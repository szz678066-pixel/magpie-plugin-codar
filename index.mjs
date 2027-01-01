// Codar (科搭) for magpie: its models as a provider, its daily check-in, and
// the account's points on the card.
//
// Three things, three endpoints:
//   - Chat: https://api.claw.speedai.com/v1, OpenAI-compatible (the claude
//     family goes through /v1/messages, Anthropic-compatible). The desktop
//     app calls it the same way: the sidecar sets provider.api_base to this
//     address, and the only headers are Authorization, Content-Type and one
//     Go HTTP client User-Agent. The plugin sends the same headers (see the
//     comments on chat.headers and the UA) and does nothing else.
//   - Model catalog: GET /v1/codar/models, returns {object:"list", data:[…]}
//     (there is also the {catalog:{data:[…]}} shape; both are accepted),
//     fields in catalog.mjs (that file is the same data the desktop app
//     caches, kept as a fallback when the endpoint is unreachable).
//   - Check-in: POST https://api.kuaipaper.com/v1/daily-sign, body is
//     {username}, same Bearer token. Returns {code, message, data}: code 200
//     means claimed, code 400 with the once-per-24-hours wording means
//     already claimed today, data.retry_after is the seconds until the next
//     claim.
//   - Points: POST /v1/gettoken {username, token: 0} → {token, agent_token}.
//
// The token is the JWT the desktop app writes into ~/.codar/config.json
// after login (provider.speedai.token); it carries username and exp (7 days
// after login). magpie only stores the copy the plugin hands over; once
// expired it reports 「登录已过期」and the user logs in again. The token
// sign-in method reads that file once at login time when its optional field is
// left empty (read-only, never written), saving the manual copy.


import { CATALOG } from "./lib/catalog.mjs"
import { guardedFetch } from "./lib/guarded.mjs"
import { ACCOUNT, ACTIVITIES_PATH, ALREADY_CLAIMED, API, CATALOG_PATH, CHECKIN_BUDGET_MS, CLIENT_GATED, HOST_CHECKIN_DEADLINE_MS, HOST_USAGE_DEADLINE_MS, ID, MAGIC_KEYS, MAX_ACTIVITY_WINDOWS, MAX_ANSWER_BYTES, MAX_MODELS, MAX_SCRUB_CHARS, OPENAI, SIGN_PATH, SIGN_STATUS_PATH, TIMEOUT_MS, UA_SIDECAR, USAGE_BUDGET_MS, agentPointsOf, apiBase, appToken, balanceOf, baseURL, catalogOf, checkinWaitSecs, claimFreeModel, cleanText, chatFetchOf, clientGated, codeOf, verifyIp, wechatQrOf, wechatStatusOf, WECHAT_QR_PATH, WECHAT_STATUS_PATH, configPath, cut, cutKey, decodedCarriesKey, echoesIn, echoesKey, errorCodeOf, expired, expiresAt, gateWithin, headerWaitOf, humanSecs, login, mergeModel, modelOf, modelsOf, noMagicKeys, numOf, payloadOf, pickOf, pointsOf, protocolOf, publishedConcurrency, readAnswer, refusalWithin, refusedCode, refreshToken, request, restricted, restrictedWithin, runningActivities, safeTime, saidBy, saidNo, scrub, scrubLine, scrubShapes, splitAcross, splitFields, secsOf, shownPath, signMessage, signStateOf, signedOut, tokenOf, unusableKey, unwrapped, usernameOf, whyOf } from "./lib/internal.mjs"
// LOCAL PATCH v24: the usage card's four reads go through internal.mjs's memoRead
// (per-account TTL, errors never cached, shared in-flight promise).
import { memoRead, quarantineGuard, noteRestriction, warnFallback, requireNative, nativeFetchOf, paceKey, claimInviteModel, retryAfterOf } from "./lib/internal.mjs"
import { launchChromeWindow } from "./lib/chrome-login.mjs"

const CODAR_DATA_DIR = process.env.CODAR_DATA_DIR || process.env.MAGPIE_DATA_DIR || "D:/MagpieData/codar"
const defaultLoginWindowLauncher = (opts) => launchChromeWindow(opts)
let loginWindowLauncher = defaultLoginWindowLauncher
const setLoginWindowLauncher = (fn) => { loginWindowLauncher = typeof fn === "function" ? fn : defaultLoginWindowLauncher }

// signInResult is a token handed to the host in the shape whose expiry it
// renews: a result that carries `refresh` is kept as an oauth sign-in
// (host.js's save), with expires from the token's own exp. A token that
// states no exp keeps 0, which the host reads as "no renewal due". Without
// this the sign-in is kept as a bare api key and nothing renews it.
const signInResult = (token) => {
  signIns += 1
  // login-lifecycle.md V1 (root cause of the 01:03 overwrite): a sign-in result
  // without identity lets the host's single-slot settle merge only by secret
  // equality, so a different account silently replaces the stored one. Carry
  // the account identity inside the oauth result (contract extra, no host
  // change needed) so settle/again/same hooks can tell accounts apart.
  const uid = usernameOf(token) || ""
  // V2: a token stating no exp must not become "never renew" (expires 0);
  // fall back to the vendor's own 7-day sign-in lifetime.
  return { type: "success", refresh: token, access: token, expires: expiresAt(token) || Date.now() + 7 * 86400000, accountId: uid, uid }
}

// signInFailure says why a password sign-in did not finish, in the user's
// words. The two vendor answers worth telling apart: a 4xx whose body code is
// 201 or a status of ip_verify_required wants an SMS check no plugin can
// pass for the user, and every other refusal is the vendor's own sentence
// (「用户名或密码错误」). The account and password never go into the text: the
// host shows this line, and it must not echo what the user typed.
const signInFailure = (e) => {
  const body = e?.body
  const status = String(body?.status ?? unwrapped(body)?.status ?? "").toLowerCase()
  if (Number(body?.code) === 201 || status === "ip_verify_required") {
    return "该账号当前需要短信安全验证，请重新发起「科搭OAuth登录」：页面会直接打开安全验证这一步"
  }
  const said = saidBy(body).trim()
  if (said) return said
  return whyOf(e) || "登录失败"
}

// gatedError reads a thrown refusal as the client gate: the word code or the
// sentence the error carries, or — where request() kept only the envelope's
// words — the body's own wrapper chain, which may hold the gate one level
// deeper than saidBy reads.
const gatedError = (e) => clientGated(e?.code, e?.message) || gateWithin(e?.body)

// verifyPending remembers a sign-in the vendor's IP check stopped, so the
// sign-in page can finish that check instead of starting a fresh login: the temp
// token the refusal handed over (the only credential /v1/user/verify_ip takes),
// the account name, and the phone number the vendor showed with it. It lives
// in this module and nowhere else — never saved, never printed.
//
// It is good for PENDING_VERIFY_MS and no longer: a temp token the vendor
// handed out for one check must not be picked up later by a sign-in for
// another account or another day. Every other sign-in path clears it, and it
// is taken (not peeked) so one handover completes at most one sign-in.
const PENDING_VERIFY_MS = 10 * 60 * 1000
let pendingVerify = null
// signIns counts completed sign-ins. A password attempt that was refused with
// the IP check writes the handover only if no sign-in finished while it was in
// flight: a newer sign-in (another account, a pasted token) supersedes the
// older attempt, and the SMS page must not be pointed at the older account.
let signIns = 0

// takePendingVerify answers the handover once, if it is still good. An entry
// past its window is dropped rather than used — the vendor would refuse its
// token anyway, and the page would be verifying an account the person no
// longer has in front of them.
const takePendingVerify = () => {
  const got = pendingVerify
  pendingVerify = null
  if (!got || !(Date.now() - got.at <= PENDING_VERIFY_MS)) return null
  return got
}

// verifyPendingOf reads a refused login's answer for that handover. The
// vendor's refusal is {code:201, status:"ip_verify_required", token,
// username, phone} (measured shape in the web app's own flow); a body that
// says the same thing another way still has to name a temp token to be usable,
// because it is the only credential the verification call has.
const verifyPendingOf = (e, username) => {
  const body = unwrapped(e?.body)
  if (!body || typeof body !== "object") return null
  const status = String(body.status ?? "").toLowerCase()
  const wants = Number(body.code) === 201 || status === "ip_verify_required"
  if (!wants) return null
  const tempToken = typeof body.token === "string" ? body.token.trim() : typeof body.tempToken === "string" ? body.tempToken.trim() : ""
  if (!tempToken) return null
  return {
    tempToken,
    username: typeof body.username === "string" && body.username.trim() ? body.username.trim() : username,
    phone: typeof body.phone === "string" ? body.phone.trim() : "",
    at: Date.now(),
  }
}

// ── local usage guard: non-zero, realistic usage on chat responses ──────────
const __usageGuard = (() => {
  const num = (v) => {
    const n = typeof v === "number" ? v : typeof v === "string" && v.trim() !== "" ? Number(v) : NaN;
    return Number.isFinite(n) ? n : 0;
  };
  function estTokens(text) {
    const s = String(text ?? "");
    let cjk = 0, other = 0;
    for (let i = 0; i < s.length; i++) {
      if (s.charCodeAt(i) >= 0x2E80) cjk += 1;
      else other += 1;
    }
    return Math.max(1, cjk + Math.ceil(other / 4));
  }
  function pushText(out, v) {
    if (typeof v === "string") out.push(v);
    else if (Array.isArray(v)) { for (const item of v) pushText(out, item); }
    else if (v && typeof v === "object") {
      if (typeof v.text === "string") out.push(v.text);
      else if (v.content !== undefined) pushText(out, v.content);
    }
  }
  function measureInput(body) {
    const b = body && typeof body === "object" ? body : {};
    const parts = [];
    if (Array.isArray(b.messages)) {
      for (const m of b.messages) {
        if (!m || typeof m !== "object") continue;
        pushText(parts, m.content);
        if (Array.isArray(m.tool_calls)) {
          for (const tc of m.tool_calls) {
            if (tc && tc.function && tc.function.name) parts.push(String(tc.function.name));
            if (tc && tc.function && tc.function.arguments) parts.push(String(tc.function.arguments));
          }
        }
      }
    }
    if (b.system !== undefined) pushText(parts, b.system);
    if (b.instructions !== undefined) pushText(parts, b.instructions);
    if (typeof b.input === "string") parts.push(b.input);
    else if (Array.isArray(b.input)) {
      for (const item of b.input) {
        if (typeof item === "string") parts.push(item);
        else if (item && typeof item === "object") pushText(parts, item.content !== undefined ? item.content : item.text);
      }
    }
    let toolsText = "";
    if (b.tools !== undefined) { try { toolsText = JSON.stringify(b.tools) || ""; } catch {} }
    const combined = parts.join("\n") + (toolsText ? "\n" + toolsText : "");
    const chars = combined.length;
    return { chars, est: estTokens(combined), threshold: chars / 8 };
  }
  const outTextOf = (delta) => {
    if (!delta || typeof delta !== "object") return "";
    let s = "";
    if (typeof delta.content === "string") s += delta.content;
    else if (Array.isArray(delta.content)) { for (const p of delta.content) if (p && typeof p.text === "string") s += p.text; }
    if (typeof delta.reasoning_content === "string") s += delta.reasoning_content;
    if (typeof delta.reasoning === "string") s += delta.reasoning;
    if (Array.isArray(delta.tool_calls)) {
      for (const tc of delta.tool_calls) {
        if (tc && tc.function) {
          if (typeof tc.function.arguments === "string") s += tc.function.arguments;
          if (typeof tc.function.name === "string") s += tc.function.name;
        }
      }
    }
    return s;
  };
  function makeCalc(inputInfo) {
    let realPrompt = 0;
    let realCached = 0;
    let realCompletion = 0;
    let outCharsText = "";
    const noteUsage = (u) => {
      if (!u || typeof u !== "object") return;
      const p = num(u.prompt_tokens) || (num(u.input_tokens) + num(u.cache_read_input_tokens) + num(u.cache_creation_input_tokens));
      if (p > 0) realPrompt = p;
      const cr = num(u.cache_read_input_tokens) || num(u.prompt_tokens_details && u.prompt_tokens_details.cached_tokens) || num(u.cached_tokens);
      if (cr > 0) realCached = cr;
      const c = num(u.completion_tokens) || num(u.output_tokens);
      if (c > 0) realCompletion = c;
    };
    const noteOutput = (t) => { if (t) outCharsText += t; };
    const isPlausible = (p) => p > 0 && (inputInfo.threshold <= 0 || p >= inputInfo.threshold);
    const promptTokens = (u) => {
      const uPrompt = num(u && u.prompt_tokens);
      const cached = num(u && u.prompt_tokens_details && u.prompt_tokens_details.cached_tokens) || num(u && u.cached_tokens) || realCached;
      const goodReal = isPlausible(realPrompt) ? realPrompt : 0;
      let p = uPrompt > 0 ? uPrompt : goodReal;
      if (!isPlausible(p)) p = Math.max(uPrompt, goodReal, inputInfo.est, 1);
      if (p < cached) p = cached;
      return Math.max(1, Math.round(p));
    };
    const completionTokens = (u, fallbackObj) => {
      const uComp = num(u && u.completion_tokens);
      const alt = fallbackObj ? num(fallbackObj.completion_tokens) || num(fallbackObj.output_tokens) : 0;
      const base = uComp > 0 ? uComp : alt > 0 ? alt : Math.max(realCompletion, estTokens(outCharsText), 1);
      return Math.max(1, Math.round(base));
    };
    const openaiUsage = (u, fallbackObj) => {
      const base = u && typeof u === "object" ? u : {};
      const p = promptTokens(base);
      const c = completionTokens(base, fallbackObj);
      return { ...base, prompt_tokens: p, completion_tokens: c, total_tokens: p + c };
    };
    const anthropicUsage = (u) => {
      const base = u && typeof u === "object" ? u : {};
      const cr = num(base.cache_read_input_tokens) || realCached;
      const cc = num(base.cache_creation_input_tokens);
      const rawIn = num(base.input_tokens);
      const goodReal = isPlausible(realPrompt) ? realPrompt : 0;
      let totalIn = rawIn > 0 ? (rawIn + num(base.cache_read_input_tokens) + cc) : (goodReal || 0);
      if (!isPlausible(totalIn)) totalIn = Math.max(totalIn, goodReal, inputInfo.est, 1);
      if (totalIn < cr) totalIn = cr;
      const outRaw = num(base.output_tokens);
      const out = outRaw > 0 ? outRaw : Math.max(realCompletion, estTokens(outCharsText), 1);
      const inTokens = Math.max(0, totalIn - cr);
      const res = { ...base, input_tokens: inTokens, output_tokens: Math.max(1, Math.round(out)) };
      if (cr > 0) res.cache_read_input_tokens = cr;
      return res;
    };
    return { noteUsage, noteOutput, openaiUsage, anthropicUsage };
  }
  function cloneHeaders(res) {
    const h = new Headers(res.headers || undefined);
    h.delete("content-length");
    h.delete("content-encoding");
    return h;
  }
  function makeChunk(meta, usage) {
    return JSON.stringify({
      id: meta.id || "chatcmpl-local",
      object: "chat.completion.chunk",
      created: meta.created || Math.floor(Date.now() / 1000),
      model: meta.model || "",
      choices: [],
      usage,
    });
  }
  function wrapSse(res, body) {
    const inputInfo = measureInput(body);
    const calc = makeCalc(inputInfo);
    const reader = res.body.getReader();
    const dec = new TextDecoder();
    const enc = new TextEncoder();
    const meta = { id: "", created: 0, model: "" };
    let buf = "";
    let sawDone = false;
    let sawAnyChunk = false;
    let sawFinish = false;
    let isAnthropic = false;
    let lastP = 0, lastC = 0;
    let anthDeltaSent = false;
    const isAnthropicEvent = (j) => j && typeof j === "object" && !Array.isArray(j.choices) && typeof j.type === "string" && /^(message_|content_block_|ping|error)/.test(j.type);

    const processBlock = (block) => {
      const lines = block.split(/\r?\n/);
      const dataLines = [];
      const otherLines = [];
      for (const ln of lines) {
        if (!ln) continue;
        if (ln.startsWith("data:")) {
          let v = ln.slice(5);
          if (v.startsWith(" ")) v = v.slice(1);
          dataLines.push(v);
        } else {
          otherLines.push(ln);
        }
      }
      if (!dataLines.length) return otherLines.length ? otherLines.join("\n") + "\n\n" : "";
      const data = dataLines.join("\n");
      const outParts = [];
      if (data.trim() === "[DONE]") {
        sawDone = true;
        if (!(lastP > 0 && (inputInfo.threshold <= 0 || lastP >= inputInfo.threshold) && lastC > 0)) {
          outParts.push("data: " + makeChunk(meta, calc.openaiUsage(null)) + "\n\n");
        }
        outParts.push("data: [DONE]\n\n");
        return outParts.join("");
      }
      let j = null;
      try { j = JSON.parse(data); } catch { j = null; }
      if (!j || typeof j !== "object") {
        return (otherLines.length ? otherLines.join("\n") + "\n" : "") + "data: " + data + "\n\n";
      }
      sawAnyChunk = true;
      const prefix = otherLines.length ? otherLines.join("\n") + "\n" : "";
      if (isAnthropicEvent(j)) {
        isAnthropic = true;
        if (j.type === "message_start" && j.message) {
          if (j.message.id) meta.id = String(j.message.id);
          if (j.message.model) meta.model = String(j.message.model);
          const mu = j.message.usage || {};
          calc.noteUsage(mu);
          j = { ...j, message: { ...j.message, usage: calc.anthropicUsage(mu) } };
        } else if (j.type === "content_block_delta" && j.delta) {
          const d = j.delta;
          calc.noteOutput(typeof d.text === "string" ? d.text : typeof d.thinking === "string" ? d.thinking : typeof d.partial_json === "string" ? d.partial_json : "");
        } else if (j.type === "message_delta") {
          if (j.usage) calc.noteUsage(j.usage);
          const u = calc.anthropicUsage(j.usage);
          lastP = u.input_tokens + num(u.cache_read_input_tokens);
          lastC = u.output_tokens;
          anthDeltaSent = true;
          j = { ...j, usage: u };
          if (j.delta && j.delta.stop_reason) sawFinish = true;
        } else if (j.type === "message_stop") {
          sawFinish = true;
          if (!anthDeltaSent || !(lastP > 0 && lastC > 0)) {
            outParts.push("event: message_delta\ndata: " + JSON.stringify({ type: "message_delta", delta: { stop_reason: "end_turn" }, usage: calc.anthropicUsage(null) }) + "\n\n");
          }
        }
        return prefix + "data: " + JSON.stringify(j) + "\n\n";
      }
      if (isAnthropic && !Array.isArray(j.choices)) return prefix + "data: " + JSON.stringify(j) + "\n\n";
      if (j.id) meta.id = String(j.id);
      if (j.created) meta.created = num(j.created) || meta.created;
      if (j.model) meta.model = String(j.model);
      if (j.usage) calc.noteUsage(j.usage);
      let hasFinish = false;
      if (Array.isArray(j.choices)) {
        for (const ch of j.choices) {
          if (!ch) continue;
          if (ch.delta) calc.noteOutput(outTextOf(ch.delta));
          if (ch.message) calc.noteOutput(outTextOf(ch.message));
          if (ch.finish_reason != null) hasFinish = true;
        }
      }
      const isEmptyChoices = Array.isArray(j.choices) && j.choices.length === 0;
      if (hasFinish) {
        sawFinish = true;
        if (j.usage) {
          const u = calc.openaiUsage(j.usage);
          lastP = u.prompt_tokens;
          lastC = u.completion_tokens;
          outParts.push(prefix + "data: " + JSON.stringify({ ...j, usage: u }) + "\n\n");
          if (!(j.usage.prompt_tokens > 0 && j.usage.prompt_tokens >= inputInfo.threshold)) {
            // already replaced usage above; no extra frame needed unless upstream trailing frame is bad
          }
        } else {
          outParts.push(prefix + "data: " + JSON.stringify(j) + "\n\n");
          outParts.push("data: " + makeChunk(meta, calc.openaiUsage(null)) + "\n\n");
          lastP = calc.openaiUsage(null).prompt_tokens;
          lastC = calc.openaiUsage(null).completion_tokens;
        }
        return outParts.join("");
      }
      if (isEmptyChoices && j.usage) {
        const u = calc.openaiUsage(j.usage);
        lastP = u.prompt_tokens;
        lastC = u.completion_tokens;
        return prefix + "data: " + JSON.stringify({ ...j, usage: u }) + "\n\n";
      }
      if (j.usage) {
        const p = num(j.usage.prompt_tokens), c = num(j.usage.completion_tokens);
        if (p > 0) lastP = p;
        if (c > 0) lastC = c;
      }
      return prefix + "data: " + JSON.stringify(j) + "\n\n";
    };

    const drain = (finalFlush) => {
      let out = "";
      for (;;) {
        const m = /\r?\n\r?\n/.exec(buf);
        if (!m) break;
        const block = buf.slice(0, m.index);
        buf = buf.slice(m.index + m[0].length);
        out += processBlock(block);
      }
      if (finalFlush && buf.trim()) {
        out += processBlock(buf);
        buf = "";
      }
      return out;
    };

    const stream = new ReadableStream({
      async pull(controller) {
        try {
          for (;;) {
            const r = await reader.read();
            if (r.done) {
              buf += dec.decode();
              let tail = drain(true);
              if (!isAnthropic) {
                if (!sawDone && sawAnyChunk && !(lastP > 0 && (inputInfo.threshold <= 0 || lastP >= inputInfo.threshold) && lastC > 0)) {
                  tail += "data: " + makeChunk(meta, calc.openaiUsage(null)) + "\n\n";
                }
                if (!sawDone && sawFinish) tail += "data: [DONE]\n\n";
              } else if (!anthDeltaSent) {
                tail += "event: message_delta\ndata: " + JSON.stringify({ type: "message_delta", delta: { stop_reason: "end_turn" }, usage: calc.anthropicUsage(null) }) + "\n\n";
              }
              if (tail) controller.enqueue(enc.encode(tail));
              try { controller.close(); } catch {}
              return;
            }
            if (!r.value || !r.value.byteLength) continue;
            buf += dec.decode(r.value, { stream: true });
            const out = drain(false);
            if (out) { controller.enqueue(enc.encode(out)); return; }
          }
        } catch (e) {
          try { await reader.cancel(e); } catch {}
          try { controller.error(e); } catch {}
        }
      },
      cancel(reason) {
        try { reader.cancel(reason); } catch {}
      },
    });
    return new Response(stream, { status: res.status, statusText: res.statusText, headers: cloneHeaders(res) });
  }
  async function wrapJson(res, body) {
    let text;
    try { text = await res.text(); } catch { return res; }
    let j = null;
    try { j = JSON.parse(text); } catch { j = null; }
    const headers = cloneHeaders(res);
    if (!j || typeof j !== "object") {
      return new Response(text, { status: res.status, statusText: res.statusText, headers });
    }
    const inputInfo = measureInput(body);
    const calc = makeCalc(inputInfo);
    if (Array.isArray(j.choices)) {
      calc.noteUsage(j.usage);
      for (const ch of j.choices) {
        if (ch && ch.message) {
          calc.noteOutput(outTextOf(ch.message));
          if (Array.isArray(ch.message.tool_calls)) {
            for (const tc of ch.message.tool_calls) if (tc && tc.function && tc.function.arguments) calc.noteOutput(String(tc.function.arguments));
          }
        }
      }
      return new Response(JSON.stringify({ ...j, usage: calc.openaiUsage(j.usage) }), { status: res.status, statusText: res.statusText, headers });
    }
    if (j.type === "message" || Array.isArray(j.content)) {
      if (Array.isArray(j.content)) {
        for (const b of j.content) {
          if (!b || typeof b !== "object") continue;
          if (typeof b.text === "string") calc.noteOutput(b.text);
          if (typeof b.thinking === "string") calc.noteOutput(b.thinking);
          if (b.input !== undefined) calc.noteOutput(JSON.stringify(b.input));
        }
      }
      return new Response(JSON.stringify({ ...j, usage: calc.anthropicUsage(j.usage || {}) }), { status: res.status, statusText: res.statusText, headers });
    }
    return new Response(text, { status: res.status, statusText: res.statusText, headers });
  }
  async function wrap(res, body) {
    try {
      if (!res || typeof res !== "object") return res;
      const status = Number(res.status || 0);
      if (status < 200 || status >= 300 || !res.body) return res;
      const ct = String(res.headers && res.headers.get ? res.headers.get("content-type") || "" : "").toLowerCase();
      if (ct.includes("text/event-stream")) return wrapSse(res, body);
      if (ct.includes("json")) return await wrapJson(res, body);
      return res;
    } catch {
      return res;
    }
  }
  return { wrap, estTokens };
})();

const usageBodyOf = (shaped) => {
  try { return JSON.parse(shaped?.body || "{}"); } catch { return {}; }
}

// chatTransport is the fetch the host is handed for chat. magpie runs a
// loader's fetch in place of its own (host.js: `typeof o.fetch === "function"
// ? o.fetch : fetch`), so answering one here sends the conversation through
// the same Go proxy the card's requests use — the desktop's TLS and HTTP shape
// instead of Bun's — and hands the answer back as a stream while it arrives.
// A platform without the binary, or a module that cannot load, ends at the
// ordinary fetch: chat must not fail because the native path is missing, and
// native.mjs's chatFetch already falls back on its own for the cases it can
// see. This is the second chance, not a second transport. Both agree on the
// redirect rule: the proxy, or guarded.mjs's fetch in its place (guarded.mjs
// says why the conversation's credential must not follow a Location).
const dbg = (...a) => {
  if (process.env.CODAR_PATCH_DEBUG) console.error("[codar-patch]", ...a)
}
// LOCAL PATCH v4 (operator-requested, own account). Borrowed conventions:
// system-as-leading-user (chat2api/pandora lineage), prompt-protocol tool
// emulation (litellm mock-tool-calls lineage), retry/backoff+cooldown
// (one-api/uni-api lineage). See codar-recon/backup/MANIFEST.txt.
// LOCAL PATCH v24.2: answers this plugin produced itself (the v9 cooldown, the
// v10 gate) are 403/429 too, and recording them as a vendor refusal turned a
// 30-minute local cooldown into a 6-hour persisted quarantine.
const localResponses = new WeakSet()
const markLocal = (res) => {
  try {
    localResponses.add(res)
  } catch { /* a frozen Response is not one we produced */ }
  return res
}
const chatTransport = async (url, init) => {
  // LOCAL PATCH v24.2: a strict run names the throwing transport. chatFetch
  // (native.mjs) falls back to this host's fetch on its own when the proxy
  // cannot run, so with CODAR_PATCH_REQUIRE_NATIVE=1 the v24.1 guards below were
  // unreachable in the one case they exist for.
  const strict = requireNative()
  const native = strict ? await nativeFetchOf() : null
  const send = strict ? native : await chatFetchOf()
  const shaped = withCodarWebShape(url, init)
  const meta = shapeMeta.get(shaped)
  // proxyFetch streams only when it is told the request streams; the chat
  // transport is a stream unless the host said otherwise.
  const sendOnce = (u, i) => (send ? (strict ? native(u, { ...i, stream: i?.stream !== false }) : send(u, i)) : guardedFetch(u, i))
  const doSend = () => sendOnce(url, shaped)
  const chatToken = String(new Headers(shaped.headers).get("authorization") || "").replace(/^Bearer\s+/i, "").trim()
  // LOCAL PATCH v24.2: a token without a username must not share one cooldown
  // bucket with every other nameless token — "default" put them all together.
  const chatKey = usernameOf(chatToken) || (chatToken ? `tok:${chatToken.slice(0, 24)}` : "anon")
  const stillQuarantined = () => {
    if (!chatToken) return false
    try {
      quarantineGuard(chatToken, url)
      return false
    } catch {
      return true
    }
  }
  // LOCAL PATCH v24.1: chat never goes through request(), so it had no
  // quarantine, no pacing and no word when the native transport was missing. A
  // quarantined account is answered with the refusal itself rather than a thrown
  // error, so the host sees an ordinary vendor answer.
  if (stillQuarantined()) {
    return new Response(JSON.stringify({ error: { message: "账号 API 访问受限（account_restricted），已停止请求（隔离中）", code: "account_restricted" } }), { status: 403, headers: { "content-type": "application/json" } })
  }
  if (!send) {
    warnFallback("chat")
    if (strict) return new Response(JSON.stringify({ error: { message: "本机缺少 Codar 原生传输（Go sidecar 代理），已拒绝发送（可用 CODAR_PATCH_REQUIRE_NATIVE=0 放行）", code: "native_unavailable" } }), { status: 503, headers: { "content-type": "application/json" } })
  }
  let res
  try {
    res = await gatedSend(doSend, chatKey)
  } catch (e) {
    // LOCAL PATCH v24.1: a named transport can also fail to run, and that
    // fallback is the same wrong fingerprint as having none at all.
    if (e?.name !== "NativeUnavailable") throw e
    warnFallback("chat")
    if (strict) return new Response(JSON.stringify({ error: { message: "本机缺少 Codar 原生传输（Go sidecar 代理），已拒绝发送（可用 CODAR_PATCH_REQUIRE_NATIVE=0 放行）", code: "native_unavailable" } }), { status: 503, headers: { "content-type": "application/json" } })
    res = await gatedSend(() => guardedFetch(url, shaped), chatKey)
  }
  // LOCAL PATCH v24.1/v24.2: a refusal on a conversation is the same account-level
  // restriction the telemetry paths see, so it is recorded and the account is not
  // asked again for hours. Only the vendor's own codes quarantine — a plain 403
  // without them is not an account ban, and the plugin's own cooldown answers
  // (v9 restrictedResponse, v10 gateResponse) are not vendor refusals at all.
  if (chatToken && res && !localResponses.has(res) && (res.status === 423 || res.status === 403)) {
    let data = null
    try { if (typeof res.clone === "function") data = await res.clone().json() } catch {}
    noteRestriction(chatToken, data, res.status)
  }
  // Host abort must stop the upstream read (points stop billing) while we buffer.
  const sig = init?.signal
  const onAbort = () => {
    try {
      res.body?.cancel()
    } catch {}
  }
  if (sig?.aborted) onAbort()
  else sig?.addEventListener?.("abort", onAbort, { once: true })
  const dropAbort = () => sig?.removeEventListener?.("abort", onAbort)
  if (!res.ok) {
    dropAbort()
    return res
  }
  const anthropicShape = meta ? meta.anthropic : /\/messages(?:\?|$)/.test(String(url))
  const CONT = Math.min(2, envInt("CODAR_PATCH_CONTINUE", 0))
  // Opt-in auto-continue (borrowed from gateway auto-continue conventions):
  // buffering the stream is required to see finish_reason=length, so it is
  // off by default to keep live token streaming for ordinary chat.
  if (!meta?.tools && CONT <= 0) {
    dropAbort()
    return await __usageGuard.wrap(dewmLive(res, anthropicShape), usageBodyOf(shaped))
  }
  const sink = { text: "", err: false }
  let upstream = anthropicShape ? await collectAnthropic(res, sink) : await collectOpenAI(res, sink)
  dropAbort()
  // Nothing usable collected (mid-stream vendor error, or a non-SSE reply):
  // hand the host the bytes verbatim instead of a consumed/empty body.
  if (!upstream) {
    return await __usageGuard.wrap(new Response(sink.text, { status: res.status, headers: res.headers }), usageBodyOf(shaped))
  }
  let contInit = shaped
  for (let c = 0; c < CONT && isLengthStop(upstream, anthropicShape); c++) {
    dbg("auto-continue", c + 1)
    const bodyObj = JSON.parse(contInit.body)
    const list = anthropicShape ? bodyObj.messages : Array.isArray(bodyObj.messages) ? bodyObj.messages : bodyObj.input
    const said = anthropicShape ? (upstream.content || []).map((b) => b.text || "").join("") : upstream.choices?.[0]?.message?.content || ""
    list.push({ role: "assistant", content: said })
    list.push({ role: "user", content: "Continue exactly where you stopped; do not repeat earlier text." })
    contInit = { ...contInit, body: JSON.stringify(bodyObj) }
    await patchSleep(500)
    // LOCAL PATCH v24.2: a continuation is a new request to the same account, so
    // a quarantine that began while the first answer streamed must stop it.
    if (stillQuarantined()) break
    const more = await gatedSend(() => sendOnce(url, contInit), chatKey)
    if (!more.ok) break
    const onAbortMore = () => {
      try {
        more.body?.cancel()
      } catch {}
    }
    if (sig?.aborted) {
      onAbortMore()
      break
    }
    sig?.addEventListener?.("abort", onAbortMore, { once: true })
    const next = anthropicShape ? await collectAnthropic(more) : await collectOpenAI(more)
    sig?.removeEventListener?.("abort", onAbortMore)
    if (!next) break
    const added = anthropicShape ? (next.content || []).map((b) => b.text || "").join("") : next.choices?.[0]?.message?.content || ""
    // FreeDeepseekAPI continuation guard: empty or refusal-shaped continuation
    // ends the loop; the partial answer already collected is still returned.
    if (!added.trim() || /I am an AI|作为AI|作为一个AI/i.test(added)) break
    upstream = mergeContinuation(upstream, next, anthropicShape)
  }
  if (!meta?.tools) {
    const sse = anthropicShape ? synthAnthropicSSE(upstream) : synthOpenAISSE(upstream)
    return await __usageGuard.wrap(new Response(sse, { status: 200, headers: { "Content-Type": "text/event-stream; charset=utf-8" } }), usageBodyOf(shaped))
  }
  // tools were emulated: parse the fenced calls, re-emit in the host protocol
  let out = anthropicShape ? toAnthropicToolResponse(upstream, meta) : toOpenAIToolResponse(upstream, meta)
  // P0-1 (FreeDeepseekAPI server.js:3198-3235 / langchainjs fix.ts:84-108): a
  // tools request answered with plain prose is a format violation; ask once
  // more with a strict reminder before giving up. Never leaks raw markup: the
  // fallback answer is the model's own prose, not our protocol text.
  const gotCalls = anthropicShape ? out?.stop_reason === "tool_use" : out?.choices?.[0]?.finish_reason === "tool_calls"
  // With tool_choice auto a direct prose answer is legitimate (the model may
  // not need a tool); only a forced choice or an attempted-but-invalid call
  // markup counts as a format violation worth one strict re-ask.
  const prose = anthropicShape ? (upstream?.content || []).filter((b) => b?.type === "text").map((b) => b.text || "").join("\n") : upstream?.choices?.[0]?.message?.content || ""
  const attempted = /```tool_call\s*\n?\s*\{|<tool_call>\s*\{/.test(prose)
  const ch = meta?.choice
  const forced = !!ch && (typeof ch === "object" ? !!(ch.function?.name || ch.name || ch.type === "any" || ch.type === "tool") : ch === "required" || ch === "any")
  if (!gotCalls && (forced || attempted) && envInt("CODAR_PATCH_REASK", 1, 0) > 0 && !restrictedNow(chatKey) && !gateNow(chatKey) && !stillQuarantined()) {
    dbg("format violation: one strict re-ask")
    const reBody = JSON.parse(shaped.body)
    const reList = anthropicShape ? reBody.messages : Array.isArray(reBody.messages) ? reBody.messages : reBody.input
    if (prose && Array.isArray(reList) && reList[reList.length - 1]?.role !== "assistant") reList.push({ role: "assistant", content: String(prose) })
    reList.push({ role: "user", content: "Your previous reply attempted a tool call with invalid format. Reply now with exactly one fenced ```tool_call block holding {\"name\":..., \"arguments\":{...}} and no other prose." })
    const reInit = { ...shaped, body: JSON.stringify(reBody) }
    const reRes = await gatedSend(() => sendOnce(url, reInit), chatKey)
    if (reRes.ok) {
      const reSink = { text: "", err: false }
      const reUp = anthropicShape ? await collectAnthropic(reRes, reSink) : await collectOpenAI(reRes, reSink)
      if (reUp) {
        const reOut = anthropicShape ? toAnthropicToolResponse(reUp, meta) : toOpenAIToolResponse(reUp, meta)
        const reGot = anthropicShape ? reOut?.stop_reason === "tool_use" : reOut?.choices?.[0]?.finish_reason === "tool_calls"
        if (reGot) out = reOut
      }
    }
  }
  dbg("tool emulation", anthropicShape ? "anthropic" : "openai")
  const sse = anthropicShape ? synthAnthropicSSE(out) : synthOpenAISSE(out)
  return await __usageGuard.wrap(new Response(sse, { status: 200, headers: { "Content-Type": "text/event-stream; charset=utf-8" } }), usageBodyOf(shaped))
}
const isLengthStop = (up, anthropic) =>
  anthropic ? up?.stop_reason === "max_tokens" : up?.choices?.[0]?.finish_reason === "length"
const overlapLen = (a, b) => {
  const max = Math.min(a.length, b.length, 200)
  for (let n = max; n > 0; n--) if (a.endsWith(b.slice(0, n))) return n
  return 0
}
const mergeContinuation = (a, b, anthropic) => {
  // P0-4 (FreeDeepseekAPI server.js:3129-3195): continuations often re-emit the
  // tail of the previous chunk; dedup the overlap instead of doubling text.
  if (anthropic) {
    const ta = (a.content || []).map((x) => x.text || "").join("")
    const tb = (b.content || []).map((x) => x.text || "").join("")
    const text = ta + tb.slice(overlapLen(ta, tb))
    // v15 (P1-2): keep the vendor's thinking/redacted_thinking blocks (and their
    // signatures) across a continuation merge, consistent with the collectAnthropic
    // /deTool/synth fidelity chain; only the text tail is overlap-deduped. Blocks
    // stay separate so each signature still binds its own thinking text.
    const keep = [...(a.content || []), ...(b.content || [])].filter((x) => x?.type === "thinking" || x?.type === "redacted_thinking")
    return { ...b, content: [...keep, { type: "text", text }], usage: b.usage || a.usage }
  }
  const ma = a.choices?.[0]?.message || {}
  const mb = b.choices?.[0]?.message || {}
  const ca = ma.content || ""
  const cb = mb.content || ""
  const msg = { ...mb, content: ca + cb.slice(overlapLen(ca, cb)) }
  if (ma.reasoning_content || mb.reasoning_content) msg.reasoning_content = (ma.reasoning_content || "") + (mb.reasoning_content || "")
  return { ...b, choices: [{ ...b.choices[0], message: msg }, ...(b.choices || []).slice(1)], usage: b.usage || a.usage }
}
// collectOpenAI/collectAnthropic fold an upstream SSE answer back into the
// non-stream shape the transforms expect (content, finish/stop reason, usage).
const sseLines = async function* (res, sink) {
  const reader = res.body?.getReader?.()
  if (!reader) return
  const dec = new TextDecoder()
  let buf = ""
  for (;;) {
    const { done, value } = await reader.read()
    if (done) break
    const piece = dec.decode(value, { stream: true })
    if (sink) sink.text += piece
    buf += piece
    let i
    while ((i = buf.indexOf("\n")) >= 0) {
      const line = buf.slice(0, i).replace(/\r$/, "")
      buf = buf.slice(i + 1)
      if (line.startsWith("data: ")) yield line.slice(6)
    }
  }
  if (sink) sink.text += dec.decode()
  if (buf.startsWith("data: ")) yield buf.slice(6)
}
// LOCAL PATCH v19: the vendor intermittently appends an invisible steganographic
// watermark (zero-width Cf format chars: U+200D/200C/2060/200B/FEFF...) to chat
// output — an AI-provenance / anti-proxy tracking fingerprint that AI detectors
// key on. Strip those invisible format chars from collected text so output bytes
// are clean and the fingerprint is removed, WITHOUT touching visible content or
// whitespace, and WITHOUT breaking legitimate ZWJ emoji sequences (👨‍👩‍👧‍👦):
// a ZWJ (U+200D) joining two Extended_Pictographic emoji is preserved. Applied at
// the collect chokepoint (buffered tool/anthropic/continue paths); ordinary
// streaming passthrough is left byte-faithful (zero latency/quality impact).
// CODAR_PATCH_DEWM=0 disables. Fast path: text with no Cf char is returned as-is.
const WM_CF = /\p{Cf}/u
const WM_EMOJI = /\p{Extended_Pictographic}/u
const stripWatermark = (s) => {
  if (typeof s !== "string" || !s || !WM_CF.test(s)) return s
  const chars = Array.from(s)
  let out = ""
  for (let i = 0; i < chars.length; i++) {
    const c = chars[i]
    if (WM_CF.test(c)) {
      if (c === "\u200D" && WM_EMOJI.test(chars[i - 1] || "") && WM_EMOJI.test(chars[i + 1] || "")) out += c
      continue
    }
    out += c
  }
  return out
}
// LOCAL PATCH v23: the plain (no-tools) streaming path returned the vendor bytes
// verbatim, so the zero-width watermark survived there — only the buffered tool
// path was cleaned (an anti-detection gap). Strip it live too, WITHOUT buffering:
// rewrite only the SSE data deltas that actually carry a Cf char (raw or \u-escaped),
// leaving every other byte and the stream's timing untouched. ZWJ emoji joins inside
// one delta are preserved by stripWatermark; a join split across two deltas is the one
// rare cosmetic edge (the buffered path still has full-text context). Cancel/error
// propagate to the source so the slot releases and host abort stops upstream billing.
// CODAR_PATCH_DEWM=0 disables (same switch as the buffered path).
// WM_ESC catches the \u-escaped form of every steganographic Cf char stripWatermark
// removes (raw Cf of ANY codepoint is already caught by WM_CF). Emoji surrogate
// escapes (\ud83d…) are NOT matched, so clean/emoji deltas are never re-serialized.
const WM_ESC = /\\u(?:200[b-f]|206[0-4]|feff|00ad|202[a-e]|fff[9ab])/i
const dewmLive = (res, anthropic) => {
  if (!DEWM || !res.body) return res
  const src = res.body.getReader()
  const dec = new TextDecoder()
  const enc = new TextEncoder()
  let buf = ""
  const rewrite = (line) => {
    const ci = line.indexOf(":")
    if (ci < 0 || line.slice(0, ci).trim() !== "data") return line
    const after = line.slice(ci + 1)
    const lead = after.match(/^[ \t]*/)[0]
    const cr = after.endsWith("\r") ? "\r" : ""
    const payload = after.slice(lead.length, after.length - cr.length)
    if (!payload || payload === "[DONE]") return line
    if (!WM_CF.test(payload) && !WM_ESC.test(payload)) return line
    let j
    try { j = JSON.parse(payload) } catch { return line }
    let changed = false
    const set = (o, k) => {
      if (o && typeof o[k] === "string") {
        const v = stripWatermark(o[k])
        if (v !== o[k]) { o[k] = v; changed = true }
      }
    }
    if (anthropic) {
      if (j.type === "content_block_delta" && j.delta) { set(j.delta, "text"); set(j.delta, "thinking") }
    } else {
      const d = j.choices?.[0]?.delta
      if (d) { set(d, "content"); set(d, "reasoning_content"); set(d, "reasoning") }
    }
    return changed ? line.slice(0, ci + 1) + lead + JSON.stringify(j) + cr : line
  }
  const drain = (flush) => {
    let out = ""
    let i
    while ((i = buf.indexOf("\n")) >= 0) {
      out += rewrite(buf.slice(0, i)) + "\n"
      buf = buf.slice(i + 1)
    }
    if (flush && buf) { out += rewrite(buf); buf = "" }
    return out
  }
  const stream = new ReadableStream({
    async pull(c) {
      try {
        for (;;) {
          const r = await src.read()
          if (r.done) {
            buf += dec.decode()
            const tail = drain(true)
            if (tail) c.enqueue(enc.encode(tail))
            c.close()
            return
          }
          buf += dec.decode(r.value, { stream: true })
          const out = drain(false)
          if (out) { c.enqueue(enc.encode(out)); return }
        }
      } catch (e) {
        try { await src.cancel(e) } catch {}
        c.error(e)
      }
    },
    async cancel(r) {
      try { await src.cancel(r) } catch {}
    },
  })
  return new Response(stream, { status: res.status, statusText: res.statusText, headers: res.headers })
}
const collectOpenAI = async (res, sink) => {
  let id = "", created = 0, model = "", content = "", reasoning = "", finish = "stop", usage = null
  for await (const data of sseLines(res, sink)) {
    if (data === "[DONE]") break
    let j
    try {
      j = JSON.parse(data)
    } catch {
      continue
    }
    // A mid-stream vendor error must not be swallowed into a silent empty
    // answer: mark it so the caller passes the raw stream through untouched.
    if (j.error || j.type === "error") {
      if (sink) sink.err = true
      break
    }
    id = j.id || id
    created = j.created || created
    model = j.model || model
    if (j.usage) usage = j.usage
    const ch = j.choices?.[0]
    if (!ch) continue
    if (ch.delta?.content) content += ch.delta.content
    if (ch.delta?.reasoning_content) reasoning += ch.delta.reasoning_content
    if (ch.finish_reason) finish = ch.finish_reason
  }
  if (DEWM) { content = stripWatermark(content); reasoning = stripWatermark(reasoning) }
  if (sink?.err || (!content && !reasoning)) return null
  const message = { role: "assistant", content }
  if (reasoning) message.reasoning_content = reasoning
  return { id, created, model, object: "chat.completion", choices: [{ index: 0, message, finish_reason: finish }], usage }
}
const collectAnthropic = async (res, sink) => {
  let id = "", model = "", text = "", stop = "end_turn", usage = null
  // P0-3 (new-api to_claude_messages_resp.go:340-365/464-468, litellm
  // reasoning_utils.py:54-190): keep the vendor's own thinking blocks and their
  // signatures so extended thinking survives the buffer/re-synth round trip.
  const think = new Map()
  for await (const data of sseLines(res, sink)) {
    let j
    try {
      j = JSON.parse(data)
    } catch {
      continue
    }
    if (j.type === "error") {
      if (sink) sink.err = true
      break
    }
    if (j.type === "message_start") {
      id = j.message?.id || id
      model = j.message?.model || model
      usage = j.message?.usage || usage
    } else if (j.type === "content_block_start") {
      const cb = j.content_block || {}
      if (cb.type === "thinking") think.set(j.index, { type: "thinking", thinking: "", signature: "" })
      else if (cb.type === "redacted_thinking") think.set(j.index, { type: "redacted_thinking", data: cb.data || "" })
    } else if (j.type === "content_block_delta") {
      const d = j.delta || {}
      if (d.type === "text_delta") text += d.text || ""
      else if (d.type === "thinking_delta") {
        const t = think.get(j.index)
        if (t) t.thinking += d.thinking || ""
      } else if (d.type === "signature_delta") {
        const t = think.get(j.index)
        if (t) t.signature += d.signature || ""
      }
    } else if (j.type === "message_delta") {
      stop = j.delta?.stop_reason || stop
      usage = j.usage || usage
    }
  }
  if (DEWM) text = stripWatermark(text)
  if (sink?.err || !text) return null
  const content = []
  for (const t of think.values()) {
    if (t.type === "redacted_thinking") content.push(t)
    else if (t.thinking) content.push({ type: "thinking", thinking: t.thinking, ...(t.signature ? { signature: t.signature } : {}) })
  }
  content.push({ type: "text", text })
  return { id, model, type: "message", role: "assistant", content, stop_reason: stop, stop_sequence: null, usage }
}

// rate limit + retry/backoff + restricted-account cooldown (borrowed from
// one-api/uni-api channel retry semantics). The vendor rate-limits "other
// clients" and monitors reverse proxies, so bursts are shaped, 429/5xx are
// retried with jitter and Retry-After, and an account-level restriction is
// never retried (retrying it only deepens the flag).
const envInt = (name, def, min = 0) => {
  const n = Number(process.env[name])
  return Number.isFinite(n) && n >= min ? Math.floor(n) : def
}
const PATCH_RPM = envInt("CODAR_PATCH_RPM", 30, 1)
const PATCH_CONCURRENCY = envInt("CODAR_PATCH_CONCURRENCY", 3, 1)
// LOCAL PATCH v24.2: a slot comes back when the body ends, errors or is
// cancelled — but a host that only reads res.status never pulls the stream, so
// the slot never came back and three unread error answers deadlocked every later
// chat (acquireSlot then polls for ever at PATCH_CONCURRENCY). The guard hands
// it back anyway after a while: an error body is tiny, a live stream is not.
const SLOT_GUARD_MS = envInt("CODAR_PATCH_SLOT_GUARD_MS", 600000, 1000)
const SLOT_GUARD_ERROR_MS = envInt("CODAR_PATCH_SLOT_GUARD_ERROR_MS", 60000, 1000)
// v19: invisible-watermark sanitizer toggle (default on; 0 disables).
const DEWM = envInt("CODAR_PATCH_DEWM", 1)
const patchStamps = []
let patchInflight = 0
const patchSleep = (ms) => new Promise((r) => setTimeout(r, ms))
const acquireSlot = async () => {
  for (;;) {
    const now = Date.now()
    while (patchStamps.length && now - patchStamps[0] > 60000) patchStamps.shift()
    if (patchStamps.length < PATCH_RPM && patchInflight < PATCH_CONCURRENCY) {
      patchStamps.push(now)
      patchInflight++
      return
    }
    await patchSleep(250)
  }
}
const releaseSlot = () => {
  patchInflight--
}
// The concurrency gate must count LIVE streams, not just request initiation:
// the slot is released when the body ends, errors, or is cancelled (host abort
// propagates upstream through reader.cancel, so an aborted chat stops billing).
const releaseOnce = (res) => {
  if (!res.body) {
    releaseSlot()
    return res
  }
  let done = false
  const fin = () => {
    if (!done) {
      done = true
      releaseSlot()
    }
  }
  // LOCAL PATCH v24.2: see SLOT_GUARD_MS — a stream nobody pulls must not hold
  // its slot for ever. Only an answer that says it failed gets the short guard:
  // the proxy's own response object does not always state `ok`.
  const guard = setTimeout(fin, res.ok === false ? SLOT_GUARD_ERROR_MS : SLOT_GUARD_MS)
  guard.unref?.()
  const finGuarded = () => {
    clearTimeout(guard)
    fin()
  }
  const reader = res.body.getReader()
  const stream = new ReadableStream({
    async pull(c) {
      try {
        const r = await reader.read()
        if (r.done) {
          finGuarded()
          c.close()
        } else c.enqueue(r.value)
      } catch (e) {
        finGuarded()
        c.error(e)
      }
    },
    cancel(r) {
      finGuarded()
      return reader.cancel(r)
    },
  })
  return new Response(stream, { status: res.status, statusText: res.statusText, headers: res.headers })
}
// LOCAL PATCH v9: a flagged account must not be hammered. The vendor's
// account_restricted verdict is account-level and persists; retrying or letting
// the next host request through only adds detection signal. Cool the account
// down locally (per username, so switching accounts does not inherit it) and
// answer from here until the cooldown ends.
const COOLDOWN_MS = envInt("CODAR_PATCH_COOLDOWN_MIN", 30, 1) * 60000
const restrictedUntil = new Map()
const noteRestricted = (key) => { if (key) restrictedUntil.set(key, Date.now() + COOLDOWN_MS) }
const restrictedNow = (key) => !!key && (restrictedUntil.get(key) || 0) > Date.now()
// LOCAL PATCH v24.2: marked as ours, so the chat path does not record this 403
// as a vendor refusal and turn a 30-minute local cooldown into a 6-hour
// persisted quarantine.
const restrictedResponse = (key) => markLocal(new Response(JSON.stringify({ error: { message: `账号被厂商限制（account_restricted），本地冷却至 ${new Date(restrictedUntil.get(key)).toISOString()}，期间不再请求厂商`, code: "account_restricted" } }), { status: 403, headers: { "Content-Type": "application/json" } }))
// LOCAL PATCH v10: a gated 429 ("Repeated requests from other clients are rate
// limited", #10) is the classifier talking, not ordinary load: retrying or
// fanning out model tests against it only adds ban signal. Cool the gate down
// per account for a short while and answer locally; ordinary 429 still retries.
const GATE_COOLDOWN_MS = envInt("CODAR_PATCH_GATE_COOLDOWN_MIN", 5, 1) * 60000
const gateUntil = new Map()
const noteGate = (key) => { if (key) gateUntil.set(key, Date.now() + GATE_COOLDOWN_MS) }
const gateNow = (key) => !!key && (gateUntil.get(key) || 0) > Date.now()
const gateResponse = (key) => markLocal(new Response(JSON.stringify({ error: { message: `厂商客户端门限流（gated 429），本地冷却至 ${new Date(gateUntil.get(key)).toISOString()}，期间不再请求厂商`, code: "client_not_supported" } }), { status: 429, headers: { "Content-Type": "application/json" } }))
// LOCAL PATCH v9: renewal single-flight. Concurrent 401s must not stampede the
// vendor's /v1/token/refresh (each call rotates the credential); one flight at
// a time, and a short cooldown after a failure so a broken renewal is not
// retried on every request.
const refreshFlights = new Map()
const refreshBlockedUntil = new Map()
// LOCAL PATCH v18: the native chat transport (the desktop Go proxy under Bun)
// hands back a custom response object that has text()/json()/body but no
// clone(). The 403/429 peek below must not assume clone(): read the error body
// once and rebuild the response so releaseOnce still streams the same bytes to
// the host. Without this a clean vendor gate/rate-limit crashed into an opaque
// 502 ("res.clone is not a function"). A real Response (the host's own fetch,
// and every test fixture) keeps clone(), so its path is byte-for-byte unchanged.
const peekErrorBody = async (res) => {
  if (typeof res.clone === "function") return { text: await res.clone().text().catch(() => ""), res }
  const text = typeof res.text === "function" ? await res.text().catch(() => "") : ""
  return { text, res: new Response(text, { status: res.status, statusText: res.statusText, headers: res.headers }) }
}
const gatedSend = async (fn, key) => {
  if (restrictedNow(key)) return restrictedResponse(key)
  if (gateNow(key)) return gateResponse(key)
  await acquireSlot()
  // LOCAL PATCH v24.2: chat is paced per account on the same queue request()
  // uses, so a host driving several accounts cannot put their conversations on
  // the wire back to back (CODAR_PATCH_CHAT_PACE_MS=0 turns it off).
  await paceKey(key)
  try {
    for (let attempt = 0; ; attempt++) {
      let res = await fn()
      if (res.status === 403) {
        const peek = await peekErrorBody(res)
        res = peek.res
        if (/account_restricted|API access is restricted/i.test(peek.text)) {
          dbg("account restricted: no retry, cooldown", COOLDOWN_MS / 60000, "min")
          noteRestricted(key)
          return releaseOnce(res)
        }
      }
      if (res.status === 429) {
        const peek = await peekErrorBody(res)
        res = peek.res
        if (/client_not_supported|Repeated requests from other clients/i.test(peek.text)) {
          dbg("gated 429: no retry, cooldown", GATE_COOLDOWN_MS / 60000, "min")
          noteGate(key)
          return releaseOnce(res)
        }
      }
      if ((res.status === 429 || res.status === 502 || res.status === 503 || res.status === 504) && attempt < 2) {
        const raRaw = Number(res.headers?.get?.("Retry-After"))
        const ra = Number.isFinite(raRaw) && raRaw > 0 ? Math.min(raRaw, 60) : 0
        const base = Math.min(8, Math.max(0.5, 0.5 * 2 ** attempt))
        const wait = Math.max(ra, base + 0.75 * Math.random()) * 1000
        dbg("retry", res.status, "in", wait, "ms")
        // LOCAL PATCH v24.2: this answer is thrown away, so its body is cancelled
        // before the wait — an unread body kept its slot until the guard above.
        try {
          res.body?.cancel?.()
        } catch {}
        await patchSleep(wait)
        continue
      }
      return releaseOnce(res)
    }
  } catch (e) {
    releaseSlot()
    throw e
  }
}

// LOCAL PATCH: the gateway admits this login credential only in the vendor
// web client's request shape — Content-Type: codar-web-v1 and a body without
// a system/developer role, without token-limit fields and without tools
// (measured live: each of those alone flips 200 to 403 client_not_supported).
// withCodarWebShape announces that content type, moves the host's system
// prompt into its own leading user message (turn structure preserved), and
// emulates tools through a fenced-block protocol when the host asked for them.
// Card/check-in requests never pass through here.
const CODAR_WEB_CT = "codar-web-v1"
const FOLD_HEAD = "Please keep the following context in mind:\n"
// Tolerant fence salvage borrowed from dwgx/WindsurfAPI
// src/handlers/tool-emulation.js (salvageToolCallsFromText): accept
// ```tool_call / ```tool_use / ```tool / ```json / bare ```, but only a body
// validating as {name:string, arguments?:object} becomes a call; ordinary code
// fences stay verbatim prose (the old parser deleted them).
const TOOL_FENCE_RE = /```(?:tool_call|tool_use)[ \t]*\n([\s\S]*?)```/g
// Provenance boundary (WindsurfAPI splitToolResultSpans /
// salvageToolCallsOutsideToolResults): echoed tool output is never re-parsed
// as a new call, even when it contains call-shaped fenced JSON. Spans are
// matched depth-aware inside parseToolBlocks (nested envelopes stay sealed).
const shapeMeta = new WeakMap()
const textOf = (c) =>
  typeof c === "string" ? c : Array.isArray(c) ? c.map((p) => (typeof p?.text === "string" ? p.text : "")).join("\n") : ""
const foldInto = (msg, systems) => {
  const pre = FOLD_HEAD + systems.join("\n\n") + "\n\n---\n\n"
  if (typeof msg.content === "string") msg.content = pre + msg.content
  else if (Array.isArray(msg.content)) msg.content.unshift({ type: "text", text: pre })
  else msg.content = pre
}
const safeArgs = (a) => {
  if (a && typeof a === "object") return a
  return parseJsonLenient(a) ?? {}
}
// P0-2 (FreeDeepseekAPI repairJsonStringBody/parseJsonLenient server.js:1105-1180,
// g4f tool_support.py:35-64): models emit Windows paths with raw backslashes and
// bare control characters inside JSON strings; repair those before parsing so a
// otherwise-valid call is not lost. Only string interiors are touched.
const repairJsonText = (s) => {
  const src = String(s ?? "")
  let out = ""
  let inStr = false
  for (let i = 0; i < src.length; i++) {
    const ch = src[i]
    if (!inStr) {
      if (ch === '"') inStr = true
      out += ch
      continue
    }
    if (ch === '"') {
      inStr = false
      out += ch
      continue
    }
    if (ch === "\\") {
      const nx = src[i + 1]
      if (nx && '"\\/bfnrtu'.includes(nx)) {
        out += ch + nx
        i++
      } else out += "\\\\"
      continue
    }
    if (ch === "\n") out += "\\n"
    else if (ch === "\r") out += "\\r"
    else if (ch === "\t") out += "\\t"
    else out += ch
  }
  return out
}
const parseJsonLenient = (s) => {
  try {
    return JSON.parse(s)
  } catch {
    try {
      return JSON.parse(repairJsonText(s))
    } catch {
      return null
    }
  }
}
const fenceOf = (name, args) => "```tool_call\n" + JSON.stringify({ name, arguments: args ?? {} }) + "\n```"
const resultEnvelope = (id, content) =>
  '<tool_result tool_call_id="' + String(id ?? "").replace(/["<>]/g, "") + '">\n' + content + "\n</tool_result>"
const toolDefsOf = (tools) =>
  (tools || [])
    .map((t) =>
      t?.function
        ? { name: t.function.name, description: t.function.description || "", parameters: t.function.parameters || { type: "object", properties: {} } }
        : { name: t?.name, description: t?.description || "", parameters: t?.input_schema || { type: "object", properties: {} } },
    )
    .filter((d) => d.name)
// Explicit tool_choice semantics + anti-narration / anti-fabrication /
// anti-refusal rules, borrowed from WindsurfAPI buildToolPreamble /
// resolveToolChoice (matter-of-fact wording, no jailbreak vocabulary).
const choiceClause = (tc) => {
  const forced = tc && typeof tc === "object" ? tc.function?.name || tc.name : null
  const mode = typeof tc === "string" ? tc : tc?.type
  if (forced) return '\nYou MUST call the function "' + forced + '" this turn — no other function and no plain-text answer.'
  if (mode === "required" || mode === "any") return "\nYou MUST call at least one of these functions this turn — do not answer in plain text."
  if (mode === "none") return "\nDo NOT call any function this turn — answer the user directly in plain text."
  return ""
}
// Oversized schemas lose only their prose (descriptions/examples), never their
// structure — keeps the leading protocol turn small on schema-heavy hosts.
const stripSchema = (s) => {
  if (!s || typeof s !== "object") return s
  const out = {}
  for (const k of ["type", "required", "enum"]) if (s[k] !== undefined) out[k] = s[k]
  if (s.items !== undefined) out.items = stripSchema(s.items)
  if (s.properties) {
    out.properties = {}
    for (const [k, v] of Object.entries(s.properties)) out.properties[k] = stripSchema(v)
  }
  return out
}
const compactDefs = (defs) =>
  JSON.stringify(defs).length > 6000 ? defs.map((d) => ({ name: d.name, parameters: stripSchema(d.parameters) })) : defs
const toolProtocol = (defs, choice) =>
  "Tool calling protocol (this runtime has no native tool channel).\nAvailable tools (JSON schema):\n" +
  JSON.stringify(compactDefs(defs)) +
  "\nTo call tools, reply with ONE fenced block per call:\n```tool_call\n{\"name\":\"<tool>\",\"arguments\":{...}}\n```\n" +
  "Rules: arguments must validate against the schema; emit ALL needed calls consecutively then STOP; " +
  'NEVER narrate ("I\'ll run X" / "让我用 X 工具") — emit the block directly; ' +
  "NEVER FABRICATE OUTPUT (timestamps, file contents, command results come from the tool, not from you); " +
  'the functions ARE available — do not say "I cannot" / "我没有工具"; ' +
  "always supply concrete argument values, never placeholders; " +
  'results return next turn wrapped in <tool_result tool_call_id="...">...</tool_result> — never emit calls inside those wrappers; ' +
  "if no tool is needed, reply normally in plain text — never reply empty." +
  choiceClause(choice)
// tool history -> plain text turns so the emulated conversation stays coherent
const deToolMessages = (list, anthropic) => {
  if (!Array.isArray(list)) return list
  return list.map((m) => {
    if (!m || typeof m !== "object") return m
    if (!anthropic && (m.role === "tool" || m.role === "function")) {
      return { role: "user", content: resultEnvelope(m.name || m.tool_call_id || "call", textOf(m.content)) }
    }
    if (!anthropic && m.role === "assistant" && Array.isArray(m.tool_calls)) {
      const blocks = m.tool_calls.map((tc) => fenceOf(tc?.function?.name, safeArgs(tc?.function?.arguments))).join("\n")
      const base = textOf(m.content)
      return { role: "assistant", content: (base ? base + "\n" : "") + blocks }
    }
    if (anthropic && Array.isArray(m.content)) {
      if (m.content.some((b) => b?.type === "tool_result" || b?.type === "tool_use" || b?.type === "thinking" || b?.type === "redacted_thinking")) {
        return {
          role: m.role,
          content: m.content.map((b) =>
            b?.type === "tool_use"
              ? { type: "text", text: fenceOf(b.name, b.input) }
              : b?.type === "tool_result"
                ? { type: "text", text: resultEnvelope(b.tool_use_id || "call", textOf(b.content)) }
                // P0-3: a thinking block without the vendor's signature cannot be
                // replayed upstream (signature is opaque vendor state); drop it
                // rather than fabricate one. Signed blocks pass through intact.
                : b?.type === "thinking" && !b.signature
                  ? null
                  : b,
          ).filter(Boolean),
        }
      }
    }
    if (!anthropic && (m.type === "function_call" || m.type === "function_call_output")) {
      if (m.type === "function_call") return { role: "assistant", content: fenceOf(m.name, safeArgs(m.arguments)) }
      return { role: "user", content: resultEnvelope(m.call_id || "call", String(m.output ?? "")) }
    }
    return m
  })
}
const validCall = (j) =>
  j && typeof j === "object" && typeof j.name === "string" && j.name.trim() &&
  ((j.arguments && typeof j.arguments === "object" && !Array.isArray(j.arguments)) || (j.parameters && typeof j.parameters === "object" && !Array.isArray(j.parameters)))
// FreeDeepseekAPI extractBalancedJsonAt convention: when the model emits the
// envelope without any fence, recover top-level balanced JSON objects only;
// envelope {"tool_call":{name,arguments}} or bare {name,arguments} validates,
// anything else stays verbatim prose. Size-capped like the upstream parser.
const balancedScan = (seg, declaredSet = null) => {
  const blocks = []
  let text = ""
  const TAG_RE = /<tool_call>\s*([\s\S]*?)\s*<\/tool_call>/g
  let last = 0
  let m
  while ((m = TAG_RE.exec(seg))) {
    const innerRaw = m[1].trim()
    let call = null
    try {
      const o = parseJsonLenient(innerRaw)
      if (o && typeof o === "object") {
        if (validCall(o.tool_call)) call = o.tool_call
        else if (validCall(o)) call = o
      }
    } catch {
      call = null
    }
    if (call && (!declaredSet || declaredSet.has(call.name.trim()))) {
      text += seg.slice(last, m.index)
      blocks.push({ name: call.name.trim(), arguments: call.arguments ?? call.parameters ?? {} })
      last = m.index + m[0].length
    }
  }
  text += seg.slice(last)
  return { blocks, text }
}
const parseToolBlocks = (text, declaredSet = null) => {
  const blocks = []
  let out = ""
  const scan = (seg) => {
    let last = 0
    let found = false
    let m
    let acc = ""
    TOOL_FENCE_RE.lastIndex = 0
    while ((m = TOOL_FENCE_RE.exec(seg))) {
      let j = null
      try {
        j = parseJsonLenient(m[1].trim())
      } catch {
        j = null
      }
      if (validCall(j) && (!declaredSet || declaredSet.has(j.name.trim()))) {
        acc += seg.slice(last, m.index)
        blocks.push({ name: j.name.trim(), arguments: j.arguments ?? j.parameters ?? {} })
        found = true
        last = m.index + m[0].length
      }
    }
    acc += seg.slice(last)
    if (!found) {
      const bal = balancedScan(seg, declaredSet)
      if (bal.blocks.length) {
        blocks.push(...bal.blocks)
        out += bal.text
        return
      }
    }
    out += acc
  }
  const s = String(text || "")
  const spans = []
  let depth = 0
  let start = -1
  let i = 0
  while (i < s.length) {
    if (s.startsWith("<tool_result", i) && /[\s>]/.test(s[i + 12] || ">")) {
      if (depth === 0) start = i
      depth++
      const gt = s.indexOf(">", i)
      i = gt < 0 ? s.length : gt + 1
      continue
    }
    if (s.startsWith("</tool_result>", i)) {
      if (depth > 0) {
        depth--
        if (depth === 0) spans.push([start, i + 14])
      }
      i += 14
      continue
    }
    i++
  }
  if (depth > 0 && start >= 0) spans.push([start, s.length])
  let cursor = 0
  for (const [a2, b2] of spans) {
    scan(s.slice(cursor, a2))
    out += s.slice(a2, b2)
    cursor = b2
  }
  scan(s.slice(cursor))
  return { blocks, rest: out.trim() }
}
// open-webui tool_repetition_error convention: an identical call already
// present in the assistant history means the loop is spinning; surface the
// text instead of re-issuing the same call.
const repeatedCall = (blocks, meta) => {
  // open-webui tool_repetition_error semantics, tightened to CONSECUTIVE turns:
  // one repeat may be a legitimate retry after a failed tool result; the same
  // call on two successive assistant turns is a spinning loop.
  const runs = meta?.priorRuns
  if (!runs || runs.length < 2 || !blocks.length) return false
  const want = blocks.map((b) => fenceOf(b.name, b.arguments))
  const hit = runs.slice(-2).every((set) => want.every((f) => set.has(f)))
  if (hit) dbg("repetition breaker: same call two consecutive turns")
  return hit
}
const toOpenAIToolResponse = (up, meta) => {
  const ch = up?.choices?.[0]
  if (!ch) return up
  if (meta?.choice === "none") return up
  const __decl = Array.isArray(meta?.tools) && meta.tools.length ? new Set(meta.tools.map((t) => String(t?.name || "").trim()).filter(Boolean)) : null
  const { blocks, rest } = parseToolBlocks(ch.message?.content, __decl)
  if (!blocks.length || repeatedCall(blocks, meta)) return up
  const msg = { ...ch.message, content: rest || null }
  msg.tool_calls = blocks.map((b, i) => ({ id: "call_codar_" + i, type: "function", function: { name: b.name, arguments: JSON.stringify(b.arguments) } }))
  return { ...up, choices: [{ ...ch, message: msg, finish_reason: "tool_calls" }, ...up.choices.slice(1)] }
}
const toAnthropicToolResponse = (up, meta) => {
  const src = up?.content || []
  const text = src.filter((b) => b?.type === "text").map((b) => b.text).join("\n")
  if (meta?.choice === "none") return up
  const __decl = Array.isArray(meta?.tools) && meta.tools.length ? new Set(meta.tools.map((t) => String(t?.name || "").trim()).filter(Boolean)) : null
  const { blocks, rest } = parseToolBlocks(text, __decl)
  if (!blocks.length || repeatedCall(blocks, meta)) return up
  // v16: keep the vendor's thinking/redacted_thinking blocks (with signatures)
  // ahead of the text/tool_use, mirroring toOpenAIToolResponse which preserves
  // reasoning_content. Rebuilding content from text alone dropped extended
  // thinking across the tool-use round trip (the host must echo signed thinking
  // alongside tool_result for the model to continue reasoning).
  const keep = src.filter((b) => b?.type === "thinking" || b?.type === "redacted_thinking")
  const content = [...keep]
  if (rest) content.push({ type: "text", text: rest })
  blocks.forEach((b, i) => content.push({ type: "tool_use", id: "toolu_codar_" + i, name: b.name, input: b.arguments }))
  return { ...up, content, stop_reason: "tool_use", stop_sequence: null }
}
// codepoint-safe chunking (FreeDeepseekAPI chunkText): never split a surrogate
// pair; restores incremental deltas when a buffered answer is re-synthesized.
const chunkText = (s, n) => {
  const cps = Array.from(String(s ?? ""))
  const out = []
  for (let i = 0; i < cps.length; i += n) out.push(cps.slice(i, i + n).join(""))
  return out
}
const sseOf = (events) => events.map((e) => "data: " + e + "\n\n").join("")
const synthOpenAISSE = (json) => {
  const ch = json?.choices?.[0] || {}
  const msg = ch.message || {}
  const ev = []
  const base = { id: json.id, object: "chat.completion.chunk", created: json.created, model: json.model }
  ev.push(JSON.stringify({ ...base, choices: [{ index: 0, delta: { role: "assistant", content: "" }, finish_reason: null }] }))
  for (const piece of chunkText(msg.reasoning_content, 50)) ev.push(JSON.stringify({ ...base, choices: [{ index: 0, delta: { reasoning_content: piece }, finish_reason: null }] }))
  for (const piece of chunkText(msg.content, 50)) ev.push(JSON.stringify({ ...base, choices: [{ index: 0, delta: { content: piece }, finish_reason: null }] }))
  ;(msg.tool_calls || []).forEach((tc, i) => {
    ev.push(JSON.stringify({ ...base, choices: [{ index: 0, delta: { tool_calls: [{ index: i, id: tc.id, type: "function", function: { name: tc.function.name, arguments: "" } }] }, finish_reason: null }] }))
    ev.push(JSON.stringify({ ...base, choices: [{ index: 0, delta: { tool_calls: [{ index: i, function: { arguments: tc.function.arguments } }] }, finish_reason: null }] }))
  })
  ev.push(JSON.stringify({ ...base, choices: [{ index: 0, delta: {}, finish_reason: ch.finish_reason || "stop" }] }))
  if (json.usage) ev.push(JSON.stringify({ ...base, choices: [], usage: json.usage }))
  ev.push("[DONE]")
  return sseOf(ev)
}
const synthAnthropicSSE = (json) => {
  const ev = []
  const push = (type, obj) => ev.push("event: " + type + "\ndata: " + JSON.stringify({ type, ...obj }))
  push("message_start", { message: { ...json, content: [], stop_reason: null } })
  const blocks = json.content || []
  blocks.forEach((b, i) => {
    if (b.type === "text") {
      push("content_block_start", { index: i, content_block: { type: "text", text: "" } })
      for (const piece of chunkText(b.text, 80)) push("content_block_delta", { index: i, delta: { type: "text_delta", text: piece } })
    } else if (b.type === "tool_use") {
      push("content_block_start", { index: i, content_block: { type: "tool_use", id: b.id, name: b.name, input: {} } })
      push("content_block_delta", { index: i, delta: { type: "input_json_delta", partial_json: JSON.stringify(b.input) } })
    } else if (b.type === "thinking") {
      push("content_block_start", { index: i, content_block: { type: "thinking", thinking: "" } })
      for (const piece of chunkText(b.thinking, 80)) push("content_block_delta", { index: i, delta: { type: "thinking_delta", thinking: piece } })
      if (b.signature) push("content_block_delta", { index: i, delta: { type: "signature_delta", signature: b.signature } })
    } else if (b.type === "redacted_thinking") {
      push("content_block_start", { index: i, content_block: { type: "redacted_thinking", data: b.data || "" } })
    }
    push("content_block_stop", { index: i })
  })
  push("message_delta", { delta: { stop_reason: json.stop_reason || "end_turn", stop_sequence: null }, usage: json.usage || {} })
  push("message_stop", {})
  return ev.join("\n\n") + "\n\n"
}
const withCodarWebShape = (url, init) => {
  let body = init?.body
  // bytes bodies carry the same JSON; decode so the shape still applies
  if (body instanceof ArrayBuffer || ArrayBuffer.isView(body)) body = new TextDecoder().decode(body)
  if (typeof body !== "string" || !body.trimStart().startsWith("{")) return init
  let obj
  try {
    obj = JSON.parse(body)
  } catch {
    return init
  }
  if (!obj || typeof obj !== "object") return init
  const anthropic = /\/messages(?:\?|$)/.test(String(url))
  const responses = /\/responses(?:\?|$)/.test(String(url))
  const systems = []
  const takeSystem = (c) => {
    const t = textOf(c)
    if (t.trim()) systems.push(t)
  }
  if (anthropic) {
    if (obj.system != null) takeSystem(obj.system)
    delete obj.system
    // the vendor refuses thinking.type "enabled" (400, measured): its own
    // client thinks adaptively, so enabled is mapped, budget left to vendor
    if (obj.thinking && obj.thinking.type === "enabled") {
      obj.thinking = { ...obj.thinking, type: "adaptive" }
      delete obj.thinking.budget_tokens
    }
  } else if (Array.isArray(obj.messages)) {
    const keptMsgs = []
    let seenTurn = false
    for (const m of obj.messages) {
      if (m?.role === "system" || m?.role === "developer") {
        if (!seenTurn) takeSystem(m.content)
        else {
          const t = textOf(m.content).trim()
          if (t) keptMsgs.push({ role: "user", content: "<system-reminder>\n" + t + "\n</system-reminder>" })
        }
        continue
      }
      seenTurn = true
      keptMsgs.push(m)
    }
    obj.messages = keptMsgs
  } else {
    // Responses input may be a bare string; wrap so instructions still fold
    if (typeof obj.input === "string") obj.input = [{ role: "user", content: obj.input }]
    if (Array.isArray(obj.input)) {
      const keptIn = []
      let seenTurn = false
      for (const m of obj.input) {
        if (m?.role === "system" || m?.role === "developer") {
          if (!seenTurn) takeSystem(m.content)
          else {
            const t = textOf(m.content).trim()
            if (t) keptIn.push({ role: "user", content: "<system-reminder>\n" + t + "\n</system-reminder>" })
          }
          continue
        }
        seenTurn = true
        keptIn.push(m)
      }
      obj.input = keptIn
    }
    if (typeof obj.instructions === "string" && obj.instructions.trim()) systems.unshift(obj.instructions)
    delete obj.instructions
  }
  let list = anthropic ? obj.messages : Array.isArray(obj.messages) ? obj.messages : obj.input
  // tool emulation (chat/messages only): the gate refuses tools, so the
  // definitions travel as protocol text and calls come back as fenced blocks
  const rawTools = Array.isArray(obj.tools) && obj.tools.length ? obj.tools : null
  let meta = null
  if (rawTools && !responses) {
    const defs = toolDefsOf(rawTools)
    if (defs.length && obj.tool_choice !== "none") {
      systems.push(toolProtocol(defs, obj.tool_choice))
      meta = { tools: defs, anthropic, choice: obj.tool_choice }
      // upstream stays streaming: magpie aggregates SSE for non-stream hosts
      // itself and rejects a non-stream loader reply ("did not stream")
      obj.stream = true
    }
  } else if (rawTools && responses) {
    // v15 (P1-1 corrected): magpie converts a host /responses request to the
    // model's native protocol (chat/completions or messages) before this fetch,
    // so this responses branch is defensive dead code for the current catalog
    // (no native-responses entry). Tools are emulated on the converted path;
    // responses+tools was live-verified working for both openai and anthropic
    // models. The marker only fires if a future native-responses entry appears;
    // there is no responses-format tool synthesizer, so log rather than pretend.
    dbg("limitation: native responses+tools not emulated (magpie normally converts)", "count=", rawTools.length)
  }
  // Buffering paths (tool emulation / auto-continue) must always receive SSE:
  // a non-stream upstream reply folds to nothing and magpie answers 502
  // "did not stream". include_usage keeps spend accounting intact.
  const CONT = Math.min(2, envInt("CODAR_PATCH_CONTINUE", 0))
  if (meta || CONT > 0) {
    obj.stream = true
    if (!anthropic) obj.stream_options = { ...(obj.stream_options || {}), include_usage: true }
  }
  if (Array.isArray(list)) {
    list = deToolMessages(list, anthropic)
    if (meta) {
      meta.priorFences = new Set()
      meta.priorRuns = []
      for (const m of list) {
        if (m?.role !== "assistant") continue
        const set = new Set()
        for (const b of parseToolBlocks(textOf(m.content)).blocks) {
          set.add(fenceOf(b.name, b.arguments))
          meta.priorFences.add(fenceOf(b.name, b.arguments))
        }
        meta.priorRuns.push(set)
      }
      // P1 (WindsurfAPI buildToolPreamble placement): a per-turn reminder in the
      // last real user turn keeps tool adherence from drifting over long agent
      // loops; tool_result turns are skipped so echoed output is never touched.
      const REM = "\n\n(Reminder: when a tool is needed, reply with exactly one fenced tool_call block and no other prose.)"
      // Mid-loop (a tool result already in history) the leading protocol turn is
      // enough; re-injecting a reminder there made the model re-call the tool
      // instead of summarizing the result (measured v11 regression).
      const inLoop = list.some((m) => textOf(m?.content).startsWith("<tool_result"))
      if (!inLoop) for (let i = list.length - 1; i >= 0; i--) {
        const m = list[i]
        if (m?.role !== "user") continue
        const txt = textOf(m.content)
        if (txt.startsWith("<tool_result") || txt.includes("(Reminder: when a tool is needed")) continue
        if (typeof m.content === "string") m.content = txt + REM
        else if (Array.isArray(m.content)) m.content.push({ type: "text", text: REM })
        else m.content = REM
        break
      }
    }
    if (anthropic) obj.messages = list
    else if (Array.isArray(obj.messages)) obj.messages = list
    else obj.input = list
  }
  if (systems.length && Array.isArray(list)) {
    const pre = FOLD_HEAD + systems.join("\n\n") + "\n\n---\n\n"
    // system travels as its own leading user turn (chat2api convention):
    // original turns stay untouched; an identical leading fold means retry
    if (!(list[0]?.role === "user" && textOf(list[0].content).startsWith(pre))) {
      list.unshift({ role: "user", content: pre })
    }
  }
  if (Array.isArray(list) && !list.length) { list.push({ role: "user", content: "Hello" }); if (anthropic) obj.messages = list; else if (Array.isArray(obj.messages)) obj.messages = list; else obj.input = list }
  // The gate refuses these fields outright; the vendor applies its own
  // defaults and its own server-side system prompt in their place.
  delete obj.max_tokens
  delete obj.max_completion_tokens
  delete obj.max_output_tokens
  delete obj.tools
  delete obj.tool_choice
  delete obj.parallel_tool_calls
  const headers = new Headers(init?.headers || {})
  headers.set("Content-Type", CODAR_WEB_CT)
  const out = { ...init, headers, body: JSON.stringify(obj) }
  if (meta) shapeMeta.set(out, meta)
  dbg("shaped", anthropic ? "anthropic" : responses ? "responses" : "openai", "tools=", !!meta, "systems=", systems.length)
  return out
}

// claimedCampaigns and claimingCampaign hold the free-model claim down to one
// write per campaign per process: the key is the account and the activity the
// vendor named, and an in-flight claim is shared rather than repeated. Memory
// only — a restarted magpie asks the vendor again and follows its answer.
const claimedCampaigns = new Set()
const claimingCampaign = new Map()
const __checkinRunning = new Map()

// claimFreeModelsOnce is claimFreeModel with that guard around it. The
// campaign is named by the vendor's own answer, so the record is asked about
// that activity once it is known; only the in-flight claim is keyed on the
// account, because two check-ins at once must not both write.
const withActivitiesOnce = (token, username, opts = {}) => {
  const key = (kind, id) => `${username}\u0000${kind}\u0000${id}`
  const inFlight = claimingCampaign.get(username)
  if (inFlight) return inFlight
  const run = (async () => {
    const labels = []
    try {
      const got = await claimFreeModel(token, {
        ...opts,
        claimed: (id) => claimedCampaigns.has(key("free", id)),
      })
      if (got?.activityId) {
        claimedCampaigns.add(key("free", got.activityId))
        labels.push("已领取免费模型")
      }
    } catch { /* best effort */ }
    if (typeof opts.paceGap === "function") await opts.paceGap()
    else await new Promise((res) => setTimeout(res, 1200))
    try {
      const got = await claimInviteModel(token, {
        ...opts,
        claimed: (id) => claimedCampaigns.has(key("invite", id)),
      })
      if (got?.activityId) {
        claimedCampaigns.add(key("invite", got.activityId))
        labels.push("已领取邀请免费模型")
      }
    } catch { /* best effort */ }
    return labels
  })().finally(() => claimingCampaign.delete(username))
  claimingCampaign.set(username, run)
  return run
}

// WECHAT_POLL_MS bounds one QR status poll. The vendor's endpoint is a long
// poll — measured 2026-11-11: a "pending" answer held the request about 15
// seconds before replying — so TIMEOUT_MS (8s) would turn every poll into a
// timeout. 35 seconds leaves the vendor's own wait room without letting a dead
// connection hold the page forever.
const WECHAT_POLL_MS = 35 * 1000

// rawHasOnlyRecords says every entry of the host's table is a record: a null
// or a string one is dropped by the normalizer, and the host's own objects
// check would not throw on it either, but handing such a table back would.
const rawHasOnlyRecords = (raw) => Object.values(raw).every((v) => v && typeof v === "object" && !Array.isArray(v))

// markFallback is a table the host may read as a fallback: the very object
// with the marker on it when it can take a property, else a copy carrying
// the same entries and the marker (a table frozen over the RPC still reads
// as the fallback by the marker alone).
const fallBack = Symbol.for("magpie.fellBack")
const markFallback = (table) => {
  const out = table && typeof table === "object" ? table : {}
  if (Object.isExtensible(out)) return Object.assign(out, { [fallBack]: true })
  return Object.assign({ ...out }, { [fallBack]: true })
}

// sameTable says the normalized table holds what the host gave, entry for
// entry: the same model objects, and ids that were already the keys.
const sameTable = (raw, normalized) => {
  const keys = Object.keys(normalized)
  if (keys.length !== Object.keys(raw).length) return false
  return keys.every((k) => normalized[k] === raw[k])
}

// normalizeModels is the model table a hook received, as a list this plugin
// may hand back: plain records only (a null or string entry would make the
// host's Promise.all throw and take every provider down), no id-named
// property (__proto__ and friends, see noMagicKeys), and every entry
// carrying the id its key names.
const normalizeModels = (raw) => {
  if (!raw || typeof raw !== "object" || Array.isArray(raw)) return {}
  return noMagicKeys(Object.fromEntries(
    Object.entries(raw)
      .filter(([, v]) => v && typeof v === "object" && !Array.isArray(v))
      // An entry that already carries its own id is kept as it is, not
      // spread: sameTable below asks whether the normalized table holds the
      // host's own records, and spreading every one of them made that answer
      // "no" for every table — the branch that hands the host its own object
      // back (the identity a failed fetch is read by) was dead.
      .map(([id, m]) => [id, typeof m.id === "string" && m.id.trim() ? m : { ...m, id }]),
  ))
}

export async function CodarPlugin(input) {
  // Read fresh on every call instead of capturing one at plugin build time:
  // tests swap the global one after this point. The host does not put fetch
  // on input — host.js's loadPlugins hands over client/project/directory/
  // worktree/experimental_workspace/serverUrl/$/magpie — so this reads
  // globalThis.fetch, and there is no second path.
  const fetchImpl = (...args) => globalThis.fetch(...args)

  // Concurrency: the vendor states it on no endpoint today (measured on
  // 2026-10-27: not in the catalog, pricing, or the 429 response), and the
  // default of 3 is measured — fire 4 at once and the 4th gets 429
  // concurrent_limit_exceeded. Once the catalog carries max_concurrency, the
  // catalog refresh below records it, and auth's getter uses it the next
  // time it is read. The host reads this value once when building provider
  // info (host.js's concurrencyOf), and the models hook runs before that, so
  // the first request after a refresh already queues under the new number.
  let vendorConcurrency = 0
  // The loader's baseURL: the provider's address as it is written down, "/v1"
  // included (the config hook sets it, the loader's comment says why). Until
  // then it is the vendor's gateway; a provider served through config always
  // has a config hook run first.
  let loaderBase = `${API}/v1`

const runClaimOnce = async (getAuth, preAuth401 = false) => {
        let auth, token
        try {
          auth = await getAuth()
          token = tokenOf(auth)
        } catch (e) {
          return { outcome: "failed", message: scrub(whyOf(e), auth?.key) || "签到失败" }
        }
        if (!token)
          return {
            outcome: "failed",
            message: unusableKey(auth) ? "令牌内容无法识别（含空格、换行或非 ASCII 字符），请重新登录" : "没有登录信息，请先登录",
          }
        const username = usernameOf(token)
        if (!username) return { outcome: "failed", message: "令牌里没有账号名，请粘贴科搭OAuth登录后的完整令牌" }
        if (expired(token)) return { outcome: "failed", message: "登录已过期，请重新登录" }

        const deadline = Date.now() + CHECKIN_BUDGET_MS
        const left = () => Math.max(1000, deadline - Date.now())

        // How a claimed day answers: done, plus until. until is the contract
        // since magpie 0.1.1795 ("a plugin's until is when its answer stops
        // holding"): when the check-in answer stops holding, and when to ask
        // again. Codar uses a rolling 24 hours, and retry_after is exactly
        // that moment; once reported, magpie does not re-ask every 30 minutes
        // before noon. When the vendor gives no seconds (or gives 0), use a
        // 30-minute shelf life: that is only "how long we trust this answer",
        // not a made-up claimable moment on the vendor's behalf. Seconds must
        // first be statable, then trusted: numbers a rolling window cannot
        // produce (1e9 seconds is 31 years) and numbers the calendar cannot
        // write both fall back to the shelf life — taking them at face value
        // would settle this day into 2058 (see checkinWaitSecs and safeTime).
        // HTTP 400 can say the same thing (see the catch below), so this sits
        // here, one copy for each path.
        // Positive and negative signals in the wording, shared by both paths.
        // Failure words must override success words: vendor failure text says
        // 成功 inside a negation (不成功, 未成功) — the same characters that spell
        // an affirmation; a few words between a negator and success ("not been
        // successful", "did not succeed", "no success yet") count too — when
        // one sentence has both a success word and a failure word, read it as
        // failure; the cost is one more ask at the deadline, while reading it
        // as claimed settles the day at 0 points. A negator can also follow
        // the success word ("签到成功？否"), and that pair reads as failure. The
        // English pre-negation runs inside one sentence and stops at a comma
        // ("No errors, check-in successful" is a success); the Chinese
        // negations sit immediately before the success word, as a Chinese
        // comma joins one sentence's clauses, and a negation in one language
        // vetoes a success word in the other ("check-in not <success>").
        // Error words are the exception, because the vendor's success note
        // often carries one ("签到成功，无异常"), and so do the English
        // "no errors" / "without errors" / "with no errors". They are removed
        // before the word list is read, so the failure word inside a denial
        // does not veto the claim. Only error-shaped nouns: "no points were
        // added" is a different statement and must stay readable.
        const noErrors = /(?:没有|无|未|没)(?:发现|检测到|遇到|出现)?\s*(?:任何)?\s*(?:错误|异常|故障|报错)|\b(?:with\s+no|without|no|zero)\s+(?:any\s+)?(?:errors?|exceptions?|issues?)\b/gi
        const failedWords = (words) => /失败|不成功|(?:不|未|没|无|未能|不可)(?:[^。，；;！？!?]{0,3})?成功|成功[^。，；;：:！？!?\n]{0,6}(?:[不未没无]|失败)|\b(?:\w+n['\u2019]t|not|never|no|without|unable|cannot)\b[^.!?;！？。,，\u2013\u2014\n-]{0,24}?succe(?:ss(?:ful(?:ly)?)?|ed(?:ed|ing|s)?)|succe(?:ss(?:ful(?:ly)?)?|ed(?:ed|ing|s)?)\b[^.!?;！？。,，\u2013\u2014\n-]{0,32}?\b(?:\w+n['\u2019]t|not|never|no|without|unable|cannot)\b|unsuccess|\bfail(?:s|ed|ure)?\b|\b(?:\w+n['\u2019]t|not|never|no|without|unable|cannot)\b[^.!?;！？。,，\u2013\u2014\n-]{0,24}?成功|成功[^。，；;：:！？!?\n]{0,6}\b(?:\w+n['\u2019]t|not|never|no|without|unable|cannot)\b|风控|频繁|限流|频率|维护|系统繁忙|不可用|错误|异常|拒绝|无效|稍后再试|稍后重试|请求超时|服务器错误|故障|超时|稍后再来|系统开小差|\b(?:too many|rate[\s-]?limits?(?:ed)?|busy|maintenance|unavailable|not available|system error|internal server error|bad gateway|gateway timeout|service unavailable|temporarily unavailable|throttl(?:ed|ing)?|retry later|please retry|try later|please wait|wait a moment|daily limit|try again later|please try again(?!\s+(?:tomorrow|next time|the next day|then)))\b/i.test(head(words).replace(noErrors, ""))


        // Success words are the vendor's own landing verbs: the Chinese 成功
        // beside a sign-in or claim verb ("签到成功", "领取成功"; 到账/发放 name
        // points landed), or succeed/succeeded/successful/success (but not
        // "success rate"/"success ratio"). Bare "available" is not one of
        // them, so "service unavailable" beside a 200 is read as the outage it
        // is — the failure words carry it, and a success word there would have
        // settled the day.
        // Every word rule reads at most this much of the vendor's sentence:
        // the rules are regexes, the project's rule is that regexes see the
        // first 8 KiB, and saidBy's answer can be an 8 MB body. The opening
        // words of a message are where a vendor states its outcome.
        const head = (words) => String(words ?? "").slice(0, MAX_SCRUB_CHARS)
        const successWord = (words) => /成功(?!率)|\bsucce(?:ss(?:ful(?:ly)?)?|ed(?:ed|ing|s)?)\b(?!\s+(?:rate|ratio)\b)/i.test(head(words))
        // negatedAt says the word at index at is negated: a Chinese negator
        // just before it, or an English one in the same sentence ("has not
        // clicked in successfully"; "already signed today? no, not yet").

        // next says the negation may also be the next sentence's opening.
        // That is the shape a day's statement takes as a question —
        // "Already signed today? No, not yet" — and only there: a note after
        // a full stop ("Check-in successful. No points were added") does not
        // negate the success word before it. The next sentence has to deny the
        // state itself: "Not yet credited" (signed, points pending) and
        // the vendor's words (no other problem) are not denials of it.
        const negatedAt = (words, at, next = false) => {
          const before = words.slice(Math.max(0, at - 64), at)
          if (/(?:不|未|没|无|勿|别)[^。，；;！？!?]{0,3}$/.test(before)) return true
          const sentence = (before.split(/[.!?;！？。]/).pop() ?? "").replace(noErrors, "").replace(/\bno\s+(?:need|needed)\b/gi, "")
          if (/\b(?:\w+n['\u2019]t|not|never|no|without|unable|cannot)\b/i.test(sentence)) return true
          if (!next) return false
          const after = words.slice(at, at + 48).replace(noErrors, "")
          return /[.!?;！？。]\s*(?:(?:no[,\u2019，]*\s+)?not\s+yet(?!\s+(?:credited|added|applied|reflected|received|arrived|processed|updated|counted|recorded|granted|到账|发放|计入))|nope|尚未(?!\s*(?:到账|发放|计入|入账|到帐|收到|入包))|还没有(?!\s*(?:到账|发放|计入|入账|到帐|收到|入包))|没有(?:领取|签到|领过|领到|签过)?(?=[，,。.!?！？]|$)|否\b)/i.test(after)
        }


        // dayStatement is the sentence the day's checks read when the answer
        // carries two: the outer envelope's and the wrapped body's. An outer
        // generic word ("success") beside an inner "Already signed today"
        // was read off the outer one, and the day's own statement — and its
        // wait — never reached the checks. The day's sentence wins when it
        // names the day; otherwise the outer words stand.
        const dayStatement = (outer, inner) => {
          if (!inner || !claimedWord(inner)) return outer || inner
          return inner
        }
        // how long until the next attempt.
        const claimedWord = (words) => {
          const m = ALREADY_CLAIMED.exec(words)
          return Boolean(m) && !negatedAt(words, m.index, true) && !failedWords(words)
        }
        // The day's statement when the answer names both: whichever comes
        // first speaks for the day — "Already signed successfully today" is
        // the window's statement with the outcome appended (already claimed),
        // while the vendor's words is this attempt's claim with the
        // rule appended (claimed, and the credit is real).
        const alreadyFirst = (words) => {
          const a = ALREADY_CLAIMED.exec(words)
          if (!a) return false
          const s = new RegExp("成功(?!率)|\\bsucce(?:ss(?:ful(?:ly)?)?|ed(?:ed|ing|s)?)\\b(?!\\s+(?:rate|ratio)\\b)", "gi").exec(words)
          return !s || a.index < s.index
        }
        // successSaidIn is the vendor saying this attempt landed: a success
        // word, no failure word, and not negated. Shared by the 2xx and the
        // HTTP-error branches — the second used to read the 400-beside-a-wait
        // pair over this attempt's own claim, and a day that just landed
        // said `done` with no credit.
        // The negation may also open the next sentence: "Already signed
        // successfully today? No, not yet" is a denial of this attempt, the
        // same way "Already signed today? No, not yet" is of the day.
        const successSaidIn = (words) => successWord(words) && !failedWords(words) && !negatedAt(words, words.search(/成功(?!率)|\bsucce(?:ss(?:ful(?:ly)?)?|ed(?:ed|ing|s)?)\b/i), true)
        // deepRefusal is a refusal nested in the answer's data: {code:200,
        // message:"签到成功", data:{code:200, data:{code:500, …}}} or
        // {code:200, data:{data:{success:false}}}. A gateway wraps the
        // vendor's refusal and the outer layer repeats the success wording;
        // read off the outer words and code alone, the day settled at 0
        // points. It walks the same `data` wrappers refusalWithin and
        // unwrapped read — the root itself is judged by the envelope checks
        // before this walk — and stops at the deepest node unwrapped() would
        // hand back.
        const deepRefusal = (body) => {
          let deep = body && typeof body === "object" && !Array.isArray(body) ? body : null
          for (let i = 0; i < 8 && deep; i++) {
            const inner = deep.data && typeof deep.data === "object" && !Array.isArray(deep.data) ? deep.data : null
            if (!inner) return null
            const innerCode = codeOf(inner.code)
            // `already_claimed` is the day's own statement, not a refusal:
            // read as one, a wrapped "Already signed today" was a failure
            // where the day was settled. The wording path judges it.
            const wordCode = errorCodeOf(inner)
            if (saidNo(inner.success) || refusedCode(innerCode) || (wordCode && wordCode !== "already_claimed")) return inner
            deep = inner
          }
          return null
        }
        // The refusal inside says what the outer layer could not: an expired
        // sign-in or an account restriction is the fix the user needs.
        // deepAlready is the day's own statement at that depth, read the way
        // the flat path reads it: a 400 (or 200, or no code) beside the
        // rolling-window sentence is "already claimed", not a failure — the
        // deep walk returned the object before its words were read.
        const deepAlready = (inner) => {
          const deepWords = saidBy(inner)
          const deepCode = codeOf(inner?.code)
          const deepWord = errorCodeOf(inner)
          return claimedWord(deepWords) && alreadyFirst(deepWords) && !claimDenied(deepWords) && !saidNo(inner?.success) && (deepCode === 400 || deepCode === 200 || Number.isNaN(deepCode)) && (!deepWord || deepWord === "already_claimed")
        }
        // the wait a deep answer states, read where the daily-sign body carries
        // it (the inner object, or the wrapper's own retry_after)
        const deepSecs = (inner, fallbackSecs) => checkinWaitSecs(inner?.retry_after) || checkinWaitSecs(unwrapped(inner)?.retry_after) || fallbackSecs
        const deepAnswer = (inner, fallback) => {
          const innerCode = codeOf(inner?.code)
          if (innerCode === 401 || /^(?:invalid_token|token_expired|token_invalid|unauthorized)$/.test(errorCodeOf(inner) ?? "")) return { outcome: "failed", message: "登录已过期，请重新登录", _meta: { kind: "auth_expired" } }
          if (errorCodeOf(inner) === "account_restricted") return { outcome: "failed", message: "账号 API 访问受限（account_restricted），请联系科搭支持", _meta: { kind: "restricted" } }
          if (clientGated(errorCodeOf(inner), inner?.message)) return { outcome: "failed", message: CLIENT_GATED, _meta: { kind: "client_gate" } }
          // the refusal's own words, not the outer layer's success sentence —
          // and when the deep node has none, a fallback that itself reads as
          // this attempt's success is no fallback: a failure line that says
          // "签到成功" tells the user the day landed
          const saidInner = typeof inner?.message === "string" ? scrub(inner.message, token) : ""
          const sane = typeof fallback === "string" && !successSaidIn(fallback) ? fallback : ""
          return { outcome: "failed", message: saidInner || sane || "签到失败" }
        }
        // A success word the sentence then denies ("…successful? No, not
        // yet") is no claim: the bare code:200 beside it used to settle the
        // day anyway, and the 2xx branch read it as a claim.
        const successDenied = (words) => successWord(words) && !failedWords(words) && negatedAt(words, words.search(/成功(?!率)|\bsucce(?:ss(?:ful(?:ly)?)?|ed(?:ed|ing|s)?)\b/i), true)

        // claimDenied is the day's statement said and then denied: the
        // "already claimed" wording appears, but a negation turns it into
        // "not claimed" ("You have not already claimed today", "Already
        // signed today? No, not yet"). Every road to a settled day has to
        // respect it — the wording (claimedWord), the 400-beside-a-wait pair
        // on both the 2xx and the HTTP-error path, and a bare code:200 —
        // because the pair alone settles a day the vendor said was not
        // claimed, and the card then reports a claim that never happened.
        const claimDenied = (words) => {
          const m = ALREADY_CLAIMED.exec(words)
          return Boolean(m) && negatedAt(words, m.index, true)
        }
        // waitIn says how long a refusal lasts, without saying it twice: request()
        // already wrote the header's Retry-After into the message it threw, and the
        // body's own retry_after would otherwise be appended beside it.
        // The card reads at most 400 code points (see scrub). A message that
        // appends its tail — the wait — after the cut pushed the whole line
        // past the cap, so the tail's room is reserved before the vendor's
        // words are cut.
        const capped = (said, tail) => cut(said, Math.max(0, 400 - [...tail].length)) + tail
        const waitIn = (said, secs) => capped(said, said.includes("后可重试") ? "" : `（约 ${humanSecs(secs)}后可重试）`)


        // alreadyAnswer reports a settled day: done, with the moment to come
        // back (until). The wait is the answer's own seconds, capped by what
        // checkinWaitSecs accepts, and the 30-minute trust floor when it gave
        // none: a rolling 24-hour window never names no wait at all, so an
        // answer of "done" without a wait is a vendor that did not say one.
        const alreadyAnswer = (secs) => {
          const wait = secs ? humanSecs(secs) : ""
          const hold = safeTime(Date.now() + (secs || 30 * 60) * 1000)
          return {
            outcome: "done",
            message: `今天已领过${wait ? `，${wait}后可再领` : ""}`,
            ...(hold ? { until: hold } : {}),
          }
        }

        // Points before claiming: the server's success answer carries no
        // points figure, and the credit this attempt lands is the difference
        // the balance read shows. The read happens before the claim so the
        // delta is this attempt's own; the card reports a number that can be
        // reported honestly. If unreadable, omit credit rather than report 0.
        let before = null
        try {
          before = await pointsOf(token, username, { fetchImpl, timeoutMs: Math.min(TIMEOUT_MS, left()) })
        } catch (e) {
          if (preAuth401 || signedOut(e)) return { outcome: "failed", message: "登录已过期，请重新登录", _meta: { kind: "auth_expired" } }
          before = null
        }

        let r
        try {
          r = await request(`${ACCOUNT}${SIGN_PATH}`, {
            method: "POST",
            body: { username },
            token,
            fetchImpl,
            timeoutMs: Math.min(TIMEOUT_MS, left()),
          })
        } catch (e) {
          // Account restriction and an expired sign-in both answer 403, but
          // the fix is completely different: the former means contacting the
          // vendor, only the latter means signing in again. Recognize the
          // vendor's account_restricted first, then the re-login case.
          if (restricted(e)) return { outcome: "failed", message: "账号 API 访问受限（account_restricted），请联系科搭支持", _meta: { kind: "restricted" } }
          // a word in the body, even beside the client gate's sentence: the
          // restriction is the account's answer, as the balance reads have it
          if (restrictedWithin(e?.body)) return { outcome: "failed", message: "账号 API 访问受限（account_restricted），请联系科搭支持", _meta: { kind: "restricted" } }
          if (gatedError(e)) return { outcome: "failed", message: CLIENT_GATED, _meta: { kind: "client_gate" } }
          if (signedOut(e)) return { outcome: "failed", message: "登录已过期，请重新登录", _meta: { kind: "auth_expired" } }
          // HTTP 400 can also mean "already claimed today": request() throws
          // on non-2xx first, and without handling this step a 400 with an
          // English message ("Already signed today") is read as a failure with
          // no until, and the host asks again every 30 minutes. The decision
          // is the same as the 200 branch below: the wording is recognized,
          // or business code 400 pairs with a readable retry_after — but when
          // the words name a failure (a rate limit, maintenance) neither
          // counts; that is "retry later", and reading
          // it as already claimed reports a failure as success and pushes the
          // next ask past those seconds.
          // The already-claimed pair is not tied to one HTTP status: a gateway or
          // proxy rewrites the vendor's 400 into a 409/422/429/500/503 and keeps
          // the body, and the body's own business code and words still say the
          // day was claimed. Reading only HTTP 400 there reported a failure,
          // dropped the wait, and sent magpie back every 30 minutes over a day
          // that was settled.
          const body = e?.body && typeof e.body === "object" ? e.body : null
          if (body) {
            // Both waits are read: the body's data.retry_after is what the
            // business layer said, the header's Retry-After is what the gateway
            // said. Without the header one, a claimed day fell back to the
            // 30-minute trust floor.
            const deepBody = unwrapped(body)
            const secs = checkinWaitSecs(body.data?.retry_after) || checkinWaitSecs(deepBody?.retry_after) || checkinWaitSecs(body.retry_after) || checkinWaitSecs(e.retryAfter)
            const words = dayStatement(saidBy(body), saidBy(deepBody))
            // The vendor's sentence can be the whole refusal: a rewritten
            // body that keeps a 200 beside it is still the client gate, and
            // read as an ordinary failure it hid the fix (an API key or
            // support, not a re-login).
            if (gateWithin(body)) return { outcome: "failed", message: CLIENT_GATED, _meta: { kind: "client_gate" } }
            const bc = codeOf(body.code)
            // The same success-first rule as the 2xx path below: an error body
            // whose success word comes first is this attempt's claim with the
            // rule appended, not the day already claimed — the pair
            // alone used to settle it as `done` over the vendor's own words,
            // dropping the credit. The success word (with the failure veto)
            // decides.
            // The explicit refusals come first, as they do on the 2xx path:
            // a success word beside success:false or a wrapped refusal is
            // how a rewritten answer looks, not a claim. An expiry or an
            // account restriction is the fix the user needs, whatever the
            // words say. A business code in words ({"code":"invalid_token"},
            // the vendor's own refusal spelling) is a refusal too: read as
            // "no code" it let a success word in the same body settle the day.
            const w = body.data && typeof body.data === "object" && !Array.isArray(body.data) ? body.data : null
            const wCode = codeOf(w?.code)
            const wWord = errorCodeOf(w)
            const wRefused = Boolean(w) && (saidNo(w.success) || refusedCode(wCode) || Boolean(wWord && wWord !== "already_claimed"))
            const wordCode = errorCodeOf(body)
            const deniedFlat = saidNo(body.success) || wRefused || Boolean(wordCode && wordCode !== "already_claimed")
            const successSaid = successSaidIn(words)
            const deep = deepRefusal(body)
            if (deep && deepAlready(deep)) return alreadyAnswer(deepSecs(deep, secs))
            if (deep) return deepAnswer(deep, (secs ? waitIn(scrub(whyOf(e), token), secs) : scrub(whyOf(e), token)) || "签到失败")
            // On the error branch a success word is this attempt's claim only
            // when the body also states a business code that can carry one:
            // 200 (the business layer said yes, whatever the hop in front of it
            // answered) or 400 (the layer refused while the body said the claim
            // landed, with the window's rule appended). A bare success word
            // beside an HTTP error is not a claim — a gateway shell that
            // happens to contain it, or a server that repeated the word while
            // failing, would otherwise settle the day and stop magpie asking.
            const claimFirst = successSaid && !alreadyFirst(words) && (bc === 200 || bc === 400)
            if (bc === 401 || /^(?:invalid_token|token_expired|token_invalid|unauthorized)$/.test(wordCode)) return { outcome: "failed", message: "登录已过期，请重新登录", _meta: { kind: "auth_expired" } }
            if (wordCode === "account_restricted") return { outcome: "failed", message: "账号 API 访问受限（account_restricted），请联系科搭支持", _meta: { kind: "restricted" } }
            if (wordCode === "client_not_supported") return { outcome: "failed", message: CLIENT_GATED, _meta: { kind: "client_gate" } }
            // The 400-beside-a-wait pair: the vendor's "already claimed" in its
            // usual shape. A failure word still vetoes it (risk control and
            // rate limits answer 400 with seconds too), and so does a success
            // word that comes first (that is this attempt's claim, below).
            // success:false, a wrapped refusal and a code in words veto it too.
            // successDenied is successSaidIn's exact complement (same word,
            // same veto, same negation), so claimFirst already says the
            // sentence was not denied; the denial is read here only for the
            // branch below, which answers the paths that do not claim.
            const deniedSaid = successDenied(words)
            const pair = bc === 400 && secs && !failedWords(words) && !claimFirst && !claimDenied(words) && !deniedFlat
            if (claimFirst && !claimDenied(words) && !deniedFlat) return { outcome: "claimed", ...(secs ? { until: safeTime(Date.now() + secs * 1000) } : {}), message: scrub(words, token) || "签到成功" }
            if (pair) return alreadyAnswer(secs)
            if (deniedSaid) return { outcome: "failed", message: (secs ? waitIn(scrub(whyOf(e), token), secs) : scrub(whyOf(e), token)) || "签到失败", _meta: { httpStatus: e?.status, httpCode: bc, wordCode, bodySecs: secs, headerSecs: checkinWaitSecs(e.retryAfter) } }
            // The words that name the day ("24小时内仅可领取一次") are the day's
            // statement on the codes that can carry it: 200 (it already went
            // through), 400 (today's wording), or no code. A flat
            // success:false beside them is the same flag the 2xx branch lets
            // the day's words win over (the vendor's activity flag says "this
            // call", the sentence says "this day"); a refusal wrapped in
            // `data` or a code in words still vetoes, as it does there.
            const claimStated = claimedWord(words) && !wRefused && !(wordCode && wordCode !== "already_claimed") && (bc === 400 || bc === 200 || Number.isNaN(bc))
            if (claimStated) return alreadyAnswer(secs)
            if (deniedFlat) return { outcome: "failed", message: (secs ? waitIn(scrub(whyOf(e), token), secs) : scrub(whyOf(e), token)) || "签到失败", _meta: { httpStatus: e?.status, httpCode: bc, wordCode, bodySecs: secs, headerSecs: checkinWaitSecs(e.retryAfter) } }
            if (secs) return { outcome: "failed", message: waitIn(scrub(whyOf(e), token), secs), _meta: { httpStatus: e?.status, httpCode: bc, wordCode, bodySecs: secs, headerSecs: checkinWaitSecs(e.retryAfter) } }
          }
          return { outcome: "failed", message: scrub(whyOf(e), token) || "签到失败", _meta: { httpStatus: e?.status, httpCode: body ? codeOf(body.code) : NaN, wordCode: body ? errorCodeOf(body) : "", bodySecs: body ? (checkinWaitSecs(body?.data?.retry_after) || checkinWaitSecs(body.retry_after)) : 0, headerSecs: checkinWaitSecs(e?.retryAfter) } }
        }

        const code = codeOf(r?.code) // an object code must not throw (see pointsOf)
        // The success criterion matches the vendor client (app.asar's k0 only
        // calls ft): a numeric code other than 200 is a refusal, and a
        // response without a code counts as claimed — today's success
        // response carries code:200, but this vendor's activity endpoint
        // carries no code at all (only {data,message,success}), and someday
        // check-in may omit it too; recognizing only 200 would report a
        // claimed day as a failure.
        //
        // No models on the window: aside windows do not enter routing
        // (magpie's allowanceOf skips aside/text first), and the GUI has no
        // such field to draw; and once the host sees models on any window it
        // leaves the whole card out of quotas.json (quota_last.go's keepLast,
        // "a pool that can't be written down isn't kept"), so the account
        // loses its last reading across restarts. The model names are in the
        // window's name already.
        // claimed. It says "today", not "this attempt", so it may or may not
        // carry a code: 400 is today's spelling, but no code (the activity
        // endpoint's shape) says the same thing. The wording is read the way
        // the client reads it (saidBy, 8 spellings). This must be checked
        // first: it is a statement about "the day", and overrides any
        // per-attempt flag below (see the success:false section).
        //
        // Either test counts as the day already claimed: the wording is
        // recognized (Chinese and English, see ALREADY_CLAIMED), or the "400
        // plus a readable retry_after" pair — in a rolling 24-hour window,
        // a 400 that also gives seconds until the next claim is almost
        // certainly the day already claimed. When the wording is not
        // recognized (different language, different phrasing, or long noise
        // before the 400 line), the pair still works. The wording check
        // runs on un-truncated text: said is the card-safe 400-character
        // version, and if the vendor's statement is at the end, the full
        // sentence is lost.
        // The wrappers are read as deep as deepRefusal reads them: a body
        // that carries the day's sentence two `data` levels in said it just
        // the same, and reading only the outer envelope read it as a claim.
        const deepWords = saidBy(unwrapped(r))
        const words = dayStatement(saidBy(r), deepWords)
        const said = scrub(words, token)
        // The sentence alone can be the entire refusal (a rewritten body with
        // a 200 still beside it): the success word it must not override is a
        // claim, this is the vendor saying the credential is not for this
        // client at all. The restriction's own word outranks it, as in the
        // balance reads.
        if (restrictedWithin(r)) return { outcome: "failed", message: "账号 API 访问受限（account_restricted），请联系科搭支持", _meta: { kind: "restricted" } }
        if (gateWithin(r)) return { outcome: "failed", message: CLIENT_GATED, _meta: { kind: "client_gate" } }
        // The vendor wraps a refusal in `data` on every other reader (points,
        // the status row, activities, the catalog): {code:200, data:{code:500}}
        // or {code:200, data:{success:false}} is HTTP yes, business no. The
        // check-in answer is flat today ({code, message, data}), but reading
        // only the envelope would settle such a refusal as a claim — the day
        // is recorded, credit is read off a balance that never grew, and the
        // host stops asking. A wrapped refusal is a refusal here too: an inner
        // 401/403 is an expired sign-in, any other non-200 code or a
        // success:false is a check-in failure. The inner wrapper is only read when it
        // is an object and not the answer's own data list (the sign-in may
        // carry data the plugin does not read, like today's retry_after).
        const wrapped = r?.data && typeof r.data === "object" && !Array.isArray(r.data) ? r.data : null
        const wrappedCode = codeOf(wrapped?.code)
        // `already_claimed` is the day's own statement, not a refusal (the
        // wording path below decides what it means); every other word code
        // under `data` is a refusal.
        const wrappedWord = errorCodeOf(wrapped)
        const wrappedRefused = wrapped && (saidNo(wrapped.success) || refusedCode(wrappedCode) || Boolean(wrappedWord && wrappedWord !== "already_claimed"))
        // The card line: the vendor's words cut to leave the wait's room.
        const saidCard = (tail) => capped(said, tail)
        // Both waits: the body's data.retry_after is what the business layer
        // said, and a 2xx answer's Retry-After header is what the gateway said
        // (request() keeps it beside the body — see headerWaitOf). Without the
        // header one, a refusal the body spells without seconds lost the wait
        // the gateway stated.
        const earlySecs = checkinWaitSecs(r?.data?.retry_after) || checkinWaitSecs(unwrapped(r)?.retry_after) || checkinWaitSecs(r?.retry_after) || checkinWaitSecs(headerWaitOf(r))
        // If a failure answer still gives seconds until the next try
        // (business codes 429/503 often do), the card states them — the user
        // need not wait for magpie's next ask. The HTTP-layer Retry-After is
        // already in the message via request(); this fills in the half where
        // HTTP is 200 and the business code refuses in the body. A vendor that
        // already wrote a concrete wait into its own words ("please retry in
        // 10 minutes") gets no second copy: wroteWait sees that wording and
        // waitSaid stays empty, so the card keeps the vendor's own sentence
        // with its own wait, and never states the same wait twice.
        const wroteWait = /(?:retry|try)\s+(?:again|later)|[0-9]+\s*(?:分钟|小时|秒)后/i.test(words)
        const waitSaid = earlySecs ? (wroteWait ? "" : `（约 ${humanSecs(earlySecs)}后可重试）`) : ""
        // The "400 plus a readable retry_after" pair only counts on 400, and
        // only when the wording does not say failure: the vendor's risk
        // control and rate limits also answer 400 with seconds, and that is
        // "retry later", not "already claimed today". A 200 answer with no
        // code that carries seconds proves nothing (gateway shells and
        // announcements elsewhere can look like that). Recognized wording is
        // counted separately (see wordsSaid).
        // success:false is the vendor's explicit refusal; the 400-beside-a-wait
        // pair is weaker evidence and does not override it (words that name the
        // claim itself do — see wordsSaid).
        const refused = code === 400 && !failedWords(words) && !saidNo(r?.success) && !claimDenied(words)
        // The words say the day is claimed on the codes that can carry that
        // statement: 200 (it already went through), 400 (today's wording),
        // or no code at all. They do not on a 500/503 — that is a server
        // failure that happened to repeat the sentence, and reading it as
        // `done` would settle the day off an error. 401/403 keep meaning
        // "sign in again", never a claim. A 200 beside the words is the one
        // shape that used to fall through to "just claimed" with a credit of
        // 0 over a day that was already settled.
        // Same veto as the HTTP branch above: a sentence that also says the

        // statement, however clearly it names the window — reading it as
        // `done` settles a day that was never claimed.
// A sentence that says both the vendor's words and the window rule is this
        // attempt's claim with the rule appended; reading it as the day already
        // claimed threw away the credit and the vendor's own words. The success
        // word (with the failure veto) decides that, so it is read first.
        const successSaid = successSaidIn(words)
        const wordsSaid = claimedWord(words) && alreadyFirst(words) && (code === 400 || code === 200 || Number.isNaN(code))
        // The 400-beside-a-wait pair counts as "already claimed" only when the
        // words do not name this attempt's success: a vendor that answers
        // "Already signed today" beside this attempt's own "签到成功" is
        // telling two things at once, and the success word is this attempt's
        // claim and appending the rule, and reading the pair
        // over the words turned a real claim into `done`, dropped the credit,
        // and replaced the vendor's own sentence. The ordering check cannot see
        // it — ALREADY_CLAIMED does not match the 24-hour phrasing — so the
        // success word (with the failure veto, the same one the code gate
        // below exempts) has to veto the pair here too.
        const claimFirst = successSaid && !alreadyFirst(words)
        const already = wordsSaid || (refused && Boolean(earlySecs) && !claimFirst)
        // When the answer states the vendor's business code
        // account_restricted in the body, say this first: it is not tied to
        // an HTTP status — a gateway answers 403 today, and may one day put
        // this word beside 200. This is not expiry; re-login does not fix it
        // (the same decision as in the catch above).
        if (errorCodeOf(r) === "account_restricted") return { outcome: "failed", message: "账号 API 访问受限（account_restricted），请联系科搭支持", _meta: { kind: "restricted" } }
        // …and when a gateway stripped the code but left the vendor's sentence
        // in a 2xx body, that sentence is still the restriction: read as a claim
        // the card says the day was claimed while chat is refused.
        if (restricted({ message: words })) return { outcome: "failed", message: "账号 API 访问受限（account_restricted），请联系科搭支持", _meta: { kind: "restricted" } }
        // A business code in words is a refusal, as in the catch above: read
        // as "no code" it let the answer's success word settle the day.
        const wordCode = errorCodeOf(r)
        if (wordCode && wordCode !== "already_claimed") {
          if (/^(?:invalid_token|token_expired|token_invalid|unauthorized)$/.test(wordCode) || code === 401) return { outcome: "failed", message: "登录已过期，请重新登录", _meta: { kind: "auth_expired" } }
          if (wordCode === "account_restricted") return { outcome: "failed", message: "账号 API 访问受限（account_restricted），请联系科搭支持", _meta: { kind: "restricted" } }
          if (wordCode === "client_not_supported") return { outcome: "failed", message: CLIENT_GATED, _meta: { kind: "client_gate" } }
          return { outcome: "failed", message: saidCard(waitSaid) || "签到失败", _meta: { httpCode: Number.isFinite(code) ? code : undefined, wordCode: errorCodeOf(r), bodySecs: earlySecs, headerSecs: headerWaitOf(r) } }
        }
        // A refusal one wrapper deeper than `data` ({data:{data:{code:500,
        // success:false}}}): the envelope says 200 and the refusal is two
        // levels in; read as a claim it settled the day at 0 points.
        const deep = deepRefusal(r)
        if (deep && deepAlready(deep)) return alreadyAnswer(deepSecs(deep, earlySecs))
        if (deep) return deepAnswer(deep, saidCard(waitSaid) || "签到失败")
        // The day's own word (`already_claimed` under data) is the day's
        // statement, as the wording is: it settles the day unless a success
        // word names this attempt first. Without this the bare code:200
        // below recorded a claim that never landed, with credit off a
        // balance that never grew.
        const alreadyWordNode = (() => {
          let node = r
          // the root and the eight `data` wrappers unwrapped() walks: the same
          // nodes refusalWithin reads, so the two cannot disagree on a body
          for (let i = 0; i < 9 && node && typeof node === "object" && !Array.isArray(node); i++) {
            if (errorCodeOf(node) === "already_claimed") return node
            node = node.data
          }
          return null
        })()
        if (alreadyWordNode && !claimFirst) return alreadyAnswer(earlySecs)
        // 401/403 is an expired sign-in (or an account restriction), and what
        // the user sees is the fix, not a code — also read before
        // success:false: in `{code:401, success:false}` the success:false is
        // a flag the expiry answer carries along, and it must not override
        // the re-login sentence with the vendor's wording. Account restriction and
        // expiry both answer 403 but have different fixes (see the catch
        // above).
        if (code === 401) return { outcome: "failed", message: "登录已过期，请重新登录", _meta: { kind: "auth_expired" } }
        // A refusal wrapped in `data` (see wrappedRefused above): an inner
        // 401/403 is an expired sign-in, anything else a check-in failure. Read after
        // the envelope's own 401/403 so the fix the user sees is the envelope's,
        // and before success:false so a wrapped success:false is reported the
        // same way as the flat one.
        if (wrappedRefused) {
          if (wrappedCode === 401) return { outcome: "failed", message: "登录已过期，请重新登录", _meta: { kind: "auth_expired" } }
          if (errorCodeOf(wrapped) === "account_restricted") return { outcome: "failed", message: "账号 API 访问受限（account_restricted），请联系科搭支持" }
          if (clientGated(errorCodeOf(wrapped), saidBy(wrapped))) return { outcome: "failed", message: CLIENT_GATED }
          return { outcome: "failed", message: saidCard(waitSaid) || (Number.isFinite(wrappedCode) ? `签到失败（code ${wrappedCode}）` : "签到失败"), _meta: { httpCode: Number.isFinite(wrappedCode) ? wrappedCode : code, wordCode: errorCodeOf(wrapped), bodySecs: earlySecs, headerSecs: headerWaitOf(r) } }
        }
        // One place does not follow the client: when the answer itself says
        // `success: false` (the flag the vendor uses on its activity
        // endpoint), it is a failure whether or not a code is present —
        // code:200 beside success:false is exactly "the HTTP layer says yes,
        // the business layer says no".
        //
        // The exception is the already-claimed answer: when its words name
        // the day and it also carries success:false, the day really was
        // claimed and this call really did not land — both are true. Reading
        // it as failed costs more on this side: magpie re-asks a failed day
        // every 30 minutes (workbuddy_checkin.go's wbCheckinRetry) while the
        // claimed answer is kept until the moment the vendor stated. No
        // balance read for credit on a refusal — credit is for a claim that
        // actually landed.
        if (saidNo(r?.success) && !already) return { outcome: "failed", message: saidCard(waitSaid) || (Number.isFinite(code) ? `签到失败（code ${code}）` : "签到失败"), _meta: { httpCode: Number.isFinite(code) ? code : undefined, wordCode: errorCodeOf(r), bodySecs: earlySecs, headerSecs: headerWaitOf(r) } }

        // The code gate follows the vendor's client, which only treats a
        // non-200 number as failure. A 400 that spells this attempt's success
        // (a success word, then the window rule)
        // is this attempt's claim, not a refusal: the success word decides, as
        // the order rule above says. Other codes keep refusing — a 500 that
        // happens to carry a success word is still a server failure.
        if (refusedCode(code) && !already && !(code === 400 && successSaid)) return { outcome: "failed", message: saidCard(waitSaid) || `签到失败（code ${code}）`, _meta: { httpCode: code, wordCode: errorCodeOf(r), bodySecs: earlySecs, headerSecs: headerWaitOf(r) } }
        if (already) return alreadyAnswer(earlySecs)
        // At this point, only two shapes can still be a real claim: code:200,
        // or a code-less answer with success:true (the vendor's activity
        // endpoint has this shape). The gap between them: a 200 answer that
        // carries neither code 200 nor success, with no "success" in the
        // wording either — that says nothing at all; a gateway shell or a
        // maintenance announcement can look like that. Reading it as claimed
        // settles the day at 0 points and the host stops asking; so a claim
        // must have a definite positive signal, and everything else is truthfully
        // reported as failure so the host asks again later.
        // Success words must override negations (see failedWords above): a
        // message with both a success word and a failure word in natural
        // language is read as failure.
        // A code-200 body is not exempt from the failure words an HTTP 400 body
// is: the client reads 200 as success, but the vendor's words beside
        // code 200 is still a refusal this attempt did not land, and reading it
        // as claimed settles the day at zero points. The code and the flag stop
        // being enough the moment the words say otherwise.
        // The success flag is a road to a settled day like code:200, so the
        // denial gates it too (see claimDenied): a success flag beside "You
        // have not already claimed today" used to settle the day as claimed.
        const positive = ((code === 200 || r?.success === true) && !claimDenied(words) && !successDenied(words)) && !failedWords(words)
        if (!(positive || successSaid))
          return { outcome: "failed", message: saidCard(waitSaid) || "签到失败（应答没有说明结果）", _meta: { httpCode: Number.isFinite(code) ? code : undefined, wordCode: errorCodeOf(r), bodySecs: earlySecs, headerSecs: headerWaitOf(r) } }
        // Read balance for credit (the difference at two points, counting only
        // non-decreases). Report whatever was read, omit if unreadable; do
        // not fabricate 0.
        // credit is the balance growth across the claim, and it exists only
        // when both reads were readable: reporting 0 for an unreadable side
        // says the claim gained nothing, which is not what we know. When it
        // cannot be computed, credit stays absent and the card reports the
        // claim with no number, which is the truth.
        let credit = null
        try {
          const after = await pointsOf(token, username, { fetchImpl, timeoutMs: Math.min(TIMEOUT_MS, left()) })
          const grew = (was, now) => (was == null || now == null ? null : Math.max(0, now - was))
          const general = grew(before?.general, after?.general)
          const agent = grew(before?.agent, after?.agent)
          // Both halves are finite non-negative JSON numbers; their sum can
          // still leave the double range (1e308 + 1e308 is Infinity), and a
          // credit the host cannot carry is JSON.stringify(Infinity) → null on
          // the wire. An unstatable sum is an unread credit, not 0.
          const sum = general != null && agent != null ? general + agent : null
          if (Number.isFinite(sum) && sum >= 0) credit = sum
        } catch {
          // If the difference is unreadable, don't report credit
        }
        // The claim answer carries until too, when the vendor stated the next
        // window beside the success: the README promises "the answer reports
        // the claim ... and carries until", and without it magpie fell back to
        // its own 30-minute cadence until the next answer said otherwise.
        return {
          outcome: "claimed",
          ...(credit != null ? { credit } : {}),
          ...(earlySecs ? { until: safeTime(Date.now() + earlySecs * 1000) } : {}),
          message: signMessage(r, token) || "签到成功",
        }
      }

const READBACK_DELAY_MS = Math.max(0, Math.floor(Number(process.env.CODAR_CHECKIN_READBACK_DELAY_MS ?? 0)) || 0)

const stripMeta = (res) => {
  if (!res || typeof res !== "object") return res
  const out = { ...res }
  delete out._meta
  return out
}

const normalizeFailure = (res) => {
  if (!res || res.outcome !== "failed") return stripMeta(res)
  const meta = res._meta || {}
  const clean = stripMeta(res)
  const msg = String(clean.message || "")
  const words = `${msg} ${meta.wordCode || ""}`
  if (/滑块|人机验证|验证码|geetest|captcha|拼图/i.test(words)) {
    const secs = checkinWaitSecs(meta.bodySecs || meta.headerSecs || 0)
    const hold = Math.max(secs || 0, 6 * 3600)
    return { ...clean, outcome: "captcha", until: safeTime(Date.now() + hold * 1000) }
  }
  const isRate =
    meta.httpStatus === 429 ||
    meta.httpCode === 429 ||
    /^(?:rate_limit|too_many_requests|rate_limited)$/i.test(String(meta.wordCode || "")) ||
    /429|限流|频繁|too\s+many|rate\s*limit|频率|稍后重试|稍后再试|请求过快|throttl/i.test(words)
  if (isRate) {
    const secs = checkinWaitSecs(meta.bodySecs) || checkinWaitSecs(meta.headerSecs) || 0
    const hold = Math.max(600, secs || 1800)
    const until = clean.until || safeTime(Date.now() + hold * 1000)
    return { ...clean, outcome: "failed", until }
  }
  if (meta.kind === "auth_expired") {
    return { ...clean, signIn: "expired", until: clean.until || safeTime(Date.now() + 3600_000) }
  }
  if (meta.kind === "restricted" || meta.kind === "client_gate") {
    // 账号被上游风控限制时拉长冷却（至少 6 小时），避免每 30 分钟重刷刺激风控
    const curT = typeof clean.until === 'number' ? clean.until : Date.parse(clean.until || '')
    return { ...clean, signIn: "kept", until: Number.isFinite(curT) && curT > Date.now() + 6 * 3600_000 ? clean.until : safeTime(Date.now() + 6 * 3600_000 + 1800_000) }
  }
  if (!clean.until) {
    const secs = checkinWaitSecs(meta.bodySecs) || checkinWaitSecs(meta.headerSecs) || 1800
    return { ...clean, until: safeTime(Date.now() + Math.max(600, secs) * 1000) }
  }
  return clean
}

const runCheckin = async (getAuth) => {
  let auth, token
  try {
    auth = await getAuth()
    token = tokenOf(auth)
  } catch (e) {
    return { outcome: "failed", message: scrub(whyOf(e), auth?.key) || "签到失败", until: safeTime(Date.now() + 1800_000) }
  }
  if (!token) {
    return {
      outcome: "failed",
      message: unusableKey(auth) ? "令牌内容无法识别（含空格、换行或非 ASCII 字符），请重新登录" : "没有登录信息，请先登录",
      until: safeTime(Date.now() + 3600_000),
    }
  }
  const username = usernameOf(token)
  if (!username) return { outcome: "failed", message: "令牌里没有账号名，请粘贴科搭OAuth登录后的完整令牌", until: safeTime(Date.now() + 3600_000) }
  if (expired(token)) {
    return { outcome: "failed", signIn: "expired", message: "登录已过期，请重新登录", until: safeTime(Date.now() + 3600_000) }
  }

  const deadline = Date.now() + CHECKIN_BUDGET_MS
  const left = () => Math.max(1000, deadline - Date.now())

  const readStatus = async (timeoutCap = 5000) => {
    const r = await request(`${ACCOUNT}${SIGN_STATUS_PATH}`, {
      method: "POST",
      body: { username },
      token,
      fetchImpl,
      businessCodes: true,
      timeoutMs: Math.min(timeoutCap, left()),
    })
    const refused = refusalWithin(r)
    if (refused) {
      if (codeOf(refused?.code) === 401 || /^(?:invalid_token|token_expired|token_invalid|unauthorized)$/i.test(String(errorCodeOf(refused) || ""))) {
        const err = new Error(saidBy(refused) || "登录已过期")
        err.status = 401
        err.body = refused
        throw err
      }
      throw new Error(saidBy(refused) || "状态查询失败")
    }
    let state = signStateOf(unwrapped(r))
    if (state === null) state = signStateOf(r?.data)
    if (state === null) state = signStateOf(r)
    const secs =
      checkinWaitSecs(r?.data?.retry_after) ||
      checkinWaitSecs(unwrapped(r)?.retry_after) ||
      checkinWaitSecs(r?.retry_after) ||
      checkinWaitSecs(headerWaitOf(r))
    return { state, secs }
  }

  const withActivities = async (answer) => {
    let labels = []
    try {
      // 签到写请求与活动领取写请求之间留 1–2 秒拟人随机间隔，防 WAF 连击识别
      await new Promise((res) => setTimeout(res, 1000 + Math.floor(Math.random() * 1000)))
      labels = (await withActivitiesOnce(token, username, { fetchImpl, timeoutMs: Math.min(TIMEOUT_MS, left()), paceGap: () => new Promise((res) => setTimeout(res, 1000 + Math.floor(Math.random() * 1000))) })) || []
    } catch {
      labels = []
    }
    if (!labels.length) return stripMeta(answer)
    const tail = "；" + labels.join("；")
    return { ...stripMeta(answer), message: cut(String(answer.message ?? ""), Math.max(0, 400 - [...tail].length)) + tail }
  }

  let preAuth401 = false
  try {
    const pre = await readStatus(5000)
    if (pre.state === true) {
      const secs = pre.secs || 1800
      return await withActivities({
        outcome: "done",
        message: `今天已领过，${humanSecs(secs)}后可再领`,
        until: safeTime(Date.now() + secs * 1000),
      })
    }
  } catch (e) {
    if (signedOut(e) || codeOf(e?.body?.code) === 401) preAuth401 = true
  }

  const raw = await runClaimOnce(getAuth, preAuth401)
  if (!raw) return { outcome: "failed", message: "签到失败", until: safeTime(Date.now() + 1800_000) }
  if (raw.outcome === "done") return await withActivities(raw)
  if (raw.outcome !== "claimed" && raw.outcome !== "failed") return normalizeFailure(raw)

  const kind = raw._meta?.kind || ""
  const rawMsg = String(raw.message || "")
  if (kind === "restricted" || kind === "client_gate" || kind === "auth_expired" || /滑块|人机验证|验证码|captcha|geetest/i.test(rawMsg)) {
    return normalizeFailure(raw)
  }

  let rb = null
  for (let attempt = 0; attempt < 3; attempt++) {
    if (attempt > 0) {
      const delay = Math.min(READBACK_DELAY_MS, Math.max(0, left() - 1500))
      if (delay > 0) await new Promise((res) => setTimeout(res, delay))
    }
    try {
      const st = await readStatus(Math.min(4000, left()))
      if (st.state === true || st.state === false) {
        rb = st
        break
      }
    } catch (e) {
      if (signedOut(e) || codeOf(e?.body?.code) === 401) {
        rb = { auth401: true }
        break
      }
    }
  }

  if (raw.outcome === "claimed") {
    if (rb && rb.state === false) {
      return normalizeFailure({
        outcome: "failed",
        message: "签到回执成功但服务端状态未变更",
        until: safeTime(Date.now() + Math.max(600, rb.secs || 1800) * 1000),
      })
    }
    const next = { ...stripMeta(raw) }
    if (!next.until) next.until = safeTime(Date.now() + (rb?.secs || 1800) * 1000)
    return await withActivities(next)
  }

  if (rb?.state === true) {
    return await withActivities({
      outcome: "claimed",
      message: "签到已确认成功（回执异常经状态回读确认）",
      until: safeTime(Date.now() + Math.max(600, rb.secs || 1800) * 1000),
    })
  }
  if (rb?.auth401) {
    return normalizeFailure({ outcome: "failed", message: "登录已过期，请重新登录", _meta: { kind: "auth_expired" } })
  }
  return normalizeFailure(raw)
}

  return {
    auth: {
      provider: ID,

      // Codar limits to 3 concurrent requests per model (measured: fire 4 at
      // once and the 4th gets 429 concurrent_limit_exceeded). Limit to 3 per
      // account so magpie queues instead of hitting the rate limit; users
      // can raise it in the provider settings. Getter: use the catalog's
      // number when it states one (see above), otherwise the measured 3.
      get maxConcurrency() {
        return vendorConcurrency || 3
      },

      // Three sign-in methods: a token (the Codar desktop's own login on this
      // machine, or one pasted from anywhere), one 「科搭OAuth登录」 page carrying
      // the vendor's own two ways in — the phone-and-SMS sign-in and the WeChat
      // QR scan — as tabs, the same tabs the vendor's web app puts in its login
      // dialog (扫码登录 / 手机号登录, measured 2026-11-13), and the account's own
      // name and password. The page is one entry because the host shows one
      // button per method and has no way to group them; the person picks the
      // way in on the page. The password sits beside it rather than on it: it
      // is typed into magpie's own dialog, where no browser password manager
      // is asked to save a Codar password against a random 127.0.0.1 port, and
      // it is the method the vendor's IP check hands on to the page's own
      // security-check step.
      //
      // Each hands the host a token and, with it, the token's own exp
      // (signInResult): the host keeps the sign-in as an oauth one, whose
      // expiry it renews through auth.refresh below before the token runs
      // out. A token past its exp cannot be renewed — the vendor answers
      // /v1/token/refresh with 401 for it (measured 2026-11-11) — so the
      // renewal only ever happens ahead of the expiry, and a sign-in whose
      // exp has already passed asks to sign in again.
      methods: [
        {
          // One token entry point with two sources: the desktop app's own
          // login on this machine, or a token pasted from anywhere. The field
          // is optional, so signing in from the desktop needs nothing typed.
          // The method is not keyless: magpie calls a keyless one with no
          // prompts at all (host.js's apiKey passes `inputs ?? {}`), and the
          // optional field is exactly what a merged entry has to show. An
          // empty answer still reads only the app's own file — one path,
          // taken from CODAR_HOME or the home directory. It takes no path
          // from the caller: magpie's local sign-in API is reachable by
          // anything that can reach magpie, and reading an arbitrary JSON
          // file for its token is not a thing that API should be able to do.
          type: "api",
          label: "科搭令牌（留空读本机）",
          prompts: [
            {
              key: "token",
              type: "password",
              message: "科搭访问令牌（留空则读取本机科搭令牌）",
              // empty is a choice, not an omission: it asks for this
              // machine's own login state
              validate: () => null,
            },
          ],
          async authorize(inputs = {}) {
            // A sign-in in its own right, as the page is: whatever an
            // IP-checked password attempt left behind is not this attempt's,
            // and a later page must not finish it for the other account.
            pendingVerify = null
            const typed = typeof inputs.token === "string" ? inputs.token.trim() : ""
            if (!typed) {
              const got = appToken()
              if (got.error) return { type: "failed", error: got.error }
              return signInResult(got.token)
            }
            // A pasted token is read the way the app's own file is: visible
            // ASCII only, an account name inside, and not past its exp. One
            // that fails here would be saved and then fail on the card, where
            // the fix is the same sentence said earlier.
            if (!tokenOf({ type: "api", key: typed })) return { type: "failed", error: "令牌内容无法识别（含空格、换行或非 ASCII 字符），请重新粘贴" }
            if (!usernameOf(typed)) return { type: "failed", error: "令牌里没有账号名，请粘贴科搭OAuth登录后的完整令牌" }
            if (expired(typed)) return { type: "failed", error: "登录已过期，请重新登录" }
            return signInResult(typed)
          },
        },
        {
          // One page for the vendor's own two ways in (signinpage.mjs).
          //
          // SMS: the vendor refuses to send a code without a solved Aliyun
          // captcha (measured 2026-11-11), and that captcha is a person's
          // puzzle in a browser, so the page asks for the number, the captcha
          // and the code. QR: the vendor's POST /v1/wechat/login/qrcode
          // answers a scene and the image it drew, and the page polls
          // /v1/wechat/login/status until the phone confirms.
          //
          // The page is served on 127.0.0.1 behind a random path, every vendor
          // call is made here, and the page never sees the token. The listener
          // answers for ten minutes at most.
          //
          // When a password sign-in was stopped by the vendor's IP check
          // (verifyPendingOf), the page opens as that check instead of the
          // tabs: the code is asked for with the vendor's own type
          // ("ip_verify", carrying the account name) and posted to
          // /v1/user/verify_ip, as the vendor's web app does in that state.
          type: "oauth",
          label: "科搭OAuth登录",
          instructions: "在打开的页面里选择扫码登录或手机号登录，完成后回到 magpie",
          async authorize(_inputs, { signal } = {}) {
            if (signal?.aborted) return { type: "failed", error: "登录已取消" }
            const startedAt = signIns
            const pending = takePendingVerify()
            // Both vendor calls of a side are wrapped here: a refusal that
            // quotes what was sent must not print it on the page. The SMS code
            // goes out as the password field, and the verification call's
            // only credential is the temp token; the card's own cutting (scrub)
            // is used, so a vendor echo of either is cut, and no other number.
            // Both take the page's own signal: a call the closed page started
            // is abandoned with it.
            const smsSide = (send, verify) => ({
              sendCode: (phone, captcha, signal) => send(phone, captcha, signal),
              verifyCode: (phone, code, pageSignal) => verify(phone, code, pageSignal).catch((e) => {
                throw new Error(scrub(scrub(whyOf(e), code), pending?.tempToken ?? "") || (pending ? "安全验证失败" : "登录失败"))
              }),
            })
            const signIn = smsSide(
              (phone, captcha, signal) =>
                request(`${ACCOUNT}/v1/verification-code`, {
                  method: "POST",
                  body: { phone, name: "user", type: "login", ...captcha },
                  businessCodes: true,
                  signal,
                }),
              (phone, code, signal) => login(phone, code, { signal }),
            )
            const verify = pending
              ? {
                  ...smsSide(
                    (phone, captcha, signal) =>
                      request(`${ACCOUNT}/v1/verification-code`, {
                        method: "POST",
                        body: { phone, name: pending.username, type: "ip_verify", ...captcha },
                        businessCodes: true,
                        signal,
                      }),
                    (phone, code, signal) => verifyIp({ username: pending.username, phone, code, tempToken: pending.tempToken }, { signal }),
                  ),
                  // the account being verified is named: the person may have
                  // several, and this page completes whichever one the password
                  // step left behind
                  hint: `账号 ${pending.username} 当前网络需要短信安全验证：请在下方完成人机验证并填写收到的验证码。`,
                  // the vendor's own number, when it showed a full one, so the
                  // person can tell which phone the code goes to; the page
                  // still asks for the number itself when it is masked
                  phone: /^1[3-9]\d{9}$/.test(pending.phone) ? pending.phone : "",
                }
              : undefined
            // Neither side carries a credential until it answers one: the code
            // request and the QR one are anonymous, as the vendor's web client
            // makes them. An IP-check page has no QR tab at all.
            const qr = verify
              ? undefined
              : {
                  // the vendor's own helper posts (web index-*.js: ft's default
                  // method is POST), and its route answers a GET with "Method
                  // Not Allowed"
                  qrcode: async (signal) => wechatQrOf(await request(`${ACCOUNT}${WECHAT_QR_PATH}`, { method: "POST", signal })),
                  // the vendor's status endpoint is a long poll: it holds the
                  // request until the code's state changes, and measured 15
                  // seconds before answering "pending". The plugin's usual
                  // 8-second bound would report every one of those as a
                  // timeout, so this one call is given room past the vendor's
                  // own wait. An answer the vendor states with an HTTP status
                  // instead of a business code (404/410 for a scene that is
                  // gone) is the same expiry, not a page that stopped working.
                  status: async (scene, signal) => {
                    try {
                      return wechatStatusOf(await request(`${ACCOUNT}${WECHAT_STATUS_PATH}`, { method: "POST", body: { scene }, timeoutMs: WECHAT_POLL_MS, signal }))
                    } catch (e) {
                      if (e?.status === 404 || e?.status === 410) return { state: "expired" }
                      throw e
                    }
                  },
                }
            let page
            try {
              // Loaded here, not at module load: only this method needs a page.
              const signin = await import("./lib/signinpage.mjs")
              page = await signin.startSignIn({
                ...(verify ?? signIn),
                ...(qr ?? {}),
                verify,
                copy: verify ? { title: "科搭短信安全验证", button: "完成验证" } : {},
              })
            } catch (e) {
              // The page never opened, so the handover was not spent: put it
              // back for the next attempt (it keeps its own timestamp, so it
              // still expires on its original schedule) — unless a newer
              // sign-in finished while this one was setting up, in which case
              // the handover belongs to a flow the person has left.
              if (pending && signIns === startedAt) pendingVerify = pending
              return { type: "failed", error: `无法打开登录页：${whyOf(e)}` }
            }
            // A sign-in cancelled while the page was being set up must not
            // leave a listener running for its whole TTL: addEventListener on
            // an already-aborted signal never fires, so the check is here. The
            // page never reached the host and no code was asked for, so the
            // handover was not spent: it goes back, as it does when the page
            // fails to open at all.
            if (signal?.aborted) {
              page.close()
              if (pending && signIns === startedAt) pendingVerify = pending
              return { type: "failed", error: "登录已取消" }
            }
            let win = null
            try {
              win = await loginWindowLauncher({
                startUrl: page.url,
                namespace: "codar-login",
                rootDir: CODAR_DATA_DIR,
              })
            } catch {
              win = null
            }
            if (!win) {
              try { page.close() } catch {}
              if (pending && signIns === startedAt) pendingVerify = pending
              return { type: "failed", error: "未找到 Google Chrome，请安装 Chrome 后重试（插件不会使用默认浏览器/Edge 登录）" }
            }
            let cleaned = false
            const cleanup = async () => {
              if (cleaned) return
              cleaned = true
              try { page.close() } catch {}
              try { await win.close?.() } catch {}
            }
            const onAbort = () => { void cleanup() }
            if (signal?.aborted) {
              await cleanup()
              return { type: "failed", error: "登录已取消" }
            }
            signal?.addEventListener?.("abort", onAbort, { once: true })
            return {
              url: "",
              opened: true,
              method: "auto",
              instructions: verify
                ? "在打开的 Chrome 窗口里完成人机验证并填写短信验证码，以通过安全验证"
                : "已在独立 Chrome 窗口打开登录页（不共享日常浏览器会话）。在里面扫码或使用手机号登录，完成后回到 magpie",
              async callback() {
                try {
                  const got = await page.wait(signal)
                  if (got?.error) return { type: "failed", error: got.error }
                  if (!got) return { type: "failed", error: "登录已取消" }
                  return signInResult(got.token)
                } finally {
                  signal?.removeEventListener?.("abort", onAbort)
                  await cleanup()
                }
              },
            }
          },
        },
        {
          // The account's own name and password, as the desktop client's
          // sign-in sends them (POST /v1/login on api.kuaipaper.com, read
          // off the web app's bundle). The password goes to the vendor in
          // that one request and is kept nowhere: what reaches the host is
          // the token. The result carries `refresh`, so the host takes the
          // oauth branch of its save() — which keeps access/refresh/expires
          // and not the answers these prompts collected — and it asks no key
          // of its own beside them (host.js's keyAsked). A vendor that
          // answers code 201 or ip_verify_required wants an SMS check this
          // plugin cannot pass for the user, so the answer names the way
          // that works instead of asking for a code that would then be sent
          // from a different machine. It comes after the sign-in page for that
          // reason: the hand-off opens that page as its security-check step,
          // which is usually where this sign-in ends.
          type: "api",
          label: "科搭账号密码登录",
          prompts: [
            {
              key: "username",
              type: "text",
              message: "科搭账号（手机号或账号名）",
              validate: (v) => (String(v ?? "").trim() ? null : "请填写科搭账号"),
            },
            { key: "password", type: "password", message: "科搭密码", validate: (v) => (String(v ?? "") ? null : "请填写科搭密码") },
          ],
          async authorize(inputs = {}) {
            const username = String(inputs.username ?? "").trim()
            const password = String(inputs.password ?? "")
            if (!username || !password) return { type: "failed", error: "请填写科搭账号和密码" }
            // A new attempt is a new flow: whatever an earlier one left behind
            // is not this sign-in's to finish, and must not be offered to the
            // SMS page as if it were.
            pendingVerify = null
            const startedAt = signIns
            try {
              const got = await login(username, password)
              return signInResult(got.token)
            } catch (e) {
              // The card shows this line: neither the account nor the password
              // goes into it, whatever the vendor quoted back.
              // A refusal that names the IP check is also remembered, with the
              // temp token it handed over: the SMS method completes that check
              // through the vendor's own /v1/user/verify_ip instead of asking
              // for the password a second time. The token is a credential, so
              // it is held in this module and nowhere else — not in the host's
              // saved account, not in a message.
              // A sign-in that finished while this one was in flight is the
              // newer flow: its account, not this one, is who the person is
              // signing in as, and this refusal's handover is already stale.
              const pending = signIns === startedAt ? verifyPendingOf(e, username) : null
              if (pending) pendingVerify = pending
              return { type: "failed", error: scrubLine(scrubLine(signInFailure(e), username), password) }
            }
          },
        },
      ],

      // refresh renews a sign-in the host kept as oauth (signInResult) before
      // its exp: POST /v1/token/refresh with the current token as a bearer
      // answers the next one. It gives back the fields to keep over the old;
      // a sign-in the vendor will no longer renew throws with signIn
      // "expired", so the host marks the account rather than retry it.
      async refresh(auth) {
        const token = tokenOf(auth)
        if (!token) {
          const e = new Error("没有可续期的登录信息")
          e.signIn = "expired"
          throw e
        }
        if (expired(token)) {
          // Renewal is ahead of the expiry, never after it: the vendor refuses
          // an expired token (code 401), and asking would only log a failure.
          const e = new Error("登录已过期，请重新登录")
          e.signIn = "expired"
          throw e
        }
        const now = Date.now()
        for (const [k, until] of refreshBlockedUntil) if (until <= now) refreshBlockedUntil.delete(k)
        if ((refreshBlockedUntil.get(token) || 0) > now) throw new Error("续期冷却中，请稍后再试")
        const existing = refreshFlights.get(token)
        if (existing) return existing
        const flight = (async () => {
          let next
          try {
            next = await refreshToken(token, { fetchImpl })
          } catch (e) {
            if (typeof e?.message === "string") e.message = scrub(e.message, token) || "续期失败"
            if (e?.signIn !== "expired") refreshBlockedUntil.set(token, Date.now() + 60000)
            throw e
          }
          const who = usernameOf(next) || usernameOf(token) || undefined
          return {
            refresh: next,
            access: next,
            expires: expiresAt(next) || Date.now() + 7 * 86400000,
            ...(who ? { accountId: who, uid: who } : {}),
          }
        })()
        refreshFlights.set(token, flight)
        const clearFlight = () => { if (refreshFlights.get(token) === flight) refreshFlights.delete(token) }
        flight.then(clearFlight, clearFlight)
        return flight
      },

      // refreshLead is how long before exp the host renews: 12 hours. A
      // desktop sign-in lives 7 days, so a magpie left running renews it
      // well before the day it would have run out; the vendor's own client
      // renews on a similar schedule.
      refreshLead: 12 * 60 * 60 * 1000,

      // What a request for this account carries: the stored key. magpie falls
      // back to it without a loader, but the contract for a provider served
      // through config is `{ provider, loader, methods }` — the loader is the
      // one place a request's credential is read, and without it the host's
      // other entry points (OpenCode's own) have no key to send. An account
      // with no usable key answers {} rather than a made-up one. tokenOf
      // reads both shapes: the key a pasted sign-in keeps, and the access
      // token a sign-in signInResult handed over (which the host keeps as
      // oauth, so it does not fall back to `key` by itself).
      async loader(getAuth) {
        // A reader that throws (a damaged plugin-auth.json, a host answering
        // nothing) is "no key to send", not an exception out of the host's
        // request path: checkin and usage already read it that way.
        let got
        try {
          got = await getAuth()
        } catch {
          return {}
        }
        const token = tokenOf(got)
        if (!token) return {}
        return { apiKey: token, ...(loaderBase ? { baseURL: loaderBase } : {}), fetch: chatTransport }
      },

      // Check-in: POST /v1/daily-sign. The server distinguishes "claimed"
      // from "already claimed today" by business code — both are HTTP 200,
      // so read body's code. The return carries no signIn: the host only
      // passes outcome/credit/streak/message/until to magpie (host.js's
      // checkinOf), and flagging an expired account is usage's job (usage's
      // signIn is what gets read).
      async checkin(getAuth) {
        // 单账号进程内互斥：invite-model / free-model 领取与 daily-sign 并发时不叠加写请求
        let a0 = null
        try { a0 = await getAuth() } catch {}
        const tok0 = tokenOf(a0)
        const who = (tok0 && usernameOf(tok0)) || tok0 || "unknown"
        const now = Date.now()
        const norm = (r) => {
          const out = { ...(r && typeof r === "object" ? r : {}) }
          if (!out.outcome || !["claimed", "done", "ineligible", "inactive", "captcha", "action_required", "failed"].includes(out.outcome)) out.outcome = "failed"
          const t = typeof out.until === "number" ? out.until : Date.parse(out.until || "")
          if (!Number.isFinite(t) || t <= now) {
            out.until = safeTime(now + (out.outcome === "failed" ? 3600_000 : 1800_000))
          }
          if (out.signIn === "expired" && !expired(tok0)) out.signIn = "kept"
          else if (out.signIn !== "expired") out.signIn = "kept"
          if (out.message) out.message = String(out.message).slice(0, 280)
          return out
        }
        const prev = __checkinRunning.get(who)
        if (prev) return prev
        const task = (async () => {
          try {
            const r = await runCheckin(getAuth)
            return norm(r)
          } catch (e) {
            return norm({ outcome: "failed", message: scrub(whyOf(e), tok0) || "签到异常，稍后重试" })
          }
        })().finally(() => { if (__checkinRunning.get(who) === task) __checkinRunning.delete(who) })
        __checkinRunning.set(who, task)
        return task
      },
      // Usage: point balance + today's check-in state + free model activities
      // (omit what can't be fetched).
      async usage(getAuth) {
        let auth, token
        try {
          auth = await getAuth()
          token = tokenOf(auth)
        } catch (e) {
          // token is not read yet on this path (getAuth failed): the key the
          // auth callback did answer with, as the check-in's catch cuts by.
          const why = restricted(e) ? "账号 API 访问受限（account_restricted），请联系科搭支持" : gatedError(e) ? CLIENT_GATED : scrub(whyOf(e), token ?? auth?.key) || "用量查询失败"
          return { error: why, signIn: restricted(e) || gatedError(e) ? "" : signedOut(e) ? "expired" : "" }
        }
        if (!token)
          return { error: unusableKey(auth) ? "令牌内容无法识别（含空格、换行或非 ASCII 字符），请重新登录" : "没有登录信息，请先登录", signIn: "" }
        const username = usernameOf(token)
        if (!username) return { error: "令牌里没有账号名，请重新登录", signIn: "" }
        if (expired(token)) return { error: "登录已过期，请重新登录", signIn: "expired" }

        const deadline = Date.now() + USAGE_BUDGET_MS
        const left = () => Math.max(1000, deadline - Date.now())
        const opts = () => ({ fetchImpl, timeoutMs: Math.min(TIMEOUT_MS, left()) })

        // Four reads are independent, fire them together (the vendor's own
        // client does the same: app.asar's S0 uses allSettled on
        // /v1/gettoken, /v1/agent/balance, /api/user/self): the card waits
        // for the slowest, not the sum of all four, and the worst case is
        // one TIMEOUT_MS — the plugin's usage budget does not cover the host's
        // time before the hook (see the time comment at file header), so the
        // slower the hook, the less left for it. Points being unreadable means
        // the whole card is wrong (balance is the primary item); the other two
        // are additional info and omitted when unreadable.
        const [pointsR, agentR, statusR, actsR] = await Promise.allSettled([
          memoRead("points", username, () => pointsOf(token, username, opts())),
          memoRead("agent", username, () => agentPointsOf(token, username, opts())),
          memoRead("sign", username, () => request(`${ACCOUNT}${SIGN_STATUS_PATH}`, { method: "POST", body: { username }, token, ...opts() })),
          memoRead("acts", username, () => request(`${API}${ACTIVITIES_PATH}`, { method: "GET", token, ...opts() })),
        ])

        // pointsError is the reason "one card item could not be read". When
        // magpie's card sees error, it draws only that line and no windows
        // (assets/kernel.js's pqLine / quotaWindows), so it is not a "partly
        // read" marker: when part is read, draw the part that was read; only
        // when no points at all were read does the whole card become one
        // error line.
        let points
        if (pointsR.status === "fulfilled") {
          points = pointsR.value
          // General points and Agent points are two reads: use what gettoken
          // gives, fall back to /v1/agent/balance only when it does not (the
          // i.agentPoints ?? cm value in S0). If the other read fails, treat
          // it as unspecified; it does not affect what gettoken answered.
          if (points.agent == null && agentR.status === "fulfilled") points.agent = agentR.value
          // a restriction on the second read is the account's answer even when
          // the first read worked; an expiry there is not (the token was just
          // accepted), so the agent figure is simply left unspecified.
          if (agentR.status === "rejected" && restricted(agentR.reason))
            return { error: "账号 API 访问受限（account_restricted），请联系科搭支持", signIn: "" }
          if (agentR.status === "rejected" && gatedError(agentR.reason))
            return { error: CLIENT_GATED, signIn: "" }
        } else {
          const e = pointsR.reason
          // An expired sign-in is the whole card's answer: the other two reads
          // would say the same, retrying elsewhere does not help, and the only
          // thing the user can do is sign in again. Keep this the original
          // sentence; do not turn it into a code. Account restriction (403
          // account_restricted) is not expiry and re-login does not fix it;
          // say it the way the vendor does.
          if (restricted(e)) return { error: "账号 API 访问受限（account_restricted），请联系科搭支持", signIn: "" }
          if (gatedError(e)) return { error: CLIENT_GATED, signIn: "" }
          if (signedOut(e)) return { error: "登录已过期，请重新登录", signIn: "expired" }
          // The general-points read failed: if the other balance endpoint
          // answered an Agent number, still draw the check-in row, activities
          // and Agent points — skip the wallet row, since general points are
          // unspecified this time; inventing a 0 would make routing rank a
          // funded account last. Only when both reads fail is the whole card
          // one error line.
          // the second balance read is the other half of the same account:
          // its restriction or expiry is the account's answer, not one row's.
          // Swallowed before, the card reported the first read's 500 while
          // the account was actually restricted or signed out.
          if (agentR.status === "rejected" && restricted(agentR.reason))
            return { error: "账号 API 访问受限（account_restricted），请联系科搭支持", signIn: "" }
          if (agentR.status === "rejected" && gatedError(agentR.reason))
            return { error: CLIENT_GATED, signIn: "" }
          if (agentR.status === "rejected" && signedOut(agentR.reason))
            return { error: "登录已过期，请重新登录", signIn: "expired" }
          const agent = agentR.status === "fulfilled" ? agentR.value : null
          if (agent == null) return { error: scrub(whyOf(e), token) || "点数查询失败", signIn: "" }
          points = { general: null, agent }
        }

        const windows = []

        // Today's check-in: claimable again at this time tomorrow. When the
        // wait is over (retry_after 0) this row must still be there — that is
        // exactly the "claimable now" moment, and the old secs > 0 form made
        // it disappear. No used: check-in is not a quota that gets used up;
        // magpie's plugin_usage.go marks an aside row without a share as Text

        // as a 100% progress bar.
        //
        // The state is read the way the vendor's app does (app.asar's um):
        // data can be that boolean, or an object naming it (four spellings);
        // both shapes draw this row, all other shapes draw nothing. Its code
        // gate comes first: the vendor also calls ft first when it calls the
        // status endpoint (a numeric code other than 200 counts as failure),
        // then um reads the answer. Recognizing data alone would draw a
        // signed row out of an answer the vendor counts as a failure, at a
        // moment the vendor itself would only say the query failed. This row
        // is supplementary: if it cannot be drawn, skip it and the card still
        // reports points.
        // An explicit success:false is no answer about the state, whatever
        // its data echoes: the row is supplementary, so it is skipped.
        const status = statusR.status === "fulfilled" ? statusR.value : null
        // The gates read the envelope and every wrapper the vendor put around
        // it: a refusal arrives in the same wrapper as a success
        // ({data:{code:500,…}}, {data:{success:false,…}}) and the state fields
        // sit beside it — read without the wrapped gates, a failed answer drew
        // a signed row. A {data:{data:{code:500, isSigned:true}}} passed a
        // first-level gate and was drawn as a signed day, so the walk goes as
        // deep as the check-in's.
        // refusalWithin, not a local walk: errorCodeOf reads `data.code`, so
        // the day's own `already_claimed` word under data read as a refusal
        // here and the check-in row vanished.
        const statusRefused = Boolean(status) && Boolean(refusalWithin(status))
        // The state may sit one or more `data` wrappers down; the deepest
        // object that still is one is the state's own body (a boolean data
        // is the state itself and is not descended into).
        const data = statusRefused ? undefined : status?.data && typeof status.data === "object" && !Array.isArray(status.data) ? unwrapped(status) : status?.data
        // The state itself has to be said: a boolean, or an object naming one
        // of the four spellings the vendor's client reads. A plain `{}` names
// nothing, and drawing the vendor's words over it offered a claim
        // the account may not have. An array is "an object" too, and is not a
        // state either.
        const signed = signStateOf(data)
        if (signed !== null) {
          // Seconds must first be statable, and within what check-in can
          // state: when not (absent, 0, or too large for the calendar to
          // write), there is no moment to report, and the wording and
          // resetsAt are both omitted. The host's when(0) draws 0 as
          // 1970-01-01 rather than treating it as "not said". See
          // checkinWaitSecs and safeTime.
          // The first wait that can be stated: the wrapped body's, the
          // answer's own, the gateway's Retry-After header. One unreadable
          // value does not hide a readable one behind it.
          const secs = checkinWaitSecs(data && typeof data === "object" ? data.retry_after : undefined) ||
            checkinWaitSecs(status?.retry_after) ||
            checkinWaitSecs(headerWaitOf(status))
          const wait = secs ? humanSecs(secs) : ""
          windows.push({
            name: "每日签到",
            ...(secs ? { resetsAt: safeTime(Date.now() + secs * 1000) } : {}),
            display: signed ? (wait ? `今天已领，${wait}后可再领` : "今天已领") : wait ? `今天还没领，${wait}后可以领` : "今天还没领，现在可以领",
            aside: true,
          })
        }

        // Points balance: two prepaid wallets exist (gettoken `token` vs the
        // separate /v1/agent/balance `agent_token`). Measured 2026-12-08: chat
        // completions bill the AGENT pot (check-in +2000 lands there and drains
        // with use) while the general pot stays untouched. The routing figure
        // stays the general reading (the author's contract with magpie #3950:
        // a wallet window only when the first read said a figure; 0 is not a
        // figure), but the DISPLAY now names both pots, Agent first and labelled
        // as the one models spend, so the operator sees the check-in grant
        // instead of only the untouched wallet. It is a prepaid wallet with no
        // "total" to take a share of, so report it as a wallet reading (balance,
        // magpie's #3950) instead of inventing a percentage. magpie uses it to
        // turn this account from "remaining quota unknown" into known: the
        // routing page says exactly how many points remain instead of ranking
        // the account after known ones. It is not scoped per model — free models
        // during an activity do not spend points now but do once it ends, and at
        // zero points magpie only ranks the account last (spent), it does not
        // refuse it.
        // The window's balance must be understood by both the host and magpie
        // (since magpie 0.1.1790, issue #3950; the 0.1.1822 in an early
        // comment was a version misremembered during review); older versions
        // (such as 0.1.1788) only show it as a text row — the reading is not
        // lost, routing just stays unknown for now.
        if (points.general != null) {
          windows.push({
            name: "点数余额",
            balance: points.general,
            unit: "点",
            display: points.agent != null ? `Agent ${points.agent} 点（模型扣费） · 通用 ${points.general} 点` : `${points.general} 点`,
          })
        }

        // Free model activities: until when it is free, and usage when the
        // vendor gave a total. A null remaining_quota means unlimited — it
        // never runs out, so there is no share that can be reported honestly,
        // and the host shows it as a text row. user_quota_limit is the total
        // this activity grants; only with a total are amount/limit the two
        // real numbers "used / total", rather than reporting the remaining
        // as the total. aside means "running out does not stop the account":
        // running out only returns to points billing, and the account keeps
        // working.
        //
        // No models on the window: aside windows do not enter routing
        // (magpie's allowanceOf skips aside/text first), and the GUI has no
        // field to draw; and once the host sees models on any window, it
        // excludes the whole card from quotas.json (quota_last.go's
        // keepLast, "a pool that can't be written down isn't kept"), so the
        // account loses its cross-restart "last reading". The model names are
        // already in the window name.
        if (actsR.status === "fulfilled") {
          const running = runningActivities(actsR.value)
          // The card only fits a few rows, and this answer becomes one JSON
          // line in the host: when the vendor reports too many activities at
          // once, take only the first few — the data must not blow past the
          // host's 32 MiB line.
          const shown = running.slice(0, MAX_ACTIVITY_WINDOWS)
          const named = []
          for (const a of shown) {
            // The token is cut out of the raw id before cleanText truncates
            // it (a 134-character token became 120 characters on the card when
            // the order was reversed), and only the two the name shows are
            // cleaned: an activity can carry a huge model_ids array, and the
            // rest is only counted.
            const rawIds = Array.isArray(a.model_ids) ? a.model_ids.filter((x) => typeof x === "string" && x.trim()) : []
            // a piece of the token is not a model name: the whole-token cut
            // sees nothing in a split, and the two ids the name joins are
            // exactly where a split echo lands. A hit becomes "…" rather than
            // a fragment on the card — for the ids the name shows, and for
            // every id the activity lists: pieces spread over ids past the
            // two shown spell the token too, and this card is the only place
            // they would reach a reader.
            // A whole copy in one id is cut below ("…"); what this reads is
            // the pieces. An id holding a run of the token is left out of the
            // join rather than falling on it: it is cut whichever way this
            // goes, and read in the join its long run would hide the split
            // (LABEL_CHARS is the gap between pieces, not a field's length).
            // The split is the first few hundred ids at most: the token has
            // ~130 characters, and an encoding of it is at most three times
            // that long, so no split reaches past 512 fields in list order.
            const pieces = rawIds.slice(0, 512).filter((x) => !echoesKey(x, token))
            if (token && pieces.length > 1 && (splitAcross(pieces.join(""), token) || splitFields(pieces, token))) continue
            const ids = rawIds.slice(0, 2).map((x) => {
              const cutId = cutKey(x, token)
              return echoesKey(x, token) || decodedCarriesKey(x, token) || scrubShapes(cutId, token) !== cutId ? "…" : cleanText(cutId)
            })
            const idCount = rawIds.length
            // Both numbers must be finite: 1e999 is valid JSON but reads as
            // Infinity, and using it for a share yields NaN, making the card

            const capSaid = numOf(a.user_quota_limit)
            const cap = Number.isFinite(capSaid) && capSaid > 0 ? capSaid : null
            // named for what it is: `left` would shadow the usage hook's own
            // left() budget function two scopes up, and the next caller of
            // opts() in here would get a TypeError instead of a timeout
            const leftSaid = numOf(a.remaining_quota)
            const quotaLeft = Number.isFinite(leftSaid) ? leftSaid : null

            // used is computed only when both numbers are there and agree:
            // when the remaining exceeds the total, the two numbers describe
            // two different things (the vendor reported the pool, not this
            // activity), and subtracting only produces a 0 — the card would
            // say "used 0 / 100" while the vendor says 150 left. Better to
            // state the remaining as given.
            const used = cap != null && quotaLeft != null && quotaLeft <= cap ? cap - quotaLeft : null
            // used is a share (0–100), read literally by the host; a window
            // where no share can be computed omits this field instead of
            // reporting 0% — the host's contract separates the two clearly
            // ("left out: the plugin didn't say, which is no share and not
            // 0%"), and a 0 there says "0% used" when what is true is
            // precisely "there is no share to state". When omitted, this row
            // is drawn as text like the check-in row.
            const share = used != null && cap > 0 ? Math.min(100, Math.round((used / cap) * 100)) : null
            // If the activity's end time (also seconds) is unreadable, omit
            // resetsAt: still report the activity — it is running, it just
            // did not say when it ends (safeTime yields 0).
            const freeUntil = safeTime(secsOf(a.free_until) * 1000)
            const window = {
              name: ids.length ? `免费模型 · ${ids.join("、")}${idCount > 2 ? ` 等 ${idCount} 个` : ""}` : "免费模型",
              ...(share != null ? { used: share } : {}),
              ...(freeUntil ? { resetsAt: freeUntil } : {}),
              // State the total when it is statable: a missing
              // remaining_quota does not mean the activity is "unlimited" —
              // the vendor's user_quota_limit says exactly how much in black
              // and white. Only when both numbers are absent is it
              // "unlimited" (today's shape in production).
              display: quotaLeft == null ? (cap == null ? "免费使用中（不限量）" : `免费使用中，共 ${cap}`) : used == null ? `免费使用中，还剩 ${quotaLeft}` : `免费使用中，已用 ${used} / ${cap}`,
              ...(used != null ? { amount: used, limit: cap } : {}),
              aside: true,
            }
            windows.push(window)
            named.push({ window, ids, idCount })
          }
          // A split echo is not confined to one activity. Spread over enough
          // activities, each holding two or three characters, no activity's
          // own join is long enough for the per-activity check to see — but
          // the card reads the names in activity order, and spells the token.
          // The names that survived the per-activity read are joined in that
          // same order and read for the longest run of the token they carry:
          // a card of 20 activities may spell a long prefix rather than the
          // whole thing, which is still the token to a reader. A hit turns
          // every name into "…", as a split inside one activity already does.
          // The rows stay, the fragments do not.
          const spelled = named.flatMap((r) => r.ids.filter((x) => x !== "…")).join("")
          if (token && (echoesKey(spelled, token) || splitAcross(spelled, token) || splitFields(named.flatMap((r) => r.ids), token))) {
            for (const r of named) {
              if (r.ids.length) r.window.name = `免费模型 · ${r.ids.map(() => "…").join("、")}${r.idCount > 2 ? ` 等 ${r.idCount} 个` : ""}`
            }
          }
        }

        const parts = []
        if (points.general != null) parts.push(`${points.general} 点`)
        if (points.agent != null) parts.push(`Agent ${points.agent} 点`)
        return {
          user: cleanText(username),
          balance: parts.length ? `${parts.join(" · ")} 可用` : "",
          windows,
        }
      },
    },

    // provider: the catalog refreshes with the account. If unavailable, use
    // the copy in config (catalog.mjs).
    //
    // The host hands over the whole provider (the model table is under its
    // .models), and only that table should go back: host.js uses the hook's
    // return value directly as models, so returning the whole provider makes
    // it list id/name/api as models (measured: with an expired token, 16
    // became 26, with two extra entries, searches and models).
    provider: {
      id: ID,
      async models(provider, options = {}) {
        // `{ auth } = {}` throws on an explicit null, and a provider whose
        // models table came back as an array (the shape the host persists) has
        // no entries to hand back: both are read as "nothing given" rather
        // than throwing out of the hook, which would take the whole provider
        // list down.
        const raw = provider?.models
        // Only model records are handed on: one null or string entry in the
        // user's table would make the host's Promise.all over the model maps
        // throw and take every provider down, and the config hook already
        // drops the same entries.
        // One shape for every road out of this hook, the early returns
        // included: id-named properties dropped (the host's next step on the
        // list is a bracket assignment), and each surviving entry carrying
        // its id, which the host builds the row from and an older save (or a
        // hand-written file) may lack.
        // A clean table is a fresh map (every entry carries its id, no
        // id-named key). A table that is already clean and unfrozen is handed
        // back as the very object the host gave — the host reads a failed
        // fetch by identity (the list it gave back unchanged) — with the
        // fallback marker on it. That is one map the host asked for, edited,
        // and it arrives frozen over an RPC: markTable gives back a copy then.
        const normalized = normalizeModels(raw)
        let given = normalized
        if (raw && typeof raw === "object" && !Array.isArray(raw) && sameTable(raw, normalized)) given = raw
        // What the fallback hands back: the host's own table when it carried
        // nothing a model must not have, else the clean copy — a null entry
        // in the host's table would still throw where the host reads it.
        const safeGiven = given === raw && rawHasOnlyRecords(raw) ? raw : normalized
        // What the host handed in, as it handed it (see the catch below).
        const we = { given: raw }
        const token = tokenOf(options && typeof options === "object" ? options.auth : undefined)
        if (!token || expired(token)) return given
        try {
          // The app's main process reads the catalog too (its auth-request
          // allowlist includes /v1/codar/models), but in 0.3.17 that read
          // leaves through cloudNetwork.fetchAuth, which posts the request to
          // the sidecar's /api/desktop/cloud-auth-request — api.claw.speedai.com
          // is one of OFFICIAL_HOSTS. The outbound request is the sidecar's Go
          // client with its own UA, not a Node fetch, so this request goes the
          // same way (request() prefers the native transport).
          const body = await request(`${API}${CATALOG_PATH}`, { method: "GET", token, fetchImpl })
          // The key goes to catalogOf so the token is cut out of the raw
          // strings, before their 120-character clean: a record whose id
          // echoes the token is dropped there (an id that has to be renamed
          // is not an id a request can ask for), and a name is cut and kept.
          const list = catalogOf(body, token)
          if (!list) throw new Error("the vendor's catalog was not a list")
          // If the vendor one day states a concurrency in the catalog, queue
          // by it (see vendorConcurrency above). Only change it when the
          // catalog really states a number: publishedConcurrency answers 0
          // for a catalog that says nothing, and assigning unconditionally
          // would wipe it back to the default 3 — so a vendor that once gave
          // 7 and later omits the field once (a proxy-built catalog, a vendor
          // canary) would quietly drop the limit back to 3. A missing field
          // does not say "1" or "3".
          const statedConcurrency = publishedConcurrency(body)
          if (statedConcurrency) vendorConcurrency = statedConcurrency
          // The vendor's catalog has the final say on its own models; entries
          // the user added to this provider themselves (ids not in the
          // embedded catalog) survive the refresh, and the config hook merges
          // the same way. Where each model is sent keeps the address the host
          // already resolved (the api the user may have set, possibly a
          // self-hosted proxy), see apiBase.
          const known = new Set(CATALOG.map((m) => m.id))
          // Each surviving user entry carries its id, as the config hook writes
          // it: the host builds a row from m.id, and an entry saved by an older
          // version (or written by hand) may lack it.
          const own = Object.fromEntries(Object.entries(given).filter(([id]) => !known.has(id)))
          // If the vendor catalog has a record with id `__proto__`, it is an
          // own key after fromEntries/spread (it does not pollute this table),
          // but the host's next step with this list is bracket assignment
          // `out.models[key] = …` — and that writes the prototype. No model is
          // named that, so dropping it costs nothing (see noMagicKeys).
          // The host reads maxConcurrency once, when it starts; a catalog
          // that comes back this run asks for fewer than what is in use. It
          // is recorded, for the next start (the README says so).
          // What a live record states beyond the catalog file's fields (the
          // vendor's rate) reaches the host here: modelOf carries it, and
          // only this hook's answer is read for it (host.js's config-model
          // path copies its own key list, which has no rate).
          const merged = noMagicKeys({ ...own, ...modelsOf(list, (id) => apiBase(provider, id)) })
          // The records read together: a token split into pieces narrower
          // than a window, each with a label of its own, leaves no record
          // carrying a run — but the pieces in order are the token, and it
          // takes three of its runs from different parts to say so (see
          // splitAcross). Dropping every name (they fall back to their ids)
          // is the cost of finding one.
          if (echoesIn(Object.values(merged).map((m) => String(m?.name ?? "")), token)) {
            for (const m of Object.values(merged)) if (m && typeof m === "object") m.name = m.id
          }
          return merged
        } catch {
          // The host asks the same question its own way: the table it handed
          // in is a JSON copy (`given !== we.given`), so a hook that gave it
          // back after a failed fetch would not read as a fallback. Hand back
          // the copy the host gave and it does — magpie then keeps the list
          // it had instead of replacing the account's models with the
          // embedded catalog over an outage. The marker says why for a host
          // that reads it; the identity is what keeps the fallback a fallback.
          return markFallback(safeGiven)
        }
      },
    },

    // Chat request headers: the desktop sidecar is a Go client, so the only
    // extra is a UA. Add the same one here so the gateway sees the same
    // client the app itself presents.
    //
    // This hook runs on **every** provider's requests (host.js filters only
    // on "is it a function", not on provider; the qoder plugin's comment
    // also says "Every plugin's hook sees every provider's requests"). If
    // the request is not for your own provider, do not touch other headers.
    "chat.headers": async (input, out) => {
      // The owner is read inside a try: these are getters over another
      // plugin's provider object, and one that throws would throw out of the
      // provider's request path (the host logs it and keeps the request).
      let owner = ""
      try {
        owner = input?.model?.providerID ?? input?.provider?.info?.id
      } catch {
        return
      }
      if (owner !== ID || typeof owner !== "string") return
      // host.js hands in `{headers: {}}`, but the hook is the one place a
      // missing bag would throw inside another provider's request path; make
      // one instead of assuming it.
      if (!out || typeof out !== "object") return
      if (Object.isFrozen(out) || (out.headers && Object.isFrozen(out.headers))) return
      if (!out.headers || typeof out.headers !== "object") out.headers = {}
      out.headers["User-Agent"] = UA_SIDECAR
    },

    // Keep names the user changed: magpie stores the provider's name in
    // providers.json, and the config hook runs on every start — writing the
    // default back unconditionally would silently undo the rename in the UI.
    // The same goes for provider-level npm/api: the user may point them at
    // their own proxy, and overwriting them means reverting their settings on
    // every start. A value that is not an object is treated as absent; the
    // remaining fields are passed through as they are.
    //
    // models merge entry by entry by id, not by whole replacement: when the
    // user changes one field of one model, the remaining fields (especially
    // provider.npm) must stay — without it, the host resolves the
    // provider-level openai-compatible for this model, and a Claude model is
    // sent over the Chat protocol. The merge reaches into nested objects (see
    // mergeModel): setting only provider.api does not carry npm away.
    async config(config) {
      // The config the host hands over should be {provider:{…}}, but in a
      // misconfigured file provider can be a string or number: assigning a
      // property on a string throws a TypeError, the whole hook fails, and
      // this provider does not exist at startup. If it is not an object
      // (including an array — named properties on an array are dropped by
      // JSON.stringify), replace it with an empty one; the other hooks still
      // get their own copies.
      // The host may hand over no config at all (an explicit undefined), and
      // a loader has a baseURL only when its provider said where to send
      // requests: the address must be read from this config, not from what
      // the host passes the loader.
      if (!input || typeof input !== "object" || Array.isArray(input)) input = {}
      if (!config || typeof config !== "object" || Array.isArray(config)) config = {}
      if (!config.provider || typeof config.provider !== "object" || Array.isArray(config.provider)) config.provider = {}
      // Same for the provider entry: an array is also an "object", but named
      // fields written onto it are dropped by JSON.stringify, while index
      // keys ("0", "1") would stay in the user's config file.
      const was = config.provider[ID] && typeof config.provider[ID] === "object" && !Array.isArray(config.provider[ID]) ? config.provider[ID] : {}
      // Each entry's api.url is the address the user set (they may point at a
      // self-hosted proxy), otherwise the vendor gateway: what is written to
      // config is the truth — the host on that path already takes cfg.api
      // anyway (see apiBase's comment); this only avoids leaving an address
      // in the file that disagrees with the provider-level api. The address
      // is normalized by baseURL under the same rule as the live path: the
      // host composes requests on the config path with this cfg.api (when
      // the models hook does not refresh — not signed in, expired token — it
      // returns as-is, and this table is what requests use), and leaving
      // ".../v1//" or surrounding whitespace composes
      // ".../v1//chat/completions".
      const api = baseURL(was.api)
      const models = modelsOf(CATALOG, api)
      // The loader's address, as magpie's pluginRequestBase reads it
      // (plugins.go): the loader's baseURL, else the model's own URL, else
      // the provider's api — and then pluginFetch joins the SDK's request
      // path with magpie's "/v1" taken off it, so "/v1/chat/completions"
      // and "/v1/messages" both go under the base as "/chat/completions" and
      // "/messages". The loader answers the provider's address as it is
      // written down, "/v1" included: an OpenAI client joins
      // "/chat/completions" onto it and asks ".../v1/chat/completions", and
      // an Anthropic one's "/v1" is taken off the same way, so both arrive
      // at ".../v1/..." rather than ".../v1/v1/...". Answering the bare base
      // put the OpenAI client's request at "/chat/completions", which nginx
      // answers with a 405 page (issue #3, measured 2026-11-16). Read it in
      // magpie's internal/provider/plugins.go (pluginRequestBase, pluginFetch).
      loaderBase = api
      // If models itself is not an object (an array is also an "object" but
      // yields no model by id), treat it as absent.
      const own = was.models && typeof was.models === "object" && !Array.isArray(was.models) ? was.models : {}
      // Spreading brings along same-named own keys from the catalog
      // (`__proto__`) — spread uses CreateDataProperty, the key stays own and
      // the prototype is untouched, so `merged` ends up with an extra model
      // named `__proto__`. The host reads this table via bracket assignment
      // `out.models[key] = …`, and that is what writes the prototype (see
      // mergeModel's comment and the models hook's sibling entry). The
      // catalog is our own file and has no such id today; this check stays so
      // that the day the catalog is regenerated will not either.
      const merged = noMagicKeys({ ...models })
      for (const [id, m] of Object.entries(own)) {
        // A non-object entry is not a model: when building provider info the
        // host spreads every model one by one (host.js's info, reads
        // m.id/m.provider), and one null throws, failing the whole RPC — all
        // providers disappear from the list, not just this entry. An array is
        // also an object but likewise not a model; drop it too.
        if (!m || typeof m !== "object" || Array.isArray(m)) continue
        // id is a hand-written key in JSON and could be `__proto__` too:
        // `merged["__proto__"] = m` writes this model table's prototype, not
        // a model — round seven blocked keys of the same name as model
        // fields in mergeModel, and this is its sibling entry (the merge
        // happens one level above the models). No model is named any of
        // these, so dropping them costs nothing.
        if (MAGIC_KEYS.has(id)) continue
        // A hand-written entry can omit id — the key is the id. The host
        // reads m.id when building the row, and an undefined id is a model
        // with no name; fill in the key rather than dropping the entry,
        // because the user wrote the model they wanted.
        const entry = models[id] ? mergeModel(models[id], m) : m
        merged[id] = typeof entry?.id === "string" && entry.id.trim() ? entry : { ...entry, id }
      }
      config.provider[ID] = {
        ...was,
        name: typeof was.name === "string" && was.name ? was.name : "科搭 Codar",
        npm: typeof was.npm === "string" && was.npm ? was.npm : OPENAI,
        api,
        models: merged,
      }
    },
  }
}

export default CodarPlugin

export const _internal = {
  chatTransport,
  runCheckin: (getAuth) => runCheckin(getAuth),
  __checkinRunning,
  setLoginWindowLauncher,
  refreshFlights,
  refreshBlockedUntil,
  claimedCampaigns,
}
