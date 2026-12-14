// Main-thread ES module client & Hakyll chapter enhancer for PLFH.
// Zero network cost on page load: the Web Worker and rootfs.tar.gz load
// only when the reader opens the chapter GHCi bar or checks a code block.

export class PlfhGhciClient {
  #worker = null;
  #workerUrl;
  #rootfsUrl;
  #nextId = 1;
  #pending = new Map();
  #progressListeners = new Set();
  booted = false;
  fromCache = false;
  ghcRev = null;

  constructor({
    workerUrl = new URL("./plfh-ghci-worker.mjs", import.meta.url).href,
    rootfsUrl = new URL("./rootfs.tar.gz", import.meta.url).href,
    ghcRev = null,
  } = {}) {
    this.#workerUrl = workerUrl;
    this.#rootfsUrl = rootfsUrl;
    this.ghcRev = ghcRev || null;
  }

  get rootfsUrl() {
    return this.#rootfsUrl;
  }

  onProgress(fn) {
    this.#progressListeners.add(fn);
    return () => this.#progressListeners.delete(fn);
  }

  #ensureWorker() {
    if (this.#worker) return;
    this.#worker = new Worker(this.#workerUrl, { type: "module" });
    this.#worker.addEventListener("message", (ev) => {
      const msg = ev.data;
      if (msg.type === "progress" || msg.type === "ready") {
        if (msg.type === "ready") {
          this.booted = true;
          this.fromCache = Boolean(msg.fromCache);
          if (msg.ghcRev) this.ghcRev = msg.ghcRev;
        }
        for (const fn of this.#progressListeners) fn(msg);
        return;
      }
      const waiter = this.#pending.get(msg.id);
      if (waiter) {
        this.#pending.delete(msg.id);
        waiter(msg);
      }
    });
    this.#worker.addEventListener("error", (ev) => {
      const errMsg = ev.message || "Web Worker failed to start";
      for (const [id, waiter] of this.#pending) {
        this.#pending.delete(id);
        waiter({ id, ok: false, status: "ERR:worker", stdout: "", stderr: errMsg, elapsedMs: 0 });
      }
    });
  }

  #call(payload) {
    this.#ensureWorker();
    const id = this.#nextId++;
    return new Promise((resolve) => {
      this.#pending.set(id, resolve);
      this.#worker.postMessage({
        id,
        rootfsUrl: this.#rootfsUrl,
        ...payload,
      });
    });
  }

  boot(chapterModule = null) {
    return this.#call({ type: "boot", chapterModule });
  }

  checkBlock({
    code,
    chapterModule = null,
    chapterPragmas = [],
    chapterImports = [],
    chapterExports = null,
    typecheckOnly = false,
    extraGhcArgs = "",
  }) {
    return this.#call({
      type: "checkBlock",
      code,
      chapterModule,
      chapterPragmas,
      chapterImports,
      chapterExports,
      typecheckOnly,
      extraGhcArgs,
    });
  }

  resetWorker(reason = "WebAssembly GHCi worker reset.") {
    if (this.#worker) {
      try {
        this.#worker.terminate();
      } catch {}
      this.#worker = null;
    }
    this.booted = false;
    this.fromCache = false;
    for (const [id, waiter] of this.#pending) {
      this.#pending.delete(id);
      waiter({
        id,
        ok: false,
        status: "ERR:timeout",
        stdout: "",
        stderr: reason,
        elapsedMs: 0,
      });
    }
  }

  repl(line, chapterModule = null, { timeoutMs = 8000 } = {}) {
    if (!timeoutMs || timeoutMs <= 0) {
      return this.#call({ type: "repl", line, chapterModule });
    }
    const t0 = performance.now();
    let timer = null;
    let unsub = null;
    const armTimer = () => {
      if (timer !== null) return;
      timer = setTimeout(() => {
        const secs = Math.round(timeoutMs / 1000);
        this.resetWorker(
          `Evaluation aborted after ${secs} s (non-terminating loop or divergence).\n` +
            "GHCi worker restarted cleanly: System FC preserves runtime type safety by diverging rather than producing an invalid Refl witness.\n" +
            'Click "Check & Load in GHCi" to reload your module.'
        );
      }, timeoutMs);
    };
    if (this.booted) {
      armTimer();
    } else {
      unsub = this.onProgress((p) => {
        if (p.type === "ready") {
          armTimer();
          unsub?.();
          unsub = null;
        }
      });
    }
    return this.#call({ type: "repl", line, chapterModule }).then((res) => {
      if (timer !== null) clearTimeout(timer);
      unsub?.();
      if (res.status === "ERR:timeout" && !res.elapsedMs) {
        return { ...res, elapsedMs: Math.round(performance.now() - t0) };
      }
      return res;
    });
  }

  raw(mode, arg1 = "", arg2 = "") {
    return this.#call({ type: "raw", mode, arg1, arg2 });
  }
}

function formatProgress(p) {
  if (p.phase === "cache") {
    return "Loading cached Dependent GHC Wasm...";
  }
  if (p.phase === "download") {
    const mb = (p.loadedBytes / (1024 * 1024)).toFixed(1);
    const tot = p.totalBytes
      ? ` / ${(p.totalBytes / (1024 * 1024)).toFixed(1)} MB`
      : " MB";
    return `Downloading Dependent GHC Wasm (${mb}${tot})...`;
  }
  if (p.phase === "link") {
    return "Linking WebAssembly GHC libraries...";
  }
  if (p.phase === "boot") {
    return "Booting GHCi 10.1 (-XDependentTypes)...";
  }
  if (p.type === "ready") {
    const src = p.fromCache ? "cached" : "loaded";
    return `GHCi 10.1 ready (${src}, ${p.bootMs} ms)`;
  }
  return "";
}

function isModuleHeaderOnly(code) {
  const stripped = code
    .replace(/^\s*(\{-#[\s\S]*?#-}\s*|--[^\n]*\n\s*|\{-[\s\S]*?-}\s*)*/g, "")
    .trimStart();
  if (!/^module\s+[A-Za-z0-9_.]+/.test(stripped)) return false;
  // Check whether every non-comment, non-blank line after `where` is an `import` (or continuation).
  const whereIdx = stripped.search(/\bwhere\b/);
  if (whereIdx === -1) return true;
  const afterWhere = stripped.slice(whereIdx + 5).split("\n");
  let inImport = false;
  for (const line of afterWhere) {
    const t = line.trim();
    if (!t || t.startsWith("--")) continue;
    if (/^import\s+/.test(t)) {
      inImport = true;
      continue;
    }
    if (inImport && /^\s+/.test(line)) {
      continue;
    }
    return false;
  }
  return true;
}

// Parse exported identifiers from a `module Foo (a, B (..), type (+)) where` header.
function parseModuleExports(headerText) {
  const m = headerText.match(/\bmodule\s+[A-Za-z0-9_.]+\s*\(([\s\S]*?)\)\s*where\b/);
  if (!m) return null;
  const inner = m[1].replace(/--[^\n]*/g, "");
  const exports = [];
  let depth = 0;
  let cur = "";
  for (const ch of inner) {
    if (ch === "(") depth++;
    else if (ch === ")") depth--;
    if (ch === "," && depth === 0) {
      exports.push(cur);
      cur = "";
    } else {
      cur += ch;
    }
  }
  if (cur.trim()) exports.push(cur);

  const names = [];
  for (const raw of exports) {
    const t = raw.trim().replace(/^type\s+/, "");
    const id = t.match(/^([A-Za-z_][A-Za-z0-9_']*|\([^)]+\))/);
    if (id) names.push(id[1]);
  }
  return names;
}

// Scrape LANGUAGE pragmas, grouped import statements, and exported names from
// the chapter's module header, plus assemble the full chapter module source.
function scrapeChapterContext(blocks) {
  const chapterPragmas = [];
  const chapterImports = [];
  let chapterExports = null;
  const fullChunks = [];

  blocks.forEach((pre) => {
    const cls = pre.classList;
    if (
      cls.contains("ignore") ||
      cls.contains("spec") ||
      cls.contains("fail") ||
      cls.contains("exercise") ||
      cls.contains("solution")
    ) {
      return;
    }
    const text = pre.textContent;
    fullChunks.push(text);

    if (isModuleHeaderOnly(text)) {
      chapterExports = parseModuleExports(text);
      let currentImport = null;
      const flushImport = () => {
        if (currentImport) {
          chapterImports.push(currentImport);
          currentImport = null;
        }
      };
      for (const line of text.split("\n")) {
        if (/^\s*\{-#\s*LANGUAGE\b/.test(line)) {
          flushImport();
          chapterPragmas.push(line.trim());
        } else if (/^\s*import\s+/.test(line)) {
          flushImport();
          currentImport = line;
        } else if (currentImport && /^\s+/.test(line) && line.trim().length > 0) {
          currentImport += "\n" + line;
        } else {
          flushImport();
        }
      }
      flushImport();
    }
  });

  return {
    chapterPragmas,
    chapterImports,
    chapterExports,
    fullChapterSource: fullChunks.join("\n\n"),
  };
}

function wireEditorKeys(editor, onRun) {
  editor.addEventListener("keydown", (ev) => {
    if (ev.key === "Tab") {
      ev.preventDefault();
      const start = editor.selectionStart;
      const end = editor.selectionEnd;
      editor.value =
        editor.value.slice(0, start) + "  " + editor.value.slice(end);
      editor.selectionStart = editor.selectionEnd = start + 2;
      editor.dispatchEvent(new Event("input", { bubbles: true }));
    } else if ((ev.ctrlKey || ev.metaKey) && ev.key === "Enter") {
      ev.preventDefault();
      onRun();
    }
  });
}

function escapeRegex(str) {
  return str.replace(/[.*+?^${}()|[\]\\]/g, "\\$&");
}

function splitTopLevelTypeSig(text) {
  let depth = 0;
  for (let i = 0; i < text.length - 3; i++) {
    const ch = text[i];
    if (ch === "(" || ch === "[" || ch === "{") depth++;
    else if (ch === ")" || ch === "]" || ch === "}") depth = Math.max(0, depth - 1);
    else if (depth === 0 && text.slice(i, i + 4) === " :: ") {
      return {
        expr: text.slice(0, i).trim(),
        typeSig: text.slice(i + 4).trim(),
      };
    }
  }
  return { expr: text.trim(), typeSig: "" };
}

function sanitizeRefinementFit(expr) {
  let out = "";
  const subgoals = [];
  let i = 0;
  while (i < expr.length) {
    const sub = expr.slice(i);
    const m = sub.match(/^\(\s*(_[A-Za-z0-9_']*)\s*::\s*/);
    if (m) {
      let depth = 1;
      let j = i + m[0].length;
      while (j < expr.length && depth > 0) {
        if (expr[j] === "(") depth++;
        else if (expr[j] === ")") depth--;
        j++;
      }
      const innerType = expr
        .slice(i + m[0].length, j - 1)
        .replace(/\s+/g, " ")
        .trim();
      subgoals.push(innerType);
      out += m[1];
      i = j;
    } else {
      out += expr[i];
      i++;
    }
  }
  return { cleanExpr: out.replace(/\s+/g, " ").trim(), subgoals };
}

// Parse GHC typed-hole diagnostics ([GHC-88464]) into structured goals, direct fits,
// subgoal-splitting refinement fits, and pattern-match case-split suggestions.
function parseTypedHoles(diagText) {
  if (!diagText || !diagText.includes("Found hole:")) return [];
  const holes = [];
  const sections = diagText.split(/(?=^[^\n]*error:\s*\[GHC-88464\])/m);
  const skipFits = new Set([
    "undefined",
    "error",
    "errorWithoutStackTrace",
    "errorCallWithCallStackException",
  ]);

  for (const sec of sections) {
    if (!sec.includes("Found hole:")) continue;
    const locMatch = sec.match(/^[^\n]*?:(\d+):(\d+):\s*error:\s*\[GHC-88464\]/m);
    const line = locMatch ? Number(locMatch[1]) : null;
    const col = locMatch ? Number(locMatch[2]) : null;

    const goalMatch = sec.match(
      /Found hole:\s+(_[A-Za-z0-9_']*)\s+::\s+([\s\S]*?)(?=\n\s*(?:Or perhaps|Where:|•|\|)|$)/
    );
    if (!goalMatch) continue;
    const name = goalMatch[1];
    const goalType = goalMatch[2].replace(/\s+/g, " ").trim();

    const eqMatch = sec.match(/In an equation for [‘']([^’']+)[’']:\s*([^\n]+)/);
    const fnName = eqMatch ? eqMatch[1].trim() : null;
    const equationText = eqMatch ? eqMatch[2].trim() : null;

    const fits = [];
    const seen = new Set();

    const parseFitEntries = (rawInline, rawBlock, isRefinement) => {
      const rawItems = [];
      if (rawInline && rawInline.trim()) {
        rawItems.push(rawInline.trim());
      }
      if (rawBlock) {
        const blockLines = rawBlock.split("\n").filter((l) => l.trim().length > 0);
        let baseIndent = null;
        let current = null;
        for (const l of blockLines) {
          const indent = l.match(/^(\s*)/)[1].length;
          const trimmed = l.trim();
          if (baseIndent === null) {
            baseIndent = indent;
            current = [trimmed];
          } else if (
            indent <= baseIndent &&
            !trimmed.startsWith("::") &&
            !trimmed.startsWith("with ") &&
            !trimmed.startsWith("where ") &&
            !trimmed.startsWith("--") &&
            !/^(?:of\b|in\b|then\b|else\b|\|\s|[)\]}])/.test(trimmed)
          ) {
            if (current) rawItems.push(current.join("\n"));
            current = [trimmed];
          } else {
            if (current) current.push(trimmed);
          }
        }
        if (current) rawItems.push(current.join("\n"));
      }

      const joinExprLines = (exprLines) => {
        const out = [];
        for (let i = 0; i < exprLines.length; i++) {
          const line = exprLines[i];
          if (/\bof$/.test(line) && i + 1 < exprLines.length && !exprLines[i + 1].startsWith("{")) {
            const alts = [];
            for (const rawAlt of exprLines.slice(i + 1)) {
              if (
                alts.length === 0 ||
                (!rawAlt.startsWith("->") && alts[alts.length - 1].includes("->") && rawAlt.includes("->"))
              ) {
                alts.push(rawAlt);
              } else {
                alts[alts.length - 1] += " " + rawAlt;
              }
            }
            out.push(`${line} { ${alts.join(" ; ")} }`);
            break;
          }
          out.push(line);
        }
        return out.join(" ").replace(/\s+/g, " ").trim();
      };

      for (const item of rawItems) {
        const lines = item.split("\n");
        const exprLines = [];
        const sigLines = [];
        const metaLines = [];
        let section = "expr";
        for (const l of lines) {
          if (/^(?:where|with)\s+/.test(l) || /^--/.test(l)) {
            section = "meta";
          } else if (section === "expr" && l.startsWith("::")) {
            section = "sig";
          }
          if (section === "meta") metaLines.push(l);
          else if (section === "sig") sigLines.push(l);
          else exprLines.push(l);
        }
        const exprJoined = joinExprLines(exprLines);
        const sigJoined = sigLines.join(" ").replace(/\s+/g, " ").trim();
        const headJoined = [exprJoined, sigJoined].filter(Boolean).join(" ").trim();
        const metaJoined = metaLines.join(" ").replace(/\s+/g, " ").trim();
        if (!headJoined) continue;

        if (isRefinement) {
          const { cleanExpr, subgoals } = sanitizeRefinementFit(headJoined);
          if (!cleanExpr || skipFits.has(cleanExpr) || seen.has(`ref:${cleanExpr}`)) {
            continue;
          }
          seen.add(`ref:${cleanExpr}`);
          fits.push({
            expr: cleanExpr,
            typeSig: subgoals.length > 0 ? `Subgoal: ${subgoals.join(", ")}` : metaJoined,
            fullTooltip: [headJoined, metaJoined].filter(Boolean).join("\n"),
            refinement: true,
          });
        } else {
          const { expr, typeSig } = splitTopLevelTypeSig(headJoined);
          if (!expr || skipFits.has(expr) || seen.has(`fit:${expr}`)) continue;
          seen.add(`fit:${expr}`);
          fits.push({
            expr,
            typeSig: typeSig || metaJoined,
            fullTooltip: [headJoined, metaJoined].filter(Boolean).join("\n"),
            refinement: false,
          });
        }
      }
    };

    const directM = sec.match(
      /Valid hole fits include(?:[ \t]+([^\n]+)|\n([\s\S]*?))(?=\n\s*(?:Valid refinement hole fits include|Suggested fixes:|\(Some hole fits suppressed|\|)|$)/
    );
    if (directM) parseFitEntries(directM[1], directM[2], false);

    const refM = sec.match(
      /Valid refinement hole fits include(?:[ \t]+([^\n]+)|\n([\s\S]*?))(?=\n\s*(?:Suggested fixes:|\(Some refinement hole fits suppressed|\|)|$)/
    );
    if (refM) parseFitEntries(refM[1], refM[2], true);

    const splits = [];
    const fixM = sec.match(/Suggested fixes:\n([\s\S]*?)(?=\n\s*\||$)/);
    if (fixM) {
      const items = fixM[1].split(/^\s*•\s+/m).filter((s) => s.trim().length > 0);
      for (const rawItem of items) {
        const flat = rawItem.replace(/\s+/g, " ").trim();
        const pm = flat.match(
          /Pattern-match on [‘']([^’']+)[’']\s*\(constructors:\s*([^)]+)\)\s*to reduce [‘']([^’']+)[’']/
        );
        if (!pm) continue;
        const varName = pm[1].trim();
        const constructors = [...pm[2].matchAll(/[‘']([^’']+)[’']/g)].map((cm) =>
          cm[1].trim()
        );
        const stuckFn = pm[3].trim();
        if (varName && constructors.length > 0) {
          splits.push({ varName, constructors, stuckFn });
        }
      }
    }

    holes.push({ line, col, name, goalType, fnName, equationText, fits, splits });
  }
  return holes;
}

function findTopLevelEquals(line) {
  let depth = 0;
  for (let i = 0; i < line.length; i++) {
    const ch = line[i];
    if (ch === "(" || ch === "[" || ch === "{") depth++;
    else if (ch === ")" || ch === "]" || ch === "}") depth = Math.max(0, depth - 1);
    else if (
      depth === 0 &&
      ch === "=" &&
      line[i - 1] !== "=" &&
      line[i - 1] !== "/" &&
      line[i - 1] !== "<" &&
      line[i - 1] !== ">" &&
      line[i + 1] !== "=" &&
      line[i + 1] !== ">"
    ) {
      return i;
    }
  }
  return -1;
}

function extractLhsBinders(line, fnName) {
  const vars = new Set();
  if (!line) return vars;
  const eqPos = findTopLevelEquals(line);
  const lhs = eqPos === -1 ? line : line.slice(0, eqPos);
  const tokens = lhs.match(/\b[a-z][A-Za-z0-9_']*\b/g) || [];
  let skippedFn = false;
  for (const tok of tokens) {
    if (!skippedFn && fnName && tok === fnName) {
      skippedFn = true;
      continue;
    }
    vars.add(tok);
  }
  return vars;
}

// Map renamed GHC skolem suffixes (e.g. `n1` -> `n`) back to the source LHS binder
// when the base binder is in scope on the equation LHS and the suffixed token is not.
function normalizeSkolemVars(expr, lhsVars, code) {
  if (!lhsVars || lhsVars.size === 0) return expr;
  return expr.replace(/\b([a-z][A-Za-z0-9_']*?)(\d+)\b/g, (full, base) => {
    if (lhsVars.has(full) || !lhsVars.has(base)) return full;
    if (code && new RegExp(`\\b${escapeRegex(full)}\\b`).test(code)) return full;
    return base;
  });
}

function findHoleLineIndex(lines, hole, lineOffset) {
  const holeRe = new RegExp(
    `(^|[^A-Za-z0-9_'])${escapeRegex(hole.name)}(?![A-Za-z0-9_'])`
  );
  if (hole.line != null && lineOffset != null) {
    const idx = hole.line - 1 - lineOffset;
    if (idx >= 0 && idx < lines.length && holeRe.test(lines[idx])) {
      return idx;
    }
  }
  if (hole.equationText) {
    const normEq = hole.equationText.replace(/\s+/g, " ").trim();
    const exactIdx = lines.findIndex(
      (l) => l.replace(/\s+/g, " ").trim() === normEq
    );
    if (exactIdx !== -1) return exactIdx;

    const eqPos = findTopLevelEquals(normEq);
    if (eqPos !== -1) {
      const lhsPrefix = normEq.slice(0, eqPos).trim();
      const lhsIdx = lines.findIndex((l) => {
        const nl = l.replace(/\s+/g, " ").trim();
        return nl.startsWith(lhsPrefix) && holeRe.test(l);
      });
      if (lhsIdx !== -1) return lhsIdx;
    }
  }
  return lines.findIndex((l) => holeRe.test(l));
}

// Replace the hole occurrence on the diagnostic's target line in `code`.
function applyHoleFit(code, hole, rawFitExpr, lineOffset = null) {
  const lines = code.split("\n");
  const idx = findHoleLineIndex(lines, hole, lineOffset);
  if (idx === -1) return code;

  const targetLine = lines[idx];
  const lhsVars = extractLhsBinders(targetLine, hole.fnName);
  const fitExpr = normalizeSkolemVars(rawFitExpr, lhsVars, code);
  const eqPos = findTopLevelEquals(targetLine);
  const searchStart = eqPos !== -1 ? eqPos : 0;

  const re = new RegExp(
    `(^|[^A-Za-z0-9_'])(${escapeRegex(hole.name)})(?![A-Za-z0-9_'])`,
    "g"
  );
  re.lastIndex = searchStart;
  let chosen = null;
  let m;
  while ((m = re.exec(targetLine)) !== null) {
    const tokCol = m.index + m[1].length + 1; // 1-based column
    if (!chosen || (hole.col != null && Math.abs(tokCol - hole.col) < Math.abs(chosen.tokCol - hole.col))) {
      chosen = { index: m.index, prefix: m[1], tok: m[2], tokCol };
    }
  }
  if (!chosen && searchStart > 0) {
    re.lastIndex = 0;
    while ((m = re.exec(targetLine)) !== null) {
      const tokCol = m.index + m[1].length + 1;
      if (!chosen || (hole.col != null && Math.abs(tokCol - hole.col) < Math.abs(chosen.tokCol - hole.col))) {
        chosen = { index: m.index, prefix: m[1], tok: m[2], tokCol };
      }
    }
  }
  if (!chosen) return code;

  const tokStart = chosen.index + chosen.prefix.length;
  const tokEnd = tokStart + chosen.tok.length;
  const before = targetLine.slice(0, tokStart);
  const needsParens = /\s/.test(fitExpr) && !/^\(.*\)$/.test(fitExpr);
  const insideApp = /[A-Za-z0-9_')\]]\s+$/.test(before);
  const replacement = needsParens && insideApp ? `(${fitExpr})` : fitExpr;
  lines[idx] = before + replacement + targetLine.slice(tokEnd);
  return lines.join("\n");
}

function inferLocalCtorArities(code) {
  const arities = new Map();
  for (const rawLine of code.split("\n")) {
    const line = rawLine.replace(/--.*$/, "").trim();
    if (!line) continue;
    // GADT constructor: `C :: a -> b -> T ...`
    const gadtM = line.match(/^([A-Z][A-Za-z0-9_']*)\s*::\s*(.*)$/);
    if (gadtM) {
      const ctor = gadtM[1];
      let sig = gadtM[2].replace(/^forall\b[^.]*\.\s*/, "");
      // Count top-level `->` arrows outside parens.
      let depth = 0;
      let arrows = 0;
      for (let i = 0; i < sig.length - 1; i++) {
        const ch = sig[i];
        if (ch === "(" || ch === "[" || ch === "{") depth++;
        else if (ch === ")" || ch === "]" || ch === "}") depth = Math.max(0, depth - 1);
        else if (depth === 0 && sig[i] === "-" && sig[i + 1] === ">") {
          arrows++;
          i++;
        }
      }
      arities.set(ctor, arrows);
      continue;
    }
    // H98 ADT line: `data Foo a = Bar | Baz a (Foo a)` or `| Baz a (Foo a)`
    const adtM = line.match(/^(?:data|newtype)\s+[^=]+=\s*(.*)$/) || line.match(/^\|\s*(.*)$/);
    if (adtM) {
      for (const alt of adtM[1].split("|")) {
        const cleaned = alt.replace(/\bderiving\b.*$/, "").trim();
        const cm = cleaned.match(/^([A-Z][A-Za-z0-9_']*)(?:\s+(.*))?$/);
        if (!cm) continue;
        const ctor = cm[1];
        const rest = (cm[2] || "").trim();
        if (!rest) {
          arities.set(ctor, 0);
        } else {
          // Count top-level whitespace-separated type arguments.
          let depth = 0;
          let args = 0;
          let inTok = false;
          for (const ch of rest) {
            if (ch === "(" || ch === "[" || ch === "{") {
              if (depth === 0 && !inTok) {
                args++;
                inTok = true;
              }
              depth++;
            } else if (ch === ")" || ch === "]" || ch === "}") {
              depth = Math.max(0, depth - 1);
            } else if (/\s/.test(ch) && depth === 0) {
              inTok = false;
            } else if (depth === 0 && !inTok) {
              args++;
              inTok = true;
            }
          }
          arities.set(ctor, args);
        }
      }
    }
  }
  return arities;
}

function pickFreshVar(base, used) {
  if (!used.has(base)) {
    used.add(base);
    return base;
  }
  for (let i = 1; i < 20; i++) {
    const cand = `${base}${i}`;
    if (!used.has(cand)) {
      used.add(cand);
      return cand;
    }
  }
  return `${base}_`;
}

function buildCtorPattern(ctor, varName, otherVars, localArities) {
  const used = new Set(otherVars);
  used.delete(varName);
  const recursiveArg = varName;

  if (ctor === "[]") return "[]";
  if (ctor === ":" || ctor === "(:)") {
    const headBase = varName.endsWith("s") && varName.length > 1 ? varName.slice(0, -1) : "x";
    const head = pickFreshVar(headBase, new Set([...used, recursiveArg]));
    return `(${head} : ${recursiveArg})`;
  }
  if (ctor === "()") return "()";

  const nullary = new Set([
    "Zero", "True", "False", "Nothing", "Refl", "ReflP", "Nil", "One",
    "FZ", "Z", "LZ", "LTZ", "EQ", "LT", "GT", "CEmpty", "TNat",
  ]);
  if (nullary.has(ctor)) return ctor;

  const unaryRecursive = new Set(["Succ", "Suc", "X0", "X1", "Inc", "FS", "S", "LS", "LTS"]);
  if (unaryRecursive.has(ctor)) return `(${ctor} ${recursiveArg})`;

  if (ctor === "Just") return `(Just ${pickFreshVar("x", used)})`;
  if (ctor === "Left") return `(Left ${pickFreshVar("x", used)})`;
  if (ctor === "Right") return `(Right ${pickFreshVar("y", used)})`;
  if (ctor === "Yes") return `(Yes ${pickFreshVar("p", used)})`;
  if (ctor === "No") return `(No ${pickFreshVar("np", used)})`;
  if (ctor === "Pair") {
    const a = pickFreshVar("x", used);
    const b = pickFreshVar("y", used);
    return `(Pair ${a} ${b})`;
  }

  const arity = localArities.get(ctor) ?? 0;
  if (arity <= 0) return ctor;
  const args = [];
  for (let i = 0; i < arity; i++) {
    args.push(pickFreshVar(i === 0 ? "x" : `x${i + 1}`, used));
  }
  return `(${ctor} ${args.join(" ")})`;
}

// Agda-mode case split: split the hole's equation line across constructors of `split.varName`.
function applyCaseSplit(code, hole, split, lineOffset = null) {
  const lines = code.split("\n");
  const idx = findHoleLineIndex(lines, hole, lineOffset);
  if (idx === -1) return code;

  const line = lines[idx];
  const eqPos = findTopLevelEquals(line);
  if (eqPos === -1) return code;

  const lhs = line.slice(0, eqPos);
  const rhs = line.slice(eqPos + 1);
  const localArities = inferLocalCtorArities(code);
  const otherVars = extractLhsBinders(line, hole.fnName);

  // Locate `split.varName` in LHS after the function name.
  const fnPrefixLen = hole.fnName ? Math.max(0, lhs.indexOf(hole.fnName) + hole.fnName.length) : 0;
  const lhsHead = lhs.slice(0, fnPrefixLen);
  const lhsArgs = lhs.slice(fnPrefixLen);
  const varRe = new RegExp(`(^|[^A-Za-z0-9_'])(${escapeRegex(split.varName)})(?![A-Za-z0-9_'])`);
  const vm = lhsArgs.match(varRe);
  if (!vm) return code;

  const varStart = vm.index + vm[1].length;
  const varEnd = varStart + vm[2].length;
  const beforeVar = lhsHead + lhsArgs.slice(0, varStart);
  const afterVar = lhsArgs.slice(varEnd);

  const pats = split.constructors.map((ctor) =>
    buildCtorPattern(ctor, split.varName, otherVars, localArities)
  );
  const maxPatLen = Math.max(...pats.map((p) => p.length));

  const newLines = split.constructors.map((ctor, i) => {
    const pat = pats[i];
    const pad = " ".repeat(Math.max(0, maxPatLen - pat.length));
    let branchRhs = rhs;
    if (hole.name !== "_") {
      const safeSuffix = ctor.replace(/[^A-Za-z0-9_]/g, "") || String(i + 1);
      const holeRe = new RegExp(
        `(^|[^A-Za-z0-9_'])${escapeRegex(hole.name)}(?![A-Za-z0-9_'])`
      );
      branchRhs = rhs.replace(holeRe, `$1${hole.name}_${safeSuffix}`);
    }
    return `${beforeVar}${pat}${pad}${afterVar}=${branchRhs}`;
  });

  lines.splice(idx, 1, ...newLines);
  return lines.join("\n");
}

// Enable general refinement hole fits (-frefinement-level-hole-fits=2 and
// -fabstract-refinement-hole-fits) and the standalone Dependent.Plugin.ProofSearch
// HoleFitPlugin for congruence/transitivity subgoal refinements & bounded synthesis.
function refinementExtraGhcArgs(uiState) {
  const parts = [];
  if (uiState.refinementFits) {
    parts.push("-frefinement-level-hole-fits=2", "-fabstract-refinement-hole-fits");
  } else {
    parts.push("-fmax-refinement-hole-fits=0");
  }
  if (uiState.proofSearch) {
    parts.push("-fplugin=Dependent.Plugin.ProofSearch");
  }
  return parts.join(" ");
}

// Render interactive Agda-mode hole goals, case-split buttons, and clickable fit chips.
function renderHolePanel(panelEl, diagText, { code = "", lineOffset = null, onFill, onSplit }) {
  const holes = parseTypedHoles(diagText);
  panelEl.innerHTML = "";
  if (holes.length === 0) {
    panelEl.hidden = true;
    return;
  }
  panelEl.hidden = false;

  const heading = document.createElement("div");
  heading.className = "plfh-hole-heading";
  heading.textContent =
    "Typed Holes (Agda-mode — click a case split or fit to refine & re-check):";
  panelEl.append(heading);

  const codeLines = code ? code.split("\n") : [];

  for (const hole of holes) {
    const card = document.createElement("div");
    card.className = "plfh-hole-card";

    const lineIdx = codeLines.length > 0 ? findHoleLineIndex(codeLines, hole, lineOffset) : -1;
    const lhsVars = extractLhsBinders(
      lineIdx !== -1 ? codeLines[lineIdx] : hole.equationText,
      hole.fnName
    );

    if (hole.equationText) {
      const eqBadge = document.createElement("div");
      eqBadge.className = "plfh-hole-eq";
      eqBadge.innerHTML = `<code>${escapeHtml(hole.equationText)}</code>`;
      card.append(eqBadge);
    }

    const goal = document.createElement("div");
    goal.className = "plfh-hole-goal";
    goal.innerHTML = `<code>${escapeHtml(hole.name)} :: ${escapeHtml(hole.goalType)}</code>`;
    card.append(goal);

    if (hole.splits.length > 0 && onSplit) {
      const splitRow = document.createElement("div");
      splitRow.className = "plfh-hole-fits";
      const lbl = document.createElement("span");
      lbl.className = "plfh-hole-row-label";
      lbl.textContent = "Case split:";
      splitRow.append(lbl);
      for (const sp of hole.splits) {
        const btn = document.createElement("button");
        btn.type = "button";
        btn.className = "plfh-hole-fit-btn plfh-hole-fit-btn--split";
        btn.textContent = `Split on ${sp.varName} (${sp.constructors.join(" | ")})`;
        btn.title = `Pattern-match on '${sp.varName}' to reduce '${sp.stuckFn}'`;
        btn.addEventListener("click", () => onSplit(hole, sp));
        splitRow.append(btn);
      }
      card.append(splitRow);
    }

    const directFits = hole.fits.filter((f) => !f.refinement);
    const refFits = hole.fits.filter((f) => f.refinement);

    if (directFits.length > 0) {
      const fitsRow = document.createElement("div");
      fitsRow.className = "plfh-hole-fits";
      const lbl = document.createElement("span");
      lbl.className = "plfh-hole-row-label";
      lbl.textContent = "Fill:";
      fitsRow.append(lbl);
      for (const fit of directFits.slice(0, 8)) {
        const displayExpr = normalizeSkolemVars(fit.expr, lhsVars, code);
        const btn = document.createElement("button");
        btn.type = "button";
        btn.className = "plfh-hole-fit-btn";
        btn.textContent = displayExpr;
        btn.title = fit.fullTooltip || `${displayExpr} :: ${fit.typeSig}`;
        btn.addEventListener("click", () => onFill(hole, fit.expr));
        fitsRow.append(btn);
      }
      card.append(fitsRow);
    }

    if (refFits.length > 0) {
      const refRow = document.createElement("div");
      refRow.className = "plfh-hole-fits";
      const lbl = document.createElement("span");
      lbl.className = "plfh-hole-row-label";
      lbl.textContent = "Refine subgoal:";
      refRow.append(lbl);
      for (const fit of refFits.slice(0, 8)) {
        const displayExpr = normalizeSkolemVars(fit.expr, lhsVars, code);
        const btn = document.createElement("button");
        btn.type = "button";
        btn.className = "plfh-hole-fit-btn plfh-hole-fit-btn--refine";
        btn.textContent = displayExpr;
        btn.title = fit.fullTooltip || `${displayExpr} (${fit.typeSig})`;
        btn.addEventListener("click", () => onFill(hole, fit.expr));
        refRow.append(btn);
      }
      card.append(refRow);
    }

    panelEl.append(card);
  }
}

function escapeHtml(str) {
  return str
    .replace(/&/g, "&amp;")
    .replace(/</g, "&lt;")
    .replace(/>/g, "&gt;");
}

const GHC_WARNING_RE =
  /(?:^|\n)[^\n]*?(?::\d+:\d+(?:-\d+)?|:\(\d+,\d+\)-\(\d+,\d+\)|<no location info>):\s*warning:/;

function hasGhcWarnings(diagText) {
  return Boolean(diagText && GHC_WARNING_RE.test(diagText));
}

// Parse GHC diagnostic locations (`path:line:col:`, `path:line:col-end:`, or
// `path:(l1,c1)-(l2,c2):`) into 0-based line indices & 0-based half-open column spans.
function parseDiagnosticSpans(diagText, lineOffset = null, severity = "error") {
  if (!diagText) return [];
  const off = lineOffset ?? 0;
  const spans = [];
  const seen = new Set();

  const rangeRe = /^[^\n]*?:(\d+):(\d+)(?:-(\d+))?:\s*(error|warning):/gm;
  let m;
  while ((m = rangeRe.exec(diagText)) !== null) {
    if (m[4] !== severity) continue;
    const lineIdx = Number(m[1]) - 1 - off;
    const startCol = Math.max(0, Number(m[2]) - 1);
    const endCol = m[3] ? Math.max(startCol + 1, Number(m[3])) : null;
    if (lineIdx < 0) continue;
    const key = `${lineIdx}:${startCol}:${endCol ?? ""}`;
    if (!seen.has(key)) {
      seen.add(key);
      spans.push({ lineIdx, startCol, endCol });
    }
  }

  const multiRe = new RegExp(
    `^[^\\n]*?:\\((\\d+),(\\d+)\\)-\\((\\d+),(\\d+)\\):\\s*${severity}:`,
    "gm"
  );
  while ((m = multiRe.exec(diagText)) !== null) {
    const l1 = Number(m[1]) - 1 - off;
    const c1 = Math.max(0, Number(m[2]) - 1);
    const l2 = Number(m[3]) - 1 - off;
    const c2 = Math.max(1, Number(m[4]));
    if (l1 < 0) continue;
    for (let li = l1; li <= Math.min(l2, l1 + 6); li++) {
      const sc = li === l1 ? c1 : 0;
      const ec = li === l2 ? c2 : null;
      const key = `${li}:${sc}:${ec ?? ""}`;
      if (!seen.has(key)) {
        seen.add(key);
        spans.push({ lineIdx: li, startCol: sc, endCol: ec });
      }
    }
  }
  return spans;
}

function parseErrorSpans(diagText, lineOffset = null) {
  return parseDiagnosticSpans(diagText, lineOffset, "error");
}

function parseWarningSpans(diagText, lineOffset = null) {
  return parseDiagnosticSpans(diagText, lineOffset, "warning");
}

const AGDA_KEYWORDS = new Set([
  "foreach",
  "forall",
  "some",
  "exists",
  "module",
  "where",
  "import",
  "qualified",
  "as",
  "hiding",
  "data",
  "newtype",
  "type",
  "class",
  "instance",
  "let",
  "in",
  "case",
  "of",
  "if",
  "then",
  "else",
  "do",
  "deriving",
  "infix",
  "infixl",
  "infixr",
  "pattern",
  "family",
]);

const AGDA_KNOWN_DATACONS = new Set([
  "Refl",
  "HRefl",
  "Zero",
  "Succ",
  "VNil",
  "VCons",
  "FZ",
  "FS",
  "Pair",
  "Pack",
  "Just",
  "Nothing",
  "Left",
  "Right",
  "True",
  "False",
  "MkIso",
  "MkEmbed",
  "Iff",
  "MkCPair",
  "Witness",
  "ZleN",
  "SleS",
  "EvenZ",
  "EvenS",
  "OddS",
  "Yes",
  "No",
  "Here",
  "There",
  "Nil",
  "Cons",
  "Lam",
  "App",
  "Var",
  "Suc",
  "Done",
  "OutOfGas",
  "MkGas",
  "CEmpty",
  "CExt",
  "TNat",
  "TArr",
  "Z",
  "S",
]);

const AGDA_KNOWN_TYCONS = new Set([
  "Type",
  "Constraint",
  "Matchability",
  "Nat",
  "Vec",
  "Fin",
  "List",
  "Maybe",
  "Either",
  "Bool",
  "Int",
  "Integer",
  "Char",
  "String",
  "Double",
  "Float",
  "IO",
  "Void",
  "Proxy",
  "Sigma",
  "SomeVec",
  "Exists",
  "Iso",
  "Embed",
  "Dec",
  "Not",
  "Even",
  "Odd",
  "All",
  "Any",
  "In",
  "Term",
  "Context",
  "EvenSigma",
  "SizedRow",
  "SizedVec",
]);

const VALID_SEMANTIC_KINDS = new Set([
  "datacon",
  "tycon",
  "tyvar",
  "fn",
  "local",
]);

function normalizeGhcLineTokens(line, rawTokens) {
  if (!rawTokens || rawTokens.length === 0) return [];
  const n = line.length;
  const out = [];
  for (const raw of rawTokens) {
    let s = Math.max(0, Math.min(raw.startCol, n));
    let e = Math.max(s, Math.min(raw.endCol, n));
    if (e <= s || !VALID_SEMANTIC_KINDS.has(raw.kind)) continue;
    // Strip surrounding parens/backticks when GHC spans `(op)` or `` `fn` ``.
    if (
      e - s >= 3 &&
      ((line[s] === "(" && line[e - 1] === ")") ||
        (line[s] === "`" && line[e - 1] === "`"))
    ) {
      s += 1;
      e -= 1;
    }
    if (e > s) {
      out.push({ startCol: s, endCol: e, kind: raw.kind });
    }
  }
  out.sort((a, b) => a.startCol - b.startCol || b.endCol - a.endCol);
  // Deduplicate overlapping starts, keeping the most specific span.
  const dedup = [];
  let lastEnd = -1;
  for (const tok of out) {
    if (tok.startCol >= lastEnd) {
      dedup.push(tok);
      lastEnd = tok.endCol;
    }
  }
  return dedup;
}

function highlightHaskellLine(
  line,
  lineIdx,
  { inBlockComment, isTypeLine, holeSpans, ghcLineTokens }
) {
  // Hole spans on this line take precedence for Agda-green goal boxes.
  const holesHere = (holeSpans || []).filter((h) => h.lineIdx === lineIdx);
  const findHoleAt = (col) =>
    holesHere.find((h) => col >= h.startCol && col < h.endCol);
  const ghcToks = normalizeGhcLineTokens(line, ghcLineTokens);
  const ghcTokByStart = new Map(ghcToks.map((t) => [t.startCol, t]));

  let out = "";
  let i = 0;
  let blockDepth = inBlockComment;
  let inTypeCtx = isTypeLine;
  const n = line.length;

  while (i < n) {
    const hole = findHoleAt(i);
    if (hole && i === hole.startCol) {
      out += `<span class="plfh-agda-hole">${escapeHtml(line.slice(hole.startCol, hole.endCol))}</span>`;
      i = hole.endCol;
      continue;
    }

    if (blockDepth > 0) {
      const openIdx = line.indexOf("{-", i);
      const closeIdx = line.indexOf("-}", i);
      if (closeIdx === -1) {
        out += `<span class="plfh-tok-comment">${escapeHtml(line.slice(i))}</span>`;
        return { html: out, inBlockComment: blockDepth };
      }
      if (openIdx !== -1 && openIdx < closeIdx) {
        out += `<span class="plfh-tok-comment">${escapeHtml(line.slice(i, openIdx + 2))}</span>`;
        blockDepth++;
        i = openIdx + 2;
      } else {
        out += `<span class="plfh-tok-comment">${escapeHtml(line.slice(i, closeIdx + 2))}</span>`;
        blockDepth--;
        i = closeIdx + 2;
      }
      continue;
    }

    // Pragmas {-# ... #-}
    if (line.startsWith("{-#", i)) {
      const end = line.indexOf("#-}", i + 3);
      const stop = end === -1 ? n : end + 3;
      out += `<span class="plfh-tok-pragma">${escapeHtml(line.slice(i, stop))}</span>`;
      i = stop;
      continue;
    }

    // Block comments {- ... -}
    if (line.startsWith("{-", i)) {
      blockDepth = 1;
      out += `<span class="plfh-tok-comment">${escapeHtml("{-")}</span>`;
      i += 2;
      continue;
    }

    // Line comments -- ...
    if (
      line.startsWith("--", i) &&
      (i + 2 === n || !/[!#$%&*+./<=>?@\\^|~:-]/.test(line[i + 2]))
    ) {
      out += `<span class="plfh-tok-comment">${escapeHtml(line.slice(i))}</span>`;
      break;
    }

    // String literals
    if (line[i] === '"') {
      let j = i + 1;
      while (j < n) {
        if (line[j] === "\\") j += 2;
        else if (line[j] === '"') {
          j++;
          break;
        } else j++;
      }
      out += `<span class="plfh-tok-str">${escapeHtml(line.slice(i, j))}</span>`;
      i = j;
      continue;
    }

    // Char literals ('a', '\n')
    if (line[i] === "'" && i + 2 < n) {
      const charM = line.slice(i).match(/^'(?:\\.|[^'\\])'/);
      if (charM) {
        out += `<span class="plfh-tok-str">${escapeHtml(charM[0])}</span>`;
        i += charM[0].length;
        continue;
      }
    }

    // Compiler-exact GHC RenamedSource semantic token span (takes precedence over heuristics).
    const ghcTok = ghcTokByStart.get(i);
    if (ghcTok && ghcTok.endCol <= n) {
      const text = line.slice(i, ghcTok.endCol);
      if (!AGDA_KEYWORDS.has(text)) {
        out += `<span class="plfh-tok-${ghcTok.kind}">${escapeHtml(text)}</span>`;
        i = ghcTok.endCol;
        continue;
      }
    }

    // Numbers
    if (/\d/.test(line[i]) && (i === 0 || !/[A-Za-z0-9_']/.test(line[i - 1]))) {
      const numM = line.slice(i).match(/^\d+(?:\.\d+)?/);
      if (numM) {
        out += `<span class="plfh-tok-lit">${escapeHtml(numM[0])}</span>`;
        i += numM[0].length;
        continue;
      }
    }

    // Identifiers / keywords / constructors
    if (/[A-Za-z_]/.test(line[i])) {
      let j = i + 1;
      while (j < n && /[A-Za-z0-9_']/.test(line[j])) j++;
      const word = line.slice(i, j);
      if (AGDA_KEYWORDS.has(word)) {
        out += `<span class="plfh-tok-kw">${escapeHtml(word)}</span>`;
        if (word === "type" || word === "data" || word === "newtype" || word === "class" || word === "instance") {
          inTypeCtx = true;
        }
      } else if (/^[A-Z]/.test(word)) {
        const isCon =
          AGDA_KNOWN_TYCONS.has(word)
            ? "plfh-tok-tycon"
            : AGDA_KNOWN_DATACONS.has(word)
              ? "plfh-tok-datacon"
              : inTypeCtx
                ? "plfh-tok-tycon"
                : "plfh-tok-datacon";
        out += `<span class="${isCon}">${escapeHtml(word)}</span>`;
      } else if (i === 0) {
        out += `<span class="plfh-tok-fn">${escapeHtml(word)}</span>`;
      } else {
        out += escapeHtml(word);
      }
      i = j;
      continue;
    }

    // Multi-char operators / symbols
    const opM = line.slice(i).match(/^(?::~~:|:~:|::|->|=>|<-|\+\+|==|\/=|<=|>=|&&|\|\||[:!#$%&*+./<=>?@\\^|~-]+)/);
    if (opM) {
      const op = opM[0];
      if (op === "::") inTypeCtx = true;
      else if (op === "=" && !line.slice(0, i).includes("type ")) inTypeCtx = false;
      out += `<span class="plfh-tok-op">${escapeHtml(op)}</span>`;
      i += op.length;
      continue;
    }

    out += escapeHtml(line[i]);
    i++;
  }

  return { html: out, inBlockComment: blockDepth };
}

function renderErrorLine(line, spansHere) {
  if (!spansHere || spansHere.length === 0) {
    return escapeHtml(line);
  }
  const sorted = [...spansHere].sort((a, b) => a.startCol - b.startCol);
  let out = "";
  let pos = 0;
  for (const sp of sorted) {
    const start = Math.max(pos, Math.min(sp.startCol, line.length));
    let end = sp.endCol !== null ? Math.min(sp.endCol, line.length) : start;
    if (end <= start) {
      const tok = line.slice(start).match(/^[A-Za-z0-9_']+|^\S+/);
      end = tok ? start + tok[0].length : Math.min(line.length, start + 1);
    }
    if (start > pos) out += escapeHtml(line.slice(pos, start));
    if (end > start) {
      out += `<span class="plfh-agda-err">${escapeHtml(line.slice(start, end))}</span>`;
    }
    pos = Math.max(pos, end);
  }
  if (pos < line.length) out += escapeHtml(line.slice(pos));
  return `<span class="plfh-agda-err-line">${out}</span>`;
}

// Render Agda-mode code backdrop: monochrome when unverified, full semantic colors
// when compiled by GHC, green goal boxes on typed holes, and red spans on errors.
function highlightDependentHaskell(
  code,
  {
    state = "unverified",
    holes = [],
    errors = [],
    warnings = [],
    lineOffset = null,
    semanticTokens = null,
  } = {}
) {
  if (state === "unverified" || state === "checking") {
    return escapeHtml(code) + "\n";
  }

  const lines = code.split("\n");
  if (state === "err") {
    const byLine = new Map();
    for (const sp of errors || []) {
      if (!byLine.has(sp.lineIdx)) byLine.set(sp.lineIdx, []);
      byLine.get(sp.lineIdx).push(sp);
    }
    return (
      lines
        .map((line, idx) => renderErrorLine(line, byLine.get(idx)))
        .join("\n") + "\n"
    );
  }

  const warnLines = new Set((warnings || []).map((sp) => sp.lineIdx));

  // Group GHC RenamedSource semantic tokens by 0-based line index when available.
  const ghcByLine = new Map();
  if (Array.isArray(semanticTokens)) {
    for (const [li, sc, ec, kind] of semanticTokens) {
      if (!ghcByLine.has(li)) ghcByLine.set(li, []);
      ghcByLine.get(li).push({ startCol: sc, endCol: ec, kind });
    }
  }

  // Verified ("ok"), warning ("warn"), or verified-with-holes ("holes"): compute exact hole spans.
  const holeSpans = [];
  for (const h of holes || []) {
    const lineIdx = findHoleLineIndex(lines, h, lineOffset);
    if (lineIdx === -1) continue;
    const lineText = lines[lineIdx];
    const targetCol = h.col ? Math.max(0, h.col - 1) : 0;
    const re = new RegExp(`(?<![A-Za-z0-9_'])${escapeRegex(h.name)}(?![A-Za-z0-9_'])`, "g");
    let best = null;
    let bestDist = Infinity;
    let mm;
    while ((mm = re.exec(lineText)) !== null) {
      const dist = Math.abs(mm.index - targetCol);
      if (dist < bestDist) {
        bestDist = dist;
        best = mm.index;
      }
    }
    if (best !== null) {
      holeSpans.push({
        lineIdx,
        startCol: best,
        endCol: best + h.name.length,
      });
    }
  }

  let inBlockComment = 0;
  let prevWasSigCont = false;
  const rendered = lines.map((line, idx) => {
    const trimmed = line.trim();
    const startsSig =
      /^[a-z_][A-Za-z0-9_']*\s*::/.test(line) ||
      /^\s*(?:type|data|newtype|class|instance)\b/.test(line) ||
      (prevWasSigCont && /^\s*(?:->|=>|::|\|)/.test(line));
    const res = highlightHaskellLine(line, idx, {
      inBlockComment,
      isTypeLine: startsSig,
      holeSpans,
      ghcLineTokens: ghcByLine.get(idx) || null,
    });
    inBlockComment = res.inBlockComment;
    prevWasSigCont =
      startsSig && trimmed.length > 0 && !trimmed.includes(" = ");
    return warnLines.has(idx)
      ? `<span class="plfh-agda-warn-line">${res.html}</span>`
      : res.html;
  });

  return rendered.join("\n") + "\n";
}

const AGDA_BADGE_LABELS = {
  unverified: "Unverified · Ctrl+Enter",
  checking: "Checking…",
  ok: "Verified ✓",
  warn: "Warning ⚠",
  holes: "Holes (Agda-mode)",
  err: "Type Error",
};

function createAgdaEditor({
  initialValue = "",
  rows = 8,
  placeholder = "",
  extraClass = "",
} = {}) {
  const root = document.createElement("div");
  root.className = "plfh-agda-editor";
  root.dataset.state = "unverified";

  const badge = document.createElement("span");
  badge.className = "plfh-agda-badge";
  badge.textContent = AGDA_BADGE_LABELS.unverified;

  const backdrop = document.createElement("pre");
  backdrop.className = "plfh-agda-backdrop";
  backdrop.setAttribute("aria-hidden", "true");
  const codeEl = document.createElement("code");
  backdrop.append(codeEl);

  const textarea = document.createElement("textarea");
  textarea.className = `plfh-wasm-editor plfh-agda-input${extraClass ? " " + extraClass : ""}`;
  textarea.spellcheck = false;
  textarea.rows = rows;
  if (placeholder) textarea.placeholder = placeholder;
  textarea.value = initialValue;

  root.append(backdrop, textarea, badge);

  let state = "unverified";
  let lastMeta = {};

  const render = () => {
    root.dataset.state = state;
    const hasGhcTokens =
      Array.isArray(lastMeta.semanticTokens) && lastMeta.semanticTokens.length > 0;
    root.dataset.semanticSource =
      state === "ok" || state === "warn" || state === "holes"
        ? hasGhcTokens
          ? "ghc"
          : "lexer"
        : "";
    badge.textContent = AGDA_BADGE_LABELS[state] || "";
    badge.title = hasGhcTokens
      ? "Semantic highlighting from GHC RenamedSource"
      : "";
    codeEl.innerHTML = highlightDependentHaskell(textarea.value, {
      state,
      ...lastMeta,
    });
    backdrop.scrollTop = textarea.scrollTop;
    backdrop.scrollLeft = textarea.scrollLeft;
  };

  textarea.addEventListener("input", () => {
    state = "unverified";
    lastMeta = {};
    render();
  });

  textarea.addEventListener("scroll", () => {
    backdrop.scrollTop = textarea.scrollTop;
    backdrop.scrollLeft = textarea.scrollLeft;
  });

  render();

  return {
    root,
    textarea,
    get value() {
      return textarea.value;
    },
    set value(v) {
      textarea.value = v;
      state = "unverified";
      lastMeta = {};
      render();
    },
    setUnverified() {
      state = "unverified";
      lastMeta = {};
      render();
    },
    setChecking() {
      state = "checking";
      lastMeta = {};
      render();
    },
    setVerified({
      holes = [],
      warnings = [],
      hasWarnings = false,
      lineOffset = null,
      semanticTokens = null,
    } = {}) {
      state =
        holes && holes.length > 0
          ? "holes"
          : hasWarnings || (warnings && warnings.length > 0)
            ? "warn"
            : "ok";
      lastMeta = { holes, warnings, lineOffset, semanticTokens };
      render();
    },
    setErrors({ errors = [], lineOffset = null } = {}) {
      state = "err";
      lastMeta = { errors, lineOffset };
      render();
    },
    focus() {
      textarea.focus();
    },
  };
}

function mountChapterBar(mountEl, client, chapterModule, ctx, uiState) {
  mountEl.innerHTML = "";
  mountEl.classList.add("plfh-chapter-bar--ready");

  const header = document.createElement("div");
  header.className = "plfh-chapter-bar-row";

  const label = document.createElement("span");
  label.className = "plfh-chapter-bar-title";
  label.innerHTML = `<strong>Interactive GHCi (Wasm):</strong> <code>${chapterModule}</code>`;

  const actions = document.createElement("div");
  actions.className = "plfh-chapter-bar-actions";

  const openBtn = document.createElement("button");
  openBtn.type = "button";
  openBtn.className = "plfh-wasm-btn plfh-wasm-check";
  openBtn.textContent = "Open Chapter GHCi";

  const checkAllBtn = document.createElement("button");
  checkAllBtn.type = "button";
  checkAllBtn.className = "plfh-wasm-btn plfh-wasm-edit";
  checkAllBtn.textContent = "Check Whole Chapter";

  const refineLabel = document.createElement("label");
  refineLabel.className = "plfh-refinement-toggle";
  refineLabel.title =
    "Enable Dependent Haskell refinement hole fits & subgoal splitting (on by default under -XDependentTypes)";
  const refineCheckbox = document.createElement("input");
  refineCheckbox.type = "checkbox";
  refineCheckbox.checked = uiState.refinementFits;
  refineCheckbox.addEventListener("change", () => {
    uiState.refinementFits = refineCheckbox.checked;
  });
  refineLabel.append(refineCheckbox, document.createTextNode(" Refinement fits"));

  const proofLabel = document.createElement("label");
  proofLabel.className = "plfh-refinement-toggle";
  proofLabel.title =
    "Enable Dependent.Plugin.ProofSearch (-fplugin=Dependent.Plugin.ProofSearch) for congruence/transitivity refinements & bounded proof search";
  const proofCheckbox = document.createElement("input");
  proofCheckbox.type = "checkbox";
  proofCheckbox.checked = uiState.proofSearch;
  proofCheckbox.addEventListener("change", () => {
    uiState.proofSearch = proofCheckbox.checked;
  });
  proofLabel.append(proofCheckbox, document.createTextNode(" ProofSearch plugin"));

  const statusSpan = document.createElement("span");
  statusSpan.className = "plfh-wasm-status";
  statusSpan.textContent = "Loads on demand";

  actions.append(openBtn, checkAllBtn, refineLabel, proofLabel);
  header.append(label, actions, statusSpan);

  const drawer = document.createElement("div");
  drawer.className = "plfh-chapter-drawer";
  drawer.hidden = true;

  const replRow = document.createElement("form");
  replRow.className = "plfh-wasm-repl";

  const promptLabel = document.createElement("span");
  promptLabel.className = "plfh-wasm-prompt";
  promptLabel.textContent = "ghci>";

  const replInput = document.createElement("input");
  replInput.type = "text";
  replInput.className = "plfh-wasm-repl-input";
  replInput.placeholder = `Try :browse ${chapterModule}, :t ..., :k! ..., or any expression`;
  replInput.setAttribute("aria-label", `Chapter GHCi prompt for ${chapterModule}`);

  const replBtn = document.createElement("button");
  replBtn.type = "submit";
  replBtn.className = "plfh-wasm-btn plfh-wasm-eval";
  replBtn.textContent = "Eval";

  replRow.append(promptLabel, replInput, replBtn);

  const scratchWrap = document.createElement("details");
  scratchWrap.className = "plfh-chapter-scratch";
  const scratchSummary = document.createElement("summary");
  scratchSummary.textContent = "Scratchpad (write & check exercises in this chapter)";
  const scratchEditor = createAgdaEditor({
    rows: 6,
    placeholder: `-- Declarations here automatically import ${chapterModule}\n-- Tip: write a typed hole like _qed to inspect goals & valid hole fits (Ctrl/Cmd+Enter)`,
  });
  const scratchBtn = document.createElement("button");
  scratchBtn.type = "button";
  scratchBtn.className = "plfh-wasm-btn plfh-wasm-check";
  scratchBtn.textContent = "Check Scratchpad";
  scratchWrap.append(scratchSummary, scratchEditor.root, scratchBtn);

  const holePanel = document.createElement("div");
  holePanel.className = "plfh-hole-panel";
  holePanel.hidden = true;

  const output = document.createElement("pre");
  output.className = "plfh-wasm-output";
  output.hidden = true;

  drawer.append(replRow, scratchWrap, holePanel, output);
  mountEl.append(header, drawer);

  client.onProgress((p) => {
    const msg = formatProgress(p);
    if (msg) statusSpan.textContent = msg;
  });

  openBtn.addEventListener("click", async () => {
    const opening = drawer.hidden;
    drawer.hidden = !opening;
    openBtn.textContent = opening ? "Hide Chapter GHCi" : "Open Chapter GHCi";
    if (!opening) return;
    replInput.focus();
    if (!client.booted) {
      openBtn.disabled = true;
      statusSpan.textContent = "Starting Dependent GHCi Wasm...";
      const res = await client.boot(chapterModule);
      openBtn.disabled = false;
      if (!res.ok) {
        output.hidden = false;
        output.dataset.state = "err";
        output.textContent = res.stderr || res.status;
        statusSpan.textContent = "Bundle unavailable";
      }
    }
  });

  checkAllBtn.addEventListener("click", async () => {
    drawer.hidden = false;
    openBtn.textContent = "Hide Chapter GHCi";
    checkAllBtn.disabled = true;
    statusSpan.textContent = client.booted
      ? `Checking ${chapterModule}...`
      : "Starting Dependent GHCi Wasm...";
    const res = await client.checkBlock({
      code: ctx.fullChapterSource,
      chapterModule,
    });
    checkAllBtn.disabled = false;
    output.hidden = false;
    output.dataset.state = res.ok ? "ok" : "err";
    statusSpan.textContent = res.ok
      ? `${chapterModule} checked (${res.elapsedMs} ms)`
      : `Check failed (${res.elapsedMs} ms)`;
    output.textContent =
      [res.stdout, res.stderr].filter(Boolean).join("\n") ||
      (res.ok
        ? `Ok, ${chapterModule} typechecked and loaded into GHCi (-XDependentTypes).`
        : res.status);
  });

  const runScratch = async () => {
    const rawCode = scratchEditor.value.trim();
    if (!rawCode) return;
    scratchBtn.disabled = true;
    holePanel.hidden = true;
    scratchEditor.setChecking();
    statusSpan.textContent = client.booted ? "Checking scratchpad..." : "Starting GHCi Wasm...";
    const res = await client.checkBlock({
      code: scratchEditor.value,
      chapterModule,
      chapterPragmas: ctx.chapterPragmas,
      chapterImports: ctx.chapterImports,
      chapterExports: ctx.chapterExports,
      extraGhcArgs: refinementExtraGhcArgs(uiState),
    });
    scratchBtn.disabled = false;
    output.hidden = false;
    const combined = [res.stdout, res.stderr].filter(Boolean).join("\n");
    const hasHoles = !res.ok && combined.includes("Found hole:");
    const hasWarnings = res.ok && hasGhcWarnings(combined);
    const lineOffset = res.lineOffset ?? null;
    output.dataset.state = res.ok
      ? hasWarnings
        ? "warn"
        : "ok"
      : hasHoles
        ? "warn"
        : "err";
    statusSpan.textContent = res.ok
      ? hasWarnings
        ? `Warning ⚠ (${res.elapsedMs} ms)`
        : `Scratchpad checked (${res.elapsedMs} ms)`
      : hasHoles
        ? `Typed hole(s) found (${res.elapsedMs} ms)`
        : `Type error (${res.elapsedMs} ms)`;
    output.textContent =
      combined ||
      (res.ok
        ? "Ok, scratchpad typechecked and loaded into GHCi (-XDependentTypes)."
        : res.status);
    if (res.ok) {
      scratchEditor.setVerified({
        holes: [],
        warnings: hasWarnings ? parseWarningSpans(combined, lineOffset) : [],
        hasWarnings,
        lineOffset,
        semanticTokens: res.semanticTokens ?? null,
      });
    } else if (hasHoles) {
      const parsedHoles = parseTypedHoles(combined);
      scratchEditor.setVerified({ holes: parsedHoles, lineOffset });
      renderHolePanel(holePanel, combined, {
        code: scratchEditor.value,
        lineOffset,
        onFill: (hole, fitExpr) => {
          scratchWrap.open = true;
          scratchEditor.value = applyHoleFit(scratchEditor.value, hole, fitExpr, lineOffset);
          scratchEditor.focus();
          runScratch();
        },
        onSplit: (hole, split) => {
          scratchWrap.open = true;
          scratchEditor.value = applyCaseSplit(scratchEditor.value, hole, split, lineOffset);
          scratchEditor.focus();
          runScratch();
        },
      });
    } else {
      scratchEditor.setErrors({
        errors: parseErrorSpans(combined, lineOffset),
        lineOffset,
      });
    }
  };

  scratchBtn.addEventListener("click", runScratch);
  wireEditorKeys(scratchEditor.textarea, runScratch);

  replRow.addEventListener("submit", async (ev) => {
    ev.preventDefault();
    const line = replInput.value.trim();
    if (!line) return;
    replBtn.disabled = true;
    statusSpan.textContent = "Evaluating...";
    const res = await client.repl(line, chapterModule);
    replBtn.disabled = false;
    output.hidden = false;
    output.dataset.state = res.ok ? "ok" : "err";
    statusSpan.textContent = res.ok
      ? `Done (${res.elapsedMs} ms)`
      : res.status === "ERR:timeout"
        ? `Diverged / timed out (${res.elapsedMs} ms)`
        : `Error (${res.elapsedMs} ms)`;
    const text = [res.stdout, res.stderr].filter(Boolean).join("\n");
    output.textContent = `ghci> ${line}\n${text}`;
  });
}

const PLAYGROUND_PRESETS = [
  {
    id: "induction",
    label: "Peano Induction",
    replHint: "natToInt (plus 2 3)",
    code: `{-# LANGUAGE DependentTypes #-}
module Playground where

import Data.Nat.Dependent (Nat (..), natToInt, plus (..), type (+))
import Data.Type.Equality.Dependent ((:~:) (Refl), cong, trans)

twoPlusThree :: (2 + 3 :: Nat) :~: 5
twoPlusThree = Refl

plusIdentityR :: foreach (m :: Nat) -> plus m Zero :~: m
plusIdentityR Zero     = Refl
plusIdentityR (Succ m) = cong Succ (plusIdentityR m)

plusSuc :: foreach (m n :: Nat) -> plus m (Succ n) :~: Succ (plus m n)
plusSuc Zero     _ = Refl
plusSuc (Succ m) n = cong Succ (plusSuc m n)

plusComm :: foreach (m n :: Nat) -> plus m n :~: plus n m
plusComm m Zero     = plusIdentityR m
plusComm m (Succ k) = plusSuc m k \`trans\` cong Succ (plusComm m k)
`,
  },
  {
    id: "routes",
    label: "Routes & Monad Stack",
    replHint: "demo",
    code: `{-# LANGUAGE DependentTypes, ListTuplePuns #-}
module Playground where

import Control.Monad.Trans.Class (lift)
import Control.Monad.Trans.State.Strict (StateT, modify', runStateT)
import Control.Monad.Trans.Writer.Strict (WriterT, runWriterT, tell)
import Data.Functor.Identity (Identity (runIdentity))
import Data.Kind (Type)
import Text.Read (readMaybe)

data RunMode = PureMode | LoggedMode | MeteredMode

-- Select the monad transformer stack and unwrapped result type with ordinary functions (no TypeFamilies):
stackM :: RunMode -> Type -> Type
stackM PureMode    = type Identity
stackM LoggedMode  = type (WriterT [String] Identity)
stackM MeteredMode = type (StateT Int (WriterT [String] Identity))

stackOut :: RunMode -> Type -> Type
stackOut PureMode    a = type a
stackOut LoggedMode  a = type (a, [String])
stackOut MeteredMode a = type ((a, Int), [String])

withStackMonad :: foreach (m :: RunMode) -> (Monad (stackM m) => a) -> a
withStackMonad PureMode    k = k
withStackMonad LoggedMode  k = k
withStackMonad MeteredMode k = k

runMode :: foreach (m :: RunMode) -> stackM m a -> stackOut m a
runMode PureMode    act = runIdentity act
runMode LoggedMode  act = runIdentity (runWriterT act)
runMode MeteredMode act = runIdentity (runWriterT (runStateT act 0))

recordHit :: foreach (m :: RunMode) -> String -> stackM m ()
recordHit PureMode    _   = pure ()
recordHit LoggedMode  msg = tell [msg]
recordHit MeteredMode msg = modify' (+ 1) >> lift (tell [msg])

data WireTy = TInt | TString | TBool

interp :: WireTy -> Type
interp TInt    = type Int
interp TString = type String
interp TBool   = type Bool

data Seg  = Users | Posts | Health
data Part = Lit Seg | Cap WireTy

infixr 5 :>
data Route = Part :> Route | Get WireTy

data Endpoint = UserPost | HealthCheck

apiRoute :: Endpoint -> Route
apiRoute UserPost    = Lit Users :> Cap TInt :> Lit Posts :> Cap TString :> Get TBool
apiRoute HealthCheck = Lit Health :> Get TString

-- Higher-order ordinary function + inline type lambdas derive both handler and link types:
routeType :: (WireTy -> Type) -> Route -> Type
routeType ret (Lit _  :> rest) = routeType ret rest
routeType ret (Cap ty :> rest) = (interp ty -> routeType ret rest)
routeType ret (Get res)        = ret res

type HandlerType m r = routeType (\\res -> stackM m (Either String (interp res))) r
type LinkType      r = routeType (\\_ -> String) r

segPath :: Seg -> String
segPath Users  = "users"
segPath Posts  = "posts"
segPath Health = "health"

wireName :: WireTy -> String
wireName TInt    = "Int"
wireName TString = "String"
wireName TBool   = "Bool"

parseWire :: foreach (t :: WireTy) -> String -> Either String (interp t)
parseWire TInt    raw = maybe (Left ("400: bad Int " ++ raw)) Right (readMaybe raw)
parseWire TString raw = Right raw
parseWire TBool   raw = maybe (Left ("400: bad Bool " ++ raw)) Right (readMaybe raw)

renderWire :: foreach (t :: WireTy) -> interp t -> String
renderWire TInt    n = show n
renderWire TString s = s
renderWire TBool   b = show b

describeRoute :: Route -> String
describeRoute (Lit s  :> rest) = "/" ++ segPath s ++ describeRoute rest
describeRoute (Cap ty :> rest) = "/<" ++ wireName ty ++ ">" ++ describeRoute rest
describeRoute (Get res)        = " -> " ++ wireName res

buildLink :: foreach (r :: Route) -> LinkType r
buildLink r = go r ""
  where
    go :: foreach (r' :: Route) -> String -> LinkType r'
    go (Lit s  :> rest) acc = go rest (acc ++ "/" ++ segPath s)
    go (Cap ty :> rest) acc = \\val -> go rest (acc ++ "/" ++ renderWire ty val)
    go (Get _)          acc = acc

dispatch :: foreach (m :: RunMode) -> foreach (r :: Route)
         -> HandlerType m r -> [String] -> stackOut m (Either String String)
dispatch m r handler path = withStackMonad m (runMode m (go r handler path))
  where
    go :: Monad (stackM m)
       => foreach (r' :: Route) -> HandlerType m r' -> [String] -> stackM m (Either String String)
    go (Lit s :> rest) h ps = case ps of
      (p : ps') | p == segPath s -> go rest h ps'
                | otherwise      -> pure (Left ("404: expected /" ++ segPath s))
      []                         -> pure (Left ("404: missing /" ++ segPath s))
    go (Cap ty :> rest) h ps = case ps of
      (p : ps') -> case parseWire ty p of
                     Left err  -> pure (Left err)
                     Right val -> go rest (h val) ps'
      []        -> pure (Left "404: missing segment")
    go (Get res) h ps = case ps of
      [] -> do
        out <- h
        pure (case out of { Left err -> Left err; Right val -> Right (renderWire res val) })
      _  -> pure (Left "404: trailing path")

handleUserPost :: foreach (m :: RunMode) -> Int -> String -> stackM m (Either String Bool)
handleUserPost m uid slug = withStackMonad m (do
  recordHit m ("GET /users/" ++ show uid ++ "/posts/" ++ slug)
  pure (Right (uid > 0 && not (null slug))))

demo :: (String, String, ((Either String String, Int), [String]))
demo =
  ( describeRoute (apiRoute UserPost)
  , buildLink (apiRoute UserPost) 42 "dependent-haskell"
  , dispatch MeteredMode (apiRoute UserPost) (handleUserPost MeteredMode) ["users", "42", "posts", "dependent-haskell"]
  )
`,
  },
  {
    id: "holes",
    label: "Agda-mode & ProofSearch",
    replHint: ":t plusAssoc",
    code: `{-# LANGUAGE DependentTypes #-}
module Playground where

import Data.Nat.Dependent (Nat (..), plus (..))
import Data.Type.Equality.Dependent ((:~:) (Refl), cong)

-- Interactive Agda-mode proof in 3 clicks (powered by Dependent.Plugin.ProofSearch):
-- 1. Click "Check & Load in GHCi" -> GHC suggests splitting on \`m\`.
-- 2. Click "Split on m (Zero | Succ)" -> GHC generates both cases.
-- 3. Click \`Refl\`, then \`cong Succ (plusAssoc m n p)\` (or refine via \`cong Succ _\`)!
plusAssoc :: foreach (m n p :: Nat)
          -> plus (plus m n) p :~: plus m (plus n p)
plusAssoc m n p = _
`,
  },
  {
    id: "dep-compose",
    label: "Dependent (.) & dependent-base",
    replHint: "composeDemo",
    code: `{-# LANGUAGE DependentTypes, ListTuplePuns #-}
{-# OPTIONS_GHC -fno-enable-rewrite-rules #-}
module Playground where

import Prelude hiding ((.))
import Data.Function.Dependent ((.))
import Data.Nat.Dependent (Nat (..), natToInt, plus (..))
import Data.Nat.Dependent.Properties (plusZero)
import Data.Type.Equality.Dependent ((:~:) (Refl), cong)
import Data.Vec.Dependent (Vec (..), toListVec)

zeros :: foreach (n :: Nat) -> Vec Nat n
zeros Zero     = VNil
zeros (Succ n) = VCons Zero (zeros n)

-- First-class dependent composition (.):
zerosPlus1 :: foreach (n :: Nat) -> Vec Nat (plus 1 n)
zerosPlus1 = (.) zeros (plus 1)

plusIdSucc :: foreach (n :: Nat) -> plus (Succ n) Zero :~: Succ n
plusIdSucc = plusZero . Succ

congSuccPlus :: foreach (m :: Nat)
             -> forall (x y :: Nat). x :~: y -> Succ (plus m x) :~: Succ (plus m y)
congSuccPlus m eq = cong (Succ . plus m) eq

composeDemo :: [Int]
composeDemo = map natToInt (toListVec (zerosPlus1 2))
`,
  },
  {
    id: "lists",
    label: "Prelude List Laws",
    replHint: ":t lengthMap",
    code: `{-# LANGUAGE DependentTypes, NoListTuplePuns #-}
{-# OPTIONS_GHC -fno-enable-rewrite-rules #-}
module Playground where

import Data.List.Dependent (size (..))
import Data.Nat.Dependent (Nat (..), plus (..))
import Data.Type.Equality.Dependent ((:~:) (Refl), cong)
import GHC.Types (List)

lengthAppend :: forall a. foreach (xs ys :: List a)
             -> size (xs ++ ys) :~: plus (size xs) (size ys)
lengthAppend []       _  = Refl
lengthAppend (_ : xs) ys = cong Succ (lengthAppend xs ys)

lengthMap :: forall a b. foreach (f :: a -> b) -> foreach (xs :: List a)
          -> size (map f xs) :~: size xs
lengthMap _ []       = Refl
lengthMap f (_ : xs) = cong Succ (lengthMap f xs)
`,
  },
  {
    id: "sigma",
    label: "Dependent Pair (Sigma)",
    replHint: "extractHalf",
    code: `{-# LANGUAGE DependentTypes, UndecidableInstances #-}
module Playground where

import Data.Nat.Dependent (Nat (..), natToInt, plus (..))
import Data.Sigma.Dependent (Sigma (Pair))
import Data.Type.Equality ((:~:) (Refl))

type EvenSigma (n :: Nat) = some (k :: Nat) | plus k k :~: n

halfOfFour :: EvenSigma 4
halfOfFour = Pair 2 Refl

extractHalf :: Int
extractHalf = case halfOfFour of
  Pair k Refl -> natToInt k
`,
  },
  {
    id: "vec",
    label: "Length-Indexed Vectors",
    replHint: "(secondWord, thirdWord)",
    code: `{-# LANGUAGE DependentTypes, OverloadedLabels #-}
module Playground where

import Data.Fin.Dependent (Fin (..), fin)
import Data.Nat.Dependent (Nat (..))
import Data.Vec.Dependent (Vec (..), appendVec, headVec, lookupVec, mapVec)

xs :: Vec String 2
xs = VCons "dependent" (VCons "haskell" VNil)

ys :: Vec String 1
ys = VCons "works" VNil

combined :: Vec String 3
combined = appendVec xs ys

-- Bounds-checked Fin numerals (\`fin 1\`, \`#2\`) alongside \`FS FZ\`:
secondWord :: String
secondWord = lookupVec (fin 1) combined

thirdWord :: String
thirdWord = lookupVec #2 combined

lengths :: Vec Int 3
lengths = mapVec length combined

firstWord :: String
firstWord = headVec combined
`,
  },
  {
    id: "monad-endofunctors",
    label: "Monad = Monoid in Endofunctors (from first principles)",
    replHint: "demoMonoids",
    code: `{-# LANGUAGE AllowAmbiguousTypes, DependentTypes, GADTs, ListTuplePuns,
             PolyKinds, RankNTypes, StandaloneKindSignatures,
             TypeApplications #-}
module Playground where

import Data.Kind (Type)
import Data.Nat.Dependent (Nat (..), natToInt, plus (..))
import Data.Nat.Dependent.Properties (plusAssoc, plusZero)
import Data.Type.Equality.Dependent ((:~:) (Refl), cong)

-- --------------------------------------------------------------------------
-- 1. MonoidObject in ANY monoidal category (zero TypeFamilies, zero DataKinds)
-- --------------------------------------------------------------------------

type MonoidObj ::
  forall {obj :: Type}.
  forall (hom :: obj -> obj -> Type) (unit :: obj) (tens :: obj -> obj -> obj) ->
  (forall a. hom a a) ->
  (forall b c a. hom b c -> hom a b -> hom a c) ->
  (forall a c b d. hom a c -> hom b d -> hom (tens a b) (tens c d)) ->
  (forall a. hom (tens unit a) a) ->
  (forall a. hom (tens a unit) a) ->
  (forall a b c. hom (tens (tens a b) c) (tens a (tens b c))) ->
  (forall (a :: obj) (b :: obj) -> hom a b -> hom a b -> Type) ->
  forall (m :: obj) -> hom unit m -> hom (tens m m) m -> Type
data MonoidObj hom unit tens idM compM tensM lUnitM rUnitM assocM eqMor m eta mu = MkMonoidObj
  { monoidLUnit :: eqMor (tens unit m) m (compM mu (tensM eta idM)) lUnitM
  , monoidRUnit :: eqMor (tens m unit) m (compM mu (tensM idM eta)) rUnitM
  , monoidAssoc :: eqMor (tens (tens m m) m) m
                     (compM mu (tensM mu idM))
                     (compM mu (compM (tensM idM mu) assocM))
  }

-- --------------------------------------------------------------------------
-- 2. The monoidal category of endofunctors [C, C] over ANY base category C
-- --------------------------------------------------------------------------

data Endo = IdE | BaseE | CompE Endo Endo

data EndoMor (f :: Endo) (g :: Endo) where
  EtaN   :: EndoMor IdE BaseE
  MuN    :: EndoMor (CompE BaseE BaseE) BaseE
  IdN    :: EndoMor f f
  CompN  :: EndoMor g h -> EndoMor f g -> EndoMor f h
  TensN  :: EndoMor f h -> EndoMor g k -> EndoMor (CompE f g) (CompE h k)
  LUnitN :: EndoMor (CompE IdE f) f
  RUnitN :: EndoMor (CompE f IdE) f
  AssocN :: EndoMor (CompE (CompE f g) h) (CompE f (CompE g h))

-- Relational action of endofunctors on objects, morphisms, and components:
type EvalObj :: forall {obj :: Type}. (obj -> obj) -> Endo -> obj -> obj -> Type
data EvalObj fObj e a b where
  ObjId   :: EvalObj fObj IdE a a
  ObjBase :: EvalObj fObj BaseE a (fObj a)
  ObjComp :: EvalObj fObj h a b -> EvalObj fObj g b c -> EvalObj fObj (CompE g h) a c

type EvalMap ::
  forall {obj :: Type}. forall (base :: obj -> obj -> Type) (fObj :: obj -> obj) ->
  (forall a b. base a b -> base (fObj a) (fObj b)) ->
  Endo -> forall {a} {b} {fa} {fb}. base a b -> base fa fb -> Type
data EvalMap base fObj fMap e m r where
  MapId   :: forall {obj} {base :: obj -> obj -> Type} {fObj}
                    {fMap :: forall x y. base x y -> base (fObj x) (fObj y)} {a} {b} {m :: base a b}.
             EvalMap base fObj fMap IdE m m
  MapBase :: forall {obj} {base :: obj -> obj -> Type} {fObj}
                    {fMap :: forall x y. base x y -> base (fObj x) (fObj y)} {a} {b} {m :: base a b}.
             EvalMap base fObj fMap BaseE m (fMap m)
  MapComp :: forall {obj} {base :: obj -> obj -> Type} {fObj}
                    {fMap :: forall x y. base x y -> base (fObj x) (fObj y)}
                    {g} {h} {a} {b} {a1} {b1} {a2} {b2} {m :: base a b} {r1 :: base a1 b1} {r2 :: base a2 b2}.
             EvalMap base fObj fMap h m r1 -> EvalMap base fObj fMap g r1 r2 ->
             EvalMap base fObj fMap (CompE g h) m r2

-- Horizontal composition: (beta (x) alpha)_a = beta_{K a} . F(alpha_a)
type EvalEndo ::
  forall {obj :: Type}. forall (base :: obj -> obj -> Type) (fObj :: obj -> obj) ->
  (forall a. base a a) -> (forall b c a. base b c -> base a b -> base a c) ->
  (forall a b. base a b -> base (fObj a) (fObj b)) ->
  (forall a. base a (fObj a)) -> (forall a. base (fObj (fObj a)) (fObj a)) ->
  forall {f} {g}. EndoMor f g -> obj -> forall {fa} {ga}. base fa ga -> Type
data EvalEndo base fObj idB compB fMap etaB muB phi a r where
  EvalEtaN   :: forall {obj} {base :: obj -> obj -> Type} {fObj}
                       {idB :: forall x. base x x} {compB :: forall y z x. base y z -> base x y -> base x z}
                       {fMap :: forall x y. base x y -> base (fObj x) (fObj y)}
                       {etaB :: forall x. base x (fObj x)} {muB :: forall x. base (fObj (fObj x)) (fObj x)} {a}.
                EvalEndo base fObj idB compB fMap etaB muB EtaN a (etaB @a)
  EvalMuN    :: forall {obj} {base :: obj -> obj -> Type} {fObj}
                       {idB :: forall x. base x x} {compB :: forall y z x. base y z -> base x y -> base x z}
                       {fMap :: forall x y. base x y -> base (fObj x) (fObj y)}
                       {etaB :: forall x. base x (fObj x)} {muB :: forall x. base (fObj (fObj x)) (fObj x)} {a}.
                EvalEndo base fObj idB compB fMap etaB muB MuN a (muB @a)
  EvalIdN    :: forall {obj} {base :: obj -> obj -> Type} {fObj}
                       {idB :: forall x. base x x} {compB :: forall y z x. base y z -> base x y -> base x z}
                       {fMap :: forall x y. base x y -> base (fObj x) (fObj y)}
                       {etaB :: forall x. base x (fObj x)} {muB :: forall x. base (fObj (fObj x)) (fObj x)}
                       {f} {a} {fa}.
                EvalObj fObj f a fa ->
                EvalEndo base fObj idB compB fMap etaB muB (IdN @f) a (idB @fa)
  EvalCompN  :: forall {obj} {base :: obj -> obj -> Type} {fObj}
                       {idB :: forall x. base x x} {compB :: forall y z x. base y z -> base x y -> base x z}
                       {fMap :: forall x y. base x y -> base (fObj x) (fObj y)}
                       {etaB :: forall x. base x (fObj x)} {muB :: forall x. base (fObj (fObj x)) (fObj x)}
                       {f} {g} {h} {a} {fa} {ga} {ha} {p :: EndoMor f g} {q :: EndoMor g h}
                       {m1 :: base fa ga} {m2 :: base ga ha}.
                EvalEndo base fObj idB compB fMap etaB muB p a m1 ->
                EvalEndo base fObj idB compB fMap etaB muB q a m2 ->
                EvalEndo base fObj idB compB fMap etaB muB (CompN q p) a (compB m2 m1)
  EvalTensN  :: forall {obj} {base :: obj -> obj -> Type} {fObj}
                       {idB :: forall x. base x x} {compB :: forall y z x. base y z -> base x y -> base x z}
                       {fMap :: forall x y. base x y -> base (fObj x) (fObj y)}
                       {etaB :: forall x. base x (fObj x)} {muB :: forall x. base (fObj (fObj x)) (fObj x)}
                       {f} {h} {g} {k} {a} {ga} {ka} {fga} {fka} {hka}
                       {beta :: EndoMor f h} {alpha :: EndoMor g k}
                       {m1 :: base ga ka} {fm1 :: base fga fka} {m2 :: base fka hka}.
                EvalEndo base fObj idB compB fMap etaB muB alpha a m1 ->
                EvalMap  base fObj fMap f m1 fm1 ->
                EvalEndo base fObj idB compB fMap etaB muB beta ka m2 ->
                EvalEndo base fObj idB compB fMap etaB muB (TensN beta alpha) a (compB m2 fm1)
  EvalLUnitN :: forall {obj} {base :: obj -> obj -> Type} {fObj}
                       {idB :: forall x. base x x} {compB :: forall y z x. base y z -> base x y -> base x z}
                       {fMap :: forall x y. base x y -> base (fObj x) (fObj y)}
                       {etaB :: forall x. base x (fObj x)} {muB :: forall x. base (fObj (fObj x)) (fObj x)}
                       {f} {a} {fa}.
                EvalObj fObj f a fa ->
                EvalEndo base fObj idB compB fMap etaB muB (LUnitN @f) a (idB @fa)
  EvalRUnitN :: forall {obj} {base :: obj -> obj -> Type} {fObj}
                       {idB :: forall x. base x x} {compB :: forall y z x. base y z -> base x y -> base x z}
                       {fMap :: forall x y. base x y -> base (fObj x) (fObj y)}
                       {etaB :: forall x. base x (fObj x)} {muB :: forall x. base (fObj (fObj x)) (fObj x)}
                       {f} {a} {fa}.
                EvalObj fObj f a fa ->
                EvalEndo base fObj idB compB fMap etaB muB (RUnitN @f) a (idB @fa)
  EvalAssocN :: forall {obj} {base :: obj -> obj -> Type} {fObj}
                       {idB :: forall x. base x x} {compB :: forall y z x. base y z -> base x y -> base x z}
                       {fMap :: forall x y. base x y -> base (fObj x) (fObj y)}
                       {etaB :: forall x. base x (fObj x)} {muB :: forall x. base (fObj (fObj x)) (fObj x)}
                       {f} {g} {h} {a} {ha} {gha} {fgha}.
                EvalObj fObj h a ha -> EvalObj fObj g ha gha -> EvalObj fObj f gha fgha ->
                EvalEndo base fObj idB compB fMap etaB muB (AssocN @f @g @h) a (idB @fgha)

type EndoEq ::
  forall {obj :: Type}. forall (base :: obj -> obj -> Type) (fObj :: obj -> obj) ->
  (forall a. base a a) -> (forall b c a. base b c -> base a b -> base a c) ->
  (forall a b. base a b -> base (fObj a) (fObj b)) ->
  (forall a. base a (fObj a)) -> (forall a. base (fObj (fObj a)) (fObj a)) ->
  (forall (a :: obj) (b :: obj) -> base a b -> base a b -> Type) ->
  forall (f :: Endo) (g :: Endo) -> EndoMor f g -> EndoMor f g -> Type
newtype EndoEq base fObj idB compB fMap etaB muB eqB f g alpha beta = MkEndoEq
  (forall a {fa} {ga} (m1 :: base fa ga) (m2 :: base fa ga).
     EvalObj fObj f a fa -> EvalObj fObj g a ga ->
     EvalEndo base fObj idB compB fMap etaB muB alpha a m1 ->
     EvalEndo base fObj idB compB fMap etaB muB beta  a m2 ->
     eqB fa ga m1 m2)

-- --------------------------------------------------------------------------
-- 3. Theorem: in ANY category C, a Monad IS a MonoidObj in [C, C]
-- --------------------------------------------------------------------------

type CatLaws :: forall {obj :: Type}. forall (base :: obj -> obj -> Type) ->
  (forall a. base a a) -> (forall b c a. base b c -> base a b -> base a c) ->
  (forall (a :: obj) (b :: obj) -> base a b -> base a b -> Type) -> Type
data CatLaws base idB compB eqB = MkCatLaws
  { symE   :: forall {a} {b} {f :: base a b} {g :: base a b}. eqB a b f g -> eqB a b g f
  , transE :: forall {a} {b} {f :: base a b} {g :: base a b} {h :: base a b}.
              eqB a b f g -> eqB a b g h -> eqB a b f h
  , congL  :: forall {a} {b} {c} (g :: base b c) {f1 :: base a b} {f2 :: base a b}.
              eqB a b f1 f2 -> eqB a c (compB g f1) (compB g f2)
  , idL    :: forall {a} {b} (f :: base a b). eqB a b (compB idB f) f
  , idR    :: forall {a} {b} (f :: base a b). eqB a b (compB f idB) f
  }

type FunctorLaws :: forall {obj :: Type}. forall (base :: obj -> obj -> Type) (fObj :: obj -> obj) ->
  (forall a. base a a) -> (forall a b. base a b -> base (fObj a) (fObj b)) ->
  (forall (a :: obj) (b :: obj) -> base a b -> base a b -> Type) -> Type
data FunctorLaws base fObj idB fMap eqB = MkFunctorLaws
  { fId   :: forall a. eqB (fObj a) (fObj a) (fMap (idB @a)) (idB @(fObj a))
  , fCong :: forall {a} {b} {m1 :: base a b} {m2 :: base a b}.
             eqB a b m1 m2 -> eqB (fObj a) (fObj b) (fMap m1) (fMap m2)
  }

type CatMonad :: forall {obj :: Type}. forall (base :: obj -> obj -> Type) (fObj :: obj -> obj) ->
  (forall a. base a a) -> (forall b c a. base b c -> base a b -> base a c) ->
  (forall a b. base a b -> base (fObj a) (fObj b)) ->
  (forall a. base a (fObj a)) -> (forall a. base (fObj (fObj a)) (fObj a)) ->
  (forall (a :: obj) (b :: obj) -> base a b -> base a b -> Type) -> Type
data CatMonad base fObj idB compB fMap etaB muB eqB = MkCatMonad
  { monadLUnit :: forall a. eqB (fObj a) (fObj a) (compB muB etaB) idB
  , monadRUnit :: forall a. eqB (fObj a) (fObj a) (compB muB (fMap etaB)) idB
  , monadAssoc :: forall a. eqB (fObj (fObj (fObj a))) (fObj a) (compB muB muB) (compB muB (fMap muB))
  }

-- Direction 1: every CatMonad on ANY category base IS a MonoidObj in [base, base]!
monadToMonoid ::
  forall {obj} {base :: obj -> obj -> Type} {fObj :: obj -> obj}
         {idB :: forall a. base a a} {compB :: forall b c a. base b c -> base a b -> base a c}
         {fMap :: forall a b. base a b -> base (fObj a) (fObj b)}
         {etaB :: forall a. base a (fObj a)} {muB :: forall a. base (fObj (fObj a)) (fObj a)}
         {eqB :: forall (a :: obj) (b :: obj) -> base a b -> base a b -> Type}.
  CatLaws base idB compB eqB ->
  FunctorLaws base fObj idB fMap eqB ->
  CatMonad base fObj idB compB fMap etaB muB eqB ->
  MonoidObj EndoMor IdE CompE IdN CompN TensN LUnitN RUnitN AssocN
            (EndoEq base fObj idB compB fMap etaB muB eqB) BaseE EtaN MuN
monadToMonoid cat fun mnd = MkMonoidObj
  { monoidLUnit = MkEndoEq (\\ @a (ObjComp ObjBase ObjId) ObjBase
      (EvalCompN (EvalTensN (EvalIdN ObjBase) MapId EvalEtaN) EvalMuN) (EvalLUnitN ObjBase) ->
      transE cat (congL cat @(muB @a) (idR cat @(etaB @(fObj a)))) (monadLUnit mnd @a))
  , monoidRUnit = MkEndoEq (\\ @a (ObjComp ObjId ObjBase) ObjBase
      (EvalCompN (EvalTensN EvalEtaN MapBase (EvalIdN ObjBase)) EvalMuN) (EvalRUnitN ObjBase) ->
      transE cat (congL cat @(muB @a) (idL cat @(fMap (etaB @a)))) (monadRUnit mnd @a))
  , monoidAssoc = MkEndoEq (\\ @a (ObjComp ObjBase (ObjComp ObjBase ObjBase)) ObjBase
      (EvalCompN (EvalTensN (EvalIdN ObjBase) (MapComp MapBase MapBase) EvalMuN) EvalMuN)
      (EvalCompN (EvalCompN (EvalAssocN ObjBase ObjBase ObjBase)
                            (EvalTensN EvalMuN MapBase (EvalIdN ObjBase))) EvalMuN) ->
      let ffId = transE cat (fCong fun (fId fun @(fObj a))) (fId fun @(fObj (fObj a)))
          lhs  = congL cat @(muB @a) (transE cat (congL cat @(muB @(fObj a)) ffId) (idR cat @(muB @(fObj a))))
          rhs  = congL cat @(muB @a)
                   (transE cat (idR cat @(compB (idB @(fObj (fObj a))) (fMap (muB @a))))
                               (idL cat @(fMap (muB @a))))
      in transE cat lhs (transE cat (monadAssoc mnd @a) (symE cat rhs)))
  }

-- Direction 2: every MonoidObj in [base, base] recovers all three CatMonad laws!
monoidToMonad ::
  forall {obj} {base :: obj -> obj -> Type} {fObj :: obj -> obj}
         {idB :: forall a. base a a} {compB :: forall b c a. base b c -> base a b -> base a c}
         {fMap :: forall a b. base a b -> base (fObj a) (fObj b)}
         {etaB :: forall a. base a (fObj a)} {muB :: forall a. base (fObj (fObj a)) (fObj a)}
         {eqB :: forall (a :: obj) (b :: obj) -> base a b -> base a b -> Type}.
  CatLaws base idB compB eqB ->
  FunctorLaws base fObj idB fMap eqB ->
  MonoidObj EndoMor IdE CompE IdN CompN TensN LUnitN RUnitN AssocN
            (EndoEq base fObj idB compB fMap etaB muB eqB) BaseE EtaN MuN ->
  CatMonad base fObj idB compB fMap etaB muB eqB
monoidToMonad cat fun (MkMonoidObj (MkEndoEq lLaw) (MkEndoEq rLaw) (MkEndoEq aLaw)) = MkCatMonad
  { monadLUnit = \\ @a ->
      transE cat (symE cat (congL cat @(muB @a) (idR cat @(etaB @(fObj a)))))
                 (lLaw @a (ObjComp ObjBase ObjId) ObjBase
                    (EvalCompN (EvalTensN (EvalIdN ObjBase) MapId EvalEtaN) EvalMuN) (EvalLUnitN ObjBase))
  , monadRUnit = \\ @a ->
      transE cat (symE cat (congL cat @(muB @a) (idL cat @(fMap (etaB @a)))))
                 (rLaw @a (ObjComp ObjId ObjBase) ObjBase
                    (EvalCompN (EvalTensN EvalEtaN MapBase (EvalIdN ObjBase)) EvalMuN) (EvalRUnitN ObjBase))
  , monadAssoc = \\ @a ->
      let ffId = transE cat (fCong fun (fId fun @(fObj a))) (fId fun @(fObj (fObj a)))
          lhs  = congL cat @(muB @a) (transE cat (congL cat @(muB @(fObj a)) ffId) (idR cat @(muB @(fObj a))))
          rhs  = congL cat @(muB @a)
                   (transE cat (idR cat @(compB (idB @(fObj (fObj a))) (fMap (muB @a))))
                               (idL cat @(fMap (muB @a))))
      in transE cat (symE cat lhs)
           (transE cat (aLaw @a (ObjComp ObjBase (ObjComp ObjBase ObjBase)) ObjBase
                          (EvalCompN (EvalTensN (EvalIdN ObjBase) (MapComp MapBase MapBase) EvalMuN) EvalMuN)
                          (EvalCompN (EvalCompN (EvalAssocN ObjBase ObjBase ObjBase)
                                                (EvalTensN EvalMuN MapBase (EvalIdN ObjBase))) EvalMuN))
                       rhs)
  }

-- --------------------------------------------------------------------------
-- 4. Instantiate in Hask: (Nat, 0, +) AND Maybe share the SAME MonoidObj!
-- --------------------------------------------------------------------------

data HaskMor a b where
  IdH        :: HaskMor a a
  CompH      :: HaskMor b c -> HaskMor a b -> HaskMor a c
  TensH      :: HaskMor a c -> HaskMor b d -> HaskMor (a, b) (c, d)
  LUnitH     :: HaskMor ((), a) a
  RUnitH     :: HaskMor (a, ()) a
  AssocH     :: HaskMor ((a, b), c) (a, (b, c))
  ZeroH      :: HaskMor () Nat
  PlusH      :: HaskMor (Nat, Nat) Nat
  MapMaybeH  :: HaskMor a b -> HaskMor (Maybe a) (Maybe b)
  RetMaybeH  :: HaskMor a (Maybe a)
  JoinMaybeH :: HaskMor (Maybe (Maybe a)) (Maybe a)

-- Ordinary Dependent Haskell function (automatically promoted to types!):
joinMaybe :: Maybe (Maybe a) -> Maybe a
joinMaybe Nothing  = Nothing
joinMaybe (Just m) = m

-- Big-step evaluation relation for HaskMor (uses promoted plus and joinMaybe):
type EvalH :: forall {a} {b}. HaskMor a b -> a -> b -> Type
data EvalH m x y where
  EvalId    :: EvalH IdH x x
  EvalComp  :: EvalH f x y -> EvalH g y z -> EvalH (CompH g f) x z
  EvalTens  :: EvalH f x x' -> EvalH g y y' -> EvalH (TensH f g) '(x, y) '(x', y')
  EvalLUnit :: EvalH LUnitH '( '(), x) x
  EvalRUnit :: EvalH RUnitH '(x, '()) x
  EvalAssoc :: EvalH AssocH '( '(x, y), z) '(x, '(y, z))
  EvalZero  :: EvalH ZeroH '() Zero
  EvalPlus  :: EvalH PlusH '(m, n) (plus m n)
  EvalMapN  :: EvalH (MapMaybeH f) Nothing Nothing
  EvalMapJ  :: EvalH f x y -> EvalH (MapMaybeH f) (Just x) (Just y)
  EvalRetM  :: EvalH RetMaybeH x (Just x)
  EvalJoinM :: EvalH JoinMaybeH mm (joinMaybe mm)

-- Evaluation is deterministic (proved once by induction on EvalH):
evalDet :: forall {a} {b} {m :: HaskMor a b} {x :: a} {y1 :: b} {y2 :: b}.
           EvalH m x y1 -> EvalH m x y2 -> y1 :~: y2
evalDet EvalId EvalId = Refl
evalDet (EvalComp p1 q1) (EvalComp p2 q2) = case evalDet p1 p2 of Refl -> evalDet q1 q2
evalDet (EvalTens p1 q1) (EvalTens p2 q2) = case (evalDet p1 p2, evalDet q1 q2) of (Refl, Refl) -> Refl
evalDet EvalLUnit EvalLUnit = Refl
evalDet EvalRUnit EvalRUnit = Refl
evalDet EvalAssoc EvalAssoc = Refl
evalDet EvalZero EvalZero = Refl
evalDet EvalPlus EvalPlus = Refl
evalDet EvalMapN EvalMapN = Refl
evalDet (EvalMapJ p1) (EvalMapJ p2) = cong Just (evalDet p1 p2)
evalDet EvalRetM EvalRetM = Refl
evalDet EvalJoinM EvalJoinM = Refl

-- Extensional equality of Hask morphisms: identical evaluation on every input:
data HaskEq (a :: Type) (b :: Type) (f :: HaskMor a b) (g :: HaskMor a b) = MkHaskEq
  { eqFwd :: foreach (x :: a) -> forall (y :: b). EvalH f x y -> EvalH g x y
  , eqBwd :: foreach (x :: a) -> forall (y :: b). EvalH g x y -> EvalH f x y
  }

haskLaws :: CatLaws HaskMor IdH CompH HaskEq
haskLaws = MkCatLaws
  { symE   = \\(MkHaskEq fwd bwd) -> MkHaskEq bwd fwd
  , transE = \\(MkHaskEq f1 b1) (MkHaskEq f2 b2) ->
               MkHaskEq (\\x e -> f2 x (f1 x e)) (\\x e -> b1 x (b2 x e))
  , congL  = \\(MkHaskEq fwd bwd) ->
               MkHaskEq (\\x (EvalComp ef eg) -> EvalComp (fwd x ef) eg)
                        (\\x (EvalComp ef eg) -> EvalComp (bwd x ef) eg)
  , idL    = MkHaskEq (\\_ (EvalComp ef EvalId) -> ef) (\\_ ef -> EvalComp ef EvalId)
  , idR    = MkHaskEq (\\_ (EvalComp EvalId ef) -> ef) (\\_ ef -> EvalComp EvalId ef)
  }

-- Instance A: ordinary Haskell monoid (Nat, 0, +) in (Type, (), (,))
natLUnitF :: foreach (p :: ((), Nat)) -> forall y.
             EvalH (CompH PlusH (TensH ZeroH IdH)) p y -> EvalH LUnitH p y
natLUnitF ((), _) (EvalComp (EvalTens EvalZero EvalId) EvalPlus) = EvalLUnit
natLUnitB :: foreach (p :: ((), Nat)) -> forall y.
             EvalH LUnitH p y -> EvalH (CompH PlusH (TensH ZeroH IdH)) p y
natLUnitB ((), _) EvalLUnit = EvalComp (EvalTens EvalZero EvalId) EvalPlus

natRUnitF :: foreach (p :: (Nat, ())) -> forall y.
             EvalH (CompH PlusH (TensH IdH ZeroH)) p y -> EvalH RUnitH p y
natRUnitF (n, ()) (EvalComp (EvalTens EvalId EvalZero) EvalPlus) = case plusZero n of Refl -> EvalRUnit
natRUnitB :: foreach (p :: (Nat, ())) -> forall y.
             EvalH RUnitH p y -> EvalH (CompH PlusH (TensH IdH ZeroH)) p y
natRUnitB (n, ()) EvalRUnit = case plusZero n of Refl -> EvalComp (EvalTens EvalId EvalZero) EvalPlus

natAssocF :: foreach (p :: ((Nat, Nat), Nat)) -> forall y.
             EvalH (CompH PlusH (TensH PlusH IdH)) p y ->
             EvalH (CompH PlusH (CompH (TensH IdH PlusH) AssocH)) p y
natAssocF ((m, n), k) (EvalComp (EvalTens EvalPlus EvalId) EvalPlus) =
  case plusAssoc m n k of Refl -> EvalComp (EvalComp EvalAssoc (EvalTens EvalId EvalPlus)) EvalPlus
natAssocB :: foreach (p :: ((Nat, Nat), Nat)) -> forall y.
             EvalH (CompH PlusH (CompH (TensH IdH PlusH) AssocH)) p y ->
             EvalH (CompH PlusH (TensH PlusH IdH)) p y
natAssocB ((m, n), k) (EvalComp (EvalComp EvalAssoc (EvalTens EvalId EvalPlus)) EvalPlus) =
  case plusAssoc m n k of Refl -> EvalComp (EvalTens EvalPlus EvalId) EvalPlus

natMonoid :: MonoidObj HaskMor () (,) IdH CompH TensH LUnitH RUnitH AssocH HaskEq Nat ZeroH PlusH
natMonoid = MkMonoidObj (MkHaskEq natLUnitF natLUnitB)
                        (MkHaskEq natRUnitF natRUnitB)
                        (MkHaskEq natAssocF natAssocB)

-- Instance B: Maybe monad -> AUTOMATICALLY a MonoidObj in [Hask, Hask]!
maybeIdF :: foreach (mx :: Maybe a) -> forall y. EvalH (MapMaybeH IdH) mx y -> EvalH IdH mx y
maybeIdF Nothing  EvalMapN          = EvalId
maybeIdF (Just _) (EvalMapJ EvalId) = EvalId
maybeIdB :: foreach (mx :: Maybe a) -> forall y. EvalH IdH mx y -> EvalH (MapMaybeH IdH) mx y
maybeIdB Nothing  EvalId = EvalMapN
maybeIdB (Just _) EvalId = EvalMapJ EvalId

maybeCong :: forall {a} {b} {m1 :: HaskMor a b} {m2 :: HaskMor a b}.
             (foreach (x :: a) -> forall y. EvalH m1 x y -> EvalH m2 x y) ->
             foreach (mx :: Maybe a) -> forall y.
             EvalH (MapMaybeH m1) mx y -> EvalH (MapMaybeH m2) mx y
maybeCong _ Nothing  EvalMapN     = EvalMapN
maybeCong f (Just x) (EvalMapJ p) = EvalMapJ (f x p)

maybeFunctor :: FunctorLaws HaskMor Maybe IdH MapMaybeH HaskEq
maybeFunctor = MkFunctorLaws (MkHaskEq maybeIdF maybeIdB)
                             (\\(MkHaskEq fwd bwd) -> MkHaskEq (maybeCong fwd) (maybeCong bwd))

maybeRUnitF :: foreach (mx :: Maybe a) -> forall y.
               EvalH (CompH JoinMaybeH (MapMaybeH RetMaybeH)) mx y -> EvalH IdH mx y
maybeRUnitF Nothing  (EvalComp EvalMapN EvalJoinM)            = EvalId
maybeRUnitF (Just _) (EvalComp (EvalMapJ EvalRetM) EvalJoinM) = EvalId
maybeRUnitB :: foreach (mx :: Maybe a) -> forall y.
               EvalH IdH mx y -> EvalH (CompH JoinMaybeH (MapMaybeH RetMaybeH)) mx y
maybeRUnitB Nothing  EvalId = EvalComp EvalMapN EvalJoinM
maybeRUnitB (Just _) EvalId = EvalComp (EvalMapJ EvalRetM) EvalJoinM

maybeAssocF :: foreach (mmm :: Maybe (Maybe (Maybe a))) -> forall y.
               EvalH (CompH JoinMaybeH JoinMaybeH) mmm y ->
               EvalH (CompH JoinMaybeH (MapMaybeH JoinMaybeH)) mmm y
maybeAssocF Nothing         (EvalComp EvalJoinM EvalJoinM) = EvalComp EvalMapN EvalJoinM
maybeAssocF (Just Nothing)  (EvalComp EvalJoinM EvalJoinM) = EvalComp (EvalMapJ EvalJoinM) EvalJoinM
maybeAssocF (Just (Just _)) (EvalComp EvalJoinM EvalJoinM) = EvalComp (EvalMapJ EvalJoinM) EvalJoinM
maybeAssocB :: foreach (mmm :: Maybe (Maybe (Maybe a))) -> forall y.
               EvalH (CompH JoinMaybeH (MapMaybeH JoinMaybeH)) mmm y ->
               EvalH (CompH JoinMaybeH JoinMaybeH) mmm y
maybeAssocB Nothing         (EvalComp EvalMapN EvalJoinM)             = EvalComp EvalJoinM EvalJoinM
maybeAssocB (Just Nothing)  (EvalComp (EvalMapJ EvalJoinM) EvalJoinM) = EvalComp EvalJoinM EvalJoinM
maybeAssocB (Just (Just _)) (EvalComp (EvalMapJ EvalJoinM) EvalJoinM) = EvalComp EvalJoinM EvalJoinM

maybeMonad :: CatMonad HaskMor Maybe IdH CompH MapMaybeH RetMaybeH JoinMaybeH HaskEq
maybeMonad = MkCatMonad
  { monadLUnit = MkHaskEq (\\_ (EvalComp EvalRetM EvalJoinM) -> EvalId)
                          (\\_ EvalId -> EvalComp EvalRetM EvalJoinM)
  , monadRUnit = MkHaskEq maybeRUnitF maybeRUnitB
  , monadAssoc = MkHaskEq maybeAssocF maybeAssocB
  }

maybeMonoid :: MonoidObj EndoMor IdE CompE IdN CompN TensN LUnitN RUnitN AssocN
                         (EndoEq HaskMor Maybe IdH CompH MapMaybeH RetMaybeH JoinMaybeH HaskEq)
                         BaseE EtaN MuN
maybeMonoid = monadToMonoid haskLaws maybeFunctor maybeMonad

maybeMonadRoundTrip :: CatMonad HaskMor Maybe IdH CompH MapMaybeH RetMaybeH JoinMaybeH HaskEq
maybeMonadRoundTrip = monoidToMonad haskLaws maybeFunctor maybeMonoid

-- Witness both MonoidObj values and the round-trip back to CatMonad in ghci>:
demoMonoids :: (Int, Maybe Int)
demoMonoids =
  let two   = Succ (Succ Zero)
      three = Succ two
      natSum = case natMonoid of
        MkMonoidObj l r a ->
          let p1 = evalDet (eqFwd l ((), two) (EvalComp (EvalTens EvalZero EvalId) EvalPlus)) EvalLUnit
              p2 = evalDet (eqFwd r (two, ()) (EvalComp (EvalTens EvalId EvalZero) EvalPlus)) EvalRUnit
              p3 = evalDet (eqFwd a ((two, three), two) (EvalComp (EvalTens EvalPlus EvalId) EvalPlus))
                           (EvalComp (EvalComp EvalAssoc (EvalTens EvalId EvalPlus)) EvalPlus)
          in case (p1, p2, p3) of
               (Refl, Refl, Refl) -> natToInt (plus two three)
      joined = case (maybeMonoid, maybeMonadRoundTrip) of
        (MkMonoidObj (MkEndoEq l) (MkEndoEq r) (MkEndoEq a), MkCatMonad _ _ rt) ->
          let l' = l @Nat (ObjComp ObjBase ObjId) ObjBase
                     (EvalCompN (EvalTensN (EvalIdN ObjBase) MapId EvalEtaN) EvalMuN) (EvalLUnitN ObjBase)
              r' = r @Nat (ObjComp ObjId ObjBase) ObjBase
                     (EvalCompN (EvalTensN EvalEtaN MapBase (EvalIdN ObjBase)) EvalMuN) (EvalRUnitN ObjBase)
              a' = a @Nat (ObjComp ObjBase (ObjComp ObjBase ObjBase)) ObjBase
                     (EvalCompN (EvalTensN (EvalIdN ObjBase) (MapComp MapBase MapBase) EvalMuN) EvalMuN)
                     (EvalCompN (EvalCompN (EvalAssocN ObjBase ObjBase ObjBase)
                                           (EvalTensN EvalMuN MapBase (EvalIdN ObjBase))) EvalMuN)
              q1 = evalDet (eqFwd l' (Just two) (EvalComp (EvalComp EvalId EvalRetM) EvalJoinM)) EvalId
              q2 = evalDet (eqFwd r' (Just two) (EvalComp (EvalComp (EvalMapJ EvalRetM) EvalId) EvalJoinM)) EvalId
              q3 = evalDet (eqFwd a' (Just (Just (Just two)))
                             (EvalComp (EvalComp (EvalMapJ (EvalMapJ EvalId)) EvalJoinM) EvalJoinM))
                           (EvalComp (EvalComp EvalId (EvalComp (EvalMapJ EvalJoinM) EvalId)) EvalJoinM)
              q4 = evalDet (eqFwd (rt @Nat) (Just (Just (Just two))) (EvalComp EvalJoinM EvalJoinM))
                           (EvalComp (EvalMapJ EvalJoinM) EvalJoinM)
          in case (q1, q2, q3, q4) of
               (Refl, Refl, Refl, Refl) -> joinMaybe (Just (Just 42))
  in (natSum, joined)
`,
  },
  {
    id: "linear-protocol",
    label: "Linear Session Protocol",
    replHint: "runSession",
    code: `{-# LANGUAGE DependentTypes, LinearTypes, ListTuplePuns #-}
module Playground where

import Data.Type.Equality ((:~:) (Refl))

data Ur a where
  Ur :: a -> Ur a

data ProtoState = StInit | StAuthed | StDone
data Agency     = ClientTurn | Closed

agency :: ProtoState -> Agency
agency StInit   = ClientTurn
agency StAuthed = ClientTurn
agency StDone   = Closed

type Payload (st :: ProtoState) = case st of
  StInit   -> String
  StAuthed -> Int
  StDone   -> ()

data Msg (from :: ProtoState) (to :: ProtoState) where
  MLogin  :: Payload StInit   -> Msg StInit   StAuthed
  MQuery  :: Payload StAuthed -> Msg StAuthed StAuthed
  MLogout ::                     Msg StAuthed StDone

data Chan (st :: ProtoState) = MkChan (Ur [String])

-- Linear retained transition: consumes the old channel once and requires ClientTurn.
send :: foreach (from %1 :: ProtoState)
     -> (agency from :~: ClientTurn)
     -> Msg from to -> Chan from %1 -> Chan to
send StInit   Refl (MLogin tok) (MkChan (Ur log0)) = MkChan (Ur (("AUTH "  ++ tok)      : log0))
send StAuthed Refl (MQuery qid) (MkChan (Ur log0)) = MkChan (Ur (("QUERY " ++ show qid) : log0))
send StAuthed Refl MLogout      (MkChan (Ur log0)) = MkChan (Ur ("BYE"                  : log0))

closeChan :: Chan StDone %1 -> [String]
closeChan (MkChan (Ur log0)) = reverse log0

runSession :: [String]
runSession =
  let c0 = MkChan (Ur []) :: Chan StInit
      c1 = send StInit   Refl (MLogin "tok-42") c0
      c2 = send StAuthed Refl (MQuery 7)        c1
      c3 = send StAuthed Refl MLogout           c2
  in closeChan c3
`,
  },
  {
    id: "typed-sql",
    label: "Typed SQL Schema",
    replHint: "sqlDemo",
    code: `{-# LANGUAGE DependentTypes, NoListTuplePuns, UndecidableInstances #-}
{-# OPTIONS_GHC -fno-enable-rewrite-rules #-}
module Playground where

import Data.Kind (Type)
import GHC.Tuple (Tuple2)
import GHC.Types (List)

data ColId = CId | CName | CActive
data SqlTy = SInt | SText | SBool
data Col   = MkCol ColId SqlTy

sqlVal :: SqlTy -> Type
sqlVal SInt  = type Int
sqlVal SText = type String
sqlVal SBool = type Bool

data Row (s :: List Col) where
  RNil  :: Row []
  RCons :: sqlVal t -> Row rest -> Row (MkCol c t : rest)

data InSchema (col :: Col) (s :: List Col) where
  Here  :: InSchema col (col : rest)
  There :: InSchema col rest -> InSchema col (other : rest)

data Table where
  MkTable :: foreach (s :: List Col) -> List (Row s) -> Table

colName :: ColId -> String
colName CId     = "id"
colName CName   = "name"
colName CActive = "active"

sqlTypeName :: SqlTy -> String
sqlTypeName SInt  = "INT"
sqlTypeName SText = "TEXT"
sqlTypeName SBool = "BOOL"

createTableDDL :: String -> List Col -> String
createTableDDL tbl cols = "CREATE TABLE " ++ tbl ++ " (" ++ go cols ++ ");"
  where
    go []                 = ""
    go [MkCol c t]        = colName c ++ " " ++ sqlTypeName t
    go (MkCol c t : rest) = colName c ++ " " ++ sqlTypeName t ++ ", " ++ go rest

getCol :: InSchema (MkCol c t) s -> Row s -> sqlVal t
getCol Here      (RCons v _)    = v
getCol (There p) (RCons _ rest) = getCol p rest

-- INNER JOIN combines schemas directly with Prelude (++):
joinRow :: Row s1 -> Row s2 -> Row (s1 ++ s2)
joinRow RNil         r2 = r2
joinRow (RCons v r1) r2 = RCons v (joinRow r1 r2)

type UserSchema = [MkCol CId SInt, MkCol CName SText, MkCol CActive SBool]

userRows :: List (Row UserSchema)
userRows =
  [ RCons 1 (RCons "Ada"   (RCons True  RNil))
  , RCons 2 (RCons "Grace" (RCons True  RNil))
  ]

usersTable :: Table
usersTable = MkTable [MkCol CId SInt, MkCol CName SText, MkCol CActive SBool] userRows

tableDDL :: String -> Table -> String
tableDDL name (MkTable s _) = createTableDDL name s

sqlDemo :: Tuple2 String (List String)
sqlDemo =
  ( tableDDL "users" usersTable
  , map (getCol (There Here)) userRows
  )
`,
  },
  {
    id: "effect-stack",
    label: "Composable Effect Stack",
    replHint: "effDemo",
    code: `{-# LANGUAGE DependentTypes, ListTuplePuns #-}
module Playground where

import Control.Monad.Trans.Class (lift)
import Control.Monad.Trans.Reader (ReaderT, ask, runReaderT)
import Control.Monad.Trans.State.Strict (StateT, modify', runStateT)
import Control.Monad.Trans.Writer.Strict (WriterT, runWriterT, tell)
import Data.Functor.Identity (Identity (runIdentity))
import Data.Kind (Type)

data Eff = EEnv | ECount | ELog

-- Ordinary higher-kinded term-to-Type functions (no TypeFamilies):
stackM :: [Eff] -> Type -> Type
stackM []            = type Identity
stackM (EEnv   : es) = type (ReaderT String (stackM es))
stackM (ECount : es) = type (StateT  Int    (stackM es))
stackM (ELog   : es) = type (WriterT [String] (stackM es))

outStep :: Eff -> Type -> Type
outStep EEnv   a = type a
outStep ECount a = type (a, Int)
outStep ELog   a = type (a, [String])

stackOut :: [Eff] -> Type -> Type
stackOut []       a = type a
stackOut (e : es) a = type (stackOut es (outStep e a))

withMonad :: foreach (es :: [Eff]) -> (Monad (stackM es) => r) -> r
withMonad []            k = k
withMonad (EEnv   : es) k = withMonad es k
withMonad (ECount : es) k = withMonad es k
withMonad (ELog   : es) k = withMonad es k

runStack :: foreach (es :: [Eff]) -> String -> stackM es a -> stackOut es a
runStack []            _   m = runIdentity m
runStack (EEnv   : es) env m = runStack es env (runReaderT m env)
runStack (ECount : es) env m = runStack es env (runStateT  m 0)
runStack (ELog   : es) env m = runStack es env (runWriterT m)

data Has (e :: Eff) (es :: [Eff]) where
  Here  :: Has e (e : es)
  There :: Has e es -> Has e (x : es)

liftStep :: foreach (x :: Eff) (es :: [Eff])
         -> (Monad (stackM es) => stackM es a -> stackM (x : es) a)
liftStep EEnv   _ m = lift m
liftStep ECount _ m = lift m
liftStep ELog   _ m = lift m

askEff :: foreach (es :: [Eff]) -> Has EEnv es -> stackM es String
askEff []       h = case h of {}
askEff (x : es) h = case x of
  EEnv   -> case h of { Here -> withMonad es ask; There p -> withMonad es (liftStep EEnv es (askEff es p)) }
  ECount -> case h of { There p -> withMonad es (liftStep ECount es (askEff es p)) }
  ELog   -> case h of { There p -> withMonad es (liftStep ELog es (askEff es p)) }

tickEff :: foreach (es :: [Eff]) -> Has ECount es -> stackM es ()
tickEff []       h = case h of {}
tickEff (x : es) h = case x of
  EEnv   -> case h of { There p -> withMonad es (liftStep EEnv es (tickEff es p)) }
  ECount -> case h of { Here -> withMonad es (modify' (+ 1)); There p -> withMonad es (liftStep ECount es (tickEff es p)) }
  ELog   -> case h of { There p -> withMonad es (liftStep ELog es (tickEff es p)) }

tellEff :: foreach (es :: [Eff]) -> Has ELog es -> String -> stackM es ()
tellEff []       h _   = case h of {}
tellEff (x : es) h msg = case x of
  EEnv   -> case h of { There p -> withMonad es (liftStep EEnv es (tellEff es p msg)) }
  ECount -> case h of { There p -> withMonad es (liftStep ECount es (tellEff es p msg)) }
  ELog   -> case h of { Here -> withMonad es (tell [msg]); There p -> withMonad es (liftStep ELog es (tellEff es p msg)) }

worker :: foreach (es :: [Eff])
       -> Has EEnv es -> Has ECount es -> Has ELog es
       -> stackM es String
worker es hEnv hCount hLog = withMonad es (do
  env <- askEff es hEnv
  tellEff es hLog ("boot:" ++ env)
  tickEff es hCount
  tickEff es hCount
  tellEff es hLog "done"
  pure ("ok@" ++ env))

effDemo :: ((String, Int), [String])
effDemo = runStack [EEnv, ECount, ELog] "prod"
  (worker [EEnv, ECount, ELog] Here (There Here) (There (There Here)))
`,
  },
  {
    id: "typed-net",
    label: "Shape-Checked Neural Net",
    replHint: "netDemo",
    code: `{-# LANGUAGE DependentTypes, ListTuplePuns #-}
module Playground where

import Data.Nat.Dependent (Nat (..), mul (..))
import Data.Nat.Dependent.Properties (mulComm)
import Data.Type.Equality.Dependent (rewrite)
import Data.Vec.Dependent (Vec (..), appendVec, foldrVec, mapVec, toListVec, zipWithVec)

type Matrix r c = Vec (Vec Double c) r

dot :: Vec Double n -> Vec Double n -> Double
dot xs ys = foldrVec (+) 0 (zipWithVec (*) xs ys)

matVec :: Matrix out inp -> Vec Double inp -> Vec Double out
matVec weights x = mapVec (\`dot\` x) weights

data Net (inp :: Nat) (out :: Nat) where
  NId    :: Net n n
  NDense :: Matrix h i -> Net h o -> Net i o

forward :: Net i o -> Vec Double i -> Vec Double o
forward NId          x = x
forward (NDense w n) x = forward n (mapVec (max 0) (matVec w x))

flatten :: foreach (r c :: Nat) -> Matrix r c -> Vec Double (mul r c)
flatten Zero     _ VNil           = VNil
flatten (Succ r) c (VCons row rs) = appendVec row (flatten r c rs)

-- Constructive reshape via dependent-base's proved mulComm (no ghc-typelits plugin):
reshapeTranspose :: foreach (r c :: Nat) -> Vec Double (mul r c) -> Vec Double (mul c r)
reshapeTranspose r c v = rewrite (mulComm r c) v

layer1 :: Matrix 2 3
layer1 =
  VCons (VCons 1.0 (VCons 2.0 (VCons (-1.0) VNil)))
 (VCons (VCons 0.5 (VCons (-1.0) (VCons 2.0 VNil))) VNil)

layer2 :: Matrix 1 2
layer2 = VCons (VCons 2.0 (VCons 3.0 VNil)) VNil

sampleNet :: Net 3 1
sampleNet = NDense layer1 (NDense layer2 NId)

netDemo :: ([Double], [Double])
netDemo =
  ( toListVec (forward sampleNet (VCons 1.0 (VCons 1.0 (VCons 1.0 VNil))))
  , toListVec (reshapeTranspose 2 3 (flatten 2 3 layer1))
  )
`,
  },
  {
    id: "checked-codec",
    label: "Checked Wire Codec",
    replHint: "codecDemo",
    code: `{-# LANGUAGE DependentTypes, ListTuplePuns #-}
module Playground where

import Data.Kind (Type)
import Data.Type.Equality.Dependent ((:~:) (Refl), cong, rewrite)

data Schema = SEnd | SInt String Schema | SBool String Schema

payload :: Schema -> Type
payload SEnd        = type ()
payload (SInt  _ r) = type (Int,  payload r)
payload (SBool _ r) = type (Bool, payload r)

docSchema :: Schema -> String
docSchema SEnd        = "{}"
docSchema (SInt  f r) = f ++ ":int, "  ++ docSchema r
docSchema (SBool f r) = f ++ ":bool, " ++ docSchema r

data Tok = TokInt Int | TokBool Bool deriving (Eq, Show)

encode :: foreach (s :: Schema) -> payload s -> [Tok]
encode SEnd        ()      = []
encode (SInt  _ r) (n, xs) = TokInt  n : encode r xs
encode (SBool _ r) (b, xs) = TokBool b : encode r xs

decode :: foreach (s :: Schema) -> [Tok] -> Either String (payload s)
decode SEnd        []               = Right ()
decode SEnd        _                = Left "trailing tokens"
decode (SInt  _ r) (TokInt  n : ts) = fmap (\\xs -> (n, xs)) (decode r ts)
decode (SBool _ r) (TokBool b : ts) = fmap (\\xs -> (b, xs)) (decode r ts)
decode (SInt  f _) _                = Left ("expected int for "  ++ f)
decode (SBool f _) _                = Left ("expected bool for " ++ f)

appendSchema :: Schema -> Schema -> Schema
appendSchema SEnd        s2 = s2
appendSchema (SInt  f r) s2 = SInt  f (appendSchema r s2)
appendSchema (SBool f r) s2 = SBool f (appendSchema r s2)

appendSchemaAssoc :: foreach (a b c :: Schema)
                  -> appendSchema (appendSchema a b) c :~: appendSchema a (appendSchema b c)
appendSchemaAssoc SEnd        _ _ = Refl
appendSchemaAssoc (SInt  f r) b c = cong (SInt  f) (appendSchemaAssoc r b c)
appendSchemaAssoc (SBool f r) b c = cong (SBool f) (appendSchemaAssoc r b c)

newtype Packet (s :: Schema) = MkPacket { unPacket :: [Tok] } deriving Show

reassocPacket :: foreach (a b c :: Schema)
              -> Packet (appendSchema (appendSchema a b) c)
              -> Packet (appendSchema a (appendSchema b c))
reassocPacket a b c p = rewrite (appendSchemaAssoc a b c) p

codecDemo :: (String, [Tok], Either String (Int, (Bool, (Int, ()))))
codecDemo =
  let wire = encode (SInt "id" (SBool "active" (SInt "score" SEnd))) (7, (True, (99, ())))
      pkt  = reassocPacket (SInt "id" SEnd) (SBool "active" SEnd) (SInt "score" SEnd) (MkPacket wire)
  in ( docSchema (SInt "id" (SBool "active" (SInt "score" SEnd)))
     , unPacket pkt
     , decode (SInt "id" (SBool "active" (SInt "score" SEnd))) (unPacket pkt)
     )
`,
  },
  {
    id: "units-of-measure",
    label: "Units of Measure",
    replHint: "physicsDemo",
    code: `{-# LANGUAGE DependentTypes, ListTuplePuns #-}
module Playground where

import Data.Nat.Dependent (Nat (..), minus (..), plus (..))
import Data.Nat.Dependent.Properties (minusDiag, plusComm)
import Data.Type.Equality.Dependent (rewrite)

newtype Qty (mp :: Nat) (mn :: Nat) (sp :: Nat) (sn :: Nat) = Qty { unQty :: Double }
  deriving Show

type Scalar = Qty 0 0 0 0
type Meter  = Qty 1 0 0 0
type Sec    = Qty 0 0 1 0
type Speed  = Qty 1 0 0 1

(+!) :: Qty mp mn sp sn -> Qty mp mn sp sn -> Qty mp mn sp sn
Qty x +! Qty y = Qty (x + y)

(*!) :: Qty mp1 mn1 sp1 sn1 -> Qty mp2 mn2 sp2 sn2
     -> Qty (plus mp1 mp2) (plus mn1 mn2) (plus sp1 sp2) (plus sn1 sn2)
Qty x *! Qty y = Qty (x * y)

(/!) :: Qty mp1 mn1 sp1 sn1 -> Qty mp2 mn2 sp2 sn2
     -> Qty (plus mp1 mn2) (plus mn1 mp2) (plus sp1 sn2) (plus sn1 sp2)
Qty x /! Qty y = Qty (x / y)

normalize :: Qty mp mn sp sn -> Qty (minus mp mn) (minus mn mp) (minus sp sn) (minus sn sp)
normalize (Qty x) = Qty x

commUnit :: foreach (mp1 mn1 sp1 sn1 mp2 mn2 sp2 sn2 :: Nat)
         -> Qty (plus mp1 mp2) (plus mn1 mn2) (plus sp1 sp2) (plus sn1 sn2)
         -> Qty (plus mp2 mp1) (plus mn2 mn1) (plus sp2 sp1) (plus sn2 sn1)
commUnit mp1 mn1 sp1 sn1 mp2 mn2 sp2 sn2 q =
  rewrite (plusComm mp1 mp2) (rewrite (plusComm mn1 mn2)
    (rewrite (plusComm sp1 sp2) (rewrite (plusComm sn1 sn2) q)))

cancelSelf :: foreach (mp mn sp sn :: Nat)
           -> Qty (plus mp mn) (plus mn mp) (plus sp sn) (plus sn sp)
           -> Scalar
cancelSelf mp mn sp sn q =
  rewrite (plusComm mn mp)
    (rewrite (plusComm sn sp)
      (rewrite (minusDiag (plus mp mn))
        (rewrite (minusDiag (plus sp sn)) (normalize q))))

physicsDemo :: (Double, Double)
physicsDemo =
  let dist  = Qty 100.0 :: Meter
      time  = Qty 10.0  :: Sec
      speed = normalize (dist /! time) :: Speed
      ratio = cancelSelf 1 0 0 0 (dist /! dist)
  in (unQty speed, unQty ratio)
`,
  },
  {
    id: "typecase-records",
    label: "Type Case, Record Dot & Sections",
    replHint: "(defaultVal String, sampleItems, pairChars)",
    code: `{-# LANGUAGE DependentTypes, ListTuplePuns, OverloadedRecordDot #-}
module Playground where

import Data.Kind (Type)
import Data.Nat.Dependent (Nat (..), natToInt)
import Data.Sigma.Dependent (Sigma (Pair), first)
import Data.Type.Equality.Dependent ((:~:) (Refl), cong)
import Data.Vec.Dependent (SomeVec, Vec (..), toListVec)
import GHC.Sigma.Projection (second)

-- 1. Runtime Type pattern matching (Proposal #378 section 4.9):
defaultVal :: foreach (a :: Type) -> Maybe a
defaultVal a = case a of
  Int    -> Just 0
  Bool   -> Just True
  [Char] -> Just "dependent haskell"
  _      -> Nothing

-- 2. Dependent OverloadedRecordDot on dependent records and Sigma:
data SizedVec a = SizedVec
  { vecLen   :: Nat
  , vecItems :: Vec a vecLen
  }

sampleVec :: SizedVec String
sampleVec = SizedVec 2 (VCons "dependent" (VCons "base" VNil))

sampleLen :: Int
sampleLen = natToInt sampleVec.vecLen

sampleItems :: [String]
sampleItems = toListVec sampleVec.vecItems

pairVec :: SomeVec Char
pairVec = Pair 2 (VCons 'o' (VCons 'k' VNil))

readSecond :: forall a. foreach (p :: SomeVec a) -> Vec a (first p)
readSecond p = p.second

pairChars :: String
pairChars = toListVec (readSecond pairVec)

-- 3. Operator sections directly inside cong:
congConsL :: forall a (x :: a) (ys1 ys2 :: [a]).
             ys1 :~: ys2 -> (x : ys1) :~: (x : ys2)
congConsL eq = cong (x :) eq

congConsR :: forall a (x1 x2 :: a) (ys :: [a]).
             x1 :~: x2 -> (x1 : ys) :~: (x2 : ys)
congConsR eq = cong (: ys) eq
`,
  },
  {
    id: "debruijn",
    label: "Intrinsically-Typed STLC",
    replHint: "evalTwoPlusTwo",
    code: `{-# LANGUAGE DependentTypes #-}
module Playground where

import Data.Type.Equality ((:~:) (Refl))
import qualified PLFH.Part2.DeBruijn as DB

-- Capture-avoiding substitution under a binder shifts free variables automatically!
shiftUnderLam
  :: DB.substSingle @(DB.CExt DB.CEmpty DB.TNat)
                    @(DB.TArr DB.TNat DB.TNat)
                    @(DB.TArr DB.TNat (DB.TArr DB.TNat DB.TNat))
       (DB.Lam (DB.Var (DB.S DB.Z)))
       (DB.Lam (DB.Var (DB.S DB.Z)))
     :~: DB.Lam (DB.Lam (DB.Var (DB.S (DB.S DB.Z))))
shiftUnderLam = Refl

termToInt :: DB.Term DB.CEmpty DB.TNat -> Int
termToInt DB.Zero    = 0
termToInt (DB.Suc n) = 1 + termToInt n
termToInt _          = -1

-- Run PLFH's intrinsically-typed STLC evaluator on \`2 + 2\` with 40 steps of gas:
evalTwoPlusTwo :: Int
evalTwoPlusTwo =
  let prog :: DB.Term DB.CEmpty DB.TNat
      prog = DB.App (DB.App DB.plusTerm DB.termTwo) DB.termTwo
  in case DB.eval (DB.MkGas 40) prog of
       DB.Done v _ _   -> termToInt v
       DB.OutOfGas _ _ -> -1
`,
  },
  {
    id: "obseq",
    label: "Observational Equality (ObsEq)",
    replHint: "sampleAccVec",
    code: `{-# LANGUAGE DependentTypes, ListTuplePuns #-}
{-# OPTIONS_GHC -fno-enable-rewrite-rules -fplugin=Dependent.Plugin.ObsEq -fplugin-opt=Dependent.Plugin.ObsEq:tests=30 #-}
module Playground where

import Data.Nat.Dependent (Nat (..), plus (..))
import Data.Type.Equality ((:~:) (Refl))
import Data.Vec.Dependent (Vec (..), toListVec)
import Dependent.ObsEq
  ( ObsConfig
  , ObsDomain
  , ObsEquivOn (projectEq)
  , castEq
  , checkObsEq
  , checkObsEqOn
  , domainVia
  , forVar
  , obsEq
  , setMaxSize
  , setTests
  , totalObsConfig
  , usingEq
  )

-- Non-structural unfold addition (lazy-equivalent to plus on partial inputs):
unfoldPlus :: Nat -> Nat -> Nat
unfoldPlus m n = step (Just m) n
  where
    step Nothing acc         = acc
    step (Just Zero) acc     = step Nothing acc
    step (Just (Succ k)) acc = Succ (step (Just k) acc)

-- Non-structural tail-recursive accumulator addition.
-- Try changing \`go Zero acc = acc\` to \`go Zero acc = Succ acc\` to see a shrunk counterexample!
accPlus :: Nat -> Nat -> Nat
accPlus m n = go m n
  where
    go Zero acc     = acc
    go (Succ k) acc = go k (Succ acc)

totalCfg :: ObsConfig
totalCfg = setMaxSize 12 (setTests 30 totalObsConfig)

unfoldPlusCorrect :: foreach (m n :: Nat) -> unfoldPlus m n :~: plus m n
unfoldPlusCorrect _ _ = obsEq

accPlusCorrect :: foreach (m n :: Nat) -> accPlus m n :~: plus m n
accPlusCorrect _ _ = checkObsEq totalCfg

-- Zero-annotation indexed transport via \`castEq\` and \`usingEq\`:
toAccVec :: foreach (m n :: Nat) -> Vec Int (plus m n) -> Vec Int (accPlus m n)
toAccVec _ _ v = castEq (checkObsEq totalCfg) v

fromAccVec :: foreach (m n :: Nat) -> Vec Int (accPlus m n) -> Vec Int (plus m n)
fromAccVec m n v = usingEq (accPlusCorrect m n) v

-- Guarded precondition + domain override (\`domainVia\` + \`forVar\`):
isEvenInt :: Int -> Bool
isEvenInt n = n \`rem\` 2 == 0

twiceHalfEven :: Int -> Int
twiceHalfEven n
  | isEvenInt n = (n \`quot\` 2) * 2
  | otherwise   = error "twiceHalfEven: odd input"

evenDomain :: ObsDomain Int
evenDomain = domainVia (* 2) (\`quot\` 2)

evenRoundtrip :: foreach (n :: Int) -> (isEvenInt n ~ True) => twiceHalfEven n :~: n
evenRoundtrip n = checkObsEq (forVar n evenDomain totalCfg)

-- Sound projection witness (\`ObsEquivOn\`): exposes only \`flatten (rotateRight t) :~: flatten t\`.
data Tree = Leaf Int | Fork Tree Tree
  deriving (Eq, Show)

flatten :: Tree -> [Int]
flatten (Leaf x)   = [x]
flatten (Fork l r) = flatten l ++ flatten r

rotateRight :: Tree -> Tree
rotateRight (Fork (Fork a b) c) = Fork a (Fork b c)
rotateRight t                   = t

rotatePreservesElems :: foreach (t :: Tree) -> ObsEquivOn flatten (rotateRight t) t
rotatePreservesElems _ = checkObsEqOn totalCfg flatten

rotateElemsEq :: foreach (t :: Tree) -> flatten (rotateRight t) :~: flatten t
rotateElemsEq t = projectEq (rotatePreservesElems t)

sampleAccVec :: [Int]
sampleAccVec = toListVec (fromAccVec 2 1 (toAccVec 2 1 (VCons 10 (VCons 20 (VCons 30 VNil)))))
`,
  },
  {
    id: "four-color",
    label: "Four-Color Theorem (ObsEq)",
    replHint: "fourColorDemo",
    code: `{-# LANGUAGE DependentTypes, ListTuplePuns #-}
{-# OPTIONS_GHC -fplugin=Dependent.Plugin.ObsEq -fplugin-opt=Dependent.Plugin.ObsEq:tests=25 #-}
module Playground where

import Data.Maybe (fromMaybe)
import Data.Type.Equality ((:~:))
import Dependent.ObsEq (ObsConfig, checkObsEq, setMaxSize, totalObsConfig)

graphCfg :: ObsConfig
graphCfg = setMaxSize 5 totalObsConfig

data Color = Red | Green | Blue | Yellow deriving (Eq, Show)

-- Delete \`Yellow\` (3-coloring) to watch GHC shrink to steps = [0] (K4):
palette :: [Color]
palette = [Red, Green, Blue, Yellow]

buildPlanar :: [Int] -> (Int, [(Int, Int)])
buildPlanar steps = go 3 [(0, 1, 2)] [(0, 1), (1, 2), (2, 0)] steps
  where
    go n _     edges []       = (n, edges)
    go n faces edges (k : ks) =
      let idx              = abs k \`mod\` length faces
          (before, rest)   = splitAt idx faces
          ((a, b, c), aft) = case rest of (f : fs) -> (f, fs); [] -> ((0, 1, 2), [])
          faces'           = before ++ [(a, b, n), (b, c, n), (c, a, n)] ++ aft
          edges'           = (a, n) : (b, n) : (c, n) : edges
      in go (n + 1) faces' edges' ks

colorGraph :: Int -> [(Int, Int)] -> Maybe [(Int, Color)]
colorGraph n edges = go 0 []
  where
    go v assigned
      | v == n    = Just (reverse assigned)
      | otherwise = firstJust [go (v + 1) ((v, c) : assigned) | c <- palette, ok v c assigned]
    ok v c assigned =
      all (\\(u, col) -> not (adj u v) || col /= c) assigned
    adj u v = any (\\(x, y) -> (x == u && y == v) || (x == v && y == u)) edges
    firstJust []             = Nothing
    firstJust (Just r  : _)  = Just r
    firstJust (Nothing : rs) = firstJust rs

validColoring :: [Int] -> Bool
validColoring steps =
  let (n, edges) = buildPlanar steps
  in case colorGraph n edges of
    Nothing  -> False
    Just col ->
      length col == n &&
      all (\\(u, v) -> lookup u col /= lookup v col) edges

data FourColorCert (steps :: [Int]) where
  MkFourColor :: [(Int, Color)] -> (validColoring steps :~: True) -> FourColorCert steps

fourColor :: foreach (steps :: [Int]) -> FourColorCert steps
fourColor steps =
  let (n, edges) = buildPlanar steps
      col        = fromMaybe [] (colorGraph n edges)
  in MkFourColor col (checkObsEq graphCfg)

colorPlanar :: [Int] -> [(Int, Color)]
colorPlanar steps = case fourColor steps of MkFourColor col _ -> col

fourColorDemo :: ([(Int, Color)], [(Int, Color)])
fourColorDemo = (colorPlanar [0], colorPlanar [0, 1, 2, 0])
`,
  },
  {
    id: "eqsat-proofs",
    label: "EqSat Proof Search & Insertion (EqSat)",
    replHint: "sampleReassocVec",
    code: `{-# LANGUAGE DataKinds, DependentTypes, GADTs, ListTuplePuns #-}
{-# OPTIONS_GHC -fplugin=Dependent.Plugin.EqSat -fplugin-opt=Dependent.Plugin.EqSat:strict-fc #-}
module Playground where

import Data.Nat.Dependent (Nat (..), plus (..))
import Data.Type.Equality ((:~:) (Refl))
import Data.Vec.Dependent (Vec (..), toListVec)
import Dependent.EqSat (EqSatLaw (..), castEqSat, eqSat)

plusZeroR :: foreach (m :: Nat) -> plus m Zero :~: m
plusZeroR Zero     = Refl
plusZeroR (Succ m) = case plusZeroR m of Refl -> Refl

plusSuccR :: foreach (m :: Nat) (n :: Nat) -> plus m (Succ n) :~: Succ (plus m n)
plusSuccR Zero     _ = Refl
plusSuccR (Succ m) n = case plusSuccR m n of Refl -> Refl

plusAssoc :: foreach (m :: Nat) (n :: Nat) (k :: Nat) -> plus (plus m n) k :~: plus m (plus n k)
plusAssoc Zero     _ _ = Refl
plusAssoc (Succ m) n k = case plusAssoc m n k of Refl -> Refl

plusComm :: foreach (m :: Nat) (n :: Nat) -> plus m n :~: plus n m
plusComm Zero     n = case plusZeroR n of Refl -> Refl
plusComm (Succ m) n = case (plusComm m n, plusSuccR n m) of (Refl, Refl) -> Refl

lawPlusAssoc :: EqSatLaw (foreach (m :: Nat) (n :: Nat) (k :: Nat) -> plus (plus m n) k :~: plus m (plus n k))
lawPlusAssoc = EqSatLaw plusAssoc

lawPlusComm :: EqSatLaw (foreach (m :: Nat) (n :: Nat) -> plus m n :~: plus n m)
lawPlusComm = EqSatLaw plusComm

-- Click Check & Load in GHCi, then click the synthesized proof chip to insert
-- the 3-step ProofTree term directly over _ (compiles standalone without EqSat!):
reassocVec ::
  foreach (n :: Nat) (m :: Nat) (k :: Nat) ->
  Vec a (plus n (plus m k)) ->
  Vec a (plus (plus k n) m)
reassocVec n m k v = _

-- Or discharge automatically with zero UnivCo via castEqSat / eqSat:
givenPlusLaw ::
  foreach (n :: Nat) (m :: Nat) (k :: Nat) ->
  (plus n m ~ k) =>
  plus (Succ m) n :~: Succ k
givenPlusLaw _ _ _ = eqSat

sampleReassocVec :: [Int]
sampleReassocVec =
  toListVec (reassocVec (Succ Zero) (Succ Zero) (Succ Zero) (VCons 10 (VCons 20 (VCons 30 VNil))))
`,
  },
  {
    id: "refined",
    label: "Native Liquid Types + Z3 (dependent-refined)",
    replHint: "demoRefined",
    code: `{-# LANGUAGE DataKinds, DependentTypes, ListTuplePuns, TypeOperators #-}
{-# OPTIONS_GHC -fplugin=Dependent.Plugin.Refined #-}
module Playground where

import Data.Type.Equality ((:~:) (Refl))
import Dependent.Refined
import GHC.Matchability (U)
import GHC.Num.Integer (integerLe, integerSub)

-- 1. Implicit refinement subtyping and path-sensitive branching:
safeDiv :: Integer -> foreach (y :: Integer) -> (Valid (y ./= 0)) => Integer
safeDiv x y = x \`div\` y

divByPositive :: Integer -> foreach (y :: Integer) -> (Valid (y .> 0)) => Integer
divByPositive x y = safeDiv x y

safeDivOrZero :: Integer -> foreach (y :: Integer) -> Integer
safeDivOrZero x y = decide (y .> 0) (safeDiv x y) 0

posList :: [Integer :| (.> 0)]
posList = [refine 1, refine 2, refine 42]

widenToNonNeg :: (Integer :| (.> 0)) -> (Integer :| (.>= 0))
widenToNonNeg = weaken

-- 2. Pure typeEvalPlugin predicate algebra (bare Refl, zero Z3 call):
andIdem :: forall (p :: Bool). And p p :~: p
andIdem = Refl

doubleNot :: forall (p :: Bool). Not (Not p) :~: p
doubleNot = Refl

subRefl :: forall a (p :: a %U -> Bool). Sub a p p :~: 'True
subRefl = Refl

-- 3. Z3 SMT equalities and honest 64-bit BitVec overflow checking:
addCommProof :: foreach (x :: Integer) -> foreach (y :: Integer) -> (x .+ y) :~: (y .+ x)
addCommProof _ _ = bySmt

-- Try removing \`ltInt x 100\` to catch 64-bit Int overflow (#x7fffffffffffffff):
intSafeBound ::
  foreach (x :: Int) ->
  (Valid (And (geInt x 0) (ltInt x 100))) =>
  Int :| (\\r -> gtInt r 0)
intSafeBound x = refine (addInt x 1)

-- 4. Core Horn / liquid-fixpoint loop-invariant inference on unannotated recursion:
-- Try changing \`acc + 1\` to \`acc - 1\` to watch Core Horn reject the loop!
countUp ::
  foreach (n :: Integer) ->
  (Valid (n .>= 0)) =>
  Integer ->
  Integer :| (.>= 0)
countUp n acc0 =
  refineChc (go (if acc0 >= 0 then acc0 else 0) n)
  where
    go acc k =
      if k <= 0
        then acc
        else go (acc + 1) (k - 1)

countUpFrom ::
  foreach (acc0 :: Integer) ->
  Integer ->
  Integer :| (\\r -> r .>= acc0)
countUpFrom acc0 n =
  refineChc (go acc0 n)
  where
    go acc k =
      if k <= 0
        then acc
        else go (acc + 1) (k - 1)

-- 5. Wave 17 totalityCheckPlugin: Z3 proves Integer countdown terminates:
{-# TOTAL countdown #-}
countdown :: Integer -> Integer
countdown n
  | integerLe n 0 = 0
  | otherwise     = countdown (integerSub n 1)

demoRefined :: (Integer, Int, Integer)
demoRefined =
  ( safeDivOrZero 42 7
  , unrefine (intSafeBound 41)
  , unrefine (countUp 5 0) + unrefine (countUpFrom 10 3) + countdown 5
  )
`,
  },
  {
    id: "productivity",
    label: "Guarded Stream Productivity (Productivity)",
    replHint: "demoStreams",
    code: `{-# OPTIONS_GHC -fplugin=Dependent.Plugin.Productivity -fplugin-opt=Dependent.Plugin.Productivity:whole:ones -fplugin-opt=Dependent.Plugin.Productivity:whole:alternating #-}
module ProductivityPlayground where

data Stream a = Cell a (Stream a)

{-# NOINLINE ones #-}
ones :: Stream Bool
ones = Cell True ones

{-# NOINLINE alternating #-}
alternating :: Stream Bool
alternating = Cell True alternate

{-# NOINLINE alternate #-}
alternate :: Stream Bool
alternate = Cell False alternating

-- Try changing -fplugin-opt above to whole:badHead or spine:aliasCycle!
{-# NOINLINE badHead #-}
badHead :: Stream Bool
badHead = Cell undefined badHead

{-# NOINLINE aliasCycle #-}
aliasCycle :: Stream Bool
aliasCycle = aliasCycle

takeS :: Int -> Stream a -> [a]
takeS n _ | n <= 0  = []
takeS n (Cell x xs) = x : takeS (n - 1) xs

demoStreams :: ([Bool], [Bool])
demoStreams = (takeS 4 ones, takeS 6 alternating)
`,
  },
  {
    id: "sized-mergesort",
    label: "Sized MergeSort & Rose Trees (-XSizedTypes)",
    replHint: "demoSized",
    code: `{-# LANGUAGE DependentTypes, SizedTypes, ScopedTypeVariables, TypeApplications, GADTs, RankNTypes #-}
module SizedMergeSortPlayground where

import GHC.Size

-- 1. Size-indexed lists: \`split\` preserves the size bound \`i\` across call
--    boundaries, so \`mergeSort\` satisfies \`{-# TOTAL #-}\` where plain SCT fails.
data SList (i :: Size) a where
  SNil  :: forall (i :: Size) a. SList i a
  SCons :: forall (i :: Size) (j :: Size) a. (j <# i) => a -> SList j a -> SList i a

{-# TOTAL split #-}
split :: forall (i :: Size) a. SList i a -> (SList i a, SList i a)
split SNil = (SNil, SNil)
split (SCons @_ @j x SNil) = (SCons @i @j x SNil, SNil)
split (SCons @_ @j x (SCons @_ @k y xs)) =
  let (l, r) = split @k xs
  in (SCons @i @k x l, SCons @i @k y r)

{-# TOTAL merge #-}
merge :: Ord a => [a] -> [a] -> [a]
merge [] ys = ys
merge xs [] = xs
merge (x:xs) (y:ys)
  | x <= y    = x : merge xs (y:ys)
  | otherwise = y : merge (x:xs) ys

{-# TOTAL mergeSort #-}
mergeSort :: forall (i :: Size) a. Ord a => SList i a -> [a]
mergeSort SNil           = []
mergeSort (SCons x SNil) = [x]
mergeSort (SCons @_ @j x (SCons @_ @k y xs)) =
  let (l, r) = split @k xs
  in merge (mergeSort @j (SCons @j @k x l))
           (mergeSort @j (SCons @j @k y r))

data SomeSList a where
  SomeSList :: forall (i :: Size) a. SList i a -> SomeSList a

toSized :: [a] -> SomeSList a
toSized []     = SomeSList @Size0 SNil
toSized (x:xs) = case toSized xs of
  SomeSList @j ys -> SomeSList @(SizeUp j) (SCons @(SizeUp j) @j x ys)

sortList :: Ord a => [a] -> [a]
sortList xs = case toSized xs of
  SomeSList @i sxs -> mergeSort @i sxs

-- 2. Higher-order recursion over rose trees through ordinary \`map\` and \`filter\`:
data Rose (i :: Size) a where
  RNode :: forall (i :: Size) (j :: Size) a. (j <# i) => a -> [Rose j a] -> Rose i a

{-# TOTAL sumInt #-}
sumInt :: [Int] -> Int
sumInt []     = 0
sumInt (x:xs) = x + sumInt xs

{-# TOTAL roseSize #-}
roseSize :: forall (i :: Size) a.
            (forall (k :: Size). Rose k a -> Bool) -> Rose i a -> Int
roseSize keep (RNode @_ @j _ ts) =
  1 + sumInt (map (roseSize @j keep) (filter (keep @j) ts))

roseRoot :: Rose i a -> a
roseRoot (RNode x _) = x

sampleRose :: Rose (SizeUp (SizeUp Size0)) Int
sampleRose =
  let leaf :: forall (i :: Size). Int -> Rose (SizeUp i) Int
      leaf x = RNode @(SizeUp i) @i x []
  in RNode @(SizeUp (SizeUp Size0)) @(SizeUp Size0) 10
       [leaf @Size0 20, leaf @Size0 30, leaf @Size0 40]

demoSized :: ([Int], Int)
demoSized =
  ( sortList [5, 2, 8, 1, 9, 3, 7, 4, 6]
  , roseSize (\\t -> roseRoot t >= 30) sampleRose
  )
`,
  },
  {
    id: "sized-streams",
    label: "Sized Streams, fibs & Coinduction (-XSizedTypes)",
    replHint: "demoStreams",
    code: `{-# LANGUAGE DataKinds, DependentTypes, SizedTypes, ScopedTypeVariables, TypeApplications, GADTs, TypeOperators, MagicHash #-}
module SizedStreamsPlayground where

import Data.Type.Equality ((:~:) (..))
import GHC.Exts (Int (..), (+#))
import GHC.Size

-- 1. Coinductive streams over ExtSize / Infty with call-by-need Delayed thunks:
{-# COINDUCTIVE Stream #-}
data Stream (s :: ExtSize) a = SCons
  { shead :: a
  , stail :: Delayed s (\\j -> Stream (Fin j) a)
  }

{-# TOTAL addInt #-}
addInt :: Int -> Int -> Int
addInt (I# a) (I# b) = I# (a +# b)

{-# TOTAL tailS #-}
tailS :: forall (s :: ExtSize) (j :: Size) a. (j <# s) => Stream s a -> Stream (Fin j) a
tailS s = force @s @j (stail s)

{-# TOTAL tailInf #-}
tailInf :: forall a. Stream Infty a -> Stream Infty a
tailInf s = closeCo @(\\t -> Stream t a) (\\ @i -> force @Infty @i (stail s))

{-# TOTAL zipWithS #-}
zipWithS :: forall (s :: ExtSize) a b c.
            (a -> b -> c) -> Stream s a -> Stream s b -> Stream s c
zipWithS f xs ys = SCons
  (f (shead xs) (shead ys))
  (delay @s (\\ @j -> zipWithS @(Fin j) f (tailS @s @j xs) (tailS @s @j ys)))

{-# TOTAL fibsIntAt #-}
fibsIntAt :: forall (i :: Size). Stream (Fin i) Int
fibsIntAt = SCons (I# 0#) (delay @(Fin i) (\\ @j ->
              SCons (I# 1#) (delay @(Fin j) (\\ @k ->
                zipWithS @(Fin k) addInt (fibsIntAt @k) (tailS @(Fin j) @k (fibsIntAt @j))))))

{-# TOTAL fibsInt #-}
fibsInt :: Stream Infty Int
fibsInt = closeCo @(\\t -> Stream t Int) (\\ @i -> fibsIntAt @i)

fibsBigAt :: forall (i :: Size). Stream (Fin i) Integer
fibsBigAt = SCons 0 (delay @(Fin i) (\\ @j ->
              SCons 1 (delay @(Fin j) (\\ @k ->
                zipWithS @(Fin k) (+) (fibsBigAt @k) (tailS @(Fin j) @k (fibsBigAt @j))))))

fibsBig :: Stream Infty Integer
fibsBig = closeCo @(\\t -> Stream t Integer) (\\ @i -> fibsBigAt @i)

-- Implicit contravariant narrowing: Stream Infty a -> Stream (Fin i) a:
{-# TOTAL narrowStream #-}
narrowStream :: forall (i :: Size) a. Stream Infty a -> Stream (Fin i) a
narrowStream s = s

-- Uncomment to watch GHC reject non-productive \`evens\` [GHC-05617] or \`Infty <# Infty\` [GHC-83865]:
-- evens :: forall (i :: Size) a. Stream (Fin i) a -> Stream (Fin i) a
-- evens s = SCons (shead s) (delay @(Fin i) (\\ @j -> evens @j (tailS @(Fin j) @j (tailS @(Fin i) @j s))))
-- badInfty :: (Infty <# Infty) => Bool
-- badInfty = True

-- 2. Composed coinductive proofs ("coinduction up-to"):
{-# COINDUCTIVE UStream #-}
data UStream a = USCons a (UStream a)

{-# TOTAL ushead #-}
ushead :: UStream a -> a
ushead (USCons x _) = x

{-# TOTAL ustail #-}
ustail :: UStream a -> UStream a
ustail (USCons _ xs) = xs

{-# TOTAL transEq #-}
transEq :: (a :~: b) -> (b :~: c) -> (a :~: c)
transEq Refl Refl = Refl

{-# COINDUCTIVE Bisim #-}
data Bisim (i :: Size) a (xs :: UStream a) (ys :: UStream a) = Bisim
  { headEq    :: ushead xs :~: ushead ys
  , tailBisim :: Delayed i (\\j -> Bisim j a (ustail xs) (ustail ys))
  }

{-# TOTAL bisimRefl #-}
bisimRefl :: forall (i :: Size) a (xs :: UStream a). Bisim i a xs xs
bisimRefl = Bisim Refl (delay (\\ @j -> bisimRefl @j))

{-# TOTAL bisimTrans #-}
bisimTrans :: forall (i :: Size) a (xs :: UStream a) (ys :: UStream a) (zs :: UStream a).
              Bisim i a xs ys -> Bisim i a ys zs -> Bisim i a xs zs
bisimTrans (Bisim eq1 tl1) (Bisim eq2 tl2) =
  Bisim (transEq eq1 eq2)
        (delay (\\ @j -> bisimTrans @j (force @i @j tl1) (force @i @j tl2)))

takeInf :: Int -> Stream Infty a -> [a]
takeInf n _ | n <= 0 = []
takeInf n s          = shead s : takeInf (n - 1) (tailInf s)

nthInf :: Int -> Stream Infty a -> a
nthInf 0 s = shead s
nthInf n s = nthInf (n - 1) (tailInf s)

-- O(n) call-by-need sharing via Delayed computes fib 100 instantaneously:
demoStreams :: ([Int], Integer)
demoStreams = (takeInf 12 fibsInt, nthInf 100 fibsBig)
`,
  },
  {
    id: "logical-types",
    label: "Logical Types (-XLogicalTypes, System DE [WIP])",
    replHint: "demoLogical",
    code: `{-# LANGUAGE DependentTypes, LogicalTypes, ScopedTypeVariables, TypeApplications, TypeOperators #-}
module LogicalTypesPlayground where

-- DISCLAIMER: -XLogicalTypes is an experimental System DE prototype.
-- Our implementation may not be sound yet — do not rely on it for formal
-- verification or security-critical guarantees!

import Data.Nat.Dependent (Nat (..), plus (..))
import Data.Proxy (Proxy (..))
import Data.Type.Equality ((:~:) (Refl))
import Data.Void (Void)
import GHC.TerminationMode (reflectEq)

-- %L requires the caller to supply a checked logical (finite) argument:
truth :: Bool %L -> Bool
truth x = if x then True else False

forward :: Bool %L -> Bool
forward x = truth x

-- Logical arrows require a variable parameter before matching:
optionalFlag :: Maybe Bool %L -> Bool
optionalFlag flag = case flag of
  Nothing -> False
  Just b  -> b

selectedOptional :: Bool %L -> Bool
selectedOptional flag =
  optionalFlag (case if flag then Just flag else Just False of
    Just v  -> Just v
    Nothing -> Nothing)

-- Combining -XLogicalTypes with -XDependentTypes retained foreach binders:
plusZeroLogical :: foreach (n %L :: Nat) -> plus n Zero :~: n
plusZeroLogical Zero     = Refl
plusZeroLogical (Succ k) = case plusZeroLogical k of Refl -> Refl

-- Checked equality reflection inside a GADT branch:
reflectPlusZero :: forall (n :: Nat). (plus n Zero :~: n) -> Proxy (plus n Zero) -> Proxy n
reflectPlusZero proof px = case proof of
  Refl -> reflectEq (Refl :: plus n Zero :~: n) px

erasedOptional :: forall (flag %L :: Maybe Bool). Proxy flag
erasedOptional = Proxy

-- Uncomment any line below and press Ctrl/Cmd+Enter to see %L rejections:
-- badProg  x = truth x             -- [GHC-89317] programmatic arg in %L
-- badUndef   = truth undefined     -- [GHC-89317] undefined in %L
-- data Bad   = MkBad (Bad -> Void)
-- badData  x = reflectEq (Refl :: Bad :~: Bad) x  -- [GHC-93017] non-positive type in %L

demoLogical :: (Bool, Bool, Bool, Proxy ('Just 'True))
demoLogical =
  ( forward True
  , selectedOptional True
  , selectedOptional False
  , erasedOptional @('Just 'True)
  )
`,
  },
  {
    id: "neg",
    label: "Type Error (2 + 2 = 5)",
    replHint: ":k! plus 2 2",
    code: `{-# LANGUAGE DependentTypes #-}
module Playground where

import Data.Nat.Dependent (Nat (..), plus (..))
import Data.Type.Equality ((:~:) (Refl))

-- GHC rejects this false proof with [GHC-83865] (4 /= 5):
bogus :: plus 2 2 :~: 5
bogus = Refl
`,
  },
  {
    id: "curry-paradox",
    label: "Totality Warning (Curry's Paradox)",
    replHint: "twoPlusTwoIsFive",
    code: `{-# LANGUAGE DependentTypes #-}
{-# OPTIONS_GHC -Wnon-total #-}
module Playground where

import Data.Nat.Dependent (Nat (..), type (+))
import Data.Type.Equality.Dependent ((:~:) (Refl))
import Data.Void (Void, absurd)

-- Curry's paradox (TharkunAB/dependent-ghc#4): a non-strictly-positive datatype inhabits
-- Void without explicit recursion. GHC flags this with -Wnon-positive-datatypes
-- and -Wnon-total-bindings (change -Wnon-total to -Werror=non-total to reject it).
data Bad = MkBad (Bad -> Void)

{-# NOINLINE selfApp #-}
selfApp :: Bad -> Void
selfApp b = case b of MkBad f -> f b

boom :: Void
boom = selfApp (MkBad selfApp)

twoPlusTwoIsFive :: (2 + 2 :: Nat) :~: 5
twoPlusTwoIsFive = absurd boom

-- The true negation also checks, yet System FC stays type-safe at runtime:
-- ignore the warning and evaluate \`twoPlusTwoIsFive\` (or \`boom\`) at ghci>
-- below to watch it diverge instead of ever fabricating a bogus Refl!
twoPlusTwoIsNotFive :: ((2 + 2 :: Nat) :~: 5) -> Void
twoPlusTwoIsNotFive r = case r of {}
`,
  },
];

const GHC_ISSUE_NEW_URL = "https://github.com/TharkunAB/dependent-ghc/issues/new";
const MAX_GH_ISSUE_URL_LEN = 7200;

function markdownFenceFor(text) {
  let maxRun = 2;
  const matches = String(text || "").match(/`+/g);
  if (matches) {
    for (const m of matches) {
      if (m.length > maxRun) maxRun = m.length;
    }
  }
  return "`".repeat(maxRun + 1);
}

function copyTextToClipboard(text) {
  if (navigator.clipboard?.writeText) {
    return navigator.clipboard.writeText(text).catch(() => copyTextFallback(text));
  }
  return Promise.resolve(copyTextFallback(text));
}

function copyTextFallback(text) {
  try {
    const ta = document.createElement("textarea");
    ta.value = text;
    ta.setAttribute("readonly", "");
    ta.style.position = "fixed";
    ta.style.top = "-9999px";
    document.body.appendChild(ta);
    ta.select();
    document.execCommand("copy");
    document.body.removeChild(ta);
  } catch {
    // Ignore clipboard failure in restricted contexts.
  }
}

function buildGhcIssueReport({
  code,
  outputText,
  statusText,
  ghcRev,
  rootfsUrl,
  pageUrl,
  presetLabel,
  flags,
}) {
  const cleanCode = String(code || "").replace(/\s+$/, "");
  const cleanOut = String(outputText || "").trim();
  const rev = ghcRev ? String(ghcRev).trim() : "";
  const rootfsName = rootfsUrl
    ? String(rootfsUrl).split("?")[0].split("/").pop() || rootfsUrl
    : "unknown";

  // Build a concise default title from the diagnostic or panic if present.
  let title = presetLabel
    ? `Playground issue (${presetLabel})`
    : "Dependent Haskell Playground issue";
  const panicMatch = cleanOut.match(/(?:panic!|the 'impossible' happened)[^\n]*/i);
  const codeMatch = cleanOut.match(/\[(GHC-\d+)\]/);
  if (panicMatch) {
    title = `Wasm GHC panic: ${panicMatch[0].trim()}`;
  } else if (codeMatch) {
    const firstMsgLine = cleanOut
      .split("\n")
      .map((l) => l.trim())
      .find((l) => l && !l.startsWith("/tmp/") && !l.startsWith("|") && !/^\d+\s*\|/.test(l));
    title = firstMsgLine
      ? `${codeMatch[1]}: ${firstMsgLine.replace(/^•\s*/, "")}`
      : `Unexpected ${codeMatch[1]} in Playground`;
  }
  if (title.length > 90) title = `${title.slice(0, 87)}...`;

  const revLine = rev
    ? `\`${rev}\` (https://github.com/TharkunAB/dependent-ghc/commit/${rev})`
    : "unknown";
  const metaLines = [
    `- **GHC commit (\`current\`):** ${revLine}`,
    `- **Wasm rootfs:** \`${rootfsName}\``,
    `- **Playground URL:** ${pageUrl}`,
    ...(flags ? [`- **Flags:** \`${flags}\``] : []),
    ...(statusText ? [`- **Status:** ${statusText}`] : []),
  ];

  const formatBody = (c, o, truncatedNote = "") => {
    const cFence = markdownFenceFor(c);
    const oFence = markdownFenceFor(o);
    return [
      "### Compiler / Wasm build",
      ...metaLines,
      "",
      "### Code",
      `${cFence}haskell`,
      c || "-- (empty)",
      cFence,
      "",
      "### Error / output",
      oFence,
      o || "(not run yet)",
      oFence,
      ...(truncatedNote ? ["", truncatedNote] : []),
      "",
      "### Expected behavior",
      "<!-- Describe what you expected GHC to do instead. -->",
    ].join("\n");
  };

  const markdown = formatBody(cleanCode, cleanOut);
  const makeUrl = (bodyStr) =>
    `${GHC_ISSUE_NEW_URL}?title=${encodeURIComponent(title)}&body=${encodeURIComponent(bodyStr)}`;

  let url = makeUrl(markdown);
  if (url.length > MAX_GH_ISSUE_URL_LEN) {
    const truncNote =
      "*(Code or output was truncated to fit GitHub's URL limit; the full report has been copied to your clipboard -- paste it here.)*";
    let cLim = Math.min(cleanCode.length, 1800);
    let oLim = Math.min(cleanOut.length, 1400);
    for (let i = 0; i < 6; i++) {
      const cShort =
        cleanCode.length > cLim ? `${cleanCode.slice(0, cLim)}\n-- ... (truncated)` : cleanCode;
      const oShort =
        cleanOut.length > oLim ? `${cleanOut.slice(0, oLim)}\n... (truncated)` : cleanOut;
      url = makeUrl(formatBody(cShort, oShort, truncNote));
      if (url.length <= MAX_GH_ISSUE_URL_LEN) break;
      cLim = Math.floor(cLim * 0.65);
      oLim = Math.floor(oLim * 0.65);
    }
  }

  return { title, markdown, url };
}

function mountStandalonePlayground(mountEl, client, uiState) {
  mountEl.innerHTML = "";
  const rawHash = window.location.hash ? window.location.hash.slice(1) : "";
  const urlPreset =
    new URLSearchParams(window.location.search).get("preset") ||
    (rawHash.startsWith("preset=")
      ? rawHash.slice("preset=".length)
      : rawHash || null);
  let activePreset =
    PLAYGROUND_PRESETS.find((p) => p.id === urlPreset) || PLAYGROUND_PRESETS[0];

  const presetBar = document.createElement("div");
  presetBar.className = "plfh-preset-bar";
  const presetBtns = new Map();

  const editor = createAgdaEditor({
    initialValue: activePreset.code,
    rows: 16,
    extraClass: "plfh-playground-editor",
  });

  const replInput = document.createElement("input");
  replInput.type = "text";
  replInput.className = "plfh-wasm-repl-input";
  replInput.placeholder = `Try ${activePreset.replHint}, :browse Prelude.Dependent, :t ..., or :k! plus 2 3`;
  replInput.setAttribute("aria-label", "Playground GHCi prompt");

  const selectPreset = (preset, updateHash = false) => {
    activePreset = preset;
    editor.value = preset.code;
    replInput.placeholder = `Try ${preset.replHint}, :browse Prelude.Dependent, :t ..., or :k! plus 2 3`;
    for (const [id, btn] of presetBtns.entries()) {
      btn.classList.toggle("plfh-preset-btn--active", id === preset.id);
    }
    if (updateHash && window.history && window.history.replaceState) {
      window.history.replaceState(null, "", `#preset=${encodeURIComponent(preset.id)}`);
    }
  };

  for (const preset of PLAYGROUND_PRESETS) {
    const btn = document.createElement("button");
    btn.type = "button";
    btn.className = "plfh-preset-btn";
    btn.textContent = preset.label;
    btn.addEventListener("click", () => selectPreset(preset, true));
    presetBtns.set(preset.id, btn);
    presetBar.append(btn);
  }
  selectPreset(activePreset, false);

  const toolbar = document.createElement("div");
  toolbar.className = "plfh-wasm-toolbar";

  const checkBtn = document.createElement("button");
  checkBtn.type = "button";
  checkBtn.className = "plfh-wasm-btn plfh-wasm-check";
  checkBtn.textContent = "Check & Load in GHCi";

  const resetBtn = document.createElement("button");
  resetBtn.type = "button";
  resetBtn.className = "plfh-wasm-btn plfh-wasm-reset";
  resetBtn.textContent = "Reset Example";
  resetBtn.addEventListener("click", () => {
    editor.value = activePreset.code;
  });

  const refineLabel = document.createElement("label");
  refineLabel.className = "plfh-refinement-toggle";
  refineLabel.title =
    "Enable Dependent Haskell refinement hole fits & subgoal splitting (on by default under -XDependentTypes)";
  const refineCheckbox = document.createElement("input");
  refineCheckbox.type = "checkbox";
  refineCheckbox.checked = uiState.refinementFits;
  refineCheckbox.addEventListener("change", () => {
    uiState.refinementFits = refineCheckbox.checked;
  });
  refineLabel.append(refineCheckbox, document.createTextNode(" Refinement fits"));

  const proofLabel = document.createElement("label");
  proofLabel.className = "plfh-refinement-toggle";
  proofLabel.title =
    "Enable Dependent.Plugin.ProofSearch (-fplugin=Dependent.Plugin.ProofSearch) for congruence/transitivity subgoal refinements & bounded proof search";
  const proofCheckbox = document.createElement("input");
  proofCheckbox.type = "checkbox";
  proofCheckbox.checked = uiState.proofSearch;
  proofCheckbox.addEventListener("change", () => {
    uiState.proofSearch = proofCheckbox.checked;
  });
  proofLabel.append(proofCheckbox, document.createTextNode(" ProofSearch plugin"));

  const statusSpan = document.createElement("span");
  statusSpan.className = "plfh-wasm-status";
  statusSpan.textContent = "Loads Dependent GHCi (Wasm) on first run";

  const reportBtn = document.createElement("a");
  reportBtn.className = "plfh-wasm-btn plfh-wasm-report";
  reportBtn.href = GHC_ISSUE_NEW_URL;
  reportBtn.target = "_blank";
  reportBtn.rel = "noopener noreferrer";
  reportBtn.textContent = "Report issue";
  reportBtn.title =
    "Copy the current code, compiler output, and Wasm GHC commit hash, and open a pre-filled issue on TharkunAB/dependent-ghc";

  toolbar.append(checkBtn, resetBtn, reportBtn, refineLabel, proofLabel, statusSpan);

  const holePanel = document.createElement("div");
  holePanel.className = "plfh-hole-panel";
  holePanel.hidden = true;

  const output = document.createElement("pre");
  output.className = "plfh-wasm-output";
  output.hidden = true;

  let reportFeedbackTimer = null;
  const buildCurrentIssue = () =>
    buildGhcIssueReport({
      code: editor.value,
      outputText: output.hidden ? "" : output.textContent,
      statusText: output.hidden ? "" : statusSpan.textContent,
      ghcRev: client.ghcRev,
      rootfsUrl: client.rootfsUrl,
      pageUrl: window.location.href,
      presetLabel: activePreset?.label || null,
      flags: refinementExtraGhcArgs(uiState),
    });

  const syncReportHref = () => {
    const report = buildCurrentIssue();
    reportBtn.href = report.url;
    return report;
  };
  reportBtn.addEventListener("mouseenter", syncReportHref);
  reportBtn.addEventListener("focus", syncReportHref);
  reportBtn.addEventListener("click", () => {
    const report = syncReportHref();
    copyTextToClipboard(report.markdown);
    reportBtn.textContent = "Copied & opening...";
    if (reportFeedbackTimer) clearTimeout(reportFeedbackTimer);
    reportFeedbackTimer = setTimeout(() => {
      reportBtn.textContent = "Report issue";
      reportFeedbackTimer = null;
    }, 2500);
  });

  const replRow = document.createElement("form");
  replRow.className = "plfh-wasm-repl";

  const promptLabel = document.createElement("span");
  promptLabel.className = "plfh-wasm-prompt";
  promptLabel.textContent = "ghci>";

  const replBtn = document.createElement("button");
  replBtn.type = "submit";
  replBtn.className = "plfh-wasm-btn plfh-wasm-eval";
  replBtn.textContent = "Eval";

  replRow.append(promptLabel, replInput, replBtn);

  mountEl.append(presetBar, toolbar, editor.root, holePanel, output, replRow);

  client.onProgress((p) => {
    const msg = formatProgress(p);
    if (msg) statusSpan.textContent = msg;
  });

  const runCheck = async () => {
    const rawCode = editor.value.trim();
    if (!rawCode) return;
    checkBtn.disabled = true;
    holePanel.hidden = true;
    editor.setChecking();
    statusSpan.textContent = client.booted
      ? "Checking..."
      : "Starting Dependent GHCi Wasm...";
    const res = await client.checkBlock({
      code: editor.value,
      chapterModule: null,
      extraGhcArgs: refinementExtraGhcArgs(uiState),
    });
    checkBtn.disabled = false;
    output.hidden = false;
    const combined = [res.stderr, res.stdout].filter(Boolean).join("\n");
    const hasHoles = !res.ok && combined.includes("Found hole:");
    const hasWarnings = res.ok && hasGhcWarnings(combined);
    const lineOffset = res.lineOffset ?? null;
    output.dataset.state = res.ok
      ? hasWarnings
        ? "warn"
        : "ok"
      : hasHoles
        ? "warn"
        : "err";
    statusSpan.textContent = res.ok
      ? hasWarnings
        ? `Warning ⚠ (${res.elapsedMs} ms)`
        : `Checked & loaded (${res.elapsedMs} ms)`
      : hasHoles
        ? `Typed hole(s) found (${res.elapsedMs} ms)`
        : `Type error (${res.elapsedMs} ms)`;
    output.textContent =
      combined ||
      (res.ok
        ? "Ok, module typechecked and loaded into GHCi (-XDependentTypes)."
        : res.status);
    if (res.ok) {
      editor.setVerified({
        holes: [],
        warnings: hasWarnings ? parseWarningSpans(combined, lineOffset) : [],
        hasWarnings,
        lineOffset,
        semanticTokens: res.semanticTokens ?? null,
      });
    } else if (hasHoles) {
      const parsedHoles = parseTypedHoles(combined);
      editor.setVerified({ holes: parsedHoles, lineOffset });
      renderHolePanel(holePanel, combined, {
        code: editor.value,
        lineOffset,
        onFill: (hole, fitExpr) => {
          editor.value = applyHoleFit(editor.value, hole, fitExpr, lineOffset);
          editor.focus();
          runCheck();
        },
        onSplit: (hole, split) => {
          editor.value = applyCaseSplit(editor.value, hole, split, lineOffset);
          editor.focus();
          runCheck();
        },
      });
    } else {
      editor.setErrors({
        errors: parseErrorSpans(combined, lineOffset),
        lineOffset,
      });
    }
  };

  checkBtn.addEventListener("click", runCheck);
  wireEditorKeys(editor.textarea, runCheck);

  replRow.addEventListener("submit", async (ev) => {
    ev.preventDefault();
    const line = replInput.value.trim();
    if (!line) return;
    replBtn.disabled = true;
    statusSpan.textContent = client.booted
      ? "Evaluating..."
      : "Starting Dependent GHCi Wasm...";
    const res = await client.repl(line, null);
    replBtn.disabled = false;
    output.hidden = false;
    output.dataset.state = res.ok ? "ok" : "err";
    statusSpan.textContent = res.ok
      ? `Done (${res.elapsedMs} ms)`
      : res.status === "ERR:timeout"
        ? `Diverged / timed out (${res.elapsedMs} ms)`
        : `Error (${res.elapsedMs} ms)`;
    const text = [res.stdout, res.stderr].filter(Boolean).join("\n");
    output.textContent = `ghci> ${line}\n${text}`;
  });
}

function mountShowcaseBar(mountEl, client, uiState, cardEntries) {
  mountEl.innerHTML = "";
  mountEl.classList.add("plfh-chapter-bar--ready");

  const isSidebar = mountEl.classList.contains("plfh-tour-sidebar-bar");
  const disclosure = mountEl.closest(".tour-sidebar-disclosure");
  const isNarrowTour = () =>
    typeof window.matchMedia === "function" &&
    window.matchMedia("(max-width: 1039px)").matches;
  if (disclosure && isNarrowTour()) {
    disclosure.open = false;
  }

  const acts = [...document.querySelectorAll(".plfh-showcase-act")];
  const completeEntries = cardEntries.filter((e) => !e.isHole);
  const holeEntries = cardEntries.filter((e) => e.isHole);

  const header = document.createElement("div");
  header.className = "plfh-chapter-bar-row";

  const label = document.createElement("span");
  label.className = "plfh-chapter-bar-title";
  const holeSuffix =
    holeEntries.length > 0
      ? ` + ${holeEntries.length} Agda-mode hole${holeEntries.length === 1 ? "" : "s"}`
      : "";
  const barTitle = isSidebar ? "Feature Tour (Wasm):" : "Live Walkthrough (Wasm):";
  label.innerHTML = `<strong>${barTitle}</strong> ${completeEntries.length} runnable modules${holeSuffix}`;

  const actions = document.createElement("div");
  actions.className = "plfh-chapter-bar-actions";

  const checkAllBtn = document.createElement("button");
  checkAllBtn.type = "button";
  checkAllBtn.className = "plfh-wasm-btn plfh-wasm-check";
  checkAllBtn.textContent = `Check All ${completeEntries.length} Modules`;

  const refineLabel = document.createElement("label");
  refineLabel.className = "plfh-refinement-toggle";
  refineLabel.title =
    "Enable general refinement hole fits (-frefinement-level-hole-fits=2 -fabstract-refinement-hole-fits)";
  const refineCheckbox = document.createElement("input");
  refineCheckbox.type = "checkbox";
  refineCheckbox.checked = uiState.refinementFits;
  refineCheckbox.addEventListener("change", () => {
    uiState.refinementFits = refineCheckbox.checked;
  });
  refineLabel.append(refineCheckbox, document.createTextNode(" Refinement fits"));

  const proofLabel = document.createElement("label");
  proofLabel.className = "plfh-refinement-toggle";
  proofLabel.title =
    "Enable Dependent.Plugin.ProofSearch (-fplugin=Dependent.Plugin.ProofSearch)";
  const proofCheckbox = document.createElement("input");
  proofCheckbox.type = "checkbox";
  proofCheckbox.checked = uiState.proofSearch;
  proofCheckbox.addEventListener("change", () => {
    uiState.proofSearch = proofCheckbox.checked;
  });
  proofLabel.append(proofCheckbox, document.createTextNode(" ProofSearch plugin"));

  const statusSpan = document.createElement("span");
  statusSpan.className = "plfh-wasm-status";
  statusSpan.textContent = "Loads Dependent GHCi (Wasm) on demand";

  actions.append(checkAllBtn, refineLabel, proofLabel);
  header.append(label, actions, statusSpan);
  mountEl.append(header);

  const actCheckBtns = [];
  const actJumpBtns = new Map();
  const actCountSpans = new Map();
  const cardOutlineLinks = new Map();

  const updateActProgress = () => {
    for (const actEl of acts) {
      const actId = actEl.id;
      const entries = completeEntries.filter((e) => e.actId === actId);
      const badge = actCountSpans.get(actId);
      if (!badge) continue;
      if (entries.length === 0) {
        badge.textContent = "hole";
        continue;
      }
      const passed = entries.filter((e) => e.passed).length;
      badge.textContent = passed === entries.length ? `✓ ${passed}/${entries.length}` : `${passed}/${entries.length}`;
      badge.classList.toggle("plfh-act-count--done", passed === entries.length);
    }
    for (const [cardId, link] of cardOutlineLinks.entries()) {
      const cardGroup = completeEntries.filter((e) => e.cardId === cardId);
      const allPassed = cardGroup.length > 0 && cardGroup.every((e) => e.passed);
      link.dataset.passed = allPassed ? "1" : "0";
    }
  };

  for (const entry of cardEntries) {
    entry.onPassChange = updateActProgress;
  }

  client.onProgress((p) => {
    if (statusSpan.dataset.active !== "1") return;
    const msg = formatProgress(p);
    if (msg) statusSpan.textContent = msg;
  });

  const setBatchDisabled = (disabled) => {
    checkAllBtn.disabled = disabled;
    for (const b of actCheckBtns) b.disabled = disabled;
  };

  const runBatch = async (entries, desc) => {
    if (entries.length === 0) return;
    setBatchDisabled(true);
    statusSpan.dataset.active = "1";
    const t0 = performance.now();
    let passed = 0;
    let failed = 0;
    for (let i = 0; i < entries.length; i++) {
      statusSpan.textContent = client.booted
        ? `Checking ${desc} (${i + 1}/${entries.length})...`
        : "Starting Dependent GHCi Wasm...";
      const ok = await entries[i].run();
      if (ok) passed++;
      else failed++;
    }
    const elapsedMs = Math.round(performance.now() - t0);
    statusSpan.dataset.active = "0";
    setBatchDisabled(false);
    updateActProgress();
    statusSpan.textContent =
      failed === 0
        ? `All ${passed}/${entries.length} modules verified ✓ (${elapsedMs} ms)`
        : `${passed}/${entries.length} verified, ${failed} failed (${elapsedMs} ms)`;
  };

  if (acts.length > 0) {
    const jumpBar = document.createElement("nav");
    jumpBar.className = "plfh-act-jump-bar";
    jumpBar.setAttribute("aria-label", "Walkthrough sections");

    for (const actEl of acts) {
      const actId = actEl.id;
      const num = actEl.dataset.actNum || "";
      const title = actEl.dataset.actTitle || actId;
      const entries = completeEntries.filter((e) => e.actId === actId);

      const jumpBtn = document.createElement("button");
      jumpBtn.type = "button";
      jumpBtn.className = "plfh-act-jump-btn";
      jumpBtn.dataset.actTarget = actId;

      const numSpan = document.createElement("span");
      numSpan.className = "plfh-act-num";
      numSpan.textContent = `Part ${num}`;

      const titleSpan = document.createElement("span");
      titleSpan.className = "plfh-act-name";
      titleSpan.textContent = title;

      const countSpan = document.createElement("span");
      countSpan.className = "plfh-act-count";
      countSpan.textContent = entries.length > 0 ? `0/${entries.length}` : "hole";

      jumpBtn.append(numSpan, titleSpan, countSpan);
      jumpBtn.addEventListener("click", () => {
        if (disclosure && isNarrowTour()) disclosure.open = false;
        actEl.scrollIntoView({ behavior: "smooth", block: "start" });
      });

      actJumpBtns.set(actId, jumpBtn);
      actCountSpans.set(actId, countSpan);

      if (isSidebar) {
        const partGroup = document.createElement("div");
        partGroup.className = "plfh-tour-part-group";
        partGroup.append(jumpBtn);

        const cardHeadings = [...actEl.querySelectorAll("h3[id]")];
        if (cardHeadings.length > 0) {
          const cardList = document.createElement("ul");
          cardList.className = "plfh-tour-card-list";
          for (const h3 of cardHeadings) {
            const li = document.createElement("li");
            const link = document.createElement("a");
            link.className = "plfh-tour-card-link";
            link.href = `#${h3.id}`;

            let shortText = h3.dataset.shortTitle || "";
            if (!shortText) {
              const clone = h3.cloneNode(true);
              clone.querySelectorAll(".plfh-heading-anchor, .plfh-anchor-alias").forEach((n) => n.remove());
              shortText = clone.textContent.trim();
            }

            const textSpan = document.createElement("span");
            textSpan.textContent = shortText;
            const checkSpan = document.createElement("span");
            checkSpan.className = "plfh-tour-card-check";
            checkSpan.setAttribute("aria-hidden", "true");
            checkSpan.textContent = "✓";

            link.append(textSpan, checkSpan);
            link.addEventListener("click", () => {
              if (disclosure && isNarrowTour()) disclosure.open = false;
            });
            cardOutlineLinks.set(h3.id, link);
            li.append(link);
            cardList.append(li);
          }
          partGroup.append(cardList);
        }
        jumpBar.append(partGroup);
      } else {
        jumpBar.append(jumpBtn);
      }

      // Inject per-section Check button right below the section heading when it has complete modules.
      const heading = actEl.querySelector("h2, h3");
      if (heading && entries.length > 0) {
        const actBar = document.createElement("div");
        actBar.className = "plfh-act-inline-bar";
        const actBtn = document.createElement("button");
        actBtn.type = "button";
        actBtn.className = "plfh-wasm-btn plfh-wasm-edit";
        actBtn.textContent = `Check Part ${num} (${entries.length} module${entries.length === 1 ? "" : "s"})`;
        actBtn.addEventListener("click", () => runBatch(entries, `Part ${num}`));
        actCheckBtns.push(actBtn);
        actBar.append(actBtn);
        heading.insertAdjacentElement("afterend", actBar);
      }
    }

    mountEl.append(jumpBar);
    updateActProgress();

    // Highlight active section in the sticky bar as the reader scrolls.
    if (typeof IntersectionObserver !== "undefined") {
      const observer = new IntersectionObserver(
        (obsEntries) => {
          for (const oe of obsEntries) {
            if (oe.isIntersecting) {
              const id = oe.target.id;
              for (const [k, b] of actJumpBtns.entries()) {
                b.classList.toggle("plfh-act-jump-btn--active", k === id);
              }
            }
          }
        },
        { rootMargin: "-20% 0px -65% 0px", threshold: 0.01 }
      );
      for (const actEl of acts) observer.observe(actEl);
    }
  }

  checkAllBtn.addEventListener("click", () => {
    runBatch(completeEntries, "all modules");
  });
}

export function enhancePlfhPage({
  workerUrl,
  rootfsUrl,
  ghcRev = document.body?.dataset?.plfhGhcRev || null,
  chapterModule = document.body?.dataset?.plfhModule || null,
  selector = "div.sourceCode pre.sourceCode.haskell, pre.plfh-interactive",
} = {}) {
  const client = new PlfhGhciClient({ workerUrl, rootfsUrl, ghcRev });
  const blocks = [...document.querySelectorAll(selector)];
  const chapterCtx = scrapeChapterContext(blocks);

  const uiState = { refinementFits: true, proofSearch: true };
  const standaloneMount = document.getElementById("plfh-standalone-playground");
  if (standaloneMount) {
    mountStandalonePlayground(standaloneMount, client, uiState);
  }
  const chapterMount = document.getElementById("plfh-chapter-playground");
  if (chapterMount && chapterModule) {
    mountChapterBar(chapterMount, client, chapterModule, chapterCtx, uiState);
  }

  const showcaseCardRunners = [];

  blocks.forEach((pre, idx) => {
    const cls = pre.classList;
    if (cls.contains("ignore") || cls.contains("spec") || cls.contains("solution")) {
      return;
    }

    const container = pre.closest("div.sourceCode") || pre;
    if (container.dataset.plfhEnhanced) return;

    const initialCode = pre.textContent;
    if (isModuleHeaderOnly(initialCode)) {
      return;
    }
    container.dataset.plfhEnhanced = "1";

    const isFail = cls.contains("fail");
    const isExercise = cls.contains("exercise");
    const isShowcaseHole =
      pre.dataset.showcaseHole === "1" || container.dataset.showcaseHole === "1";
    const expectedCode = container.dataset.expect || pre.dataset.expect || null;
    const disableProofSearch =
      container.dataset.noProofSearch === "1" || pre.dataset.noProofSearch === "1";
    const verifySpec = container.dataset.verify || pre.dataset.verify || null;
    const verifyEval = container.dataset.verifyEval || pre.dataset.verifyEval || null;
    const verifyFlags = container.dataset.verifyFlags || pre.dataset.verifyFlags || null;
    const verifyImports = container.dataset.verifyImports || pre.dataset.verifyImports || null;
    const verifyHint = container.dataset.verifyHint || pre.dataset.verifyHint || null;
    const blockMod =
      pre.dataset.plfhModule || container.dataset.plfhModule || chapterModule;

    const wrapper = document.createElement("div");
    wrapper.className = "plfh-wasm-widget";

    const bar = document.createElement("div");
    bar.className = "plfh-wasm-toolbar";

    const checkBtn = document.createElement("button");
    checkBtn.type = "button";
    checkBtn.className = "plfh-wasm-btn plfh-wasm-check";
    checkBtn.textContent = isFail
      ? "Verify Failure (Wasm)"
      : isExercise
        ? "Typecheck (Wasm)"
        : "Check in GHCi (Wasm)";

    const validateBtn =
      isExercise && verifySpec ? document.createElement("button") : null;
    if (validateBtn) {
      validateBtn.type = "button";
      validateBtn.className = "plfh-wasm-btn plfh-wasm-validate";
      validateBtn.textContent = "Check Answer (Wasm)";
    }

    const editBtn = document.createElement("button");
    editBtn.type = "button";
    editBtn.className = "plfh-wasm-btn plfh-wasm-edit";
    editBtn.textContent = isExercise ? "Solve / Edit" : "Edit";

    let solutionContainer = null;
    let solutionCode = null;
    if (isExercise) {
      const nextSib = container.nextElementSibling;
      const solPre = nextSib?.matches("div.sourceCode")
        ? nextSib.querySelector("pre.solution")
        : nextSib?.matches("pre.solution")
          ? nextSib
          : null;
      if (solPre) {
        solutionContainer = nextSib;
        solutionCode = solPre.textContent.replace(/\n+$/, "");
      }
    }

    const revealBtn = solutionContainer ? document.createElement("button") : null;
    if (revealBtn) {
      revealBtn.type = "button";
      revealBtn.className = "plfh-wasm-btn plfh-wasm-reveal";
      revealBtn.textContent = "Reveal Answer";
    }

    const resetBtn = document.createElement("button");
    resetBtn.type = "button";
    resetBtn.className = "plfh-wasm-btn plfh-wasm-reset";
    resetBtn.textContent = "Reset";
    resetBtn.hidden = true;

    const statusSpan = document.createElement("span");
    statusSpan.className = "plfh-wasm-status";
    if (isFail && expectedCode) {
      statusSpan.textContent = `Expected: ${expectedCode}`;
    }

    bar.append(
      ...[checkBtn, validateBtn, editBtn, revealBtn, resetBtn, statusSpan].filter(Boolean)
    );

    const editor = createAgdaEditor({
      initialValue: initialCode,
      rows: Math.max(4, Math.min(24, initialCode.split("\n").length + 1)),
    });
    editor.root.hidden = true;

    const replRow = document.createElement("form");
    replRow.className = "plfh-wasm-repl";
    replRow.hidden = true;

    const promptLabel = document.createElement("span");
    promptLabel.className = "plfh-wasm-prompt";
    promptLabel.textContent = "ghci>";

    const replInput = document.createElement("input");
    replInput.type = "text";
    replInput.className = "plfh-wasm-repl-input";
    replInput.placeholder = ":t ..., :k! ..., or any Haskell expression";
    replInput.setAttribute("aria-label", `GHCi prompt for block ${idx + 1}`);

    const replBtn = document.createElement("button");
    replBtn.type = "submit";
    replBtn.className = "plfh-wasm-btn plfh-wasm-eval";
    replBtn.textContent = "Eval";

    replRow.append(promptLabel, replInput, replBtn);

    const holePanel = document.createElement("div");
    holePanel.className = "plfh-hole-panel";
    holePanel.hidden = true;

    let solutionPanel = null;
    if (solutionContainer && solutionCode !== null) {
      solutionPanel = document.createElement("div");
      solutionPanel.className = "plfh-solution-panel";
      solutionPanel.hidden = true;

      const solHeader = document.createElement("div");
      solHeader.className = "plfh-solution-header";
      const solTitle = document.createElement("span");
      solTitle.textContent = "Reference Answer";
      const loadSolBtn = document.createElement("button");
      loadSolBtn.type = "button";
      loadSolBtn.className = "plfh-wasm-btn plfh-wasm-load-solution";
      loadSolBtn.textContent = "Load into Editor";
      loadSolBtn.addEventListener("click", () => {
        if (editor.root.hidden) {
          editor.root.hidden = false;
          container.hidden = true;
          resetBtn.hidden = false;
          editBtn.textContent = "View Highlighted";
        }
        editor.value = solutionCode;
        editor.focus();
      });
      solHeader.append(solTitle, loadSolBtn);
      solutionPanel.append(solHeader, solutionContainer);

      revealBtn.addEventListener("click", () => {
        const show = solutionPanel.hidden;
        solutionPanel.hidden = !show;
        revealBtn.textContent = show ? "Hide Answer" : "Reveal Answer";
      });
    }

    const output = document.createElement("pre");
    output.className = "plfh-wasm-output";
    output.hidden = true;

    wrapper.append(
      ...[bar, editor.root, replRow, holePanel, solutionPanel, output].filter(Boolean)
    );
    container.insertAdjacentElement("afterend", wrapper);

    const setContainerState = (st) => {
      container.classList.remove(
        "plfh-block--ok",
        "plfh-block--warn",
        "plfh-block--holes",
        "plfh-block--err"
      );
      if (st) container.classList.add(`plfh-block--${st}`);
    };

    client.onProgress((p) => {
      if (statusSpan.dataset.active !== "1") return;
      const msg = formatProgress(p);
      if (msg) statusSpan.textContent = msg;
    });

    editBtn.addEventListener("click", () => {
      const editing = editor.root.hidden;
      editor.root.hidden = !editing;
      container.hidden = editing;
      resetBtn.hidden = !editing;
      editBtn.textContent = editing
        ? "View Highlighted"
        : isExercise
          ? "Solve / Edit"
          : "Edit";
      if (editing) editor.focus();
    });

    resetBtn.addEventListener("click", () => {
      editor.value = initialCode;
      setContainerState(null);
    });

    const runCheck = async () => {
      checkBtn.disabled = true;
      holePanel.hidden = true;
      editor.setChecking();
      statusSpan.dataset.active = "1";
      statusSpan.textContent = client.booted
        ? "Checking..."
        : "Starting GHCi Wasm...";
      const rawCode = editor.root.hidden ? initialCode : editor.value;
      const res = await client.checkBlock({
        code: rawCode,
        chapterModule: blockMod,
        chapterPragmas: chapterCtx.chapterPragmas,
        chapterImports: chapterCtx.chapterImports,
        chapterExports: chapterCtx.chapterExports,
        extraGhcArgs: refinementExtraGhcArgs(
          disableProofSearch ? { ...uiState, proofSearch: false } : uiState
        ),
      });
      statusSpan.dataset.active = "0";
      checkBtn.disabled = false;
      output.hidden = false;

      const combined = [res.stderr, res.stdout].filter(Boolean).join("\n");
      const lineOffset = res.lineOffset ?? null;
      if (isFail && expectedCode) {
        if (!res.ok && combined.includes(expectedCode)) {
          statusSpan.textContent = `Rejected as expected (${expectedCode}, ${res.elapsedMs} ms)`;
          output.dataset.state = "ok";
          output.textContent = combined;
          setContainerState("ok");
          editor.setErrors({ errors: parseErrorSpans(combined, lineOffset), lineOffset });
          return true;
        } else if (res.ok) {
          statusSpan.textContent = `Unexpectedly passed (${res.elapsedMs} ms)`;
          output.dataset.state = "warn";
          output.textContent =
            combined || "Module typechecked (was expected to fail with " + expectedCode + ").";
          setContainerState("holes");
          editor.setVerified({ holes: [], lineOffset });
          return false;
        } else {
          statusSpan.textContent = `Failed (${res.elapsedMs} ms)`;
          output.dataset.state = "err";
          output.textContent = combined || res.status;
          setContainerState("err");
          editor.setErrors({ errors: parseErrorSpans(combined, lineOffset), lineOffset });
          return false;
        }
      }

      if (res.ok) {
        const hasWarnings = hasGhcWarnings(combined);
        replRow.hidden = false;
        statusSpan.textContent = hasWarnings
          ? `Warning ⚠ (${res.elapsedMs} ms)`
          : `Checked (${res.elapsedMs} ms)`;
        output.dataset.state = hasWarnings ? "warn" : "ok";
        output.textContent =
          [res.stdout, res.stderr].filter(Boolean).join("\n") ||
          "Ok, module typechecked and loaded into GHCi (-XDependentTypes).";
        setContainerState(hasWarnings ? "warn" : "ok");
        editor.setVerified({
          holes: [],
          warnings: hasWarnings ? parseWarningSpans(combined, lineOffset) : [],
          hasWarnings,
          lineOffset,
          semanticTokens: res.semanticTokens ?? null,
        });
        return true;
      } else {
        const hasHoles = combined.includes("Found hole:");
        statusSpan.textContent = hasHoles
          ? `Typed hole(s) found (${res.elapsedMs} ms)`
          : `Type error (${res.elapsedMs} ms)`;
        output.dataset.state = hasHoles ? "warn" : "err";
        output.textContent = combined || res.status;
        if (hasHoles) {
          const parsedHoles = parseTypedHoles(combined);
          setContainerState("holes");
          editor.setVerified({ holes: parsedHoles, lineOffset });
          const revealEditor = () => {
            if (editor.root.hidden) {
              editor.root.hidden = false;
              container.hidden = true;
              resetBtn.hidden = false;
              editBtn.textContent = "View Highlighted";
            }
          };
          renderHolePanel(holePanel, combined, {
            code: editor.value,
            lineOffset,
            onFill: (hole, fitExpr) => {
              revealEditor();
              editor.value = applyHoleFit(editor.value, hole, fitExpr, lineOffset);
              editor.focus();
              runCheck();
            },
            onSplit: (hole, split) => {
              revealEditor();
              editor.value = applyCaseSplit(editor.value, hole, split, lineOffset);
              editor.focus();
              runCheck();
            },
          });
        } else {
          setContainerState("err");
          editor.setErrors({
            errors: parseErrorSpans(combined, lineOffset),
            lineOffset,
          });
        }
        return false;
      }
    };

    checkBtn.addEventListener("click", runCheck);
    wireEditorKeys(editor.textarea, runCheck);

    if (validateBtn && verifySpec) {
      const verifyLines = verifySpec
        .split(";;")
        .map((s) => s.trim())
        .filter(Boolean)
        .join("\n");
      const verifyImportLines = verifyImports
        ? verifyImports
            .split(";;")
            .map((s) => s.trim())
            .filter(Boolean)
        : [];

      const runValidate = async () => {
        checkBtn.disabled = true;
        validateBtn.disabled = true;
        holePanel.hidden = true;
        editor.setChecking();
        statusSpan.dataset.active = "1";
        statusSpan.textContent = client.booted
          ? "Checking answer..."
          : "Starting GHCi Wasm...";
        const rawCode = editor.root.hidden ? initialCode : editor.value;
        const augmentedCode = `${rawCode.trimEnd()}\n\n${verifyLines}\n`;
        const extraArgs = [refinementExtraGhcArgs(uiState), verifyFlags]
          .filter(Boolean)
          .join(" ");
        const tStart = performance.now();
        try {
          const res = await client.checkBlock({
            code: augmentedCode,
            chapterModule: blockMod,
            chapterPragmas: chapterCtx.chapterPragmas,
            chapterImports: [...chapterCtx.chapterImports, ...verifyImportLines],
            chapterExports: chapterCtx.chapterExports,
            extraGhcArgs: extraArgs,
          });
          statusSpan.dataset.active = "0";
          output.hidden = false;

          const combined = [res.stderr, res.stdout].filter(Boolean).join("\n");
          const lineOffset = res.lineOffset ?? null;
          if (!res.ok) {
            const hasHoles = combined.includes("Found hole:");
            if (hasHoles) {
              statusSpan.textContent = `Incomplete: typed hole(s) remain (${res.elapsedMs} ms)`;
              output.dataset.state = "warn";
              output.textContent = verifyHint
                ? `${verifyHint}\n\n${combined}`
                : combined;
              const parsedHoles = parseTypedHoles(combined);
              setContainerState("holes");
              editor.setVerified({ holes: parsedHoles, lineOffset });
              const revealEditor = () => {
                if (editor.root.hidden) {
                  editor.root.hidden = false;
                  container.hidden = true;
                  resetBtn.hidden = false;
                  editBtn.textContent = "View Highlighted";
                }
              };
              renderHolePanel(holePanel, combined, {
                code: editor.value,
                lineOffset,
                onFill: (hole, fitExpr) => {
                  revealEditor();
                  editor.value = applyHoleFit(editor.value, hole, fitExpr, lineOffset);
                  editor.focus();
                  runValidate();
                },
                onSplit: (hole, split) => {
                  revealEditor();
                  editor.value = applyCaseSplit(editor.value, hole, split, lineOffset);
                  editor.focus();
                  runValidate();
                },
              });
            } else {
              const specFailed =
                combined.includes("__plfh_") ||
                combined.includes("ObsEq") ||
                combined.includes("Counterexample");
              statusSpan.textContent = specFailed
                ? `Answer check failed (${res.elapsedMs} ms)`
                : `Type error (${res.elapsedMs} ms)`;
              output.dataset.state = "err";
              output.textContent =
                specFailed && verifyHint
                  ? `Answer does not satisfy the exercise specification.\n${verifyHint}\n\n${combined}`
                  : combined || res.status;
              setContainerState("err");
              editor.setErrors({
                errors: parseErrorSpans(combined, lineOffset),
                lineOffset,
              });
            }
            return false;
          }

          if (verifyEval) {
            const evalRes = await client.repl(verifyEval, blockMod);
            const evalCombined = [evalRes.stdout, evalRes.stderr]
              .filter(Boolean)
              .join("\n");
            const threw =
              !evalRes.ok ||
              /\*\*\*\s*Exception:/i.test(evalCombined) ||
              /Prelude\.undefined/i.test(evalCombined) ||
              evalRes.stdout.trim() !== "True";
            if (threw) {
              const totalMs = Math.round(performance.now() - tStart);
              statusSpan.textContent = `Answer check failed (${totalMs} ms)`;
              output.dataset.state = "err";
              output.textContent = verifyHint
                ? `Answer does not satisfy the exercise specification.\n${verifyHint}\n\n${evalCombined}`
                : evalCombined || "Answer check failed.";
              setContainerState("err");
              return false;
            }
          }

          const totalMs = Math.round(performance.now() - tStart);
          const hasWarnings = hasGhcWarnings(combined);
          replRow.hidden = false;
          statusSpan.textContent = hasWarnings
            ? `Answer passed with warnings ⚠ (${totalMs} ms)`
            : `Answer passed (${totalMs} ms)`;
          output.dataset.state = hasWarnings ? "warn" : "ok";
          output.textContent = hasWarnings
            ? `Answer passed, with compiler warnings:\n\n${combined}`
            : "Answer passed: solution satisfies the exercise specification.";
          setContainerState(hasWarnings ? "warn" : "ok");
          editor.setVerified({
            holes: [],
            warnings: hasWarnings ? parseWarningSpans(combined, lineOffset) : [],
            hasWarnings,
            lineOffset,
            semanticTokens: res.semanticTokens ?? null,
          });
          return true;
        } finally {
          statusSpan.dataset.active = "0";
          checkBtn.disabled = false;
          validateBtn.disabled = false;
        }
      };

      validateBtn.addEventListener("click", runValidate);
    }

    if (!isFail && !isExercise) {
      const actEl = container.closest(".plfh-showcase-act");
      const tabEl = container.closest(".plfh-domain-tab");
      let cardId = null;
      if (actEl) {
        let cur = container;
        while (cur && cur.parentElement !== actEl) cur = cur.parentElement;
        while (cur) {
          if (cur.tagName === "H3" && cur.id) {
            cardId = cur.id;
            break;
          }
          cur = cur.previousElementSibling;
        }
      }
      const entry = {
        actId: actEl?.id || "all",
        tabId: tabEl?.id || null,
        cardId,
        isHole: isShowcaseHole,
        passed: false,
        onPassChange: null,
        run: async () => {
          const ok = await runCheck();
          entry.passed = Boolean(ok);
          entry.onPassChange?.();
          return ok;
        },
      };
      // Also update sticky Act progress counter when the user clicks an individual card's Check button.
      checkBtn.removeEventListener("click", runCheck);
      checkBtn.addEventListener("click", () => {
        entry.run();
      });
      showcaseCardRunners.push(entry);
    }

    replRow.addEventListener("submit", async (ev) => {
      ev.preventDefault();
      const line = replInput.value.trim();
      if (!line) return;
      replBtn.disabled = true;
      statusSpan.dataset.active = "1";
      statusSpan.textContent = "Evaluating...";
      const res = await client.repl(line, blockMod);
      statusSpan.dataset.active = "0";
      replBtn.disabled = false;
      output.hidden = false;
      output.dataset.state = res.ok ? "ok" : "err";
      statusSpan.textContent = res.ok
        ? `Done (${res.elapsedMs} ms)`
        : res.status === "ERR:timeout"
          ? `Diverged / timed out (${res.elapsedMs} ms)`
          : `Error (${res.elapsedMs} ms)`;
      const text = [res.stdout, res.stderr].filter(Boolean).join("\n");
      output.textContent = `ghci> ${line}\n${text}`;
    });
  });

function mountDomainTabs(cardEntries, client) {
  const groups = [...document.querySelectorAll(".plfh-domain-tabs")];
  for (const group of groups) {
    const panels = [...group.querySelectorAll(":scope > .plfh-domain-tab")];
    if (panels.length === 0) continue;

    const tabBar = document.createElement("div");
    tabBar.className = "plfh-tab-bar";
    tabBar.setAttribute("role", "tablist");
    tabBar.setAttribute("aria-label", "Real-world Dependent Haskell examples");

    const buttons = [];
    const btnByPanelId = new Map();

    const activate = (idx, updateHash = false) => {
      const clamped = Math.max(0, Math.min(idx, panels.length - 1));
      panels.forEach((panel, i) => {
        const active = i === clamped;
        panel.hidden = !active;
        buttons[i].setAttribute("aria-selected", active ? "true" : "false");
        buttons[i].tabIndex = active ? 0 : -1;
      });
      if (updateHash && panels[clamped].id) {
        try {
          history.replaceState(null, "", `#${panels[clamped].id}`);
        } catch {}
      }
    };

    panels.forEach((panel, idx) => {
      if (!panel.id) panel.id = `domain-tab-${idx + 1}`;
      panel.setAttribute("role", "tabpanel");
      const label = panel.dataset.tabLabel || panel.querySelector("h3")?.textContent?.trim() || `Example ${idx + 1}`;
      const sub = panel.dataset.tabAudience || "";

      const btn = document.createElement("button");
      btn.type = "button";
      btn.className = "plfh-tab-btn";
      btn.id = `${panel.id}-btn`;
      btn.setAttribute("role", "tab");
      btn.setAttribute("aria-controls", panel.id);
      btn.setAttribute("aria-selected", "false");
      panel.setAttribute("aria-labelledby", btn.id);

      const head = document.createElement("span");
      head.className = "plfh-tab-btn-head";
      const titleSpan = document.createElement("span");
      titleSpan.textContent = label;
      const checkSpan = document.createElement("span");
      checkSpan.className = "plfh-tab-check";
      checkSpan.setAttribute("aria-hidden", "true");
      checkSpan.textContent = "✓";
      head.append(titleSpan, checkSpan);
      btn.append(head);

      if (sub) {
        const subSpan = document.createElement("span");
        subSpan.className = "plfh-tab-sub";
        subSpan.textContent = sub;
        btn.append(subSpan);
      }

      btn.addEventListener("click", () => activate(idx, true));
      btn.addEventListener("keydown", (ev) => {
        if (ev.key === "ArrowRight") {
          ev.preventDefault();
          const next = (idx + 1) % panels.length;
          activate(next, true);
          buttons[next].focus();
        } else if (ev.key === "ArrowLeft") {
          ev.preventDefault();
          const prev = (idx - 1 + panels.length) % panels.length;
          activate(prev, true);
          buttons[prev].focus();
        }
      });

      buttons.push(btn);
      btnByPanelId.set(panel.id, btn);
      tabBar.append(btn);
    });

    group.prepend(tabBar);

    if (group.dataset.batchCheck === "1") {
      const groupEntries = cardEntries.filter(
        (e) => !e.isHole && e.tabId && btnByPanelId.has(e.tabId)
      );
      if (groupEntries.length > 0) {
        const hdr = document.createElement("div");
        hdr.className = "plfh-domain-header";

        const titleEl = document.createElement("span");
        titleEl.className = "plfh-domain-header-title";
        titleEl.textContent = `Real-world Haskell, by domain · ${groupEntries.length} live Wasm demos`;

        const actionsEl = document.createElement("div");
        actionsEl.className = "plfh-domain-header-actions";

        const batchBtn = document.createElement("button");
        batchBtn.type = "button";
        batchBtn.className = "plfh-wasm-btn plfh-wasm-edit plfh-domain-check-all";
        batchBtn.textContent = `Check all ${groupEntries.length} tabs`;

        const statusEl = document.createElement("span");
        statusEl.className = "plfh-wasm-status";

        if (client) {
          client.onProgress((p) => {
            if (statusEl.dataset.active !== "1") return;
            const msg = formatProgress(p);
            if (msg) statusEl.textContent = msg;
          });
        }

        batchBtn.addEventListener("click", async () => {
          batchBtn.disabled = true;
          statusEl.dataset.active = "1";
          const t0 = performance.now();
          let passed = 0;
          let failed = 0;
          for (let i = 0; i < groupEntries.length; i++) {
            statusEl.textContent = client?.booted
              ? `Checking tab ${i + 1}/${groupEntries.length}...`
              : "Starting GHCi Wasm...";
            const ok = await groupEntries[i].run();
            if (ok) passed++;
            else failed++;
          }
          const elapsedMs = Math.round(performance.now() - t0);
          statusEl.dataset.active = "0";
          batchBtn.disabled = false;
          statusEl.textContent =
            failed === 0
              ? `All ${passed}/${groupEntries.length} verified ✓ (${elapsedMs} ms)`
              : `${passed}/${groupEntries.length} verified, ${failed} failed (${elapsedMs} ms)`;
        });

        actionsEl.append(batchBtn, statusEl);
        hdr.append(titleEl, actionsEl);
        group.prepend(hdr);
      }
    }

    const syncTabChecks = () => {
      for (const panel of panels) {
        const btn = btnByPanelId.get(panel.id);
        if (!btn) continue;
        const panelEntries = cardEntries.filter((e) => e.tabId === panel.id);
        const allPassed = panelEntries.length > 0 && panelEntries.every((e) => e.passed);
        btn.dataset.passed = allPassed ? "1" : "0";
      }
    };

    for (const entry of cardEntries) {
      if (entry.tabId && btnByPanelId.has(entry.tabId)) {
        const prevCb = entry.onPassChange;
        entry.onPassChange = () => {
          prevCb?.();
          syncTabChecks();
        };
      }
    }

    const resolveHashPanel = () => {
      const raw = window.location.hash ? window.location.hash.slice(1) : "";
      if (!raw) return null;
      let h = raw;
      try {
        h = decodeURIComponent(raw);
      } catch {
        // Keep raw fragment if malformed percent-encoding.
      }
      const targetEl = document.getElementById(h);
      if (!targetEl) return null;
      const targetPanel = targetEl.closest(".plfh-domain-tab");
      const found = targetPanel ? panels.indexOf(targetPanel) : -1;
      return found >= 0 ? { idx: found, targetEl } : null;
    };

    const initialHit = resolveHashPanel();
    activate(initialHit ? initialHit.idx : 0, false);
    if (initialHit) {
      requestAnimationFrame(() => {
        initialHit.targetEl.scrollIntoView({ behavior: "auto", block: "start" });
      });
    }
    window.addEventListener("hashchange", () => {
      const hit = resolveHashPanel();
      if (hit) {
        activate(hit.idx, false);
        requestAnimationFrame(() => {
          hit.targetEl.scrollIntoView({ behavior: "auto", block: "start" });
        });
      }
    });
  }
}

  const showcaseMount = document.getElementById("plfh-showcase-bar");
  if (showcaseMount && showcaseCardRunners.length > 0) {
    mountShowcaseBar(showcaseMount, client, uiState, showcaseCardRunners);
  }
  mountDomainTabs(showcaseCardRunners, client);

  return client;
}
