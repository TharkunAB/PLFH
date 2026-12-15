// UI wiring for Section 2 of the unlisted /transformers/ page:
// Looped Transformers & Certified GoI VM (DeltaLoopedTP) running delta_looped_vm.wgsl
// on WebGPU (with bit-exact JS fallback) and verifying certificates in Wasm Dependent GHCi.

import {
  ACTION_NAMES,
  DELTA_VM_PROGRAMS,
  PORT_ROLES,
  STACK_TAGS,
  VM_STATUSES,
  formatStack,
  runDeltaVMProgram,
  verifyDeltaVMInWasmGhci,
} from "./webgpu-delta-vm.mjs";

const root = document.getElementById("delta-vm-demo");
if (root) {
  const wgslUrl = root.dataset?.wgslUrl || null;
  const selProgram = document.getElementById("dvm-program");
  const inputTicks = document.getElementById("dvm-ticks");
  const inputExtra = document.getElementById("dvm-extra");
  const chkCpu = document.getElementById("dvm-chk-cpu");
  const btnRun = document.getElementById("dvm-btn-run");
  const badge = document.getElementById("dvm-badge");
  const statusLine = document.getElementById("dvm-status");
  const progSummary = document.getElementById("dvm-prog-summary");
  const infoRegs = document.getElementById("dvm-info-regs");
  const infoStable = document.getElementById("dvm-info-stable");
  const infoRam = document.getElementById("dvm-info-ram");
  const ramStrip = document.getElementById("dvm-ram-strip");
  const probePanel = document.getElementById("dvm-probe-panel");
  const probeBody = document.getElementById("dvm-probe-body");
  const traceBody = document.getElementById("dvm-trace-body");
  const tabSexpr = document.getElementById("dvm-tab-sexpr");
  const tabCert = document.getElementById("dvm-tab-cert");
  const tabWgsl = document.getElementById("dvm-tab-wgsl");
  const btnCopy = document.getElementById("dvm-btn-copy");
  const btnVerify = document.getElementById("dvm-btn-verify");
  const codeView = document.getElementById("dvm-code-view");
  const verifyOut = document.getElementById("dvm-verify-output");

  let lastResult = null;
  let activeTab = "sexpr";

  function formatAdapterLabel(info) {
    if (!info) return "WebGPU GPU";
    const parts = [info.vendor, info.architecture, info.device, info.description].filter(Boolean);
    const label = parts.length > 0 ? parts.join(" / ") : "WebGPU adapter";
    return info.isFallback ? `WebGPU (fallback: ${label})` : `WebGPU: ${label}`;
  }

  function renderCode() {
    if (!lastResult) return;
    if (activeTab === "sexpr") codeView.textContent = lastResult.sexpr;
    else if (activeTab === "cert") codeView.textContent = lastResult.certHs;
    else codeView.textContent = lastResult.wgslSource;
  }

  function setActiveTab(tab) {
    activeTab = tab;
    tabSexpr.className = tab === "sexpr" ? "tp-tab tp-tab--active" : "tp-tab";
    tabCert.className = tab === "cert" ? "tp-tab tp-tab--active" : "tp-tab";
    tabWgsl.className = tab === "wgsl" ? "tp-tab tp-tab--active" : "tp-tab";
    renderCode();
  }

  function renderRamStrip(res) {
    ramStrip.innerHTML = "";
    const { dk, g, stateAtT, initState } = res;
    const curPort = stateAtT.regs[1];
    const sp = stateAtT.regs[5];
    const stackEnd = g + res.program.stackCap;

    for (let col = 0; col < dk; col++) {
      const cell = document.createElement("div");
      const r0 = stateAtT.mem[col];
      const r1 = stateAtT.mem[dk + col];
      const r2 = stateAtT.mem[2 * dk + col];
      const changed =
        r0 !== initState.mem[col] ||
        r1 !== initState.mem[dk + col] ||
        r2 !== initState.mem[2 * dk + col];

      const isGraph = col < g;
      const isStackArea = col >= g && col < stackEnd;
      const isLiveStack = col >= g && col < sp;
      const isCur = col === curPort;
      const isSp = col === sp;

      let cls = "dvm-mem-cell";
      if (isGraph) cls += " dvm-mem-cell--graph";
      else if (isLiveStack) cls += " dvm-mem-cell--stack";
      else if (isStackArea) cls += " dvm-mem-cell--free";
      else cls += " dvm-mem-cell--bos";
      if (changed) cls += " dvm-mem-cell--dirty";
      if (isCur) cls += " dvm-mem-cell--cur";
      if (isSp) cls += " dvm-mem-cell--sp";

      cell.className = cls;
      const shortVal = isGraph
        ? (PORT_ROLES[r0] || `${r0}`).replace(/^R/, "")
        : col === dk - 1
          ? "BOS"
          : r0 === 0
            ? "0"
            : (STACK_TAGS[r0] || `${r0}`).replace(/^Tag/, "");
      cell.innerHTML = `<span class="dvm-mem-idx">${col}</span><span class="dvm-mem-val">${shortVal}</span>`;
      cell.title = isGraph
        ? `col ${col} (graph port): role=${PORT_ROLES[r0] || r0}, w1=${r1}, w2=${r2}${isCur ? " [curPort]" : ""}`
        : col === dk - 1
          ? `col ${col} (BOS sentinel)`
          : `col ${col} (DeltaNet stack slot ${col - g}): tag=${STACK_TAGS[r0] || r0} (${r0})${isLiveStack ? " [active]" : ""}${isSp ? " [sp]" : ""}${changed ? " [updated via rank-1 write]" : ""}`;
      ramStrip.appendChild(cell);
    }
  }

  function renderTrace(res) {
    traceBody.innerHTML = "";
    const rows = res.fullTrace;
    if (rows.length === 0) {
      traceBody.innerHTML = '<tr><td colspan="8">Set tick budget T &gt; 0 to trace execution.</td></tr>';
      return;
    }
    for (const r of rows) {
      const tr = document.createElement("tr");
      if (r.tick > res.ticks) tr.className = "dvm-trace-extra";
      const updateText =
        r.beta === 1
          ? `S[:,${r.writeCol}] <- ${STACK_TAGS[r.writeTag] || r.writeTag} (was ${STACK_TAGS[r.oldTag] || r.oldTag})`
          : "beta=0 (retain S)";
      tr.innerHTML =
        `<td>${r.tick}${r.tick > res.ticks ? " (+)" : ""}</td>` +
        `<td>${r.curPort} (${PORT_ROLES[r.pRole] || r.pRole})</td>` +
        `<td>${STACK_TAGS[r.topTag] || r.topTag}</td>` +
        `<td>${ACTION_NAMES[r.act] || r.act}</td>` +
        `<td>${r.nextPort}</td>` +
        `<td>${VM_STATUSES[r.nextStatus] || r.nextStatus}</td>` +
        `<td>${r.nextSp} (d=${Math.max(0, r.nextSp - res.g)})</td>` +
        `<td class="${r.beta === 1 ? "dvm-write-on" : ""}">${updateText}</td>`;
      traceBody.appendChild(tr);
    }
  }

  function renderProbes(res) {
    if (!res.probeResults) {
      probePanel.hidden = true;
      return;
    }
    probePanel.hidden = false;
    probeBody.innerHTML = "";
    for (const pr of res.probeResults) {
      const tr = document.createElement("tr");
      const verdict =
        pr.decoded === true
          ? `== ${pr.k} (Z witness)`
          : pr.decoded === false
            ? `> ${pr.k} (S witness)`
            : "Not halted";
      tr.innerHTML =
        `<td>k = ${pr.k}</td>` +
        `<td>${pr.status} @ port ${pr.port}</td>` +
        `<td>${formatStack(pr.stack)}</td>` +
        `<td class="${pr.decoded !== null ? "tp-pct-ok" : ""}">${verdict}</td>` +
        `<td class="${pr.stable ? "tp-pct-ok" : ""}">${pr.stable ? "Fixed (+extra)" : "Changed"}</td>`;
      probeBody.appendChild(tr);
    }
  }

  async function runSelected() {
    const key = selProgram.value;
    const prog = DELTA_VM_PROGRAMS[key];
    const ticks = Math.max(0, Math.min(200, Number.parseInt(inputTicks.value, 10) || 0));
    const extraTicks = Math.max(0, Math.min(32, Number.parseInt(inputExtra.value, 10) || 0));
    const preferCpu = chkCpu.checked;

    progSummary.textContent = prog.summary;
    btnRun.disabled = true;
    btnCopy.disabled = true;
    btnVerify.disabled = true;
    verifyOut.className = "tp-verify-out";
    verifyOut.textContent = "";
    statusLine.textContent = preferCpu
      ? `Running ${prog.shortName} for T=${ticks} (+${extraTicks}) via pure-JS CPU fallback...`
      : `Running ${prog.shortName} for T=${ticks} (+${extraTicks}) via delta_looped_vm.wgsl...`;

    try {
      const res = await runDeltaVMProgram({
        programKey: key,
        ticks,
        extraTicks,
        preferCpu,
        wgslUrl,
      });
      lastResult = res;

      if (res.backend === "webgpu") {
        badge.className = "tp-badge tp-badge--gpu";
        badge.textContent = `${formatAdapterLabel(res.adapterInfo)} (${res.elapsedMs.toFixed(2)} ms)`;
      } else {
        badge.className = "tp-badge tp-badge--cpu";
        badge.textContent = `CPU Fallback (${res.elapsedMs.toFixed(2)} ms)`;
      }

      const exactNote =
        res.gpuBitExact === true
          ? " | GPU == CPU bit-exact"
          : res.gpuBitExact === false
            ? " | GPU MISMATCH"
            : "";
      statusLine.textContent =
        `Executed ${prog.shortName} via ${res.backend} in ${res.elapsedMs.toFixed(2)} ms ` +
        `(g=${res.g}, cap=${prog.stackCap}, dk=${res.dk}, T=${res.ticks}+${res.extraTicks}${exactNote}).`;

      const st = res.stateAtT;
      infoRegs.textContent =
        `status = ${VM_STATUSES[st.regs[4]]} (${st.regs[4]})\n` +
        `curPort = ${st.regs[1]} | sp = ${st.regs[5]} (depth ${Math.max(0, st.regs[5] - res.g)})\n` +
        `stack = ${formatStack(res.stackAtT)}\n` +
        `result: ${res.decodedSummary}`;

      const stableLabel = res.haltStable
        ? `FIXED POINT STABLE (step(s_T) == s_T, s_{T+${res.extraTicks}} == s_T)`
        : res.endExtraEqual && !res.oneStepFixed
          ? `NOT HALTED (oscillating cycle: step(s_T) != s_T, s_{T+${res.extraTicks}} == s_T)`
          : `NOT HALTED (state changed over +${res.extraTicks} ticks)`;
      infoStable.textContent =
        `${stableLabel}\n` +
        `T = ${res.ticks} -> status=${VM_STATUSES[st.regs[4]]}, port=${st.regs[1]}\n` +
        `T+${res.extraTicks} = ${res.ticks + res.extraTicks} -> status=${VM_STATUSES[res.stateAtExtra.regs[4]]}, port=${res.stateAtExtra.regs[1]}\n` +
        `checked: 8 regs + ${3 * res.dk} DeltaNet RAM words`;

      infoRam.textContent =
        `matrix S: 3 x ${res.dk} = ${3 * res.dk} words (g=${res.g} graph + ${prog.stackCap} stack + BOS)\n` +
        `rank-1 writes (beta=1): ${res.writeCount} | retain ticks (beta=0): ${res.noopCount}\n` +
        `weights: 3 x ${res.dk}x${res.dk} = ${(3 * res.weights.stride).toLocaleString()} u32 (analytical)`;

      renderRamStrip(res);
      renderProbes(res);
      renderTrace(res);
      renderCode();

      btnCopy.disabled = false;
      btnVerify.disabled = false;
    } catch (err) {
      statusLine.textContent = `Execution error: ${err.message || err}`;
    } finally {
      btnRun.disabled = false;
    }
  }

  selProgram.addEventListener("change", () => {
    const prog = DELTA_VM_PROGRAMS[selProgram.value];
    if (prog) {
      inputTicks.value = String(prog.defaultTicks);
      progSummary.textContent = prog.summary;
    }
    runSelected();
  });

  btnRun.addEventListener("click", runSelected);
  tabSexpr.addEventListener("click", () => setActiveTab("sexpr"));
  tabCert.addEventListener("click", () => setActiveTab("cert"));
  tabWgsl.addEventListener("click", () => setActiveTab("wgsl"));

  btnCopy.addEventListener("click", async () => {
    if (!lastResult || !navigator.clipboard) return;
    await navigator.clipboard.writeText(codeView.textContent);
    btnCopy.textContent = "Copied";
    setTimeout(() => { btnCopy.textContent = "Copy"; }, 1200);
  });

  btnVerify.addEventListener("click", async () => {
    if (!lastResult) return;
    if (!window.plfhClient) {
      verifyOut.className = "tp-verify-out tp-verify-out--info";
      verifyOut.textContent =
        "Standalone mode: window.plfhClient is not loaded on this page.\n" +
        "When loaded in the book, this button checks DeltaVMCert.hs in WebAssembly Dependent GHCi\n" +
        "with -Wall -Werror -fwrite-totality -Wnon-total -Werror=non-total.";
      return;
    }

    btnVerify.disabled = true;
    verifyOut.className = "tp-verify-out tp-verify-out--info";
    verifyOut.textContent =
      `Checking DeltaVMCert.hs (${lastResult.program.shortName}) in WebAssembly Dependent GHCi ` +
      "(-Wall -Werror -fwrite-totality -Wnon-total -Werror=non-total)...";
    try {
      const v = await verifyDeltaVMInWasmGhci(window.plfhClient, lastResult.certHs);
      if (v.ok) {
        verifyOut.className = "tp-verify-out tp-verify-out--ok";
        verifyOut.textContent =
          `VERIFIED in WebAssembly Dependent GHCi (${Math.round(v.elapsedMs)} ms).\n` +
          `DeltaVMCert.hs for ${lastResult.program.shortName} passed with zero warnings and strict totality.`;
      } else {
        const resp = v.response || {};
        verifyOut.className = "tp-verify-out tp-verify-out--err";
        verifyOut.textContent =
          `Check failed (${Math.round(v.elapsedMs)} ms):\n` +
          (resp.stderr || resp.stdout || resp.status || "Unknown error");
      }
    } catch (err) {
      verifyOut.className = "tp-verify-out tp-verify-out--err";
      verifyOut.textContent = `Wasm GHCi error: ${err.message || err}`;
    } finally {
      btnVerify.disabled = false;
    }
  });

  // Auto-run the default program (netII) on initial load so the VM readout is live immediately.
  runSelected();
}
