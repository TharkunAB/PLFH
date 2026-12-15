// UI wiring for the unlisted /transformers/ WebGPU Transformer Programs demo.
// Imports ./webgpu-tp-trainer.mjs (which resolves ./train_tp.wgsl via import.meta.url)
// and bridges snapped weights + proofs into window.plfhClient when requested.

import {
  detectWebGPU,
  trainAllTasks,
  verifyInWasmGhci,
} from "./webgpu-tp-trainer.mjs";

const demoRoot = document.getElementById("tp-webgpu-demo");
if (demoRoot) {
  const wgslUrl = demoRoot.dataset?.wgslUrl || null;
  const btnTrain = document.getElementById("btn-train");
  const btnSeed42 = document.getElementById("btn-seed-42");
  const btnSeed1 = document.getElementById("btn-seed-1");
  const inputSeed = document.getElementById("input-seed");
  const chkCpu = document.getElementById("chk-cpu");
  const badge = document.getElementById("backend-badge");
  const statusLine = document.getElementById("status-line");
  const predMatrix = document.getElementById("pred-matrix");
  const heldoutBody = document.getElementById("heldout-body");
  const tabWeights = document.getElementById("tab-weights");
  const tabCircuits = document.getElementById("tab-circuits");
  const btnCopy = document.getElementById("btn-copy");
  const btnVerifyWasm = document.getElementById("btn-verify-wasm");
  const codeView = document.getElementById("code-view");
  const verifyOutput = document.getElementById("verify-output");

  let lastResult = null;
  let activeTab = "weights";

  function formatAdapterLabel(info) {
    if (!info) return "WebGPU GPU";
    const parts = [info.vendor, info.architecture, info.device, info.description].filter(Boolean);
    const label = parts.length > 0 ? parts.join(" / ") : "WebGPU adapter";
    return info.isFallback ? `WebGPU (fallback: ${label})` : `WebGPU: ${label}`;
  }

  function drawLossPlot(canvasId, curve) {
    const canvas = document.getElementById(canvasId);
    const ctx = canvas.getContext("2d");
    const w = canvas.width;
    const h = canvas.height;
    ctx.clearRect(0, 0, w, h);
    ctx.fillStyle = "#f8fafc";
    ctx.fillRect(0, 0, w, h);

    if (!curve || curve.length === 0) return;
    const maxVal = Math.max(0.05, ...curve);
    ctx.strokeStyle = "#e2e8f0";
    ctx.lineWidth = 1;
    for (let g = 1; g <= 3; g++) {
      const y = (h - 14) * (g / 4) + 6;
      ctx.beginPath();
      ctx.moveTo(6, y);
      ctx.lineTo(w - 6, y);
      ctx.stroke();
    }

    ctx.strokeStyle = "#1d62c1";
    ctx.lineWidth = 2;
    ctx.beginPath();
    for (let i = 0; i < curve.length; i++) {
      const x = 6 + ((w - 12) * i) / Math.max(curve.length - 1, 1);
      const y = h - 8 - ((h - 16) * Math.max(0, curve[i])) / maxVal;
      if (i === 0) ctx.moveTo(x, y);
      else ctx.lineTo(x, y);
    }
    ctx.stroke();

    ctx.fillStyle = "#475569";
    ctx.font = "10px monospace";
    ctx.fillText(`max ${maxVal.toFixed(2)}`, 8, 14);
    ctx.fillText(`end ${curve[curve.length - 1].toFixed(4)}`, w - 82, 14);
  }

  function renderMatrix(mat) {
    predMatrix.innerHTML = "";
    for (let q = 0; q < 8; q++) {
      for (let k = 0; k < 8; k++) {
        const cell = document.createElement("div");
        const on = mat ? Boolean(mat[q][k]) : false;
        cell.className = on ? "tp-cell tp-cell--on" : "tp-cell";
        cell.textContent = on ? "1" : "0";
        cell.title = `q=${q}, k=${k}: ${on ? "True" : "False"}`;
        predMatrix.appendChild(cell);
      }
    }
  }

  function renderCode() {
    if (!lastResult) return;
    codeView.textContent =
      activeTab === "weights"
        ? lastResult.learnedWeightsHs
        : lastResult.learnedCircuitsHs;
  }

  async function refreshProbe() {
    const probe = await detectWebGPU();
    if (probe.available) {
      if (probe.device) probe.device.destroy();
      badge.className = "tp-badge tp-badge--gpu";
      badge.textContent = formatAdapterLabel(probe.adapterInfo);
    } else {
      badge.className = "tp-badge tp-badge--cpu";
      badge.textContent = "CPU Fallback (WebGPU unavailable)";
    }
  }

  async function runTraining() {
    const seed = Number.parseInt(inputSeed.value, 10) || 42;
    const preferCpu = chkCpu.checked;

    btnTrain.disabled = true;
    btnCopy.disabled = true;
    btnVerifyWasm.disabled = true;
    verifyOutput.className = "tp-verify-out";
    verifyOutput.textContent = "";
    statusLine.textContent = preferCpu
      ? `Running pure-JS CPU fallback (seed=${seed})...`
      : `Running WebGPU WGSL shaders (seed=${seed})...`;

    try {
      const res = await trainAllTasks({
        seed,
        batchSize: 2048,
        chunkSize: 50,
        preferCpu,
        wgslUrl,
        onProgress: (p) => {
          statusLine.textContent =
            `Training ${p.task}: step ${p.step}/${p.totalSteps} | tau=${p.tau.toFixed(3)} | loss=${p.loss.toFixed(5)}`;
        },
      });
      lastResult = res;

      if (res.backend === "webgpu") {
        badge.className = "tp-badge tp-badge--gpu";
        badge.textContent = `${formatAdapterLabel(res.adapterInfo)} (${res.totalMs.toFixed(1)} ms)`;
      } else {
        badge.className = "tp-badge tp-badge--cpu";
        badge.textContent = `CPU Fallback (${res.totalMs.toFixed(1)} ms)`;
      }

      statusLine.textContent =
        `Done via ${res.backend} in ${res.totalMs.toFixed(1)} ms (seed=${res.seed}, WGSL msgs=${res.wgslMessages}).`;

      drawLossPlot("plot-hist", res.tasks.hist.lossCurve);
      drawLossPlot("plot-reverse", res.tasks.reverse.lossCurve);
      drawLossPlot("plot-prevShift", res.tasks.prevShift.lossCurve);

      const isId = res.snapped.histPred.every((row, q) =>
        row.every((v, k) => v === (q === k))
      );
      document.getElementById("info-hist").textContent =
        `${res.tasks.hist.elapsedMs.toFixed(1)} ms | MSE=${res.tasks.hist.finalLoss.toFixed(6)}\n` +
        `Snapped: ${isId ? "I_8 (RPEq)" : "custom 8x8"}, ${res.snapped.histMaskName}`;
      document.getElementById("info-reverse").textContent =
        `${res.tasks.reverse.elapsedMs.toFixed(1)} ms | CE=${res.tasks.reverse.finalLoss.toFixed(6)}\n` +
        `Snapped: (${res.snapped.revPredName}, ${res.snapped.revMaskName}, CatFirst)`;
      const proofNote =
        res.snapped.prevPredName === "PosPrev"
          ? "proof: direct Refl == tpPrevShift"
          : res.snapped.prevPredName === "PosLt"
            ? "proof: inductive ext. eq. to PosPrev"
            : "proof: custom head";
      document.getElementById("info-prevShift").textContent =
        `${res.tasks.prevShift.elapsedMs.toFixed(1)} ms | CE=${res.tasks.prevShift.finalLoss.toFixed(6)}\n` +
        `Snapped: (${res.snapped.prevPredName}, Causal) + [${res.snapped.prevMlp.join(",")}]\n` +
        proofNote;

      renderMatrix(res.snapped.histPred);

      heldoutBody.innerHTML = "";
      for (const row of res.heldOut) {
        const tr = document.createElement("tr");
        tr.innerHTML =
          `<td>n = ${row.length}</td>` +
          `<td class="${row.hist.pct === 100 ? "tp-pct-ok" : ""}">${row.hist.correct}/${row.hist.total} (${row.hist.pct.toFixed(2)}%)</td>` +
          `<td class="${row.reverse.pct === 100 ? "tp-pct-ok" : ""}">${row.reverse.correct}/${row.reverse.total} (${row.reverse.pct.toFixed(2)}%)</td>` +
          `<td class="${row.prevShift.pct === 100 ? "tp-pct-ok" : ""}">${row.prevShift.correct}/${row.prevShift.total} (${row.prevShift.pct.toFixed(2)}%)</td>`;
        heldoutBody.appendChild(tr);
      }

      renderCode();
      btnCopy.disabled = false;
      btnVerifyWasm.disabled = false;
    } catch (err) {
      statusLine.textContent = `Training error: ${err.message || err}`;
    } finally {
      btnTrain.disabled = false;
    }
  }

  tabWeights.addEventListener("click", () => {
    activeTab = "weights";
    tabWeights.className = "tp-tab tp-tab--active";
    tabCircuits.className = "tp-tab";
    renderCode();
  });

  tabCircuits.addEventListener("click", () => {
    activeTab = "circuits";
    tabCircuits.className = "tp-tab tp-tab--active";
    tabWeights.className = "tp-tab";
    renderCode();
  });

  btnCopy.addEventListener("click", async () => {
    if (!lastResult || !navigator.clipboard) return;
    await navigator.clipboard.writeText(codeView.textContent);
    btnCopy.textContent = "Copied";
    setTimeout(() => { btnCopy.textContent = "Copy"; }, 1200);
  });

  btnVerifyWasm.addEventListener("click", async () => {
    if (!lastResult) return;
    if (!window.plfhClient) {
      verifyOutput.className = "tp-verify-out tp-verify-out--info";
      verifyOutput.textContent =
        "Standalone mode: window.plfhClient is not loaded on this page.\n" +
        "When embedded in an interactive Wasm GHCi page, this button writes /tmp/work/LearnedWeights.hs,\n" +
        "checks LearnedCircuits.hs in Dependent GHC 10.1 (-XDependentTypes -Wall -Werror), and runs proofs live.";
      return;
    }

    btnVerifyWasm.disabled = true;
    verifyOutput.className = "tp-verify-out tp-verify-out--info";
    verifyOutput.textContent = "Checking LearnedWeights.hs and LearnedCircuits.hs in WebAssembly Dependent GHCi...";
    try {
      const v = await verifyInWasmGhci(window.plfhClient, lastResult);
      if (v.ok) {
        verifyOutput.className = "tp-verify-out tp-verify-out--ok";
        verifyOutput.textContent =
          `VERIFIED in WebAssembly Dependent GHCi (${Math.round(v.elapsedMs)} ms).\n` +
          `All length-polymorphic proofs in LearnedCircuits.hs passed with zero warnings and strict totality.`;
      } else {
        const resp = v.circuitsResponse || v.weightsResponse || v.response || {};
        verifyOutput.className = "tp-verify-out tp-verify-out--err";
        verifyOutput.textContent =
          `Check failed at stage "${v.stage}" (${Math.round(v.elapsedMs)} ms):\n` +
          (resp.stderr || resp.stdout || resp.status || "Unknown error");
      }
    } catch (err) {
      verifyOutput.className = "tp-verify-out tp-verify-out--err";
      verifyOutput.textContent = `Wasm GHCi error: ${err.message || err}`;
    } finally {
      btnVerifyWasm.disabled = false;
    }
  });

  btnTrain.addEventListener("click", runTraining);
  btnSeed42.addEventListener("click", () => { inputSeed.value = "42"; runTraining(); });
  btnSeed1.addEventListener("click", () => { inputSeed.value = "1"; runTraining(); });

  renderMatrix(null);
  refreshProbe();
}
