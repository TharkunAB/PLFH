// WebGPU WGSL trainer and pure-JS CPU fallback for discrete Transformer Programs.
// Trains three algorithmic tasks (hist, reverse, prevShift) from input/output
// examples at short lengths (n <= 6, K = 8) using Gumbel-softmax with
// exponential temperature annealing and Adam, evaluates held-out length
// generalization (n = 8, 12, 16), and emits Dependent Haskell modules compatible
// with Data.Transformer.RASP.Dependent.

export const K = 8;
export const NUM_POS_PRED = 5;
export const NUM_MASK = 2;
export const MAX_TRAIN_LEN = 6;
export const NUM_WORKERS = 256;
export const PARTIAL_STRIDE = 72;
export const STATE_STRIDE = 136;
export const OFF_THETA = 0;
export const OFF_M = 136;
export const OFF_V = 272;
export const OFF_PROBS = 408;

export const POS_PRED_NAMES = [
  "PosEq",
  "PosLe",
  "PosLt",
  "PosAntiDiag",
  "PosPrev",
];

export const MASK_NAMES = ["BiDir", "Causal"];

export const TASK_DEFAULTS = {
  hist: { steps: 500, lr: 0.12, thetaLen: 130, seedOffset: 101 },
  reverse: { steps: 300, lr: 0.15, thetaLen: 7, seedOffset: 202 },
  prevShift: { steps: 600, lr: 0.12, thetaLen: 69, seedOffset: 303 },
};

// ----------------------------------------------------------------------------
// Deterministic 32-bit PRNG (matches train_tp.wgsl pcg32 exactly)
// ----------------------------------------------------------------------------

function pcg32(v) {
  const state = (Math.imul(v >>> 0, 747796405) + 2891336453) >>> 0;
  const shift = ((state >>> 28) + 4) >>> 0;
  const word = Math.imul(((state >>> shift) ^ state) >>> 0, 277803737) >>> 0;
  return ((word >>> 22) ^ word) >>> 0;
}

function makeRng(seed) {
  let ctr = (seed >>> 0) || 1;
  return {
    nextU32() {
      ctr = (ctr + 1) >>> 0;
      return pcg32(ctr ^ Math.imul(seed >>> 0, 2246822519));
    },
    nextFloat() {
      return (this.nextU32() + 0.5) / 4294967296.0;
    },
    nextInt(lo, hi) {
      return lo + (this.nextU32() % (hi - lo + 1));
    },
    nextNormal(stdDev) {
      const u1 = Math.max(1e-7, this.nextFloat());
      const u2 = this.nextFloat();
      return Math.sqrt(-2.0 * Math.log(u1)) * Math.cos(2.0 * Math.PI * u2) * stdDev;
    },
  };
}

function sampleGumbelAt(seed, step, idx) {
  const h0 = pcg32((seed >>> 0) ^ ((Math.imul(step >>> 0, 1664525) + 1013904223) >>> 0));
  const h1 = pcg32(h0 ^ ((Math.imul(idx >>> 0, 2246822519) + 3266489917) >>> 0));
  const u = Math.min(1.0 - 1e-6, Math.max(1e-6, (h1 + 0.5) / 4294967296.0));
  return -Math.log(-Math.log(u));
}

function stepTau(step, totalSteps) {
  const denom = Math.max(totalSteps - 1, 1);
  return 2.0 * Math.pow(0.05 / 2.0, step / denom);
}

function floatToU32Bits(x) {
  const buf = new ArrayBuffer(4);
  new Float32Array(buf)[0] = x;
  return new Uint32Array(buf)[0];
}

function argmaxSlice(arr, offset, len) {
  let best = 0;
  let bestVal = arr[offset];
  for (let i = 1; i < len; i++) {
    if (arr[offset + i] > bestVal) {
      bestVal = arr[offset + i];
      best = i;
    }
  }
  return best;
}

// ----------------------------------------------------------------------------
// Deterministic Positional Attention Semantics (matches RASP.Dependent)
// ----------------------------------------------------------------------------

export function evalPosPred(pred, seqLen, kPos, qPos) {
  switch (pred) {
    case 0:
      return kPos === qPos;
    case 1:
      return kPos <= qPos;
    case 2:
      return kPos < qPos;
    case 3:
      return qPos + kPos === seqLen - 1;
    case 4:
      return kPos + 1 === qPos;
    default:
      return false;
  }
}

export function hardAttendPos(pred, maskMode, aggMode, seqLen, xs, xBase, qPos) {
  if (aggMode === 0) {
    for (let k = 0; k < seqLen; k++) {
      if (maskMode === 1 && k > qPos) continue;
      if (evalPosPred(pred, seqLen, k, qPos)) return xs[xBase + k];
    }
    return xs[xBase];
  }
  let chosen = xs[xBase];
  for (let k = 0; k <= qPos; k++) {
    if (evalPosPred(pred, seqLen, k, qPos)) chosen = xs[xBase + k];
  }
  return chosen;
}

// ----------------------------------------------------------------------------
// Dataset Generation (n in [2..6], K = 8)
// ----------------------------------------------------------------------------

export function createTrainingDataset(seed = 42, batchSize = 2048) {
  const rng = makeRng(seed);
  const lens = new Uint32Array(batchSize);
  const xs = new Uint32Array(batchSize * MAX_TRAIN_LEN);
  const histY = new Uint32Array(batchSize * MAX_TRAIN_LEN);
  const revY = new Uint32Array(batchSize * MAX_TRAIN_LEN);
  const prevY = new Uint32Array(batchSize * MAX_TRAIN_LEN);
  let totalTokens = 0;

  for (let b = 0; b < batchSize; b++) {
    const seqLen = rng.nextInt(2, MAX_TRAIN_LEN);
    lens[b] = seqLen;
    totalTokens += seqLen;
    const base = b * MAX_TRAIN_LEN;
    for (let i = 0; i < seqLen; i++) {
      xs[base + i] = rng.nextInt(0, K - 1);
    }
    for (let i = 0; i < seqLen; i++) {
      let count = 0;
      for (let j = 0; j < seqLen; j++) {
        if (xs[base + j] === xs[base + i]) count++;
      }
      histY[base + i] = count;
      revY[base + i] = xs[base + (seqLen - 1 - i)];
      const prev = i === 0 ? xs[base] : xs[base + i - 1];
      prevY[base + i] = (prev + 1) % K;
    }
  }

  function packForTargets(targets) {
    const packed = new Uint32Array(batchSize + batchSize * MAX_TRAIN_LEN * 2);
    packed.set(lens, 0);
    packed.set(xs, batchSize);
    packed.set(targets, batchSize + batchSize * MAX_TRAIN_LEN);
    return packed;
  }

  return {
    batchSize,
    totalTokens,
    invTotalTok: 1.0 / totalTokens,
    lens,
    xs,
    targets: { hist: histY, reverse: revY, prevShift: prevY },
    packed: {
      hist: packForTargets(histY),
      reverse: packForTargets(revY),
      prevShift: packForTargets(prevY),
    },
  };
}

function initTheta(thetaLen, seed) {
  const rng = makeRng(seed);
  const state = new Float32Array(STATE_STRIDE * 4);
  for (let i = 0; i < thetaLen; i++) {
    state[OFF_THETA + i] = rng.nextNormal(0.1);
  }
  return state;
}

// ----------------------------------------------------------------------------
// WebGPU Detection & Compute Pipeline Runner
// ----------------------------------------------------------------------------

export async function detectWebGPU() {
  if (typeof navigator === "undefined" || !navigator.gpu) {
    return {
      available: false,
      reason: "navigator.gpu is unavailable in this runtime.",
      adapterInfo: null,
      device: null,
    };
  }
  try {
    let adapter = await navigator.gpu.requestAdapter();
    let isFallback = false;
    if (!adapter) {
      adapter = await navigator.gpu.requestAdapter({ forceFallbackAdapter: true });
      isFallback = Boolean(adapter);
    }
    if (!adapter) {
      return {
        available: false,
        reason: "No WebGPU adapter is available.",
        adapterInfo: null,
        device: null,
      };
    }
    const device = await adapter.requestDevice();
    const info = adapter.info || {};
    const adapterInfo = {
      vendor: info.vendor || "",
      architecture: info.architecture || "",
      device: info.device || "",
      description: info.description || "",
      isFallback: isFallback || Boolean(adapter.isFallbackAdapter),
    };
    return { available: true, reason: null, adapterInfo, device };
  } catch (err) {
    return {
      available: false,
      reason: String(err && err.message ? err.message : err),
      adapterInfo: null,
      device: null,
    };
  }
}

async function loadWgslSource(wgslSource, wgslUrl) {
  if (typeof wgslSource === "string" && wgslSource.length > 0) {
    return wgslSource;
  }
  const url = wgslUrl || new URL("./train_tp.wgsl", import.meta.url);
  if (typeof fetch === "function" && (!url.protocol || url.protocol !== "file:")) {
    const resp = await fetch(url);
    if (!resp.ok) {
      throw new Error(`Failed to fetch WGSL shader (${url}): HTTP ${resp.status}`);
    }
    return await resp.text();
  }
  const fs = await import("node:fs/promises");
  return await fs.readFile(url, "utf8");
}

function makeStorageBuffer(device, typedArray, extraUsage = 0) {
  const byteLength = Math.max(4, Math.ceil(typedArray.byteLength / 4) * 4);
  const buf = device.createBuffer({
    size: byteLength,
    usage:
      GPUBufferUsage.STORAGE |
      GPUBufferUsage.COPY_DST |
      extraUsage,
  });
  device.queue.writeBuffer(buf, 0, typedArray);
  return buf;
}

async function readBackFloat32(device, srcBuf, count) {
  const byteLength = count * 4;
  const staging = device.createBuffer({
    size: byteLength,
    usage: GPUBufferUsage.MAP_READ | GPUBufferUsage.COPY_DST,
  });
  const enc = device.createCommandEncoder();
  enc.copyBufferToBuffer(srcBuf, 0, staging, 0, byteLength);
  device.queue.submit([enc.finish()]);
  await staging.mapAsync(GPUMapMode.READ);
  const copy = new Float32Array(staging.getMappedRange()).slice();
  staging.unmap();
  staging.destroy();
  return copy;
}

async function runTaskWebGPU({
  device,
  pipelines,
  taskName,
  packedData,
  batchSize,
  invTotalTok,
  steps,
  lr,
  seed,
  thetaLen,
  chunkSize,
  onProgress,
}) {
  const initState = initTheta(thetaLen, seed ^ 0x9e3779b9);
  const metaArr = new Uint32Array([
    0,
    steps,
    batchSize,
    seed >>> 0,
    floatToU32Bits(invTotalTok),
    floatToU32Bits(lr),
  ]);

  const dataBuf = makeStorageBuffer(device, packedData);
  const metaBuf = makeStorageBuffer(device, metaArr);
  const stateBuf = makeStorageBuffer(device, initState, GPUBufferUsage.COPY_SRC);
  const partialsBuf = device.createBuffer({
    size: NUM_WORKERS * PARTIAL_STRIDE * 4,
    usage: GPUBufferUsage.STORAGE,
  });
  const lossBuf = device.createBuffer({
    size: steps * 4,
    usage: GPUBufferUsage.STORAGE | GPUBufferUsage.COPY_SRC,
  });

  const bindGroup = device.createBindGroup({
    layout: pipelines.bindGroupLayout,
    entries: [
      { binding: 0, resource: { buffer: dataBuf } },
      { binding: 1, resource: { buffer: metaBuf } },
      { binding: 2, resource: { buffer: stateBuf } },
      { binding: 3, resource: { buffer: partialsBuf } },
      { binding: 4, resource: { buffer: lossBuf } },
    ],
  });

  const taskPipes = pipelines[taskName];
  const fbWorkgroups = Math.ceil(NUM_WORKERS / 64);

  const t0 = performance.now();
  let done = 0;
  while (done < steps) {
    const count = Math.min(chunkSize, steps - done);
    const enc = device.createCommandEncoder();
    for (let s = 0; s < count; s++) {
      const pSample = enc.beginComputePass();
      pSample.setPipeline(taskPipes.sample);
      pSample.setBindGroup(0, bindGroup);
      pSample.dispatchWorkgroups(1);
      pSample.end();

      const pFb = enc.beginComputePass();
      pFb.setPipeline(taskPipes.fb);
      pFb.setBindGroup(0, bindGroup);
      pFb.dispatchWorkgroups(fbWorkgroups);
      pFb.end();

      const pReduce = enc.beginComputePass();
      pReduce.setPipeline(taskPipes.reduce);
      pReduce.setBindGroup(0, bindGroup);
      pReduce.dispatchWorkgroups(1);
      pReduce.end();
    }
    device.queue.submit([enc.finish()]);
    done += count;

    if (onProgress) {
      const partialLoss = await readBackFloat32(device, lossBuf, done);
      onProgress({
        task: taskName,
        step: done,
        totalSteps: steps,
        loss: partialLoss[done - 1],
        tau: stepTau(done - 1, steps),
      });
    }
  }

  await device.queue.onSubmittedWorkDone();
  const stateOut = await readBackFloat32(device, stateBuf, STATE_STRIDE);
  const lossCurve = await readBackFloat32(device, lossBuf, steps);
  const elapsedMs = performance.now() - t0;

  dataBuf.destroy();
  metaBuf.destroy();
  stateBuf.destroy();
  partialsBuf.destroy();
  lossBuf.destroy();

  return {
    theta: stateOut.subarray(0, thetaLen),
    lossCurve: Array.from(lossCurve),
    finalLoss: lossCurve[steps - 1],
    steps,
    elapsedMs,
  };
}

// ----------------------------------------------------------------------------
// Pure-JS CPU Fallback (used only when navigator.gpu is unavailable)
// ----------------------------------------------------------------------------

function yieldEventLoop() {
  return new Promise((resolve) => setTimeout(resolve, 0));
}

function adamStepCpu(state, idx, g, lr, step1) {
  const b1 = 0.9;
  const b2 = 0.999;
  const mNext = b1 * state[OFF_M + idx] + (1.0 - b1) * g;
  const vNext = b2 * state[OFF_V + idx] + (1.0 - b2) * g * g;
  state[OFF_M + idx] = mNext;
  state[OFF_V + idx] = vNext;
  const mHat = mNext / (1.0 - Math.pow(b1, step1));
  const vHat = vNext / (1.0 - Math.pow(b2, step1));
  state[OFF_THETA + idx] -= (lr * mHat) / (Math.sqrt(vHat) + 1e-8);
}

function gumbelSoftmaxSliceCpu(state, offset, len, tau, seed, step) {
  const z = new Float32Array(len);
  let maxZ = -1e30;
  for (let c = 0; c < len; c++) {
    z[c] = (state[OFF_THETA + offset + c] + sampleGumbelAt(seed, step, offset + c)) / tau;
    if (z[c] > maxZ) maxZ = z[c];
  }
  let sum = 0.0;
  for (let c = 0; c < len; c++) {
    const e = Math.exp(z[c] - maxZ);
    state[OFF_PROBS + offset + c] = e;
    sum += e;
  }
  for (let c = 0; c < len; c++) {
    state[OFF_PROBS + offset + c] /= sum;
  }
}

async function runTaskCpu({
  taskName,
  dataset,
  steps,
  lr,
  seed,
  thetaLen,
  chunkSize,
  onProgress,
}) {
  const state = initTheta(thetaLen, seed ^ 0x9e3779b9);
  const lossCurve = new Array(steps);
  const { batchSize, invTotalTok, lens, xs } = dataset;
  const targets = dataset.targets[taskName];
  const t0 = performance.now();

  for (let step = 0; step < steps; step++) {
    const tau = stepTau(step, steps);
    const step1 = step + 1;

    if (taskName === "hist") {
      for (let i = 0; i < 65; i++) {
        gumbelSoftmaxSliceCpu(state, i * 2, 2, tau, seed, step);
      }
      const pCausal = state[OFF_PROBS + 129];
      const gPred = new Float32Array(64);
      let gCausal = 0.0;
      let loss = 0.0;

      for (let b = 0; b < batchSize; b++) {
        const seqLen = lens[b];
        const base = b * MAX_TRAIN_LEN;
        for (let i = 0; i < seqLen; i++) {
          const qi = xs[base + i];
          let predCount = 0.0;
          for (let j = 0; j < seqLen; j++) {
            const kj = xs[base + j];
            const maskW = j <= i ? 1.0 : 1.0 - pCausal;
            predCount += state[OFF_PROBS + (qi * K + kj) * 2 + 1] * maskW;
          }
          const diff = predCount - targets[base + i];
          loss += diff * diff * invTotalTok;
          const dOut = 2.0 * diff * invTotalTok;
          for (let j = 0; j < seqLen; j++) {
            const kj = xs[base + j];
            const slot = qi * K + kj;
            const maskW = j <= i ? 1.0 : 1.0 - pCausal;
            gPred[slot] += dOut * maskW;
            if (j > i) {
              gCausal -= dOut * state[OFF_PROBS + slot * 2 + 1];
            }
          }
        }
      }

      for (let idx = 0; idx < 64; idx++) {
        const off = idx * 2;
        const p0 = state[OFF_PROBS + off];
        const p1 = state[OFF_PROBS + off + 1];
        const dP1 = gPred[idx];
        const dot = p1 * dP1;
        adamStepCpu(state, off, (p0 / tau) * (0.0 - dot), lr, step1);
        adamStepCpu(state, off + 1, (p1 / tau) * (dP1 - dot), lr, step1);
      }
      const p0 = state[OFF_PROBS + 128];
      const p1 = state[OFF_PROBS + 129];
      const dotM = p1 * gCausal;
      adamStepCpu(state, 128, (p0 / tau) * (0.0 - dotM), lr, step1);
      adamStepCpu(state, 129, (p1 / tau) * (gCausal - dotM), lr, step1);
      lossCurve[step] = loss;
    } else if (taskName === "reverse") {
      gumbelSoftmaxSliceCpu(state, 0, NUM_POS_PRED, tau, seed, step);
      gumbelSoftmaxSliceCpu(state, 5, NUM_MASK, tau, seed, step);

      const gPred = new Float32Array(NUM_POS_PRED);
      const gMask = new Float32Array(NUM_MASK);
      const hitMask = new Uint8Array(10);
      let loss = 0.0;

      for (let b = 0; b < batchSize; b++) {
        const seqLen = lens[b];
        const base = b * MAX_TRAIN_LEN;
        for (let i = 0; i < seqLen; i++) {
          const tgt = targets[base + i];
          let probTgt = 0.0;
          for (let p = 0; p < NUM_POS_PRED; p++) {
            for (let m = 0; m < NUM_MASK; m++) {
              const outTok = hardAttendPos(p, m, 0, seqLen, xs, base, i);
              const hit = outTok === tgt ? 1 : 0;
              hitMask[p * 2 + m] = hit;
              if (hit) probTgt += state[OFF_PROBS + p] * state[OFF_PROBS + 5 + m];
            }
          }
          const safeProb = probTgt + 1e-7;
          loss -= Math.log(safeProb) * invTotalTok;
          const dProb = -invTotalTok / safeProb;
          for (let p = 0; p < NUM_POS_PRED; p++) {
            for (let m = 0; m < NUM_MASK; m++) {
              if (hitMask[p * 2 + m]) {
                gPred[p] += dProb * state[OFF_PROBS + 5 + m];
                gMask[m] += dProb * state[OFF_PROBS + p];
              }
            }
          }
        }
      }

      let dotP = 0.0;
      for (let p = 0; p < NUM_POS_PRED; p++) dotP += state[OFF_PROBS + p] * gPred[p];
      for (let p = 0; p < NUM_POS_PRED; p++) {
        adamStepCpu(state, p, (state[OFF_PROBS + p] / tau) * (gPred[p] - dotP), lr, step1);
      }
      const dotM = state[OFF_PROBS + 5] * gMask[0] + state[OFF_PROBS + 6] * gMask[1];
      adamStepCpu(state, 5, (state[OFF_PROBS + 5] / tau) * (gMask[0] - dotM), lr, step1);
      adamStepCpu(state, 6, (state[OFF_PROBS + 6] / tau) * (gMask[1] - dotM), lr, step1);
      lossCurve[step] = loss;
    } else if (taskName === "prevShift") {
      gumbelSoftmaxSliceCpu(state, 0, NUM_POS_PRED, tau, seed, step);
      for (let row = 0; row < K; row++) {
        gumbelSoftmaxSliceCpu(state, 5 + row * K, K, tau, seed, step);
      }

      const gPred = new Float32Array(NUM_POS_PRED);
      const gMlp = new Float32Array(K * K);
      const hTok = new Uint32Array(NUM_POS_PRED);
      const histH = new Float32Array(K);
      let loss = 0.0;

      for (let b = 0; b < batchSize; b++) {
        const seqLen = lens[b];
        const base = b * MAX_TRAIN_LEN;
        for (let i = 0; i < seqLen; i++) {
          const tgt = targets[base + i];
          histH.fill(0.0);
          for (let p = 0; p < NUM_POS_PRED; p++) {
            const tok = hardAttendPos(p, 1, 1, seqLen, xs, base, i);
            hTok[p] = tok;
            histH[tok] += state[OFF_PROBS + p];
          }
          let probTgt = 0.0;
          for (let u = 0; u < K; u++) {
            probTgt += histH[u] * state[OFF_PROBS + 5 + u * K + tgt];
          }
          const safeProb = probTgt + 1e-7;
          loss -= Math.log(safeProb) * invTotalTok;
          const dProb = -invTotalTok / safeProb;
          for (let u = 0; u < K; u++) {
            if (histH[u] > 0.0) {
              gMlp[u * K + tgt] += dProb * histH[u];
            }
          }
          for (let p = 0; p < NUM_POS_PRED; p++) {
            gPred[p] += dProb * state[OFF_PROBS + 5 + hTok[p] * K + tgt];
          }
        }
      }

      let dotP = 0.0;
      for (let p = 0; p < NUM_POS_PRED; p++) dotP += state[OFF_PROBS + p] * gPred[p];
      for (let p = 0; p < NUM_POS_PRED; p++) {
        adamStepCpu(state, p, (state[OFF_PROBS + p] / tau) * (gPred[p] - dotP), lr, step1);
      }
      for (let row = 0; row < K; row++) {
        const rowOff = 5 + row * K;
        let dotR = 0.0;
        for (let c = 0; c < K; c++) dotR += state[OFF_PROBS + rowOff + c] * gMlp[row * K + c];
        for (let c = 0; c < K; c++) {
          adamStepCpu(
            state,
            rowOff + c,
            (state[OFF_PROBS + rowOff + c] / tau) * (gMlp[row * K + c] - dotR),
            lr,
            step1
          );
        }
      }
      lossCurve[step] = loss;
    }

    if (onProgress && ((step + 1) % chunkSize === 0 || step + 1 === steps)) {
      onProgress({
        task: taskName,
        step: step + 1,
        totalSteps: steps,
        loss: lossCurve[step],
        tau,
      });
      if (typeof window !== "undefined") {
        await yieldEventLoop();
      }
    }
  }

  return {
    theta: state.slice(0, thetaLen),
    lossCurve,
    finalLoss: lossCurve[steps - 1],
    steps,
    elapsedMs: performance.now() - t0,
  };
}

// ----------------------------------------------------------------------------
// Snapping & Held-Out Length Generalization (n = 8, 12, 16)
// ----------------------------------------------------------------------------

export function snapParameters(histTheta, revTheta, prevTheta) {
  const histPred = [];
  for (let q = 0; q < K; q++) {
    const row = [];
    for (let k = 0; k < K; k++) {
      const off = (q * K + k) * 2;
      row.push(histTheta[off + 1] > histTheta[off]);
    }
    histPred.push(row);
  }
  const histMask = argmaxSlice(histTheta, 128, 2);
  const revPred = argmaxSlice(revTheta, 0, NUM_POS_PRED);
  const revMask = argmaxSlice(revTheta, 5, NUM_MASK);
  const prevPred = argmaxSlice(prevTheta, 0, NUM_POS_PRED);
  const prevMlp = [];
  for (let u = 0; u < K; u++) {
    prevMlp.push(argmaxSlice(prevTheta, 5 + u * K, K));
  }
  return {
    histPred,
    histMask,
    histMaskName: MASK_NAMES[histMask],
    revPred,
    revPredName: POS_PRED_NAMES[revPred],
    revMask,
    revMaskName: MASK_NAMES[revMask],
    prevPred,
    prevPredName: POS_PRED_NAMES[prevPred],
    prevMlp,
  };
}

export function evaluateHeldOut(snapped, evalSeed = 1337, seqsPerLen = 512) {
  const rng = makeRng(evalSeed);
  const evalLens = [8, 12, 16];
  const results = [];

  for (const seqLen of evalLens) {
    let okHist = 0;
    let okRev = 0;
    let okPrev = 0;
    let total = 0;
    const x = new Uint32Array(seqLen);

    for (let s = 0; s < seqsPerLen; s++) {
      for (let i = 0; i < seqLen; i++) x[i] = rng.nextInt(0, K - 1);
      for (let i = 0; i < seqLen; i++) {
        total++;

        let hGot = 0;
        let hExp = 0;
        for (let j = 0; j < seqLen; j++) {
          if (x[j] === x[i]) hExp++;
          if (snapped.histMask === 1 && j > i) continue;
          if (snapped.histPred[x[i]][x[j]]) hGot++;
        }
        if (hGot === hExp) okHist++;

        const rGot = hardAttendPos(snapped.revPred, snapped.revMask, 0, seqLen, x, 0, i);
        if (rGot === x[seqLen - 1 - i]) okRev++;

        const pMid = hardAttendPos(snapped.prevPred, 1, 1, seqLen, x, 0, i);
        const pGot = snapped.prevMlp[pMid];
        const pExp = ((i === 0 ? x[0] : x[i - 1]) + 1) % K;
        if (pGot === pExp) okPrev++;
      }
    }

    results.push({
      length: seqLen,
      total,
      hist: { correct: okHist, total, pct: (100.0 * okHist) / total },
      reverse: { correct: okRev, total, pct: (100.0 * okRev) / total },
      prevShift: { correct: okPrev, total, pct: (100.0 * okPrev) / total },
    });
  }
  return results;
}

// ----------------------------------------------------------------------------
// Dependent Haskell Source Emission (LearnedWeights.hs & LearnedCircuits.hs)
// ----------------------------------------------------------------------------

function emitFin(v) {
  let s = "FZ";
  for (let i = 0; i < v; i++) s = `FS (${s})`;
  return s;
}

export function emitLearnedWeightsHs(snapped) {
  const lines = [];
  lines.push("{-# LANGUAGE DependentTypes #-}");
  lines.push("{-# LANGUAGE GADTs #-}");
  lines.push("{-# LANGUAGE NoListTuplePuns #-}");
  lines.push("{-# OPTIONS_GHC -Werror=incomplete-patterns #-}");
  lines.push("");
  lines.push("-- | Snapped discrete weights emitted from browser WebGPU/CPU");
  lines.push("-- Gumbel-softmax training (n <= 6, K = 8). Contains zero proofs.");
  lines.push("module LearnedWeights (");
  lines.push("    TrainedTag (..),");
  lines.push("    K8,");
  lines.push("    sk8 (..),");
  lines.push("    learnedHistPredTable (..),");
  lines.push("    learnedHistTP (..),");
  lines.push("    learnedReverseTP (..),");
  lines.push("    learnedPrevShiftMlpTbl (..),");
  lines.push("    learnedPrevShiftTP (..),");
  lines.push(") where");
  lines.push("");
  lines.push("import Data.Fin.Dependent (Fin (..))");
  lines.push("import Data.Nat.Dependent (Nat (..))");
  lines.push("import Data.Transformer.RASP.Dependent");
  lines.push("import Data.Vec.Dependent (Vec (..))");
  lines.push("import Prelude (Bool (..))");
  lines.push("");
  lines.push("-- | Tag indexing snapped trained parameters so Dependent GHC retains");
  lines.push("-- checked source-table equations for zero-overhead Refl proofs.");
  lines.push("data TrainedTag = Trained");
  lines.push("");
  lines.push("-- | Alphabet size K = 8.");
  lines.push("type K8 = Succ (Succ (Succ (Succ (Succ (Succ (Succ (Succ Zero)))))))");
  lines.push("");
  lines.push("-- | Singleton for alphabet size K = 8.");
  lines.push("sk8 :: SNat K8");
  lines.push("sk8 = SS (SS (SS (SS (SS (SS (SS (SS SZ)))))))");
  lines.push("");
  lines.push("-- | 8x8 binary predicate matrix snapped from Gumbel-softmax logits.");
  lines.push("learnedHistPredTable :: TrainedTag -> PredTable K8");
  lines.push("learnedHistPredTable Trained =");
  for (let q = 0; q < K; q++) {
    let row = "    VCons (";
    for (let k = 0; k < K; k++) {
      row += `VCons ${snapped.histPred[q][k] ? "True" : "False"} (`;
    }
    row += "VNil" + ")".repeat(K) + ")";
    if (q > 0) row = "      (" + row;
    lines.push(row);
  }
  lines.push("      VNil" + ")".repeat(K - 1));
  lines.push("");
  lines.push("-- | Snapped 1-layer discrete Transformer Program trained on token histograms (n <= 6).");
  lines.push("learnedHistTP :: TrainedTag -> TProgram K8 (VNum : InitCtx) VNum");
  lines.push("learnedHistTP Trained =");
  lines.push("    MkTProgram");
  lines.push(`        (TLSnoc TLNil (TWidthAttnHead VHere VHere (learnedHistPredTable Trained) ${snapped.histMaskName}))`);
  lines.push("        VHere");
  lines.push("");
  lines.push("-- | Snapped 1-layer positional Transformer Program trained on reversal (n <= 6).");
  lines.push("learnedReverseTP :: TrainedTag -> TProgram K8 (VCat : InitCtx) VCat");
  lines.push("learnedReverseTP Trained =");
  lines.push("    MkTProgram");
  lines.push(`        (TLSnoc TLNil (TPosCatAttnHead (VThere (VThere VHere)) (VThere (VThere VHere)) VHere ${snapped.revPredName} ${snapped.revMaskName} CatFirst))`);
  lines.push("        VHere");
  lines.push("");
  lines.push("-- | 8-entry discrete MLP lookup table snapped from Gumbel-softmax logits.");
  lines.push("learnedPrevShiftMlpTbl :: TrainedTag -> Vec (Fin K8) K8");
  lines.push("learnedPrevShiftMlpTbl Trained =");
  for (let u = 0; u < K; u++) {
    const line = `    VCons (${emitFin(snapped.prevMlp[u])})`;
    lines.push(u > 0 ? "      (" + line : line);
  }
  lines.push("      VNil" + ")".repeat(K - 1));
  lines.push("");
  lines.push("-- | Snapped 2-layer causal Transformer Program (attention + discrete MLP, trained on n <= 6).");
  lines.push("learnedPrevShiftTP :: TrainedTag -> TProgram K8 (VCat : VCat : InitCtx) VCat");
  lines.push("learnedPrevShiftTP Trained =");
  lines.push("    MkTProgram");
  lines.push("        ( TLSnoc");
  lines.push(`            (TLSnoc TLNil (TPosCatAttnHead (VThere (VThere VHere)) (VThere (VThere VHere)) VHere ${snapped.prevPredName} Causal CatNearestLeft))`);
  lines.push("            (TCatMLP1 VHere (learnedPrevShiftMlpTbl Trained))");
  lines.push("        )");
  lines.push("        VHere");
  return lines.join("\n") + "\n";
}

export function emitLearnedCircuitsHs(snapped) {
  const isPosPrev = snapped.prevPredName === "PosPrev";
  const prevSection = isPosPrev
    ? `-- | Proof by Refl that GPU-trained prevShift weights equal canonical tpPrevShift.
learnedPrevShiftEqCanonical ::
    learnedPrevShiftTP Trained :~: tpPrevShift sk8 (learnedPrevShiftMlpTbl Trained)
learnedPrevShiftEqCanonical = Refl

prevSpecZeroFromEq ::
    forall {m :: Nat} (p :: TProgram K8 (VCat : VCat : InitCtx) VCat).
    foreach (sk :: SNat K8) ->
    foreach (tbl :: Vec (Fin K8) K8) ->
    p :~: tpPrevShift sk tbl ->
    (foreach (x :: Fin K8) -> lookupTable1 tbl x :~: shiftMod8 x) ->
    foreach (sm :: SNat m) ->
    foreach (xs :: SSeq (Succ m) (Fin K8)) ->
    sseqAt (evalTPCat (SS sm) p xs) FZ :~: shiftMod8 (sseqAt xs FZ)
prevSpecZeroFromEq sk tbl Refl mlpEq sm xs =
    trans (tpPrevShiftSpecZero sk tbl sm xs) (mlpEq (sseqAt xs FZ))

-- | Position-0 BOS specification of learnedPrevShiftTP for ALL non-empty lengths.
learnedPrevShiftSpecZero ::
    forall {m :: Nat}.
    foreach (sm :: SNat m) ->
    foreach (xs :: SSeq (Succ m) (Fin K8)) ->
    sseqAt (evalTPCat (SS sm) (learnedPrevShiftTP Trained) xs) FZ :~: shiftMod8 (sseqAt xs FZ)
learnedPrevShiftSpecZero =
    prevSpecZeroFromEq sk8 (learnedPrevShiftMlpTbl Trained) learnedPrevShiftEqCanonical learnedMlpIsShiftMod8

prevSpecSuccFromEq ::
    forall {m :: Nat} (p :: TProgram K8 (VCat : VCat : InitCtx) VCat).
    foreach (sk :: SNat K8) ->
    foreach (tbl :: Vec (Fin K8) K8) ->
    p :~: tpPrevShift sk tbl ->
    (foreach (x :: Fin K8) -> lookupTable1 tbl x :~: shiftMod8 x) ->
    foreach (sm :: SNat m) ->
    foreach (xs :: SSeq (Succ m) (Fin K8)) ->
    foreach (j :: Fin m) ->
    sseqAt (evalTPCat (SS sm) p xs) (FS j) :~: shiftMod8 (sseqAt xs (weakenFin j))
prevSpecSuccFromEq sk tbl Refl mlpEq sm xs j =
    trans (tpPrevShiftSpecSucc sk tbl sm xs j) (mlpEq (sseqAt xs (weakenFin j)))

-- | Position-(j+1) shift specification of learnedPrevShiftTP for ALL non-empty lengths.
learnedPrevShiftSpecSucc ::
    forall {m :: Nat}.
    foreach (sm :: SNat m) ->
    foreach (xs :: SSeq (Succ m) (Fin K8)) ->
    foreach (j :: Fin m) ->
    sseqAt (evalTPCat (SS sm) (learnedPrevShiftTP Trained) xs) (FS j) :~: shiftMod8 (sseqAt xs (weakenFin j))
learnedPrevShiftSpecSucc =
    prevSpecSuccFromEq sk8 (learnedPrevShiftMlpTbl Trained) learnedPrevShiftEqCanonical learnedMlpIsShiftMod8

prevExtEqFromEq ::
    forall {m :: Nat} (p :: TProgram K8 (VCat : VCat : InitCtx) VCat).
    foreach (sk :: SNat K8) ->
    foreach (tbl :: Vec (Fin K8) K8) ->
    p :~: tpPrevShift sk tbl ->
    foreach (sm :: SNat m) ->
    foreach (xs :: SSeq (Succ m) (Fin K8)) ->
    evalTPCat (SS sm) p xs :~: evalTPCat (SS sm) (tpPrevShift sk tbl) xs
prevExtEqFromEq _ _ Refl _ _ = Refl

-- | Extensional equivalence for ALL lengths n = Succ m.
learnedPrevShiftExtEqCanonical ::
    forall {m :: Nat}.
    foreach (sm :: SNat m) ->
    foreach (xs :: SSeq (Succ m) (Fin K8)) ->
    evalTPCat (SS sm) (learnedPrevShiftTP Trained) xs :~: evalTPCat (SS sm) (tpPrevShift sk8 (learnedPrevShiftMlpTbl Trained)) xs
learnedPrevShiftExtEqCanonical =
    prevExtEqFromEq sk8 (learnedPrevShiftMlpTbl Trained) learnedPrevShiftEqCanonical`
    : `-- Prefix-true boolean row matching k < q.
prefixTrueRow :: forall {n :: Nat}. SNat n -> Fin n -> SSeq n Bool
prefixTrueRow SZ i = case i of {}
prefixTrueRow (SS m) FZ = sreplicate (SS m) False
prefixTrueRow (SS m) (FS j) = VCons True (prefixTrueRow m j)

sseqAtPrefixTrueRow ::
    forall {n :: Nat}.
    foreach (sn :: SNat n) ->
    foreach (q :: Fin n) ->
    foreach (k :: Fin n) ->
    sseqAt (prefixTrueRow sn q) k :~: ltFin k q
sseqAtPrefixTrueRow SZ q _ = case q of {}
sseqAtPrefixTrueRow (SS _) FZ FZ = Refl
sseqAtPrefixTrueRow (SS m) FZ (FS j) = sseqAtReplicate m False j
sseqAtPrefixTrueRow (SS _) (FS _) FZ = Refl
sseqAtPrefixTrueRow (SS m) (FS q') (FS k') = sseqAtPrefixTrueRow m q' k'

andLeLt ::
    forall {n :: Nat}.
    foreach (k :: Fin n) ->
    foreach (q :: Fin n) ->
    andBool (leFin k q) (ltFin k q) :~: ltFin k q
andLeLt FZ FZ = Refl
andLeLt FZ (FS _) = Refl
andLeLt (FS _) FZ = Refl
andLeLt (FS k') (FS q') = andLeLt k' q'

sseqAtSelAndRowL ::
    forall {n :: Nat}.
    foreach (r1 :: SSeq n Bool) ->
    foreach (r2 :: SSeq n Bool) ->
    foreach (j :: Fin n) ->
    sseqAt (selAndRow r1 r2) j :~: andBool (sseqAt r1 j) (sseqAt r2 j)
sseqAtSelAndRowL VNil VNil j = case j of {}
sseqAtSelAndRowL (VCons _ _) (VCons _ _) FZ = Refl
sseqAtSelAndRowL (VCons _ r1) (VCons _ r2) (FS j) = sseqAtSelAndRowL r1 r2 j

sseqAtSelAndL ::
    forall {m :: Nat} {n :: Nat}.
    foreach (s1 :: Vec (SSeq n Bool) m) ->
    foreach (s2 :: Vec (SSeq n Bool) m) ->
    foreach (i :: Fin m) ->
    sseqAt (selAnd s1 s2) i :~: selAndRow (sseqAt s1 i) (sseqAt s2 i)
sseqAtSelAndL VNil VNil i = case i of {}
sseqAtSelAndL (VCons _ _) (VCons _ _) FZ = Refl
sseqAtSelAndL (VCons _ s1) (VCons _ s2) (FS i) = sseqAtSelAndL s1 s2 i

sseqAtSelectPosRowL ::
    forall {n :: Nat} {m :: Nat}.
    foreach (sn :: SNat n) ->
    foreach (p :: PosPred) ->
    foreach (ks :: Vec (Fin n) m) ->
    foreach (q :: Fin n) ->
    foreach (j :: Fin m) ->
    sseqAt (selectPosRow sn p ks q) j :~: evalPosPred sn p (sseqAt ks j) q
sseqAtSelectPosRowL _ _ VNil _ j = case j of {}
sseqAtSelectPosRowL _ _ (VCons _ _) _ FZ = Refl
sseqAtSelectPosRowL sn p (VCons _ ks) q (FS j) = sseqAtSelectPosRowL sn p ks q j

sseqAtSelectPosL ::
    forall {n :: Nat} {m :: Nat} {r :: Nat}.
    foreach (sn :: SNat n) ->
    foreach (p :: PosPred) ->
    foreach (ks :: Vec (Fin n) m) ->
    foreach (qs :: Vec (Fin n) r) ->
    foreach (i :: Fin r) ->
    sseqAt (selectPos sn p ks qs) i :~: selectPosRow sn p ks (sseqAt qs i)
sseqAtSelectPosL _ _ _ VNil i = case i of {}
sseqAtSelectPosL _ _ _ (VCons _ _) FZ = Refl
sseqAtSelectPosL sn p ks (VCons _ qs) (FS i) = sseqAtSelectPosL sn p ks qs i

selAtSelectPosL ::
    forall {n :: Nat}.
    foreach (sn :: SNat n) ->
    foreach (p :: PosPred) ->
    foreach (i :: Fin n) ->
    foreach (j :: Fin n) ->
    selAt (selectPos sn p (indices sn) (indices sn)) i j :~: evalPosPred sn p j i
selAtSelectPosL sn p i j =
    trans
        (cong (\\row -> sseqAt row j) (sseqAtSelectPosL sn p (indices sn) (indices sn) i))
        ( trans
            (sseqAtSelectPosRowL sn p (indices sn) (sseqAt (indices sn) i) j)
            (cong2 (evalPosPred sn p) (sseqAtIndices sn j) (sseqAtIndices sn i))
        )

ltFullRowEqPrefix ::
    forall {m :: Nat}.
    foreach (sm :: SNat m) ->
    foreach (i :: Fin (Succ m)) ->
    sseqAt (selAnd (causalSel (SS sm)) (maskSel Causal (SS sm) (selectPos (SS sm) PosLt (indices (SS sm)) (indices (SS sm))))) i
        :~: prefixTrueRow (SS sm) i
ltFullRowEqPrefix sm i =
    let sLt = selectPos (SS sm) PosLt (indices (SS sm)) (indices (SS sm))
        sMask = maskSel Causal (SS sm) sLt
        sFull = selAnd (causalSel (SS sm)) sMask
     in sseqExt
            (SS sm)
            (sseqAt sFull i)
            (prefixTrueRow (SS sm) i)
            ( \\j ->
                let cEq :: selAt (causalSel (SS sm)) i j :~: leFin j i
                    cEq = selAtSelectPosL (SS sm) PosLe i j
                    lEq :: selAt sLt i j :~: ltFin j i
                    lEq = selAtSelectPosL (SS sm) PosLt i j
                    mEq :: selAt sMask i j :~: ltFin j i
                    mEq =
                        trans
                            (cong (\\r -> sseqAt r j) (sseqAtSelAndL (causalSel (SS sm)) sLt i))
                            ( trans
                                (sseqAtSelAndRowL (sseqAt (causalSel (SS sm)) i) (sseqAt sLt i) j)
                                (trans (cong2 andBool cEq lEq) (andLeLt j i))
                            )
                    fEq :: selAt sFull i j :~: ltFin j i
                    fEq =
                        trans
                            (cong (\\r -> sseqAt r j) (sseqAtSelAndL (causalSel (SS sm)) sMask i))
                            ( trans
                                (sseqAtSelAndRowL (sseqAt (causalSel (SS sm)) i) (sseqAt sMask i) j)
                                (trans (cong2 andBool cEq mEq) (andLeLt j i))
                            )
                 in trans fEq (sym (sseqAtPrefixTrueRow (SS sm) i j))
            )

aggLastMaybeReplicateFalseL ::
    forall {a} {n :: Nat}.
    foreach (sn :: SNat n) ->
    foreach (xs :: SSeq n a) ->
    aggLastMaybe (sreplicate sn False) xs :~: NoVal
aggLastMaybeReplicateFalseL SZ VNil = Refl
aggLastMaybeReplicateFalseL (SS m) (VCons _ xs) =
    case aggLastMaybeReplicateFalseL m xs of
        Refl -> Refl

aggLastMaybePrefixSucc ::
    forall {a} {m :: Nat}.
    foreach (sm :: SNat m) ->
    foreach (j :: Fin m) ->
    foreach (xs :: SSeq (Succ m) a) ->
    aggLastMaybe (prefixTrueRow (SS sm) (FS j)) xs :~: HasVal (sseqAt xs (weakenFin j))
aggLastMaybePrefixSucc SZ j _ = case j of {}
aggLastMaybePrefixSucc (SS p) FZ (VCons _ rest) =
    case aggLastMaybeReplicateFalseL (SS p) rest of
        Refl -> Refl
aggLastMaybePrefixSucc (SS p) (FS j') (VCons _ rest) =
    case aggLastMaybePrefixSucc p j' rest of
        Refl -> Refl

sseqAtRaspMapAggLastL ::
    forall {k :: Nat} {m :: Nat} {n :: Nat}.
    foreach (tbl :: Vec (Fin k) k) ->
    foreach (rows :: Vec (SSeq n Bool) m) ->
    foreach (vs :: SSeq n (Fin k)) ->
    foreach (def :: Fin k) ->
    foreach (i :: Fin m) ->
    sseqAt (raspMapTable1 tbl (aggLastRows rows vs def)) i
        :~: lookupTable1 tbl (fromMaybeVal def (aggLastMaybe (sseqAt rows i) vs))
sseqAtRaspMapAggLastL _ VNil _ _ i = case i of {}
sseqAtRaspMapAggLastL _ (VCons _ _) _ _ FZ = Refl
sseqAtRaspMapAggLastL tbl (VCons _ rows) vs def (FS i) = sseqAtRaspMapAggLastL tbl rows vs def i

learnedPrevShiftSpecZeroRaw ::
    forall {m :: Nat}.
    foreach (sm :: SNat m) ->
    foreach (xs :: SSeq (Succ m) (Fin K8)) ->
    sseqAt (evalTPCat (SS sm) (learnedPrevShiftTP Trained) xs) FZ :~: lookupTable1 (learnedPrevShiftMlpTbl Trained) (sseqAt xs FZ)
learnedPrevShiftSpecZeroRaw sm (VCons x0 rest) =
    let sMask = maskSel Causal (SS sm) (selectPos (SS sm) PosLt (indices (SS sm)) (indices (SS sm)))
        sFull = selAnd (causalSel (SS sm)) sMask
     in case decompileTPSoundCat sk8 (SS sm) (learnedPrevShiftTP Trained) (VCons x0 rest) of
            Refl ->
                case trans
                    (cong (\\row -> fromMaybeVal x0 (aggLastMaybe row (VCons x0 rest))) (ltFullRowEqPrefix sm FZ))
                    (cong (fromMaybeVal x0) (aggLastMaybeReplicateFalseL (SS sm) (VCons x0 rest))) of
                    Refl -> sseqAtRaspMapAggLastL (learnedPrevShiftMlpTbl Trained) sFull (VCons x0 rest) x0 FZ

learnedPrevShiftSpecSuccRaw ::
    forall {m :: Nat}.
    foreach (sm :: SNat m) ->
    foreach (xs :: SSeq (Succ m) (Fin K8)) ->
    foreach (j :: Fin m) ->
    sseqAt (evalTPCat (SS sm) (learnedPrevShiftTP Trained) xs) (FS j) :~: lookupTable1 (learnedPrevShiftMlpTbl Trained) (sseqAt xs (weakenFin j))
learnedPrevShiftSpecSuccRaw sm (VCons x0 rest) j =
    let sMask = maskSel Causal (SS sm) (selectPos (SS sm) PosLt (indices (SS sm)) (indices (SS sm)))
        sFull = selAnd (causalSel (SS sm)) sMask
     in case decompileTPSoundCat sk8 (SS sm) (learnedPrevShiftTP Trained) (VCons x0 rest) of
            Refl ->
                case trans
                    (cong (\\row -> fromMaybeVal x0 (aggLastMaybe row (VCons x0 rest))) (ltFullRowEqPrefix sm (FS j)))
                    (cong (fromMaybeVal x0) (aggLastMaybePrefixSucc sm j (VCons x0 rest))) of
                    Refl -> sseqAtRaspMapAggLastL (learnedPrevShiftMlpTbl Trained) sFull (VCons x0 rest) x0 (FS j)

-- | Position-0 BOS specification of learnedPrevShiftTP for ALL non-empty lengths.
learnedPrevShiftSpecZero ::
    forall {m :: Nat}.
    foreach (sm :: SNat m) ->
    foreach (xs :: SSeq (Succ m) (Fin K8)) ->
    sseqAt (evalTPCat (SS sm) (learnedPrevShiftTP Trained) xs) FZ :~: shiftMod8 (sseqAt xs FZ)
learnedPrevShiftSpecZero sm xs =
    trans (learnedPrevShiftSpecZeroRaw sm xs) (learnedMlpIsShiftMod8 (sseqAt xs FZ))

-- | Position-(j+1) shift specification of learnedPrevShiftTP for ALL non-empty lengths.
learnedPrevShiftSpecSucc ::
    forall {m :: Nat}.
    foreach (sm :: SNat m) ->
    foreach (xs :: SSeq (Succ m) (Fin K8)) ->
    foreach (j :: Fin m) ->
    sseqAt (evalTPCat (SS sm) (learnedPrevShiftTP Trained) xs) (FS j) :~: shiftMod8 (sseqAt xs (weakenFin j))
learnedPrevShiftSpecSucc sm xs j =
    trans (learnedPrevShiftSpecSuccRaw sm xs j) (learnedMlpIsShiftMod8 (sseqAt xs (weakenFin j)))

-- | Extensional equivalence for ALL lengths n = Succ m: GPU-discovered PosLt circuit
-- produces the exact same output stream as canonical PosPrev tpPrevShift.
learnedPrevShiftExtEqCanonical ::
    forall {m :: Nat}.
    foreach (sm :: SNat m) ->
    foreach (xs :: SSeq (Succ m) (Fin K8)) ->
    evalTPCat (SS sm) (learnedPrevShiftTP Trained) xs :~: evalTPCat (SS sm) (tpPrevShift sk8 (learnedPrevShiftMlpTbl Trained)) xs
learnedPrevShiftExtEqCanonical sm xs =
    sseqExt
        (SS sm)
        (evalTPCat (SS sm) (learnedPrevShiftTP Trained) xs)
        (evalTPCat (SS sm) (tpPrevShift sk8 (learnedPrevShiftMlpTbl Trained)) xs)
        ( \\i ->
            case i of
                FZ -> trans (learnedPrevShiftSpecZeroRaw sm xs) (sym (tpPrevShiftSpecZero sk8 (learnedPrevShiftMlpTbl Trained) sm xs))
                FS j -> trans (learnedPrevShiftSpecSuccRaw sm xs j) (sym (tpPrevShiftSpecSucc sk8 (learnedPrevShiftMlpTbl Trained) sm xs j))
        )`;

  const imports = isPosPrev
    ? `import Data.Fin.Dependent (Fin (..), weakenFin (..))
import Data.Nat.Dependent (LE (..), Nat (..))
import Data.Transformer.RASP.Dependent
import Data.Type.Equality.Dependent (trans, (:~:) (Refl))
import Data.Vec.Dependent (Vec)
import LearnedWeights`
    : `import Data.Fin.Dependent (Fin (..), weakenFin (..))
import Data.Nat.Dependent (LE (..), Nat (..))
import Data.Transformer.RASP.Dependent
import Data.Type.Equality.Dependent (cong, cong2, sym, trans, (:~:) (Refl))
import Data.Vec.Dependent (Vec (..))
import LearnedWeights
import Prelude (Bool (..))`;

  return `{-# LANGUAGE DependentTypes #-}
{-# LANGUAGE EmptyCase #-}
{-# LANGUAGE GADTs #-}
{-# LANGUAGE NoListTuplePuns #-}
{-# OPTIONS_GHC -Werror=incomplete-patterns #-}

-- | Machine-checked Dependent Haskell proofs certifying the snapped weights
-- exported by "LearnedWeights" for ALL sequence lengths n :: Nat.
module LearnedCircuits (
    module LearnedWeights,
    learnedHistEqCanonical,
    learnedHistDecompPredEq,
    learnedHistSpec,
    learnedHistGeOne,
    learnedHistConst,
    learnedReverseEqCanonical,
    learnedReverseSpec,
    learnedReverseInvol,
    shiftMod8 (..),
    learnedMlpIsShiftMod8,
    learnedPrevShiftSpecZero,
    learnedPrevShiftSpecSucc,
    learnedPrevShiftExtEqCanonical,
) where

${imports}

-- | Single matrix-equality check: snapped 8x8 predicate matrix equals eqPredTable sk8.
learnedHistPredEq :: learnedHistPredTable Trained :~: eqPredTable sk8
learnedHistPredEq = Refl

mkHistEq ::
    forall (tbl :: PredTable K8).
    foreach (sk :: SNat K8) ->
    tbl :~: eqPredTable sk ->
    MkTProgram (TLSnoc TLNil (TWidthAttnHead VHere VHere tbl BiDir)) VHere :~: tpHist sk
mkHistEq (SS _) Refl = Refl

-- | Proof that trained histogram weights equal canonical tpHist.
learnedHistEqCanonical :: learnedHistTP Trained :~: tpHist sk8
learnedHistEqCanonical = mkHistEq sk8 learnedHistPredEq

decompFromEq ::
    forall (tbl :: PredTable K8).
    foreach (sk :: SNat K8) ->
    tbl :~: eqPredTable sk ->
    decompilePredTable sk tbl :~: RPEq
decompFromEq sk Refl = decompilePredEqTable sk

-- | Proof that lossless decompilation recovers symbolic RPEq (key == query).
learnedHistDecompPredEq :: decompilePredTable sk8 (learnedHistPredTable Trained) :~: RPEq
learnedHistDecompPredEq = decompFromEq sk8 learnedHistPredEq

histSpecFromEq ::
    forall {n :: Nat} (p :: TProgram K8 (VNum : InitCtx) VNum).
    foreach (sk :: SNat K8) ->
    p :~: tpHist sk ->
    foreach (sn :: SNat n) ->
    foreach (xs :: SSeq n (Fin K8)) ->
    evalTPNum sn p xs :~: raspHistFin xs
histSpecFromEq sk Refl sn xs = tpHistSpec sk sn xs

-- | Length-polymorphic correctness of learnedHistTP for ALL n :: Nat.
learnedHistSpec ::
    forall {n :: Nat}.
    foreach (sn :: SNat n) ->
    foreach (xs :: SSeq n (Fin K8)) ->
    evalTPNum sn (learnedHistTP Trained) xs :~: raspHistFin xs
learnedHistSpec = histSpecFromEq sk8 learnedHistEqCanonical

histGeOneFromEq ::
    forall {n :: Nat} (p :: TProgram K8 (VNum : InitCtx) VNum).
    foreach (sk :: SNat K8) ->
    p :~: tpHist sk ->
    foreach (sn :: SNat n) ->
    foreach (xs :: SSeq n (Fin K8)) ->
    foreach (i :: Fin n) ->
    LE (Succ Zero) (sseqAt (evalTPNum sn p xs) i)
histGeOneFromEq sk Refl sn xs i = tpHistGeOne sk sn xs i

-- | Every output frequency of learnedHistTP is at least 1 for ALL n :: Nat.
learnedHistGeOne ::
    forall {n :: Nat}.
    foreach (sn :: SNat n) ->
    foreach (xs :: SSeq n (Fin K8)) ->
    foreach (i :: Fin n) ->
    LE (Succ Zero) (sseqAt (evalTPNum sn (learnedHistTP Trained) xs) i)
learnedHistGeOne = histGeOneFromEq sk8 learnedHistEqCanonical

histConstFromEq ::
    forall {n :: Nat} (p :: TProgram K8 (VNum : InitCtx) VNum).
    foreach (sk :: SNat K8) ->
    p :~: tpHist sk ->
    foreach (sn :: SNat n) ->
    foreach (c :: Fin K8) ->
    foreach (i :: Fin n) ->
    sseqAt (evalTPNum sn p (sreplicate sn c)) i :~: n
histConstFromEq sk Refl sn c i = tpHistConst sk sn c i

-- | On any constant sequence of arbitrary length n, learnedHistTP outputs n everywhere.
learnedHistConst ::
    forall {n :: Nat}.
    foreach (sn :: SNat n) ->
    foreach (c :: Fin K8) ->
    foreach (i :: Fin n) ->
    sseqAt (evalTPNum sn (learnedHistTP Trained) (sreplicate sn c)) i :~: n
learnedHistConst = histConstFromEq sk8 learnedHistEqCanonical

-- | Proof by Refl that trained reversal weights equal canonical tpReverse.
learnedReverseEqCanonical :: learnedReverseTP Trained :~: tpReverse sk8
learnedReverseEqCanonical = Refl

-- | Length-polymorphic correctness of learnedReverseTP for ALL n :: Nat.
learnedReverseSpec ::
    forall {n :: Nat}.
    foreach (sn :: SNat n) ->
    foreach (xs :: SSeq n (Fin K8)) ->
    evalTPCat sn (learnedReverseTP Trained) xs :~: raspReverse sn xs
learnedReverseSpec sn xs =
    case learnedReverseEqCanonical of
        Refl -> tpReverseSpec sk8 sn xs

-- | Involution theorem: applying learnedReverseTP twice recovers xs for ALL n :: Nat.
learnedReverseInvol ::
    forall {n :: Nat}.
    foreach (sn :: SNat n) ->
    foreach (xs :: SSeq n (Fin K8)) ->
    evalTPCat sn (learnedReverseTP Trained) (evalTPCat sn (learnedReverseTP Trained) xs) :~: xs
learnedReverseInvol sn xs =
    case learnedReverseEqCanonical of
        Refl -> tpReverseInvol sk8 sn xs

-- | Exact specification of modular +1 shift on Fin 8.
shiftMod8 :: Fin K8 -> Fin K8
shiftMod8 FZ = FS FZ
shiftMod8 (FS FZ) = FS (FS FZ)
shiftMod8 (FS (FS FZ)) = FS (FS (FS FZ))
shiftMod8 (FS (FS (FS FZ))) = FS (FS (FS (FS FZ)))
shiftMod8 (FS (FS (FS (FS FZ)))) = FS (FS (FS (FS (FS FZ))))
shiftMod8 (FS (FS (FS (FS (FS FZ))))) = FS (FS (FS (FS (FS (FS FZ)))))
shiftMod8 (FS (FS (FS (FS (FS (FS FZ)))))) = FS (FS (FS (FS (FS (FS (FS FZ))))))
shiftMod8 (FS (FS (FS (FS (FS (FS (FS FZ))))))) = FZ
shiftMod8 (FS (FS (FS (FS (FS (FS (FS (FS i)))))))) = case i of {}

-- | Machine-checked proof that the trained MLP table computes (x + 1) mod 8.
learnedMlpIsShiftMod8 :: foreach (x :: Fin K8) -> lookupTable1 (learnedPrevShiftMlpTbl Trained) x :~: shiftMod8 x
learnedMlpIsShiftMod8 FZ = Refl
learnedMlpIsShiftMod8 (FS FZ) = Refl
learnedMlpIsShiftMod8 (FS (FS FZ)) = Refl
learnedMlpIsShiftMod8 (FS (FS (FS FZ))) = Refl
learnedMlpIsShiftMod8 (FS (FS (FS (FS FZ)))) = Refl
learnedMlpIsShiftMod8 (FS (FS (FS (FS (FS FZ))))) = Refl
learnedMlpIsShiftMod8 (FS (FS (FS (FS (FS (FS FZ)))))) = Refl
learnedMlpIsShiftMod8 (FS (FS (FS (FS (FS (FS (FS FZ))))))) = Refl
learnedMlpIsShiftMod8 (FS (FS (FS (FS (FS (FS (FS (FS i)))))))) = case i of {}

${prevSection}
`;
}

// ----------------------------------------------------------------------------
// Top-Level Entry Point: Train All 3 Tasks (WebGPU with CPU Fallback)
// ----------------------------------------------------------------------------

async function buildWebGPUPipelines(device, wgslCode) {
  const shaderModule = device.createShaderModule({
    label: "train_tp.wgsl",
    code: wgslCode,
  });
  const info = await shaderModule.getCompilationInfo();
  const errors = info.messages.filter((m) => m.type === "error");
  if (errors.length > 0) {
    const details = errors
      .map((e) => `line ${e.lineNum}:${e.linePos}: ${e.message}`)
      .join("\n");
    throw new Error(`WGSL compilation failed:\n${details}`);
  }

  const bindGroupLayout = device.createBindGroupLayout({
    entries: [
      { binding: 0, visibility: GPUShaderStage.COMPUTE, buffer: { type: "read-only-storage" } },
      { binding: 1, visibility: GPUShaderStage.COMPUTE, buffer: { type: "storage" } },
      { binding: 2, visibility: GPUShaderStage.COMPUTE, buffer: { type: "storage" } },
      { binding: 3, visibility: GPUShaderStage.COMPUTE, buffer: { type: "storage" } },
      { binding: 4, visibility: GPUShaderStage.COMPUTE, buffer: { type: "storage" } },
    ],
  });
  const pipelineLayout = device.createPipelineLayout({
    bindGroupLayouts: [bindGroupLayout],
  });

  const mk = (entryPoint) =>
    device.createComputePipeline({
      layout: pipelineLayout,
      compute: { module: shaderModule, entryPoint },
    });

  return {
    bindGroupLayout,
    wgslMessages: info.messages.length,
    hist: {
      sample: mk("sample_hist"),
      fb: mk("fb_hist"),
      reduce: mk("reduce_adam_hist"),
    },
    reverse: {
      sample: mk("sample_reverse"),
      fb: mk("fb_reverse"),
      reduce: mk("reduce_adam_reverse"),
    },
    prevShift: {
      sample: mk("sample_prevshift"),
      fb: mk("fb_prevshift"),
      reduce: mk("reduce_adam_prevshift"),
    },
  };
}

export async function trainAllTasks({
  seed = 42,
  batchSize = 2048,
  chunkSize = 50,
  preferCpu = false,
  wgslUrl = null,
  wgslSource = null,
  onProgress = null,
} = {}) {
  const dataset = createTrainingDataset(seed, batchSize);
  let backend = "cpu-fallback";
  let backendReason = preferCpu ? "CPU fallback selected explicitly." : null;
  let adapterInfo = null;
  let wgslMessages = 0;
  let gpuDevice = null;
  let pipelines = null;

  if (!preferCpu) {
    const probe = await detectWebGPU();
    if (probe.available && probe.device) {
      gpuDevice = probe.device;
      adapterInfo = probe.adapterInfo;
      const wgslCode = await loadWgslSource(wgslSource, wgslUrl);
      pipelines = await buildWebGPUPipelines(gpuDevice, wgslCode);
      wgslMessages = pipelines.wgslMessages;
      backend = "webgpu";
    } else {
      backendReason = probe.reason;
    }
  }

  const tStart = performance.now();
  const taskNames = ["hist", "reverse", "prevShift"];
  const taskRuns = {};

  for (const taskName of taskNames) {
    const cfg = TASK_DEFAULTS[taskName];
    const taskSeed = (seed + cfg.seedOffset) >>> 0;
    if (backend === "webgpu") {
      taskRuns[taskName] = await runTaskWebGPU({
        device: gpuDevice,
        pipelines,
        taskName,
        packedData: dataset.packed[taskName],
        batchSize: dataset.batchSize,
        invTotalTok: dataset.invTotalTok,
        steps: cfg.steps,
        lr: cfg.lr,
        seed: taskSeed,
        thetaLen: cfg.thetaLen,
        chunkSize,
        onProgress,
      });
    } else {
      taskRuns[taskName] = await runTaskCpu({
        taskName,
        dataset,
        steps: cfg.steps,
        lr: cfg.lr,
        seed: taskSeed,
        thetaLen: cfg.thetaLen,
        chunkSize,
        onProgress,
      });
    }
  }

  const totalMs = performance.now() - tStart;
  if (gpuDevice) {
    gpuDevice.destroy();
  }

  const snapped = snapParameters(
    taskRuns.hist.theta,
    taskRuns.reverse.theta,
    taskRuns.prevShift.theta
  );
  const heldOut = evaluateHeldOut(snapped, (seed ^ 0x51a3) >>> 0, 512);
  const learnedWeightsHs = emitLearnedWeightsHs(snapped);
  const learnedCircuitsHs = emitLearnedCircuitsHs(snapped);

  return {
    backend,
    backendReason,
    adapterInfo,
    wgslMessages,
    seed,
    batchSize,
    totalMs,
    tasks: {
      hist: {
        steps: taskRuns.hist.steps,
        elapsedMs: taskRuns.hist.elapsedMs,
        finalLoss: taskRuns.hist.finalLoss,
        lossCurve: taskRuns.hist.lossCurve,
      },
      reverse: {
        steps: taskRuns.reverse.steps,
        elapsedMs: taskRuns.reverse.elapsedMs,
        finalLoss: taskRuns.reverse.finalLoss,
        lossCurve: taskRuns.reverse.lossCurve,
      },
      prevShift: {
        steps: taskRuns.prevShift.steps,
        elapsedMs: taskRuns.prevShift.elapsedMs,
        finalLoss: taskRuns.prevShift.finalLoss,
        lossCurve: taskRuns.prevShift.lossCurve,
      },
    },
    snapped,
    heldOut,
    learnedWeightsHs,
    learnedCircuitsHs,
  };
}

// ----------------------------------------------------------------------------
// Browser Wasm GHCi Bridge (matches PlfhGhciClient in plfh-ghci-client.mjs)
// ----------------------------------------------------------------------------

export async function verifyInWasmGhci(
  client,
  result,
  extraGhcArgs = "-Wall -Werror -fwrite-totality -Wnon-total -Werror=non-total"
) {
  if (!client || typeof client.raw !== "function" || typeof client.checkBlock !== "function") {
    throw new Error("A PlfhGhciClient instance with raw() and checkBlock() is required.");
  }
  const t0 = performance.now();
  await client.boot();
  const writeWeights = await client.raw(
    "write",
    "/tmp/work/LearnedWeights.hs",
    result.learnedWeightsHs
  );
  if (!writeWeights.ok) {
    return { ok: false, stage: "write-weights", response: writeWeights, elapsedMs: performance.now() - t0 };
  }
  const loadWeights = await client.checkBlock({
    code: result.learnedWeightsHs,
    typecheckOnly: false,
    extraGhcArgs,
  });
  if (!loadWeights.ok) {
    return { ok: false, stage: "check-weights", response: loadWeights, elapsedMs: performance.now() - t0 };
  }
  const checkCircuits = await client.checkBlock({
    code: result.learnedCircuitsHs,
    typecheckOnly: false,
    extraGhcArgs,
  });
  return {
    ok: checkCircuits.ok,
    stage: checkCircuits.ok ? "verified" : "check-circuits",
    weightsResponse: loadWeights,
    circuitsResponse: checkCircuits,
    elapsedMs: performance.now() - t0,
  };
}
