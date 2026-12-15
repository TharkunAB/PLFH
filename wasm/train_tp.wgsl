// WebGPU WGSL compute shaders for discrete Transformer Program training.
// Implements Gumbel-softmax with exponential temperature annealing and Adam
// for three algorithmic tasks matching Data.Transformer.RASP.Dependent:
//   1. hist      : 1-layer TWidthAttnHead (8x8 PredTable + MaskMode)
//   2. reverse   : 1-layer TPosCatAttnHead (PosPred x MaskMode, CatFirst)
//   3. prevShift : 2-layer TPosCatAttnHead + TCatMLP1 (PosPred + 8-entry MLP)
//
// Design note: all shaders use only core WebGPU 1.0 32-bit u32/f32 storage
// buffers (5 bindings total, below the 8-binding WebGPU minimum guarantee) and
// deterministic two-pass workgroup reduction with zero floating-point atomics.

const K : u32 = 8u;
const NUM_POS_PRED : u32 = 5u;
const NUM_MASK : u32 = 2u;
const MAX_TRAIN_LEN : u32 = 6u;
const NUM_WORKERS : u32 = 256u;
const PARTIAL_STRIDE : u32 = 72u;

// Packed offsets inside stateBuf (each slice has capacity 136 f32 elements).
const STATE_STRIDE : u32 = 136u;
const OFF_THETA : u32 = 0u;
const OFF_M : u32 = 136u;
const OFF_V : u32 = 272u;
const OFF_PROBS : u32 = 408u;

// Read-only packed dataset:
//   lens    : dataBuf[0 .. B - 1]
//   xs      : dataBuf[B .. B + B * 6 - 1]
//   targets : dataBuf[B + B * 6 .. B + B * 12 - 1]
@group(0) @binding(0) var<storage, read> dataBuf : array<u32>;

// Metadata updated on GPU across chained steps:
//   runMeta[0] = step
//   runMeta[1] = totalSteps
//   runMeta[2] = batchSize
//   runMeta[3] = seed
//   runMeta[4] = bitcast<u32>(invTotalTok)
//   runMeta[5] = bitcast<u32>(lr)
@group(0) @binding(1) var<storage, read_write> runMeta : array<u32>;

// Packed trainable parameters and Adam moments: theta, m, v, probs.
@group(0) @binding(2) var<storage, read_write> stateBuf : array<f32>;

// Deterministic per-worker gradient and loss partials: [NUM_WORKERS * PARTIAL_STRIDE].
@group(0) @binding(3) var<storage, read_write> partials : array<f32>;

// Per-step scalar loss history recorded on GPU.
@group(0) @binding(4) var<storage, read_write> lossHistory : array<f32>;

var<workgroup> sharedGrad : array<f32, 72>;

// ----------------------------------------------------------------------------
// Shared helpers: PRNG, temperature schedule, Adam, positional attention
// ----------------------------------------------------------------------------

fn pcg32(v : u32) -> u32 {
    let state = v * 747796405u + 2891336453u;
    let word = ((state >> ((state >> 28u) + 4u)) ^ state) * 277803737u;
    return (word >> 22u) ^ word;
}

fn sampleGumbel(seed : u32, step : u32, idx : u32) -> f32 {
    let h0 = pcg32(seed ^ (step * 1664525u + 1013904223u));
    let h1 = pcg32(h0 ^ (idx * 2246822519u + 3266489917u));
    let u = clamp((f32(h1) + 0.5) / 4294967296.0, 1e-6, 1.0 - 1e-6);
    return -log(-log(u));
}

fn stepTau(step : u32, totalSteps : u32) -> f32 {
    let denom = f32(max(totalSteps - 1u, 1u));
    let frac = f32(step) / denom;
    return 2.0 * pow(0.05 / 2.0, frac);
}

fn adamUpdate(idx : u32, g : f32, lr : f32, step1 : f32) {
    let b1 = 0.9;
    let b2 = 0.999;
    let mPrev = stateBuf[OFF_M + idx];
    let vPrev = stateBuf[OFF_V + idx];
    let mNext = b1 * mPrev + (1.0 - b1) * g;
    let vNext = b2 * vPrev + (1.0 - b2) * g * g;
    stateBuf[OFF_M + idx] = mNext;
    stateBuf[OFF_V + idx] = vNext;
    let mHat = mNext / (1.0 - pow(b1, step1));
    let vHat = vNext / (1.0 - pow(b2, step1));
    stateBuf[OFF_THETA + idx] = stateBuf[OFF_THETA + idx] - lr * mHat / (sqrt(vHat) + 1e-8);
}

fn evalPosPred(pred : u32, seqLen : u32, kPos : u32, qPos : u32) -> bool {
    switch pred {
        case 0u: { return kPos == qPos; }
        case 1u: { return kPos <= qPos; }
        case 2u: { return kPos < qPos; }
        case 3u: { return (qPos + kPos) == (seqLen - 1u); }
        case 4u: { return (kPos + 1u) == qPos; }
        default: { return false; }
    }
}

fn hardAttendPos(
    pred : u32,
    maskMode : u32,
    aggMode : u32,
    seqLen : u32,
    xBase : u32,
    qPos : u32
) -> u32 {
    if (aggMode == 0u) {
        for (var k : u32 = 0u; k < seqLen; k = k + 1u) {
            if (maskMode == 1u && k > qPos) {
                continue;
            }
            if (evalPosPred(pred, seqLen, k, qPos)) {
                return dataBuf[xBase + k];
            }
        }
        return dataBuf[xBase];
    }
    var chosen : u32 = dataBuf[xBase];
    for (var k : u32 = 0u; k <= qPos; k = k + 1u) {
        if (evalPosPred(pred, seqLen, k, qPos)) {
            chosen = dataBuf[xBase + k];
        }
    }
    return chosen;
}

// ============================================================================
// Task 1: hist (TWidthAttnHead, 8x8 PredTable + MaskMode)
//   theta[0..127] : 64 binary pairs (false, true)
//   theta[128..129] : mask pair (BiDir, Causal)
//   partials layout (66 floats): [0..63] dPredTrue, [64] dCausal, [65] loss
// ============================================================================

@compute @workgroup_size(65)
fn sample_hist(@builtin(local_invocation_id) lid : vec3<u32>) {
    let idx = lid.x;
    let step = runMeta[0u];
    let totalSteps = runMeta[1u];
    let seed = runMeta[3u];
    let tau = stepTau(step, totalSteps);

    let off = idx * 2u;
    let g0 = sampleGumbel(seed, step, off);
    let g1 = sampleGumbel(seed, step, off + 1u);
    let z0 = (stateBuf[OFF_THETA + off] + g0) / tau;
    let z1 = (stateBuf[OFF_THETA + off + 1u] + g1) / tau;
    let m = max(z0, z1);
    let e0 = exp(z0 - m);
    let e1 = exp(z1 - m);
    let invS = 1.0 / (e0 + e1);
    stateBuf[OFF_PROBS + off] = e0 * invS;
    stateBuf[OFF_PROBS + off + 1u] = e1 * invS;
}

@compute @workgroup_size(64)
fn fb_hist(@builtin(global_invocation_id) gid : vec3<u32>) {
    let tid = gid.x;
    if (tid >= NUM_WORKERS) {
        return;
    }

    let B = runMeta[2u];
    let invTotalTok = bitcast<f32>(runMeta[4u]);
    let xsOffset = B;
    let tgtOffset = B + B * MAX_TRAIN_LEN;
    let pCausal = stateBuf[OFF_PROBS + 129u];

    var gPred : array<f32, 64>;
    for (var idx : u32 = 0u; idx < 64u; idx = idx + 1u) {
        gPred[idx] = 0.0;
    }
    var gCausal : f32 = 0.0;
    var localLoss : f32 = 0.0;

    for (var b : u32 = tid; b < B; b = b + NUM_WORKERS) {
        let seqLen = dataBuf[b];
        let xBase = xsOffset + b * MAX_TRAIN_LEN;
        let yBase = tgtOffset + b * MAX_TRAIN_LEN;

        for (var i : u32 = 0u; i < seqLen; i = i + 1u) {
            let qi = dataBuf[xBase + i];
            var predCount : f32 = 0.0;
            for (var j : u32 = 0u; j < seqLen; j = j + 1u) {
                let kj = dataBuf[xBase + j];
                let maskW = select(1.0 - pCausal, 1.0, j <= i);
                let pTrue = stateBuf[OFF_PROBS + (qi * K + kj) * 2u + 1u];
                predCount = predCount + pTrue * maskW;
            }
            let diff = predCount - f32(dataBuf[yBase + i]);
            localLoss = localLoss + diff * diff * invTotalTok;
            let dOut = 2.0 * diff * invTotalTok;

            for (var j : u32 = 0u; j < seqLen; j = j + 1u) {
                let kj = dataBuf[xBase + j];
                let slot = qi * K + kj;
                let maskW = select(1.0 - pCausal, 1.0, j <= i);
                gPred[slot] = gPred[slot] + dOut * maskW;
                if (j > i) {
                    let pTrue = stateBuf[OFF_PROBS + slot * 2u + 1u];
                    gCausal = gCausal - dOut * pTrue;
                }
            }
        }
    }

    let pBase = tid * PARTIAL_STRIDE;
    for (var idx : u32 = 0u; idx < 64u; idx = idx + 1u) {
        partials[pBase + idx] = gPred[idx];
    }
    partials[pBase + 64u] = gCausal;
    partials[pBase + 65u] = localLoss;
}

@compute @workgroup_size(72)
fn reduce_adam_hist(@builtin(local_invocation_id) lid : vec3<u32>) {
    let k = lid.x;
    if (k < 66u) {
        var acc : f32 = 0.0;
        for (var t : u32 = 0u; t < NUM_WORKERS; t = t + 1u) {
            acc = acc + partials[t * PARTIAL_STRIDE + k];
        }
        sharedGrad[k] = acc;
    }
    let step = runMeta[0u];
    let totalSteps = runMeta[1u];
    let lr = bitcast<f32>(runMeta[5u]);
    let tau = stepTau(step, totalSteps);
    let step1 = f32(step + 1u);
    workgroupBarrier();

    if (k < 65u) {
        let off = k * 2u;
        let p0 = stateBuf[OFF_PROBS + off];
        let p1 = stateBuf[OFF_PROBS + off + 1u];
        let dP1 = sharedGrad[k];
        let dot = p1 * dP1;
        let gL0 = (p0 / tau) * (0.0 - dot);
        let gL1 = (p1 / tau) * (dP1 - dot);
        adamUpdate(off, gL0, lr, step1);
        adamUpdate(off + 1u, gL1, lr, step1);
    }
    if (k == 65u) {
        lossHistory[step] = sharedGrad[65u];
        runMeta[0u] = step + 1u;
    }
}

// ============================================================================
// Task 2: reverse (TPosCatAttnHead, PosPred x MaskMode, CatFirst)
//   theta[0..4] : PosPred logits
//   theta[5..6] : MaskMode logits (BiDir, Causal)
//   partials layout (8 floats): [0..4] dPred, [5..6] dMask, [7] loss
// ============================================================================

@compute @workgroup_size(1)
fn sample_reverse() {
    let step = runMeta[0u];
    let totalSteps = runMeta[1u];
    let seed = runMeta[3u];
    let tau = stepTau(step, totalSteps);

    // 5-way Gumbel-softmax for PosPred
    var zP : array<f32, 5>;
    var maxP : f32 = -1e30;
    for (var p : u32 = 0u; p < NUM_POS_PRED; p = p + 1u) {
        zP[p] = (stateBuf[OFF_THETA + p] + sampleGumbel(seed, step, p)) / tau;
        maxP = max(maxP, zP[p]);
    }
    var sumP : f32 = 0.0;
    for (var p : u32 = 0u; p < NUM_POS_PRED; p = p + 1u) {
        let e = exp(zP[p] - maxP);
        stateBuf[OFF_PROBS + p] = e;
        sumP = sumP + e;
    }
    for (var p : u32 = 0u; p < NUM_POS_PRED; p = p + 1u) {
        stateBuf[OFF_PROBS + p] = stateBuf[OFF_PROBS + p] / sumP;
    }

    // 2-way Gumbel-softmax for MaskMode
    let z0 = (stateBuf[OFF_THETA + 5u] + sampleGumbel(seed, step, 5u)) / tau;
    let z1 = (stateBuf[OFF_THETA + 6u] + sampleGumbel(seed, step, 6u)) / tau;
    let maxM = max(z0, z1);
    let e0 = exp(z0 - maxM);
    let e1 = exp(z1 - maxM);
    let invM = 1.0 / (e0 + e1);
    stateBuf[OFF_PROBS + 5u] = e0 * invM;
    stateBuf[OFF_PROBS + 6u] = e1 * invM;
}

@compute @workgroup_size(64)
fn fb_reverse(@builtin(global_invocation_id) gid : vec3<u32>) {
    let tid = gid.x;
    if (tid >= NUM_WORKERS) {
        return;
    }

    let B = runMeta[2u];
    let invTotalTok = bitcast<f32>(runMeta[4u]);
    let xsOffset = B;
    let tgtOffset = B + B * MAX_TRAIN_LEN;

    var gPred : array<f32, 5>;
    for (var p : u32 = 0u; p < NUM_POS_PRED; p = p + 1u) {
        gPred[p] = 0.0;
    }
    var gMask : array<f32, 2>;
    gMask[0u] = 0.0;
    gMask[1u] = 0.0;
    var localLoss : f32 = 0.0;

    for (var b : u32 = tid; b < B; b = b + NUM_WORKERS) {
        let seqLen = dataBuf[b];
        let xBase = xsOffset + b * MAX_TRAIN_LEN;
        let yBase = tgtOffset + b * MAX_TRAIN_LEN;

        for (var i : u32 = 0u; i < seqLen; i = i + 1u) {
            let tgt = dataBuf[yBase + i];
            var probTgt : f32 = 0.0;
            var hitMask : array<u32, 10>;
            for (var p : u32 = 0u; p < NUM_POS_PRED; p = p + 1u) {
                for (var m : u32 = 0u; m < NUM_MASK; m = m + 1u) {
                    let outTok = hardAttendPos(p, m, 0u, seqLen, xBase, i);
                    let hit = select(0u, 1u, outTok == tgt);
                    hitMask[p * 2u + m] = hit;
                    if (hit == 1u) {
                        probTgt = probTgt + stateBuf[OFF_PROBS + p] * stateBuf[OFF_PROBS + 5u + m];
                    }
                }
            }
            let safeProb = probTgt + 1e-7;
            localLoss = localLoss - log(safeProb) * invTotalTok;
            let dProb = (-invTotalTok) / safeProb;

            for (var p : u32 = 0u; p < NUM_POS_PRED; p = p + 1u) {
                for (var m : u32 = 0u; m < NUM_MASK; m = m + 1u) {
                    if (hitMask[p * 2u + m] == 1u) {
                        gPred[p] = gPred[p] + dProb * stateBuf[OFF_PROBS + 5u + m];
                        gMask[m] = gMask[m] + dProb * stateBuf[OFF_PROBS + p];
                    }
                }
            }
        }
    }

    let pBase = tid * PARTIAL_STRIDE;
    for (var p : u32 = 0u; p < NUM_POS_PRED; p = p + 1u) {
        partials[pBase + p] = gPred[p];
    }
    partials[pBase + 5u] = gMask[0u];
    partials[pBase + 6u] = gMask[1u];
    partials[pBase + 7u] = localLoss;
}

@compute @workgroup_size(72)
fn reduce_adam_reverse(@builtin(local_invocation_id) lid : vec3<u32>) {
    let k = lid.x;
    if (k < 8u) {
        var acc : f32 = 0.0;
        for (var t : u32 = 0u; t < NUM_WORKERS; t = t + 1u) {
            acc = acc + partials[t * PARTIAL_STRIDE + k];
        }
        sharedGrad[k] = acc;
    }
    workgroupBarrier();

    if (k == 0u) {
        let step = runMeta[0u];
        let totalSteps = runMeta[1u];
        let lr = bitcast<f32>(runMeta[5u]);
        let tau = stepTau(step, totalSteps);
        let step1 = f32(step + 1u);

        var dotP : f32 = 0.0;
        for (var p : u32 = 0u; p < NUM_POS_PRED; p = p + 1u) {
            dotP = dotP + stateBuf[OFF_PROBS + p] * sharedGrad[p];
        }
        for (var p : u32 = 0u; p < NUM_POS_PRED; p = p + 1u) {
            let gL = (stateBuf[OFF_PROBS + p] / tau) * (sharedGrad[p] - dotP);
            adamUpdate(p, gL, lr, step1);
        }

        let dotM = stateBuf[OFF_PROBS + 5u] * sharedGrad[5u] + stateBuf[OFF_PROBS + 6u] * sharedGrad[6u];
        adamUpdate(5u, (stateBuf[OFF_PROBS + 5u] / tau) * (sharedGrad[5u] - dotM), lr, step1);
        adamUpdate(6u, (stateBuf[OFF_PROBS + 6u] / tau) * (sharedGrad[6u] - dotM), lr, step1);

        lossHistory[step] = sharedGrad[7u];
        runMeta[0u] = step + 1u;
    }
}

// ============================================================================
// Task 3: prevShift (2-layer: PosPred Causal CatNearestLeft + 8x8 TCatMLP1)
//   theta[0..4]   : PosPred logits
//   theta[5..68]  : 8 rows x 8 columns MLP logits
//   partials layout (70 floats): [0..4] dPred, [5..68] dMlp, [69] loss
// ============================================================================

@compute @workgroup_size(9)
fn sample_prevshift(@builtin(local_invocation_id) lid : vec3<u32>) {
    let idx = lid.x;
    let step = runMeta[0u];
    let totalSteps = runMeta[1u];
    let seed = runMeta[3u];
    let tau = stepTau(step, totalSteps);

    if (idx == 0u) {
        var zP : array<f32, 5>;
        var maxP : f32 = -1e30;
        for (var p : u32 = 0u; p < NUM_POS_PRED; p = p + 1u) {
            zP[p] = (stateBuf[OFF_THETA + p] + sampleGumbel(seed, step, p)) / tau;
            maxP = max(maxP, zP[p]);
        }
        var sumP : f32 = 0.0;
        for (var p : u32 = 0u; p < NUM_POS_PRED; p = p + 1u) {
            let e = exp(zP[p] - maxP);
            stateBuf[OFF_PROBS + p] = e;
            sumP = sumP + e;
        }
        for (var p : u32 = 0u; p < NUM_POS_PRED; p = p + 1u) {
            stateBuf[OFF_PROBS + p] = stateBuf[OFF_PROBS + p] / sumP;
        }
    } else {
        let row = idx - 1u;
        let rowOff = 5u + row * K;
        var zR : array<f32, 8>;
        var maxR : f32 = -1e30;
        for (var c : u32 = 0u; c < K; c = c + 1u) {
            zR[c] = (stateBuf[OFF_THETA + rowOff + c] + sampleGumbel(seed, step, rowOff + c)) / tau;
            maxR = max(maxR, zR[c]);
        }
        var sumR : f32 = 0.0;
        for (var c : u32 = 0u; c < K; c = c + 1u) {
            let e = exp(zR[c] - maxR);
            stateBuf[OFF_PROBS + rowOff + c] = e;
            sumR = sumR + e;
        }
        for (var c : u32 = 0u; c < K; c = c + 1u) {
            stateBuf[OFF_PROBS + rowOff + c] = stateBuf[OFF_PROBS + rowOff + c] / sumR;
        }
    }
}

@compute @workgroup_size(64)
fn fb_prevshift(@builtin(global_invocation_id) gid : vec3<u32>) {
    let tid = gid.x;
    if (tid >= NUM_WORKERS) {
        return;
    }

    let B = runMeta[2u];
    let invTotalTok = bitcast<f32>(runMeta[4u]);
    let xsOffset = B;
    let tgtOffset = B + B * MAX_TRAIN_LEN;

    var gPred : array<f32, 5>;
    for (var p : u32 = 0u; p < NUM_POS_PRED; p = p + 1u) {
        gPred[p] = 0.0;
    }
    var gMlp : array<f32, 64>;
    for (var idx : u32 = 0u; idx < 64u; idx = idx + 1u) {
        gMlp[idx] = 0.0;
    }
    var localLoss : f32 = 0.0;

    for (var b : u32 = tid; b < B; b = b + NUM_WORKERS) {
        let seqLen = dataBuf[b];
        let xBase = xsOffset + b * MAX_TRAIN_LEN;
        let yBase = tgtOffset + b * MAX_TRAIN_LEN;

        for (var i : u32 = 0u; i < seqLen; i = i + 1u) {
            let tgt = dataBuf[yBase + i];
            var hTok : array<u32, 5>;
            var histH : array<f32, 8>;
            for (var u : u32 = 0u; u < K; u = u + 1u) {
                histH[u] = 0.0;
            }
            for (var p : u32 = 0u; p < NUM_POS_PRED; p = p + 1u) {
                let tok = hardAttendPos(p, 1u, 1u, seqLen, xBase, i);
                hTok[p] = tok;
                histH[tok] = histH[tok] + stateBuf[OFF_PROBS + p];
            }

            var probTgt : f32 = 0.0;
            for (var u : u32 = 0u; u < K; u = u + 1u) {
                probTgt = probTgt + histH[u] * stateBuf[OFF_PROBS + 5u + u * K + tgt];
            }
            let safeProb = probTgt + 1e-7;
            localLoss = localLoss - log(safeProb) * invTotalTok;
            let dProb = (-invTotalTok) / safeProb;

            for (var u : u32 = 0u; u < K; u = u + 1u) {
                if (histH[u] > 0.0) {
                    gMlp[u * K + tgt] = gMlp[u * K + tgt] + dProb * histH[u];
                }
            }
            for (var p : u32 = 0u; p < NUM_POS_PRED; p = p + 1u) {
                let tok = hTok[p];
                gPred[p] = gPred[p] + dProb * stateBuf[OFF_PROBS + 5u + tok * K + tgt];
            }
        }
    }

    let pBase = tid * PARTIAL_STRIDE;
    for (var p : u32 = 0u; p < NUM_POS_PRED; p = p + 1u) {
        partials[pBase + p] = gPred[p];
    }
    for (var idx : u32 = 0u; idx < 64u; idx = idx + 1u) {
        partials[pBase + 5u + idx] = gMlp[idx];
    }
    partials[pBase + 69u] = localLoss;
}

@compute @workgroup_size(72)
fn reduce_adam_prevshift(@builtin(local_invocation_id) lid : vec3<u32>) {
    let k = lid.x;
    if (k < 70u) {
        var acc : f32 = 0.0;
        for (var t : u32 = 0u; t < NUM_WORKERS; t = t + 1u) {
            acc = acc + partials[t * PARTIAL_STRIDE + k];
        }
        sharedGrad[k] = acc;
    }
    let step = runMeta[0u];
    let totalSteps = runMeta[1u];
    let lr = bitcast<f32>(runMeta[5u]);
    let tau = stepTau(step, totalSteps);
    let step1 = f32(step + 1u);
    workgroupBarrier();

    if (k == 0u) {
        var dotP : f32 = 0.0;
        for (var p : u32 = 0u; p < NUM_POS_PRED; p = p + 1u) {
            dotP = dotP + stateBuf[OFF_PROBS + p] * sharedGrad[p];
        }
        for (var p : u32 = 0u; p < NUM_POS_PRED; p = p + 1u) {
            let gL = (stateBuf[OFF_PROBS + p] / tau) * (sharedGrad[p] - dotP);
            adamUpdate(p, gL, lr, step1);
        }
        lossHistory[step] = sharedGrad[69u];
        runMeta[0u] = step + 1u;
    } else if (k <= 8u) {
        let row = k - 1u;
        let rowOff = 5u + row * K;
        var dotR : f32 = 0.0;
        for (var c : u32 = 0u; c < K; c = c + 1u) {
            dotR = dotR + stateBuf[OFF_PROBS + rowOff + c] * sharedGrad[rowOff + c];
        }
        for (var c : u32 = 0u; c < K; c = c + 1u) {
            let gL = (stateBuf[OFF_PROBS + rowOff + c] / tau) * (sharedGrad[rowOff + c] - dotR);
            adamUpdate(rowOff + c, gL, lr, step1);
        }
    }
}
