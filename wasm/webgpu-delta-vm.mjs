// Hybrid Looped Transformer + Orthogonal-Key DeltaNet Fast-Weight RAM (DeltaLoopedTP)
// Browser WebGPU engine (running delta_looped_vm.wgsl) + bit-exact JS reference,
// decompiled DeltaLoopedDRASP S-expression emitter, and Dependent Haskell proof
// certificate emitter for WebAssembly Dependent GHCi.

export const PORT_ROLES = [
  "RExit",
  "REra",
  "RConPrin",
  "RConAux1",
  "RConAux2",
  "RDupPrin",
  "RDupAux1",
  "RDupAux2",
];

export const VM_STATUSES = ["VMRun", "VMExit", "VMStuck"];

export const STACK_TAGS = ["Empty", "TagConL", "TagConR", "TagDupL", "TagDupR"];

export const ACTION_NAMES = [
  "0:Freeze",
  "1:HaltExit",
  "2:HaltStuck",
  "3:Push(w1)",
  "4:Pop(w1)",
  "5:Pop(w2)",
];

const TAG_CON_L = 1;
const TAG_CON_R = 2;
const TAG_DUP_L = 3;
const TAG_DUP_R = 4;

// Port-addressed Lafont Interaction Combinator graphs matching
// Data.Transformer.RASP.VM.Dependent and Data.GPU.DeltaVM.
export const DELTA_VM_PROGRAMS = {
  netII: {
    key: "netII",
    label: "netII — Application (I I)",
    shortName: "I I",
    summary: "3 CON cells + Exit (10 ports). Linear beta-reduction reduces I I to I in 11 ticks.",
    kind: "identity",
    ports: [
      [0, 0, 0],
      [2, 7, 0],
      [3, 4, 4],
      [4, 4, 4],
      [2, 6, 5],
      [3, 1, 1],
      [4, 1, 1],
      [2, 9, 8],
      [3, 2, 2],
      [4, 2, 2],
    ],
    entryPort: 3,
    stackCap: 4,
    defaultTicks: 11,
    initStack: [TAG_CON_R],
    expectedStatus: 1,
    expectedPort: 0,
    expectedStack: [TAG_CON_L],
  },
  netBIII: {
    key: "netBIII",
    label: "netBIII — 11-cell Lafont net ((B I) I) I",
    shortName: "((B I) I) I",
    summary: "11 CON cells + Exit (34 ports). Full 5-cell B combinator applied to three I combinators; halts in 67 ticks.",
    kind: "identity",
    ports: [
      [0, 0, 0],
      [2, 31, 0],
      [3, 6, 6],
      [4, 6, 6],
      [2, 28, 1],
      [3, 9, 9],
      [4, 9, 9],
      [2, 25, 4],
      [3, 10, 10],
      [4, 10, 10],
      [2, 19, 13],
      [3, 7, 7],
      [4, 7, 7],
      [2, 22, 16],
      [3, 12, 12],
      [4, 12, 12],
      [2, 23, 21],
      [3, 15, 15],
      [4, 15, 15],
      [2, 24, 18],
      [3, 11, 11],
      [4, 11, 11],
      [2, 17, 20],
      [3, 14, 14],
      [4, 14, 14],
      [2, 27, 26],
      [3, 8, 8],
      [4, 8, 8],
      [2, 30, 29],
      [3, 5, 5],
      [4, 5, 5],
      [2, 33, 32],
      [3, 2, 2],
      [4, 2, 2],
    ],
    entryPort: 3,
    stackCap: 8,
    defaultTicks: 67,
    initStack: [TAG_CON_R],
    expectedStatus: 1,
    expectedPort: 0,
    expectedStack: [TAG_CON_L],
  },
  netDupEraL: {
    key: "netDupEraL",
    label: "netDupEra (DUP-L -> CON(I) -> Exit)",
    shortName: "DUP-L / I",
    summary: "8 ports with DUP, CON(I), and ERA. Exponential TagDupL routes through I and exits in 5 ticks.",
    kind: "dupera-l",
    ports: [
      [0, 0, 0],
      [5, 4, 7],
      [6, 0, 0],
      [7, 0, 0],
      [2, 6, 5],
      [3, 2, 2],
      [4, 2, 2],
      [1, 3, 3],
    ],
    entryPort: 1,
    stackCap: 4,
    defaultTicks: 5,
    initStack: [TAG_DUP_L, TAG_CON_R],
    expectedStatus: 1,
    expectedPort: 0,
    expectedStack: [TAG_DUP_L, TAG_CON_L],
  },
  netDupEraR: {
    key: "netDupEraR",
    label: "netDupEra (DUP-R -> ERA -> VMStuck)",
    shortName: "DUP-R / ERA",
    summary: "8 ports with DUP, CON(I), and ERA. Exponential TagDupR routes into eraser ERA and freezes in VMStuck at tick 2.",
    kind: "dupera-r",
    ports: [
      [0, 0, 0],
      [5, 4, 7],
      [6, 0, 0],
      [7, 0, 0],
      [2, 6, 5],
      [3, 2, 2],
      [4, 2, 2],
      [1, 3, 3],
    ],
    entryPort: 1,
    stackCap: 4,
    defaultTicks: 2,
    initStack: [TAG_DUP_R, TAG_CON_R],
    expectedStatus: 2,
    expectedPort: 7,
    expectedStack: [TAG_CON_R],
  },
  netCycle: {
    key: "netCycle",
    label: "netCycle — Non-1D period-4 cycle (control)",
    shortName: "Cycle (1->4->5->2->1)",
    summary: "6-port non-1D cyclic wiring negative control. Oscillates across non-adjacent jumps 1->4->5->2->1 without halting.",
    kind: "cycle",
    ports: [
      [0, 0, 0],
      [2, 4, 0],
      [3, 1, 1],
      [0, 3, 3],
      [3, 5, 5],
      [2, 2, 0],
    ],
    entryPort: 1,
    stackCap: 3,
    defaultTicks: 4,
    initStack: [TAG_CON_L],
    expectedStatus: 0,
    expectedPort: 1,
    expectedStack: [TAG_CON_L],
  },
  twoViaId: {
    key: "twoViaId",
    label: "DepLinkTop.twoViaId — Combinator closure (Scott Nat 2)",
    shortName: "DepLinkTop.twoViaId",
    summary: "28-port unreduced Interaction Net lowered from a combinator closure. Executes 3 parallel Scott-Nat probes (k=0,1,2) to observe Nat = 2.",
    kind: "scott-nat",
    ports: [
      [0, 0, 0],
      [2, 27, 4],
      [3, 0, 0],
      [4, 0, 0],
      [2, 7, 9],
      [3, 3, 3],
      [4, 3, 3],
      [2, 10, 6],
      [3, 5, 5],
      [4, 5, 5],
      [2, 26, 13],
      [3, 8, 8],
      [4, 8, 8],
      [2, 16, 18],
      [3, 12, 12],
      [4, 12, 12],
      [2, 19, 15],
      [3, 14, 14],
      [4, 14, 14],
      [2, 24, 22],
      [3, 17, 17],
      [4, 17, 17],
      [2, 25, 20],
      [3, 21, 21],
      [4, 21, 21],
      [1, 23, 23],
      [1, 11, 11],
      [1, 2, 2],
    ],
    entryPort: 1,
    stackCap: 16,
    defaultTicks: 20,
    // Primary trace probe tests k = 2 (the halting Z witness); GPU batch executes k = 0, 1, 2 together.
    initStack: [TAG_CON_R, TAG_CON_L, TAG_CON_L, TAG_CON_R, TAG_CON_L, TAG_CON_L, TAG_CON_R, TAG_CON_R],
    scottProbes: [0, 1, 2],
    expectedScottNat: 2,
  },
};

export function goiProbeScottNatAt(k) {
  const out = [];
  for (let i = 0; i < k; i++) out.push(TAG_CON_R, TAG_CON_L, TAG_CON_L);
  out.push(TAG_CON_R, TAG_CON_R);
  return out;
}

export function decodeGoIScottNatAt(k, status, port, stack) {
  if (status !== 1 || port !== 0) return null;
  const pfx = [];
  for (let i = 0; i < k; i++) pfx.push(TAG_CON_R, TAG_CON_L, TAG_CON_L);
  const zTarget = [...pfx, TAG_CON_L];
  const sTarget = [...pfx, TAG_CON_R, TAG_CON_L, TAG_CON_R];
  const eq = (a, b) => a.length === b.length && a.every((v, i) => v === b[i]);
  if (eq(stack, zTarget)) return true;
  if (eq(stack, sTarget)) return false;
  return null;
}

export function formatStack(stack) {
  if (!stack || stack.length === 0) return "[]";
  return "[" + stack.map((t) => STACK_TAGS[t] || `?${t}`).join(", ") + "]";
}

export function minDeltaAlphabet(g, cap) {
  return Math.max(9, g + cap + 2);
}

function clampFinU32(x, dk) {
  const u = x >>> 0;
  if (u >= 0x80000000) return 0;
  return u >= dk ? dk - 1 : u;
}

function clampTagU32(x) {
  const u = x >>> 0;
  if (u >= 0x80000000) return 0;
  return u >= 4 ? 4 : u;
}

function roleToTagU32(r) {
  if (r === 3) return 1;
  if (r === 4) return 2;
  if (r === 6) return 3;
  if (r === 7) return 4;
  return 0;
}

function roleTagU32(pRole, tag) {
  if (pRole === 0) return 0;
  if (pRole === 1) return 1;
  if (pRole === 2) return tag === 1 ? 2 : tag === 2 ? 3 : 1;
  if (pRole === 3 || pRole === 4) return 4;
  if (pRole === 5) return tag === 3 ? 2 : tag === 4 ? 3 : 1;
  if (pRole === 6 || pRole === 7) return 4;
  return 1;
}

function spCheckU32(stackBase, stackMax, mode, sp) {
  if (mode === 0) return 1;
  if (mode === 1) return 2;
  if (mode === 2) return stackBase < sp ? 4 : 2;
  if (mode === 3) return stackBase < sp ? 5 : 2;
  if (mode === 4) return sp < stackMax ? 3 : 2;
  return 2;
}

function statusActU32(st, rawAct) {
  return st === 0 ? rawAct : 0;
}

// Analytically compile the three dk x dk TCatMLP2 controller weight matrices
// (wRoleTag, wSpCheck, wStatusAct) matching Data.GPU.DeltaVM.compileDeltaVMWeights.
export function compileDeltaVMWeights(g, cap, dkIn = 0) {
  const dk = Math.max(minDeltaAlphabet(g, cap), dkIn);
  const stackMax = g + cap;
  const stride = dk * dk;
  const flatWeights = new Uint32Array(3 * stride);
  for (let r = 0; r < dk; r++) {
    for (let c = 0; c < dk; c++) {
      const idx = r * dk + c;
      flatWeights[idx] = roleTagU32(r, c);
      flatWeights[stride + idx] = spCheckU32(g, stackMax, r, c);
      flatWeights[2 * stride + idx] = statusActU32(r, c);
    }
  }
  return {
    dk,
    stackBase: g,
    stackCap: cap,
    stride,
    flatWeights,
  };
}

export function loadDeltaVMState(dk, program, initStack = program.initStack, status = 0, curPort = program.entryPort) {
  const g = program.ports.length;
  const bos = dk - 1;
  const sp = clampFinU32(g + initStack.length, dk);
  const regs = new Uint32Array([bos, clampFinU32(curPort, dk), 0, 0, status >>> 0, sp, 0, 0]);
  const mem = new Uint32Array(3 * dk);
  for (let i = 0; i < g; i++) {
    const [role, w1, w2] = program.ports[i];
    mem[i] = role >>> 0;
    mem[dk + i] = clampFinU32(w1, dk);
    mem[2 * dk + i] = clampFinU32(w2, dk);
  }
  // Head of initStack is top of stack -> column g + (initStack.length - 1).
  for (let idx = 0; idx < initStack.length; idx++) {
    const col = g + (initStack.length - 1 - idx);
    if (col < dk) {
      mem[col] = initStack[idx] >>> 0;
      mem[dk + col] = 0;
      mem[2 * dk + col] = 0;
    }
  }
  return { dk, regs, mem };
}

export function readDeltaVMStack(g, state) {
  const sp = state.regs[5];
  const out = [];
  for (let col = sp - 1; col >= g; col--) {
    out.push(state.mem[col]);
  }
  return out;
}

export function packDeltaVMBatch(states) {
  const batch = states.length;
  const dk = states[0].dk;
  const nRows = 8 + 3 * dk;
  const buf = new Uint32Array(nRows * batch);
  for (let b = 0; b < batch; b++) {
    const st = states[b];
    for (let r = 0; r < 8; r++) buf[r * batch + b] = st.regs[r];
    for (let i = 0; i < 3 * dk; i++) buf[(8 + i) * batch + b] = st.mem[i];
  }
  return buf;
}

export function unpackDeltaVMBatch(batch, dk, flat) {
  const states = [];
  for (let b = 0; b < batch; b++) {
    const regs = new Uint32Array(8);
    const mem = new Uint32Array(3 * dk);
    for (let r = 0; r < 8; r++) regs[r] = flat[r * batch + b];
    for (let i = 0; i < 3 * dk; i++) mem[i] = flat[(8 + i) * batch + b];
    states.push({ dk, regs, mem });
  }
  return states;
}

export function statesBitEqual(a, b) {
  if (a.dk !== b.dk || a.regs.length !== b.regs.length || a.mem.length !== b.mem.length) return false;
  for (let i = 0; i < a.regs.length; i++) if (a.regs[i] !== b.regs[i]) return false;
  for (let i = 0; i < a.mem.length; i++) if (a.mem[i] !== b.mem[i]) return false;
  return true;
}

// Single tick of the 6-layer LoopedTProgram + gated rank-1 DeltaNet RAM,
// matching delta_looped_vm.wgsl and Data.GPU.DeltaVM bit-for-bit.
export function stepDeltaLoopedJS(weights, state, g) {
  const dk = weights.dk;
  const stride = weights.stride;
  const w2Off = 2 * stride;
  const W = weights.flatWeights;
  const bos = dk - 1;

  const curPort = state.regs[1];
  const status = state.regs[4];
  const sp = state.regs[5];
  const spPrev = sp > 0 ? sp - 1 : 0;

  // 1. Orthogonal-key DeltaNet reads: S * e_{curPort}, S * e_{spPrev}, S * e_{sp}
  let cell0 = 0, cell1 = 0, cell2 = 0, stk0 = 0, old0 = 0, old1 = 0, old2 = 0;
  for (let col = 0; col < dk; col++) {
    const s0 = state.mem[col];
    const s1 = state.mem[dk + col];
    const s2 = state.mem[2 * dk + col];
    const kc = col === curPort ? 1 : 0;
    const ks = col === spPrev ? 1 : 0;
    const kw = col === sp ? 1 : 0;
    cell0 = (cell0 + Math.imul(s0, kc)) >>> 0;
    cell1 = (cell1 + Math.imul(s1, kc)) >>> 0;
    cell2 = (cell2 + Math.imul(s2, kc)) >>> 0;
    stk0 = (stk0 + Math.imul(s0, ks)) >>> 0;
    old0 = (old0 + Math.imul(s0, kw)) >>> 0;
    old1 = (old1 + Math.imul(s1, kw)) >>> 0;
    old2 = (old2 + Math.imul(s2, kw)) >>> 0;
  }

  // 2. 8-slot injected register bus
  const w1 = clampFinU32(cell1, dk);
  const w2 = clampFinU32(cell2, dk);
  const pRole = clampFinU32(cell0, dk);
  const topTag = clampTagU32(stk0);

  // 3. 6-layer LoopedTProgram controller (3 PosPrev shifts + 3 TCatMLP2 lookups)
  const km = W[pRole * dk + topTag];
  const rawAct = W[stride + km * dk + sp];
  const act = W[w2Off + status * dk + rawAct];

  // 4. Register latch
  const nextPort = act === 3 || act === 4 ? w1 : act === 5 ? w2 : curPort;
  const nextStatus = act === 1 ? 1 : act === 2 ? 2 : act >= 3 && act < 6 ? 0 : status;
  const spSucc = sp + 1 < dk ? sp + 1 : bos;
  const nextSp = act === 3 ? spSucc : act === 4 || act === 5 ? spPrev : sp;

  // 5. Gated rank-1 DeltaNet update: S' = (1 - beta) * S + beta * (S + (v - S k) k^T)
  const beta = act === 3 ? 1 : 0;
  const oneMinusBeta = 1 - beta;
  const wTag = roleToTagU32(pRole);
  const d0 = (wTag - old0) >>> 0;
  const d1 = (0 - old1) >>> 0;
  const d2 = (0 - old2) >>> 0;

  const nextMem = new Uint32Array(3 * dk);
  for (let ucol = 0; ucol < dk; ucol++) {
    const kw = ucol === sp ? 1 : 0;
    const m0 = state.mem[ucol];
    const m1 = state.mem[dk + ucol];
    const m2 = state.mem[2 * dk + ucol];
    nextMem[ucol] = (Math.imul(oneMinusBeta, m0) + Math.imul(beta, (m0 + Math.imul(d0, kw)) >>> 0)) >>> 0;
    nextMem[dk + ucol] = (Math.imul(oneMinusBeta, m1) + Math.imul(beta, (m1 + Math.imul(d1, kw)) >>> 0)) >>> 0;
    nextMem[2 * dk + ucol] = (Math.imul(oneMinusBeta, m2) + Math.imul(beta, (m2 + Math.imul(d2, kw)) >>> 0)) >>> 0;
  }

  const nextRegs = new Uint32Array([bos, nextPort, 0, 0, nextStatus, nextSp, 0, 0]);
  const nextState = { dk, regs: nextRegs, mem: nextMem };
  const traceRow = {
    curPort,
    status,
    sp,
    depth: Math.max(0, sp - g),
    pRole,
    topTag,
    km,
    rawAct,
    act,
    nextPort,
    nextStatus,
    nextSp,
    beta,
    writeCol: sp,
    oldTag: old0,
    writeTag: wTag,
    stackAfter: readDeltaVMStack(g, nextState),
  };
  return { nextState, traceRow };
}

export function evalDeltaLoopedJS(ticks, weights, initState, g) {
  let st = { dk: initState.dk, regs: initState.regs.slice(), mem: initState.mem.slice() };
  const trace = [];
  for (let t = 0; t < ticks; t++) {
    const { nextState, traceRow } = stepDeltaLoopedJS(weights, st, g);
    trace.push({ tick: t + 1, ...traceRow });
    st = nextState;
  }
  return { state: st, trace };
}

let cachedWgslSource = null;

export async function loadDeltaVMWgsl(wgslUrl = null) {
  if (cachedWgslSource && !wgslUrl) return cachedWgslSource;
  const url = wgslUrl || new URL("./delta_looped_vm.wgsl", import.meta.url);
  const resp = await fetch(url);
  if (!resp.ok) throw new Error(`Failed to fetch ${url}: HTTP ${resp.status}`);
  const text = await resp.text();
  if (!wgslUrl) cachedWgslSource = text;
  return text;
}

// Run one batch of DeltaVMState instances for `ticks` iterations using the exact
// 3-buffer WebGPU 1.0 kernel emitted by Data.GPU.Kernel.Dependent.deltaLoopedVMKernel.
export async function runDeltaVMWebGPUBatch({ weights, states, ticks, wgslUrl = null }) {
  if (typeof navigator === "undefined" || !navigator.gpu) {
    return { available: false, reason: "navigator.gpu unavailable" };
  }
  const adapter =
    (await navigator.gpu.requestAdapter()) ||
    (await navigator.gpu.requestAdapter({ forceFallbackAdapter: true }));
  if (!adapter) {
    return { available: false, reason: "no WebGPU adapter" };
  }
  const wgslSource = await loadDeltaVMWgsl(wgslUrl);
  const device = await adapter.requestDevice();
  try {
    const module = device.createShaderModule({ code: wgslSource });
    const info = await module.getCompilationInfo();
    const errs = info.messages.filter((m) => m.type === "error");
    if (errs.length > 0) {
      throw new Error(errs.map((e) => `${e.lineNum}:${e.linePos} ${e.message}`).join("\n"));
    }
    const pipeline = device.createComputePipeline({
      layout: "auto",
      compute: { module, entryPoint: "delta_looped_vm" },
    });

    const batch = states.length;
    const dk = weights.dk;
    const paramsArr = new Uint32Array([batch, dk, ticks, weights.stride]);
    const stateArr = packDeltaVMBatch(states);

    const makeBuf = (arr, extraUsage = 0) => {
      const size = Math.max(4, Math.ceil(arr.byteLength / 4) * 4);
      const buf = device.createBuffer({
        size,
        usage: GPUBufferUsage.STORAGE | GPUBufferUsage.COPY_DST | extraUsage,
      });
      device.queue.writeBuffer(buf, 0, arr);
      return { buf, size };
    };

    const b0 = makeBuf(paramsArr, 0);
    const b1 = makeBuf(weights.flatWeights, 0);
    const b2 = makeBuf(stateArr, GPUBufferUsage.COPY_SRC);
    const staging = device.createBuffer({
      size: b2.size,
      usage: GPUBufferUsage.MAP_READ | GPUBufferUsage.COPY_DST,
    });

    const bindGroup = device.createBindGroup({
      layout: pipeline.getBindGroupLayout(0),
      entries: [
        { binding: 0, resource: { buffer: b0.buf } },
        { binding: 1, resource: { buffer: b1.buf } },
        { binding: 2, resource: { buffer: b2.buf } },
      ],
    });

    const t0 = performance.now();
    const enc = device.createCommandEncoder();
    const pass = enc.beginComputePass();
    pass.setPipeline(pipeline);
    pass.setBindGroup(0, bindGroup);
    pass.dispatchWorkgroups(Math.ceil(batch / 64));
    pass.end();
    enc.copyBufferToBuffer(b2.buf, 0, staging, 0, b2.size);
    device.queue.submit([enc.finish()]);
    await staging.mapAsync(GPUMapMode.READ);
    const outFlat = new Uint32Array(staging.getMappedRange().slice(0));
    const gpuMs = performance.now() - t0;

    staging.unmap();
    staging.destroy();
    b0.buf.destroy();
    b1.buf.destroy();
    b2.buf.destroy();

    return {
      available: true,
      gpuMs,
      wgslMessages: info.messages.length,
      adapterInfo: adapter.info || null,
      states: unpackDeltaVMBatch(batch, dk, outFlat),
      wgslSource,
    };
  } finally {
    device.destroy();
  }
}

// Decompiled 6-layer DeltaLoopedDRASP S-expression matching DepRASPVM.emitControllerSExpr
// (exact decompileDeltaLoopedTP output for compileGoIVMToDeltaLoopedTP).
export function emitDeltaLoopedSExpr(program, weights) {
  const dk = weights.dk;
  const g = program.ports.length;
  const sMax = g + program.stackCap;
  return [
    `; Exact decompileDeltaLoopedTP S-expression for ${program.key} (g=${g}, stackCap=${program.stackCap}, dk=${dk})`,
    `(delta-looped-controller goi-vm (alphabet ${dk}) (layers 6) (readout v5)`,
    `  ; DeltaNet read bridge: S * e_{curPort} -> (pRole, w1, w2); S * e_{pred(sp)} -> topTag`,
    `  (attn-pos v0 val=tokens PosPrev Causal CatNearestLeft)  ; L1: shift pRole -> slot 7`,
    `  (attn-pos v1 val=v0 PosPrev Causal CatNearestLeft)      ; L2: shift sp    -> slot 7`,
    `  (attn-pos v2 val=v1 PosPrev Causal CatNearestLeft)      ; L3: shift status-> slot 7`,
    `  (mlp2 v3 v0 tokens ${dk}x${dk})                             ; L4: wRoleTag(pRole, topTag) -> km`,
    `  (mlp2 v4 v3 v1 ${dk}x${dk})                                 ; L5: wSpCheck[${g}..${sMax}](km, sp) -> rawAct`,
    `  (mlp2 v5 v2 v4 ${dk}x${dk}))                                ; L6: wStatusAct(status, rawAct) -> act`,
    `; Rank-1 DeltaNet fast-weight RAM update (alpha = 1, beta = [act == 3]):`,
    `;   S' = (1 - beta) * S + beta * (S + (v - S * e_{sp}) * e_{sp}^T)`,
  ].join("\n");
}

function peanoNat(n) {
  return "Succ (".repeat(n) + "Zero" + ")".repeat(n);
}

function peanoFin(n) {
  return "FS (".repeat(n) + "FZ" + ")".repeat(n);
}

function peanoSNat(n) {
  return "SS (".repeat(n) + "SZ" + ")".repeat(n);
}

// Emit a strictly total Dependent Haskell certificate module targeting
// Data.Transformer.RASP.VM.Dependent for the selected GoI program.
export function emitDeltaVMCertHs(programKey) {
  const header = [
    "{-# LANGUAGE DependentTypes #-}",
    "{-# LANGUAGE NoListTuplePuns #-}",
    "{-# OPTIONS_GHC -Werror=incomplete-patterns #-}",
  ].join("\n");

  const deltaAfterHaltBlock = [
    "-- | Architecture-level adaptive halting stability for any DeltaLoopedTP and extra ticks.",
    "certDeltaAfterHaltStable ::",
    "  forall {k :: Nat} {nReg :: Nat} {ctx} {dv :: Nat} {dk :: Nat}.",
    "  foreach (t :: Nat) ->",
    "  foreach (extra :: Nat) ->",
    "  foreach (dtp :: DeltaLoopedTP k nReg ctx dv dk) ->",
    "  foreach (st :: DeltaState k nReg dv dk) ->",
    "  stepDeltaLoopedTP dtp (evalDeltaLoopedTP t dtp st) :~: evalDeltaLoopedTP t dtp st ->",
    "  evalDeltaLoopedTP (plus t extra) dtp st :~: evalDeltaLoopedTP t dtp st",
    "certDeltaAfterHaltStable = evalDeltaLoopedAfterHaltStable",
  ].join("\n");

  if (programKey === "netII") {
    return `${header}
module DeltaVMCert (
  certNetIIHalts,
  certNetIISimSound,
  certNetIIHaltStable,
  certDeltaAfterHaltStable,
) where

import Data.Fin.Dependent (Fin (..))
import Data.Nat.Dependent (Nat (..), plus (..))
import Data.Transformer.RASP.Dependent (SNat (..))
import Data.Transformer.RASP.VM.Dependent
import Data.Type.Equality.Dependent ((:~:) (Refl))
import Data.Vec.Dependent (Vec (..))

type N7 = Succ N6

-- | Concrete 11-tick Refl proof that netII (I I) maps [TagConR] to [TagConL] at Exit port 0.
certNetIIHalts ::
  runGoIVM (${peanoNat(11)}) N4 netII
    (MkGoIVMState VMRun (FS (FS (FS FZ))) (TagConR : []))
    :~: MkGoIVMState VMExit FZ (TagConL : [])
certNetIIHalts = Refl

-- | Step-for-step simulation theorem for compiled 6-layer DeltaLoopedTP on netII for all t :: Nat.
certNetIISimSound ::
  foreach (sm :: SNat N7) ->
  foreach (t :: Nat) ->
  foreach (ds :: DeltaState (VMAlph N7) VMRegLen VMMemRows (VMAlph N7)) ->
  VMRel N7 sm N10 N4 netII (MkGoIVMState VMRun (FS (FS (FS FZ))) (TagConR : [])) ds ->
  VMRel N7 sm N10 N4 netII
    (runGoIVM t N4 netII (MkGoIVMState VMRun (FS (FS (FS FZ))) (TagConR : [])))
    (evalDeltaLoopedTP t (compileGoIVMToDeltaLoopedTP sm N10 (plus N10 N4)) ds)
certNetIISimSound sm t ds rel =
  goiDeltaRunSimSoundCompiled sm (${peanoNat(10)}) (${peanoNat(4)}) capII t
    netII (MkGoIVMState VMRun (FS (FS (FS FZ))) (TagConR : [])) ds rel

-- | Compiled halting fixed-point stability for ALL extra :: Nat beyond tick 11.
certNetIIHaltStable ::
  foreach (sm :: SNat N7) ->
  foreach (extra :: Nat) ->
  foreach (ds :: DeltaState (VMAlph N7) VMRegLen VMMemRows (VMAlph N7)) ->
  VMRel N7 sm N10 N4 netII (MkGoIVMState VMRun (FS (FS (FS FZ))) (TagConR : [])) ds ->
  evalDeltaLoopedTP (plus (${peanoNat(11)}) extra) (compileGoIVMToDeltaLoopedTP sm N10 (plus N10 N4)) ds
    :~: evalDeltaLoopedTP (${peanoNat(11)}) (compileGoIVMToDeltaLoopedTP sm N10 (plus N10 N4)) ds
certNetIIHaltStable sm extra ds rel =
  goiDeltaHaltStableCompiled sm (${peanoNat(10)}) (${peanoNat(4)}) capII
    (${peanoNat(11)}) extra netII (MkGoIVMState VMRun (FS (FS (FS FZ))) (TagConR : []))
    ds rel VMExit Refl FZ (TagConL : []) certNetIIHalts

${deltaAfterHaltBlock}
`;
  }

  if (programKey === "netBIII") {
    return `${header}
module DeltaVMCert (
  certNetBIIISimSound,
  certNetBIIIHaltStable,
  certNetBIIIDecompileSound,
  certDeltaAfterHaltStable,
) where

import Data.Fin.Dependent (Fin (..))
import Data.Nat.Dependent (Nat (..), plus (..))
import Data.Transformer.RASP.Dependent (SNat (..))
import Data.Transformer.RASP.VM.Dependent
import Data.Type.Equality.Dependent ((:~:) (Refl))

type N35 = Succ N34

-- | Step-for-step simulation of compiled 6-layer DeltaLoopedTP on the 11-cell netBIII (34 ports) for all t :: Nat.
certNetBIIISimSound ::
  foreach (sm :: SNat N35) ->
  foreach (t :: Nat) ->
  foreach (ds :: DeltaState (VMAlph N35) VMRegLen VMMemRows (VMAlph N35)) ->
  VMRel N35 sm N34 N8 netBIII (MkGoIVMState VMRun (FS (FS (FS FZ))) (TagConR : [])) ds ->
  VMRel N35 sm N34 N8 netBIII
    (runGoIVM t N8 netBIII (MkGoIVMState VMRun (FS (FS (FS FZ))) (TagConR : [])))
    (evalDeltaLoopedTP t (compileGoIVMToDeltaLoopedTP sm N34 (plus N34 N8)) ds)
certNetBIIISimSound sm t ds rel =
  goiDeltaRunSimSoundCompiled sm (${peanoNat(34)}) (${peanoNat(8)}) capBIII t
    netBIII (MkGoIVMState VMRun (FS (FS (FS FZ))) (TagConR : [])) ds rel

-- | Compiled halting stability for netBIII: once halted at tick t (e.g. t = 67), any extra ticks leave regs & RAM fixed.
certNetBIIIHaltStable ::
  foreach (sm :: SNat N35) ->
  foreach (t :: Nat) ->
  foreach (extra :: Nat) ->
  foreach (ds :: DeltaState (VMAlph N35) VMRegLen VMMemRows (VMAlph N35)) ->
  VMRel N35 sm N34 N8 netBIII (MkGoIVMState VMRun (FS (FS (FS FZ))) (TagConR : [])) ds ->
  runGoIVM t N8 netBIII (MkGoIVMState VMRun (FS (FS (FS FZ))) (TagConR : []))
    :~: MkGoIVMState VMExit FZ (TagConL : []) ->
  evalDeltaLoopedTP (plus t extra) (compileGoIVMToDeltaLoopedTP sm N34 (plus N34 N8)) ds
    :~: evalDeltaLoopedTP t (compileGoIVMToDeltaLoopedTP sm N34 (plus N34 N8)) ds
certNetBIIIHaltStable sm t extra ds rel eqHalt =
  goiDeltaHaltStableCompiled sm (${peanoNat(34)}) (${peanoNat(8)}) capBIII
    t extra netBIII (MkGoIVMState VMRun (FS (FS (FS FZ))) (TagConR : []))
    ds rel VMExit Refl FZ (TagConL : []) eqHalt

-- | Decompiled DeltaLoopedDRASP matches netBIII step-for-step for all t :: Nat.
certNetBIIIDecompileSound ::
  foreach (sm :: SNat N35) ->
  foreach (t :: Nat) ->
  foreach (ds :: DeltaState (VMAlph N35) VMRegLen VMMemRows (VMAlph N35)) ->
  VMRel N35 sm N34 N8 netBIII (MkGoIVMState VMRun (FS (FS (FS FZ))) (TagConR : [])) ds ->
  VMRel N35 sm N34 N8 netBIII
    (runGoIVM t N8 netBIII (MkGoIVMState VMRun (FS (FS (FS FZ))) (TagConR : [])))
    (evalDeltaLoopedDRASP t (compileGoIVMToDeltaLoopedDRASP sm N34 (plus N34 N8)) ds)
certNetBIIIDecompileSound sm t ds rel =
  goiDeltaRunDraspSimSoundCompiled sm (${peanoNat(34)}) (${peanoNat(8)}) capBIII t
    netBIII (MkGoIVMState VMRun (FS (FS (FS FZ))) (TagConR : [])) ds rel

${deltaAfterHaltBlock}
`;
  }

  if (programKey === "netDupEraL") {
    return `${header}
module DeltaVMCert (
  certDupEraLHalts,
  certDupEraLHaltStable,
  certDeltaAfterHaltStable,
) where

import Data.Fin.Dependent (Fin (..))
import Data.Nat.Dependent (Nat (..), plus (..))
import Data.Transformer.RASP.Dependent (SNat (..))
import Data.Transformer.RASP.VM.Dependent
import Data.Type.Equality.Dependent ((:~:) (Refl))
import Data.Vec.Dependent (Vec (..))

type N5 = Succ N4

-- | Concrete 5-tick Refl proof: DUP-L routes through CON(I) and exits at port 0 with [TagDupL, TagConL].
certDupEraLHalts ::
  runGoIVM (${peanoNat(5)}) N4 netDupEra
    (MkGoIVMState VMRun (FS FZ) (TagDupL : TagConR : []))
    :~: MkGoIVMState VMExit FZ (TagDupL : TagConL : [])
certDupEraLHalts = Refl

-- | Compiled halting fixed-point stability for ALL extra :: Nat beyond tick 5.
certDupEraLHaltStable ::
  foreach (sm :: SNat N5) ->
  foreach (extra :: Nat) ->
  foreach (ds :: DeltaState (VMAlph N5) VMRegLen VMMemRows (VMAlph N5)) ->
  VMRel N5 sm N8 N4 netDupEra (MkGoIVMState VMRun (FS FZ) (TagDupL : TagConR : [])) ds ->
  evalDeltaLoopedTP (plus (${peanoNat(5)}) extra) (compileGoIVMToDeltaLoopedTP sm N8 (plus N8 N4)) ds
    :~: evalDeltaLoopedTP (${peanoNat(5)}) (compileGoIVMToDeltaLoopedTP sm N8 (plus N8 N4)) ds
certDupEraLHaltStable sm extra ds rel =
  goiDeltaHaltStableCompiled sm (${peanoNat(8)}) (${peanoNat(4)}) capDupEra
    (${peanoNat(5)}) extra netDupEra (MkGoIVMState VMRun (FS FZ) (TagDupL : TagConR : []))
    ds rel VMExit Refl FZ (TagDupL : TagConL : []) certDupEraLHalts

${deltaAfterHaltBlock}
`;
  }

  if (programKey === "netDupEraR") {
    return `${header}
module DeltaVMCert (
  certDupEraRHalts,
  certDupEraRHaltStable,
  certDeltaAfterHaltStable,
) where

import Data.Fin.Dependent (Fin (..))
import Data.Nat.Dependent (Nat (..), plus (..))
import Data.Transformer.RASP.Dependent (SNat (..))
import Data.Transformer.RASP.VM.Dependent
import Data.Type.Equality.Dependent ((:~:) (Refl))
import Data.Vec.Dependent (Vec (..))

type N5 = Succ N4

-- | Concrete 2-tick Refl proof: DUP-R routes into eraser ERA at port 7 and freezes in VMStuck.
certDupEraRHalts ::
  runGoIVM (${peanoNat(2)}) N4 netDupEra
    (MkGoIVMState VMRun (FS FZ) (TagDupR : TagConR : []))
    :~: MkGoIVMState VMStuck (${peanoFin(7)}) (TagConR : [])
certDupEraRHalts = Refl

-- | Compiled halting fixed-point stability: VMStuck stays frozen for ALL extra :: Nat.
certDupEraRHaltStable ::
  foreach (sm :: SNat N5) ->
  foreach (extra :: Nat) ->
  foreach (ds :: DeltaState (VMAlph N5) VMRegLen VMMemRows (VMAlph N5)) ->
  VMRel N5 sm N8 N4 netDupEra (MkGoIVMState VMRun (FS FZ) (TagDupR : TagConR : [])) ds ->
  evalDeltaLoopedTP (plus (${peanoNat(2)}) extra) (compileGoIVMToDeltaLoopedTP sm N8 (plus N8 N4)) ds
    :~: evalDeltaLoopedTP (${peanoNat(2)}) (compileGoIVMToDeltaLoopedTP sm N8 (plus N8 N4)) ds
certDupEraRHaltStable sm extra ds rel =
  goiDeltaHaltStableCompiled sm (${peanoNat(8)}) (${peanoNat(4)}) capDupEra
    (${peanoNat(2)}) extra netDupEra (MkGoIVMState VMRun (FS FZ) (TagDupR : TagConR : []))
    ds rel VMStuck Refl (${peanoFin(7)}) (TagConR : []) certDupEraRHalts

${deltaAfterHaltBlock}
`;
  }

  if (programKey === "netCycle") {
    return `${header}
module DeltaVMCert (
  certCyclePeriod4,
  certCycleSimSound,
  certDeltaAfterHaltStable,
) where

import Data.Fin.Dependent (Fin (..))
import Data.Nat.Dependent (Nat (..), plus (..))
import Data.Transformer.RASP.Dependent (SNat (..))
import Data.Transformer.RASP.VM.Dependent
import Data.Type.Equality.Dependent ((:~:) (Refl))
import Data.Vec.Dependent (Vec (..))

type N2 = Succ (Succ Zero)

-- | Concrete 4-tick Refl proof: non-1D cyclic wiring returns to port 1 in VMRun (period-4 oscillation).
certCyclePeriod4 ::
  runGoIVM (${peanoNat(4)}) N3 netCycle
    (MkGoIVMState VMRun (FS FZ) (TagConL : []))
    :~: MkGoIVMState VMRun (FS FZ) (TagConL : [])
certCyclePeriod4 = Refl

-- | Compiled 6-layer DeltaLoopedTP faithfully simulates the non-1D cycle for every tick t :: Nat.
certCycleSimSound ::
  foreach (sm :: SNat N2) ->
  foreach (t :: Nat) ->
  foreach (ds :: DeltaState (VMAlph N2) VMRegLen VMMemRows (VMAlph N2)) ->
  VMRel N2 sm N6 N3 netCycle (MkGoIVMState VMRun (FS FZ) (TagConL : [])) ds ->
  VMRel N2 sm N6 N3 netCycle
    (runGoIVM t N3 netCycle (MkGoIVMState VMRun (FS FZ) (TagConL : [])))
    (evalDeltaLoopedTP t (compileGoIVMToDeltaLoopedTP sm N6 (plus N6 N3)) ds)
certCycleSimSound sm t ds rel =
  goiDeltaRunSimSoundCompiled sm (${peanoNat(6)}) (${peanoNat(3)}) capCycle t
    netCycle (MkGoIVMState VMRun (FS FZ) (TagConL : [])) ds rel

${deltaAfterHaltBlock}
`;
  }

  // twoViaId (real 28-port combinator closure lowered to GoIGraph N28)
  const prog = DELTA_VM_PROGRAMS.twoViaId;
  let vecExpr = "VNil";
  for (let i = prog.ports.length - 1; i >= 0; i--) {
    const [r, w1, w2] = prog.ports[i];
    vecExpr = `VCons (MkGoIPort ${PORT_ROLES[r]} (${peanoFin(w1)}) (${peanoFin(w2)})) (${vecExpr})`;
  }
  return `${header}
module DeltaVMCert (
  TwoViaIdTag (..),
  netTwoViaId (..),
  capTwoViaId,
  certTwoViaIdSimSound,
  certTwoViaIdHaltStable,
  certTwoViaIdDecompileSound,
  certDeltaAfterHaltStable,
) where

import Data.Fin.Dependent (Fin (..))
import Data.Nat.Dependent (LE (..), Nat (..), plus (..))
import Data.Transformer.RASP.Dependent (SNat (..))
import Data.Transformer.RASP.VM.Dependent
import Data.Type.Equality.Dependent ((:~:) (Refl))
import Data.Vec.Dependent (Vec (..))
import GHC.List (List)

type N28 = ${peanoNat(28)}
type N37 = ${peanoNat(37)}

data TwoViaIdTag = MkTwoViaId

capLELocal :: forall {n :: Nat}. SNat n -> LE n n
capLELocal SZ = LEZero
capLELocal (SS m) = LESucc (capLELocal m)

-- | 28-port Interaction Combinator graph lowered from combinator closure DepLinkTop.twoViaId.
netTwoViaId :: foreach (tag :: TwoViaIdTag) -> GoIGraph N28
netTwoViaId MkTwoViaId =
  ${vecExpr}

-- | Capacity certificate: 28 ports + 16 stack slots = 44 < VMPredAlph 37 (dk = 46).
capTwoViaId :: LE (Succ (plus N28 N16)) (VMPredAlph N37)
capTwoViaId = capLELocal (${peanoSNat(45)})

-- | Compiled DeltaLoopedTP simulates DepLinkTop.twoViaId for every probe stack and tick budget t :: Nat.
certTwoViaIdSimSound ::
  foreach (sm :: SNat N37) ->
  foreach (t :: Nat) ->
  foreach (stk :: List StackTag) ->
  foreach (ds :: DeltaState (VMAlph N37) VMRegLen VMMemRows (VMAlph N37)) ->
  VMRel N37 sm N28 N16 (netTwoViaId MkTwoViaId) (MkGoIVMState VMRun (FS FZ) stk) ds ->
  VMRel N37 sm N28 N16 (netTwoViaId MkTwoViaId)
    (runGoIVM t N16 (netTwoViaId MkTwoViaId) (MkGoIVMState VMRun (FS FZ) stk))
    (evalDeltaLoopedTP t (compileGoIVMToDeltaLoopedTP sm N28 (plus N28 N16)) ds)
certTwoViaIdSimSound sm t stk ds rel =
  goiDeltaRunSimSoundCompiled sm (${peanoNat(28)}) (${peanoNat(16)}) capTwoViaId t
    (netTwoViaId MkTwoViaId) (MkGoIVMState VMRun (FS FZ) stk) ds rel

-- | Compiled halting fixed-point stability for DepLinkTop.twoViaId across all extra ticks.
certTwoViaIdHaltStable ::
  foreach (sm :: SNat N37) ->
  foreach (t :: Nat) ->
  foreach (extra :: Nat) ->
  foreach (stk :: List StackTag) ->
  foreach (ds :: DeltaState (VMAlph N37) VMRegLen VMMemRows (VMAlph N37)) ->
  VMRel N37 sm N28 N16 (netTwoViaId MkTwoViaId) (MkGoIVMState VMRun (FS FZ) stk) ds ->
  foreach (stkH :: List StackTag) ->
  runGoIVM t N16 (netTwoViaId MkTwoViaId) (MkGoIVMState VMRun (FS FZ) stk)
    :~: MkGoIVMState VMExit FZ stkH ->
  evalDeltaLoopedTP (plus t extra) (compileGoIVMToDeltaLoopedTP sm N28 (plus N28 N16)) ds
    :~: evalDeltaLoopedTP t (compileGoIVMToDeltaLoopedTP sm N28 (plus N28 N16)) ds
certTwoViaIdHaltStable sm t extra stk ds rel stkH eqHalt =
  goiDeltaHaltStableCompiled sm (${peanoNat(28)}) (${peanoNat(16)}) capTwoViaId t extra
    (netTwoViaId MkTwoViaId) (MkGoIVMState VMRun (FS FZ) stk) ds rel VMExit Refl FZ stkH eqHalt

-- | Decompiled DeltaLoopedDRASP matches DepLinkTop.twoViaId step-for-step for all t :: Nat.
certTwoViaIdDecompileSound ::
  foreach (sm :: SNat N37) ->
  foreach (t :: Nat) ->
  foreach (stk :: List StackTag) ->
  foreach (ds :: DeltaState (VMAlph N37) VMRegLen VMMemRows (VMAlph N37)) ->
  VMRel N37 sm N28 N16 (netTwoViaId MkTwoViaId) (MkGoIVMState VMRun (FS FZ) stk) ds ->
  VMRel N37 sm N28 N16 (netTwoViaId MkTwoViaId)
    (runGoIVM t N16 (netTwoViaId MkTwoViaId) (MkGoIVMState VMRun (FS FZ) stk))
    (evalDeltaLoopedDRASP t (compileGoIVMToDeltaLoopedDRASP sm N28 (plus N28 N16)) ds)
certTwoViaIdDecompileSound sm t stk ds rel =
  goiDeltaRunDraspSimSoundCompiled sm (${peanoNat(28)}) (${peanoNat(16)}) capTwoViaId t
    (netTwoViaId MkTwoViaId) (MkGoIVMState VMRun (FS FZ) stk) ds rel

${deltaAfterHaltBlock}
`;
}

// High-level execution helper: runs T ticks and T + extra ticks via WebGPU (or JS fallback),
// captures full per-tick register + DeltaNet write trace, and verifies GPU == Ref bit-exactness.
export async function runDeltaVMProgram({
  programKey = "netII",
  ticks = null,
  extraTicks = 4,
  preferCpu = false,
  wgslUrl = null,
} = {}) {
  const program = DELTA_VM_PROGRAMS[programKey];
  if (!program) throw new Error(`Unknown DeltaLoopedTP program: ${programKey}`);

  const g = program.ports.length;
  const runTicks = Math.max(0, Number.isFinite(ticks) && ticks !== null ? ticks : program.defaultTicks);
  const runExtra = Math.max(0, Number.isFinite(extraTicks) ? extraTicks : 4);
  const dk = minDeltaAlphabet(g, program.stackCap);
  const weights = compileDeltaVMWeights(g, program.stackCap, dk);

  // Build batch of initial states (for Scott-Nat closures, probe k = 0, 1, 2 in parallel).
  const probeDefs =
    program.kind === "scott-nat"
      ? program.scottProbes.map((k) => ({ label: `probe k=${k}`, k, stack: goiProbeScottNatAt(k) }))
      : [{ label: "primary", k: null, stack: program.initStack }];

  const initStates = probeDefs.map((p) => loadDeltaVMState(dk, program, p.stack));
  const primaryIdx = program.kind === "scott-nat" ? probeDefs.length - 1 : 0;

  // Compute exact step-by-step JS reference traces for T and T + extra.
  const tRef0 = performance.now();
  const refAtT = initStates.map((st) => evalDeltaLoopedJS(runTicks, weights, st, g));
  const refAtExtra = refAtT.map((r) => evalDeltaLoopedJS(runExtra, weights, r.state, g));
  const refMs = performance.now() - tRef0;

  let backend = "cpu-fallback";
  let gpuMs = null;
  let adapterInfo = null;
  let wgslMessages = 0;
  let gpuBitExact = null;
  let finalStatesAtT = refAtT.map((r) => r.state);
  let finalStatesAtExtra = refAtExtra.map((r) => r.state);
  let wgslSource = null;

  if (!preferCpu) {
    try {
      const gpu1 = await runDeltaVMWebGPUBatch({
        weights,
        states: initStates,
        ticks: runTicks,
        wgslUrl,
      });
      if (gpu1.available) {
        const gpu2 = await runDeltaVMWebGPUBatch({
          weights,
          states: initStates,
          ticks: runTicks + runExtra,
          wgslUrl,
        });
        backend = "webgpu";
        gpuMs = gpu1.gpuMs + gpu2.gpuMs;
        adapterInfo = gpu1.adapterInfo;
        wgslMessages = gpu1.wgslMessages;
        wgslSource = gpu1.wgslSource;
        finalStatesAtT = gpu1.states;
        finalStatesAtExtra = gpu2.states;
        gpuBitExact =
          gpu1.states.every((s, i) => statesBitEqual(s, refAtT[i].state)) &&
          gpu2.states.every((s, i) => statesBitEqual(s, refAtExtra[i].state));
      }
    } catch {
      backend = "cpu-fallback";
    }
  }

  if (!wgslSource) {
    try {
      wgslSource = await loadDeltaVMWgsl(wgslUrl);
    } catch {
      wgslSource = "// delta_looped_vm.wgsl unavailable in standalone mode.";
    }
  }

  const primaryT = finalStatesAtT[primaryIdx];
  const primaryExtra = finalStatesAtExtra[primaryIdx];
  const primaryTraceT = refAtT[primaryIdx].trace;
  const primaryTraceExtra = refAtExtra[primaryIdx].trace.map((r) => ({ ...r, tick: runTicks + r.tick }));
  const fullTrace = [...primaryTraceT, ...primaryTraceExtra];

  // True fixed-point stability checks step(state(T)) == state(T) for every probe,
  // AND bit-exact agreement between state(T) and state(T + extra) (including GPU readback).
  const oneStepFixed = finalStatesAtT.every((st) => {
    const { nextState } = stepDeltaLoopedJS(weights, st, g);
    return statesBitEqual(st, nextState);
  });
  const endExtraEqual = finalStatesAtT.every((st, i) => statesBitEqual(st, finalStatesAtExtra[i]));
  const haltStable = oneStepFixed && endExtraEqual;
  const writeRows = fullTrace.filter((r) => r.beta === 1);
  const stackAtT = readDeltaVMStack(g, primaryT);
  const stackAtExtra = readDeltaVMStack(g, primaryExtra);

  // Decode program-specific result
  let decodedSummary = "";
  let probeResults = null;
  if (program.kind === "scott-nat") {
    probeResults = probeDefs.map((p, i) => {
      const st = finalStatesAtT[i];
      const stk = readDeltaVMStack(g, st);
      const dec = decodeGoIScottNatAt(p.k, st.regs[4], st.regs[1], stk);
      return {
        k: p.k,
        status: VM_STATUSES[st.regs[4]],
        port: st.regs[1],
        stack: stk,
        decoded: dec,
        stable: statesBitEqual(st, finalStatesAtExtra[i]),
      };
    });
    const matched = probeResults.find((r) => r.decoded === true);
    const allBeforeFalse = matched
      ? probeResults.filter((r) => r.k < matched.k).every((r) => r.decoded === false)
      : false;
    decodedSummary =
      matched && allBeforeFalse
        ? `Scott Nat = ${matched.k} (k=0:>0, k=1:>1, k=2:==2)`
        : "Incomplete (increase tick budget T)";
  } else {
    const stName = VM_STATUSES[primaryT.regs[4]];
    if (stName === "VMExit" && primaryT.regs[1] === 0) {
      decodedSummary = `Halted ${stName} @ port 0, stack ${formatStack(stackAtT)}`;
    } else if (stName === "VMStuck") {
      decodedSummary = `Halted ${stName} @ port ${primaryT.regs[1]}, stack ${formatStack(stackAtT)}`;
    } else {
      decodedSummary = `Running (${stName}) @ port ${primaryT.regs[1]}, stack ${formatStack(stackAtT)}`;
    }
  }

  return {
    program,
    weights,
    backend,
    elapsedMs: backend === "webgpu" ? gpuMs : refMs,
    refMs,
    adapterInfo,
    wgslMessages,
    gpuBitExact,
    ticks: runTicks,
    extraTicks: runExtra,
    dk,
    g,
    initState: initStates[primaryIdx],
    stateAtT: primaryT,
    stateAtExtra: primaryExtra,
    stackAtT,
    stackAtExtra,
    oneStepFixed,
    endExtraEqual,
    haltStable,
    writeCount: writeRows.length,
    noopCount: fullTrace.length - writeRows.length,
    traceAtT: primaryTraceT,
    traceExtra: primaryTraceExtra,
    fullTrace,
    probeResults,
    decodedSummary,
    sexpr: emitDeltaLoopedSExpr(program, weights),
    certHs: emitDeltaVMCertHs(programKey),
    wgslSource,
  };
}

// Verify emitted DeltaVMCert.hs in browser WebAssembly Dependent GHCi with strict totality.
export async function verifyDeltaVMInWasmGhci(
  client,
  certHs,
  extraGhcArgs = "-Wall -Werror -fwrite-totality -Wnon-total -Werror=non-total"
) {
  if (!client || typeof client.checkBlock !== "function") {
    throw new Error("A PlfhGhciClient instance with checkBlock() is required.");
  }
  const t0 = performance.now();
  const resp = await client.checkBlock({
    code: certHs,
    extraGhcArgs,
  });
  return {
    ok: Boolean(resp.ok),
    elapsedMs: performance.now() - t0,
    response: resp,
  };
}
