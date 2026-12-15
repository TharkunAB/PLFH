---
title: "WebGPU Transformer Programs"
description: "Train discrete Transformer Programs in WebGPU and verify length-polymorphic proofs in Dependent Haskell."
unlisted: true
playground: true
---

Train three discrete Transformer Programs (`hist`, `reverse`, and two-layer
`prevShift`) directly in your browser with WebGPU WGSL compute shaders
(Gumbel-softmax and Adam on sequences of length `n <= 6` over vocabulary size
`K = 8`). The trainer evaluates held-out length generalization at
`n = 8, 12, 16`, emits `LearnedWeights.hs` and `LearnedCircuits.hs`, and checks
the length-polymorphic proofs for all `n :: Nat` in WebAssembly Dependent GHCi.

Use **Seed 42 (PosPrev)** to snap `prevShift` to canonical `PosPrev`
(`k + 1 == q`), certified by `Refl` against `tpPrevShift`. Use **Seed 1
(PosLt)** to discover the alternative `PosLt` (`k < q`) head under `Causal`
with `CatNearestLeft`, certified extensionally equal to `tpPrevShift` for every
non-empty length `n = Succ m` by structural induction.

<style>
.tp-shell {
  max-width: 100%;
  margin: 18px 0 8px;
  --tp-ok-bg: #ecfdf5;
  --tp-ok-border: #86efac;
  --tp-ok-text: #166534;
  --tp-warn-bg: #fffbeb;
  --tp-warn-border: #fcd34d;
  --tp-warn-text: #92400e;
}
.tp-toolbar {
  display: flex;
  flex-wrap: wrap;
  align-items: center;
  gap: 8px 12px;
  padding: 12px 14px;
  background: var(--attr-bg);
  border: 1px solid var(--border-color);
  border-radius: 6px;
  margin-bottom: 14px;
}
.tp-btn {
  font-family: var(--prose-font);
  font-size: 0.88rem;
  font-weight: 600;
  padding: 7px 14px;
  border-radius: 5px;
  border: 1px solid var(--brand-color);
  background: var(--brand-color);
  color: #ffffff;
  cursor: pointer;
  transition: background 0.12s ease;
}
.tp-btn:hover:not(:disabled) { background: var(--brand-dark); }
.tp-btn:disabled { opacity: 0.55; cursor: not-allowed; }
.tp-btn--secondary {
  background: #ffffff;
  color: var(--text-color);
  border-color: #cbd5e1;
  font-weight: 500;
}
.tp-btn--secondary:hover:not(:disabled) {
  background: #f1f5f9;
  border-color: #94a3b8;
}
.tp-control {
  display: inline-flex;
  align-items: center;
  gap: 6px;
  font-size: 0.85rem;
  color: #334155;
}
.tp-control input[type="number"] {
  width: 72px;
  padding: 5px 8px;
  border: 1px solid #cbd5e1;
  border-radius: 4px;
  font-family: var(--code-font);
  font-size: 0.85rem;
}
.tp-badge {
  display: inline-flex;
  align-items: center;
  gap: 6px;
  margin-left: auto;
  padding: 4px 10px;
  border-radius: 999px;
  font-family: var(--code-font);
  font-size: 0.78rem;
  border: 1px solid var(--border-color);
  background: #ffffff;
  color: #334155;
}
.tp-badge--gpu {
  background: var(--tp-ok-bg);
  border-color: var(--tp-ok-border);
  color: var(--tp-ok-text);
}
.tp-badge--cpu {
  background: var(--tp-warn-bg);
  border-color: var(--tp-warn-border);
  color: var(--tp-warn-text);
}
.tp-status {
  font-family: var(--code-font);
  font-size: 0.82rem;
  color: #334155;
  margin: 0 0 14px;
  min-height: 1.4em;
}
.tp-grid {
  display: grid;
  grid-template-columns: repeat(3, minmax(0, 1fr));
  gap: 12px;
  margin-bottom: 16px;
}
@media (max-width: 760px) {
  .tp-grid { grid-template-columns: 1fr; }
}
.tp-card {
  background: #ffffff;
  border: 1px solid var(--border-color);
  border-top: 3px solid var(--brand-color);
  border-radius: 6px;
  padding: 12px 14px;
}
.tp-shell .tp-card h2 {
  margin: 0 0 4px;
  padding: 0;
  border: 0;
  font-size: 0.96rem;
  font-weight: 600;
}
.tp-card-sub {
  margin: 0 0 8px;
  font-family: var(--code-font);
  font-size: 0.76rem;
  color: var(--muted-color);
}
.tp-canvas {
  width: 100%;
  height: 104px;
  display: block;
  background: #f8fafc;
  border: 1px solid #e2e8f0;
  border-radius: 4px;
  margin-bottom: 8px;
}
.tp-kv {
  font-family: var(--code-font);
  font-size: 0.78rem;
  line-height: 1.5;
  color: #1e293b;
  white-space: pre-line;
}
.tp-two-col {
  display: grid;
  grid-template-columns: 240px minmax(0, 1fr);
  gap: 14px;
  margin-bottom: 18px;
}
@media (max-width: 760px) {
  .tp-two-col { grid-template-columns: 1fr; }
}
.tp-panel {
  background: #ffffff;
  border: 1px solid var(--border-color);
  border-radius: 6px;
  padding: 12px 14px;
  overflow-x: auto;
}
.tp-shell .tp-panel h3 {
  margin: 0 0 8px;
  font-size: 0.92rem;
  font-weight: 600;
}
.tp-matrix {
  display: grid;
  grid-template-columns: repeat(8, 22px);
  gap: 3px;
  justify-content: start;
  margin-top: 6px;
}
.tp-cell {
  width: 22px;
  height: 22px;
  border-radius: 3px;
  font-family: var(--code-font);
  font-size: 0.7rem;
  display: flex;
  align-items: center;
  justify-content: center;
  border: 1px solid #cbd5e1;
  background: #f8fafc;
  color: #94a3b8;
}
.tp-cell--on {
  background: var(--brand-color);
  border-color: var(--brand-dark);
  color: #ffffff;
  font-weight: 600;
}
.post-content table.tp-table {
  display: table;
  width: 100%;
  margin: 0;
  border-collapse: collapse;
  font-family: var(--code-font);
  font-size: 0.8rem;
}
.post-content table.tp-table th,
.post-content table.tp-table td {
  padding: 6px 8px;
  border-bottom: 1px solid var(--border-color);
  text-align: left;
}
.post-content table.tp-table th {
  color: var(--muted-color);
  font-weight: 600;
  background: var(--attr-bg);
}
.tp-pct-ok {
  color: var(--tp-ok-text);
  font-weight: 600;
}
.tp-code-wrap {
  border: 1px solid var(--code-border);
  border-radius: 6px;
  overflow: hidden;
  background: #ffffff;
}
.tp-code-bar {
  display: flex;
  flex-wrap: wrap;
  align-items: center;
  gap: 6px;
  padding: 8px 10px;
  background: var(--code-bg);
  border-bottom: 1px solid var(--code-border);
}
.tp-tab {
  font-family: var(--code-font);
  font-size: 0.8rem;
  padding: 4px 10px;
  border-radius: 4px;
  border: 1px solid transparent;
  background: transparent;
  color: #334155;
  cursor: pointer;
}
.tp-tab--active {
  background: #ffffff;
  border-color: var(--code-border);
  color: var(--brand-dark);
  font-weight: 600;
}
.tp-code-actions {
  margin-left: auto;
  display: flex;
  flex-wrap: wrap;
  gap: 6px;
}
.tp-shell pre.tp-code {
  margin: 0;
  padding: 12px 14px;
  border: 0;
  border-radius: 0;
  max-height: 360px;
  overflow: auto;
  font-family: var(--code-font);
  font-size: 0.78rem;
  line-height: 1.45;
  background: #fafcff;
  color: #0f172a;
}
.tp-verify-out {
  margin-top: 12px;
  padding: 10px 12px;
  border-radius: 6px;
  border: 1px solid var(--border-color);
  background: var(--attr-bg);
  font-family: var(--code-font);
  font-size: 0.78rem;
  white-space: pre-wrap;
  display: none;
}
.tp-verify-out--ok {
  display: block;
  background: var(--tp-ok-bg);
  border-color: var(--tp-ok-border);
  color: var(--tp-ok-text);
}
.tp-verify-out--err {
  display: block;
  background: #fef2f2;
  border-color: #fca5a5;
  color: #991b1b;
}
.tp-verify-out--info {
  display: block;
}
</style>

<div id="tp-webgpu-demo" class="tp-shell">
<div class="tp-toolbar">
  <button id="btn-train" type="button" class="tp-btn">Train All 3 Tasks</button>
  <button id="btn-seed-42" type="button" class="tp-btn tp-btn--secondary">Seed 42 (PosPrev)</button>
  <button id="btn-seed-1" type="button" class="tp-btn tp-btn--secondary">Seed 1 (PosLt)</button>
  <label class="tp-control">
    Seed:
    <input id="input-seed" type="number" value="42" min="1" max="999999">
  </label>
  <label class="tp-control">
    <input id="chk-cpu" type="checkbox">
    Force CPU fallback
  </label>
  <span id="backend-badge" class="tp-badge">Probing WebGPU...</span>
</div>

<p id="status-line" class="tp-status">Ready. Click "Train All 3 Tasks" to run WGSL compute shaders.</p>

<div class="tp-grid">
  <div class="tp-card">
    <h2>1. Token Histogram (<code>hist</code>)</h2>
    <p class="tp-card-sub">TWidthAttnHead &middot; 8&times;8 PredTable + MaskMode</p>
    <canvas id="plot-hist" class="tp-canvas" width="280" height="104"></canvas>
    <div id="info-hist" class="tp-kv">Not trained yet.</div>
  </div>
  <div class="tp-card">
    <h2>2. Sequence Reversal (<code>reverse</code>)</h2>
    <p class="tp-card-sub">TPosCatAttnHead &middot; PosPred &times; MaskMode</p>
    <canvas id="plot-reverse" class="tp-canvas" width="280" height="104"></canvas>
    <div id="info-reverse" class="tp-kv">Not trained yet.</div>
  </div>
  <div class="tp-card">
    <h2>3. Causal Prev+1 Shift (<code>prevShift</code>)</h2>
    <p class="tp-card-sub">2-layer PosPred + 8-entry TCatMLP1</p>
    <canvas id="plot-prevShift" class="tp-canvas" width="280" height="104"></canvas>
    <div id="info-prevShift" class="tp-kv">Not trained yet.</div>
  </div>
</div>

<div class="tp-two-col">
  <div class="tp-panel">
    <h3>Snapped 8&times;8 <code>PredTable</code></h3>
    <div id="pred-matrix" class="tp-matrix" aria-label="Snapped 8 by 8 predicate matrix"></div>
  </div>
  <div class="tp-panel">
    <h3>Held-Out Length Generalization (512 seqs/len)</h3>
    <table class="tp-table">
      <thead>
        <tr>
          <th>Length</th>
          <th><code>hist</code></th>
          <th><code>reverse</code></th>
          <th><code>prevShift</code></th>
        </tr>
      </thead>
      <tbody id="heldout-body">
        <tr><td colspan="4">Run training to evaluate held-out lengths n = 8, 12, 16.</td></tr>
      </tbody>
    </table>
  </div>
</div>

<div class="tp-code-wrap">
  <div class="tp-code-bar">
    <button id="tab-weights" type="button" class="tp-tab tp-tab--active">LearnedWeights.hs</button>
    <button id="tab-circuits" type="button" class="tp-tab">LearnedCircuits.hs</button>
    <div class="tp-code-actions">
      <button id="btn-copy" type="button" class="tp-btn tp-btn--secondary" disabled>Copy</button>
      <button id="btn-verify-wasm" type="button" class="tp-btn" disabled>Check &amp; Prove in Wasm GHCi</button>
    </div>
  </div>
  <pre id="code-view" class="tp-code">-- Train models above to emit Dependent Haskell weights and proofs.</pre>
</div>

<div id="verify-output" class="tp-verify-out"></div>
</div>

<script type="module" src="/wasm/webgpu-tp-page.mjs"></script>
