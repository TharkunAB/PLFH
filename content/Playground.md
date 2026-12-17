---
title: "Dependent Haskell Playground"
description: "Write, typecheck, fill typed holes, and evaluate Dependent Haskell (-XDependentTypes) in your browser via WebAssembly GHC 10.1."
prev: /overview/
next: /
src: content/Playground.md
playground: true
---

Write, check, and run Dependent Haskell (`-XDependentTypes`, GHC 10.1) in your
browser through WebAssembly. Pick a preset or edit the code, then press
**`Ctrl/Cmd+Enter`** or click **Check & Load in GHCi**.

<div id="plfh-standalone-playground" class="plfh-playground-root"></div>

### Preloaded environment and shortcuts

The WebAssembly session preloads nine [`dependent-libraries`](/dependent-libraries/) packages—[`dependent-base`](/dependent-libraries/#dependent-base),
[`dependent-linear`](/dependent-libraries/#dependent-linear),
[`dependent-math`](/dependent-libraries/#dependent-math),
[`dependent-containers`](/dependent-libraries/#dependent-containers),
[`dependent-array`](/dependent-libraries/#dependent-array),
[`dependent-transformers`](/dependent-libraries/#dependent-transformers),
[`dependent-mtl`](/dependent-libraries/#dependent-mtl),
[`dependent-stm`](/dependent-libraries/#dependent-stm), and
[`dependent-gpu`](/dependent-libraries/#packages)—alongside
[`dependent-proof-search`](https://github.com/TharkunAB/dependent-plugins/tree/main/dependent-proof-search),
[`dependent-obs-eq`](https://github.com/TharkunAB/dependent-plugins/tree/main/dependent-obs-eq),
[`dependent-eqsat`](https://github.com/TharkunAB/dependent-plugins/tree/main/dependent-eqsat),
[`dependent-refined`](https://github.com/TharkunAB/dependent-plugins/tree/main/dependent-refined)
(with bundled Z3 5.3.0),
[`dependent-productivity`](https://github.com/TharkunAB/dependent-plugins/tree/main/dependent-productivity),
`transformers`, `mtl`, and all 25 `PLFH.*` chapter modules. See
[Plugins](/plugins/) for the dedicated plugin showcase.

- **Agda-mode highlighting and warnings:** Edited code dims until GHC checks it,
  then lights up with `RenamedSource` semantic colors, green typed-hole goal
  boxes, yellow warning badges (`Warning ⚠`) on compiler warnings such as
  `-Wnon-positive-datatypes`, and red error spans.
- **Totality Warning (Curry's Paradox):** Select
  **Totality Warning (Curry's Paradox)** to see `-Wnon-total`
  (`-Wnon-positive-datatypes` and `-Wnon-total-bindings`) flag a non-positive
  proof of `2 + 2 = 5`, change `-Wnon-total` to `-Werror=non-total` to reject it
  at compile time, or ignore the warning and force `twoPlusTwoIsFive` at `ghci>`
  to see divergence preserve runtime type safety.
- **Typed holes & ProofSearch:** Select **Agda-mode & ProofSearch** (or replace
  any proof with `_`) to split stuck equations across constructors, refine
  subgoals (`cong Succ _`), or synthesize proofs with
  `Dependent.Plugin.ProofSearch`.
- **Observational Equality (ObsEq):** Select **Observational Equality (ObsEq)**
  to check non-structural functions with `Dependent.Plugin.ObsEq`, or break an
  equation to see a shrunk counterexample.
- **Equality Saturation & Proof Insertion (EqSat):** Select **EqSat Proof
  Search & Insertion (EqSat)** to run `Dependent.Plugin.EqSat` (`cfta:egraph`)
  for zero-`UnivCo` Core proofs (`eqSat` / `castEqSat`) or click the synthesized
  `ProofTree` hole-fit chip to insert a standalone proof term over `_`.
- **Native Liquid Types + Z3 (`dependent-refined`):** Select **Native Liquid
  Types + Z3 (dependent-refined)** to check `Refined`/`:|` subset types,
  `typeEvalPlugin` boolean normalization, 64-bit `Int` `BitVec` overflow
  checks, Core Horn inductive loop invariants (`refineChc`), and Z3-verified
  `{-# TOTAL #-}` arithmetic termination (`totalityCheckPlugin`) with bundled
  `liquid-fixpoint` and Z3 5.3.0 (no extra download).
- **Guarded Stream Productivity (`dependent-productivity`):** Select
  **Guarded Stream Productivity (Productivity)** to run
  `Dependent.Plugin.Productivity` (`spine:<name>`, `whole:<name>`) on closed
  lazy stream producers without conflating coinductive productivity with
  inductive totality.
- **Sized Types &amp; Coinduction (`-XSizedTypes`):** Select **Sized MergeSort
  &amp; Rose Trees** for compositional `{-# TOTAL #-}` termination across
  `split` and higher-order `map`/`filter`, or **Sized Streams, `fibs` &amp;
  Coinduction** for call-by-need `Delayed` streams (`ExtSize`/`Infty`,
  `closeCo`, `fib 100`) and coinductive `Bisim` transitivity. See
  [Sized Types &amp; Coinduction](/sized-types/).
- **Logical Types (`-XLogicalTypes`, experimental):** Select **Logical Types
  (`-XLogicalTypes`, System DE)** to test `%L`/`%P` termination modes,
  `foreach (n %L :: Nat)`, and checked `reflectEq` (see
  [System DE &amp; Logical Types](/system-de/) for the experimental caveats).
- **Interactive prompt:** Use `ghci>` below the editor for `:t`, `:k!`, `:i`,
  `:browse Prelude.Dependent`, or runtime evaluation.

See the [Dependent Haskell Overview](/overview/) for domain demos, the
[15-module Feature Tour](/tour/) for language building blocks, or browse
[`dependent-base`](/dependent-libraries/) and the [Source Browser](/source/).
Found a compiler bug, panic, or unexpected type error? Please
[file an issue on `TharkunAB/dependent-ghc`](https://github.com/TharkunAB/dependent-ghc/issues)
with a minimal reproducer.
