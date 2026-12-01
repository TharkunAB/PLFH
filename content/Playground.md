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

The WebAssembly session preloads [`dependent-base`](/dependent-libraries/),
[`dependent-obs-eq`](https://github.com/TharkunAB/dependent-obs-eq),
[`dependent-proof-search`](https://github.com/TharkunAB/dependent-proof-search),
`transformers`, `mtl`, and all 25 `PLFH.*` chapter modules.

- **Agda-mode highlighting and warnings:** Edited code dims until GHC checks it,
  then lights up with `RenamedSource` semantic colors, green typed-hole goal
  boxes, yellow warning badges (`Warning ⚠`) on compiler warnings such as
  `-Wnon-positive-datatypes`, and red error spans.
- **Totality Warning (Curry's Paradox):** Select
  **Totality Warning (Curry's Paradox)** to see `-Wtotality`
  (`-Wnon-positive-datatypes` and `-Wnon-total-bindings`) flag a non-positive
  proof of `2 + 2 = 5`, change `-Wtotality` to `-Werror=totality` to reject it
  at compile time, or ignore the warning and force `twoPlusTwoIsFive` at `ghci>`
  to see divergence preserve runtime type safety.
- **Typed holes & ProofSearch:** Select **Agda-mode & ProofSearch** (or replace
  any proof with `_`) to split stuck equations across constructors, refine
  subgoals (`cong Succ _`), or synthesize proofs with
  `Dependent.Plugin.ProofSearch`.
- **Observational Equality (ObsEq):** Select **Observational Equality (ObsEq)**
  to check non-structural functions with `Dependent.Plugin.ObsEq`, or break an
  equation to see a shrunk counterexample.
- **Liquid Haskell + Z3 (optional):** Select **Liquid Haskell + Z3 (Optional ~22 MB)**
  to lazy-load [`dependent-liquid-haskell-plugin`](https://github.com/TharkunAB/dependent-liquid-haskell-plugin)
  and Z3 5.3.0 into the browser WebAssembly session for PLE equality proofs and
  `Refined` subset types.
- **Interactive prompt:** Use `ghci>` below the editor for `:t`, `:k!`, `:i`,
  `:browse Prelude.Dependent`, or runtime evaluation.

See the [Dependent Haskell Overview](/overview/) for the guided walkthrough, or
browse [`dependent-base`](/dependent-libraries/) and the [Source Browser](/source/).
Found a compiler bug, panic, or unexpected type error? Please
[file an issue on `TharkunAB/dependent-ghc`](https://github.com/TharkunAB/dependent-ghc/issues)
with a minimal reproducer.
