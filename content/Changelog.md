---
title: "Changelog: Fixes Since Launch"
description: "Compiler fixes, WebAssembly bundle updates, and site improvements for Dependent Haskell in GHC since launch."
prev: /overview/
next: /status/
src: content/Changelog.md
---

This page tracks compiler fixes, WebAssembly bundle updates, and site
improvements shipped since launch. The live browser playground and book
currently run `TharkunAB/ghc` commit
[`6ba70ae659`](https://github.com/TharkunAB/ghc/commit/6ba70ae659). Report
compiler bugs or regressions on the
[`TharkunAB/ghc` issue tracker](https://github.com/TharkunAB/ghc/issues).

## `6ba70ae659`: Lambda-bound and variable-only large eliminations

- **Compiler:**
  - Certify single-clause lambda-bound, `\case`/`\cases`, and variable-only
    `Type`-returning definitions (such as `finSucc = \x -> Fin (Succ x)`,
    `finSucc x = Fin (Succ x)`, and `Type -> Type` identities) in
    `SourceTable` outside `-XStrict`, while rejecting self-recursive
    variable-only clauses
    ([`6ba70ae659`](https://github.com/TharkunAB/ghc/commit/6ba70ae659)).

## `f818a0f112`: `-Wtotality` warnings, yellow Playground warning badge, and Curry's Paradox preset

- **Compiler:**
  - Replaced `-freport-totality` with standard GHC warning and dump controls:
    `-Wnon-positive-datatypes` (`GHC-92841`), `-Wnon-total-bindings`
    (`GHC-92842`), the `-Wtotality` warning group (supporting
    `-Werror=totality` and `-Wno-totality`), and `-ddump-totality`
    ([`f818a0f112`](https://github.com/TharkunAB/ghc/commit/f818a0f112),
    motivated by [`TharkunAB/ghc#4`](https://github.com/TharkunAB/ghc/issues/4)).
- **Playground and site:**
  - Captured compiler warnings across the Playground, chapter scratchpads,
    inline blocks, and checked exercises so modules with warnings show a yellow
    **Warning ⚠** badge and highlighted lines instead of green **Verified ✓**.
  - Enabled `-Wnon-positive-datatypes` by default in browser WebAssembly checks
    and added the **Totality Warning (Curry's Paradox)** preset
    ([`/playground/?preset=curry-paradox`](/playground/?preset=curry-paradox))
    with an 8-second REPL divergence watchdog that resets the worker cleanly
    when forcing a non-total proof.
  - Updated [Setup](/setup/), [Preface](/preface/), [Overview](/overview/), and
    [Playground](/playground/) documentation from `-freport-totality` to
    `-Wtotality`.

## `154d529ba1`: Source-family type applications and `deepSubstTy` fixpoint

- **Compiler:**
  - Avoid generic `TyCon` lookup for uncertified local source families on
    visible type applications (such as `f @Type Int`), reporting `GHC-20967`
    instead of panicking with `GHC-76329`
    ([`154d529ba1`](https://github.com/TharkunAB/ghc/commit/154d529ba1)).
  - Update local `TermVarTy` types and multiplicities in `deepSubstTy` so
    `niFixSubst` terminates when a substitution maps a type variable inside a
    local term variable's type
    ([`725af0aa0d`](https://github.com/TharkunAB/ghc/commit/725af0aa0d)).
- **Tooling:**
  - Parallelized `scripts/check_plfh.sh` and `scripts/audit_ifaces.hs` for
    faster native chapter, interface, and negative-control verification.

## `98d1e295b0`: Visible type applications on source calls and changelog

- **Compiler and plugins:**
  - Support visible type applications (`@a`) and ground `Type` operands on
    promoted source calls
    ([`98d1e295b0`](https://github.com/TharkunAB/ghc/commit/98d1e295b0)).
  - Upgraded `Dependent.Plugin.ObsEq` to suppress the redundant
    `No instance for ObsEq ...` error after reporting a refuted counterexample
    ([`887d552`](https://github.com/TharkunAB/dependent-obs-eq/commit/887d552)).
- **Site and release tooling:**
  - Added this changelog page for returning readers.
  - Added **Typecheck (Wasm)**, **Check Answer (Wasm)**, and **Reveal Answer**
    with behind-the-scenes dependent-type, witness, and `ObsEq` checks across
    all 24 textbook chapters with code and proof exercises.
  - Updated `release.sh` to keep the vendored local `browser_wasi_shim.mjs`
    import when syncing `dyld.mjs`.

## `27c5c24a1c`: Matchability inference, hole-fit scoping, and Act 1 clarifications

- **Compiler:**
  - Preserve unsaturated type-family matchability binders during `HsType`
    inference
    ([`27c5c24a1c`](https://github.com/TharkunAB/ghc/commit/27c5c24a1c)).
  - Keep peer type signatures in scope at typed holes in staged local bindings
    ([`45a3728c89`](https://github.com/TharkunAB/ghc/commit/45a3728c89)).
  - Infer existential witnesses by unification instead of retained matching
    ([`91d6ea34fe`](https://github.com/TharkunAB/ghc/commit/91d6ea34fe)).
  - Instantiate promoted constructor matchability from type application
    arguments and omit default `Matchable` kind arguments in `Typeable`
    rendering
    ([`2d9e2e23a1`](https://github.com/TharkunAB/ghc/commit/2d9e2e23a1)).
- **Site:** Updated all eight Act 1 cards on
  [Dependent Haskell in GHC](/overview/) from `Replaces:` to scoped
  `Compare with:` labels, and added a closed vs. open universe (Expression
  Problem) note on [Card 1.1](/overview/#card-servant-stack) crediting
  `u/AlpMestan`
  ([`3a0f1ed`](https://github.com/TharkunAB/PLFH/commit/3a0f1ed)).

## `1c3e15b3ed`: On-demand Liquid Haskell + Z3 5.3.0 Wasm and Stackage-sweep fixes

- **Browser WebAssembly and plugins:**
  - Added the optional `~22 MB` Liquid Haskell + Z3 5.3.0 WebAssembly overlay
    (loaded on demand with no `SharedArrayBuffer` and cached separately in the
    browser), powering [Card 5.4](/overview/#card-liquid) and the
    `Liquid Haskell + Z3` preset in the [Playground](/playground/)
    ([`0352c8e`](https://github.com/TharkunAB/PLFH/commit/0352c8e)).
  - Fixed `wasm/dyld.mjs` to load the vendored local `./browser_wasi_shim.mjs`
    instead of an external `esm.sh` URL that stalled worker startup.
- **Compiler (Stackage-sweep compatibility fixes):**
  - Fixed `GHC-68947` matchability prefix reification, forward CSE alias
    unwrapping during closure certification, and `KindLevel` defaulting for
    promoted constructor kind-arrow fields
    ([`1c3e15b3ed`](https://github.com/TharkunAB/ghc/commit/1c3e15b3ed),
    [`a1b47e7510`](https://github.com/TharkunAB/ghc/commit/a1b47e7510),
    [`068588af05`](https://github.com/TharkunAB/ghc/commit/068588af05)).
  - Fixed coerced trailing value patterns in `findSatArity`, reflexive `CoPat`
    elimination, promoted constructor callback matchability, defunctionalization
    kind-arrow synonyms, and `Matchability` meta-variable quantification under
    `-XNoPolyKinds`
    ([`b1b9a0d10b`](https://github.com/TharkunAB/ghc/commit/b1b9a0d10b),
    [`61d618e058`](https://github.com/TharkunAB/ghc/commit/61d618e058),
    [`c934daeab5`](https://github.com/TharkunAB/ghc/commit/c934daeab5),
    [`0da9a2e59b`](https://github.com/TharkunAB/ghc/commit/0da9a2e59b),
    [`36f1d31480`](https://github.com/TharkunAB/ghc/commit/36f1d31480),
    [`8468575f59`](https://github.com/TharkunAB/ghc/commit/8468575f59)).

## Earlier post-launch updates

- **Hackage overlay:** Published the TUF-signed
  [`dependent.head.hackage`](/setup/#dependent-hackage) overlay serving
  `dependent-*` packages, `liquidhaskell`, `liquid-fixpoint`,
  `dependent-liquid-haskell-plugin`, and Day-0 `haskell-language-server`
  ([`1b8a76c`](https://github.com/TharkunAB/PLFH/commit/1b8a76c)).
- **API search:** Renamed `/dependentbase/` to
  [`/dependent-base/`](/dependent-base/), added full symbol type signatures,
  and added client-side mini-Hoogle search
  ([`aec4253`](https://github.com/TharkunAB/PLFH/commit/aec4253),
  [`bfa341d`](https://github.com/TharkunAB/PLFH/commit/bfa341d)).
- **Textbook and routing cleanup:** Dropped remaining `TypeFamilies` across the
  book and showcase, upgraded `Dependent.Plugin.ObsEq` to `0.2.0.0`, and
  standardized lowercase canonical URLs
  ([`c391b01`](https://github.com/TharkunAB/PLFH/commit/c391b01),
  [`9079af4`](https://github.com/TharkunAB/PLFH/commit/9079af4)).
