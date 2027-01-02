---
title: "Changelog: Fixes Since Launch"
description: "Compiler fixes, WebAssembly bundle updates, and site improvements for Dependent Haskell in GHC since launch."
prev: /overview/
next: /ambiguities/
src: content/Changelog.md
---

This page tracks compiler fixes, WebAssembly bundle updates, and site
improvements since launch. The target compiler revision for this edition is
[`73cf7a52ae`](https://github.com/TharkunAB/dependent-ghc/releases/tag/snapshot-2027-01-02-73cf7a52ae).
Report compiler bugs or regressions on the
[`TharkunAB/dependent-ghc` issue tracker](https://github.com/TharkunAB/dependent-ghc/issues).

## `73cf7a52ae` (2027-01-02, `hiVersion 106`)

- GHC 10.1.20270102 uses interface stamp `100120270102106`. Rebuild
  packages and GHC API clients when you change snapshots.
  [Installation instructions](/setup/).
- GHC can now skip recompiling a client when you rename a function
  argument in a module it imports. GHC gives leading value arguments
  stable names in ordinary unfoldings and `INLINE` unfoldings.
  In the [recompilation test](https://github.com/TharkunAB/dependent-ghc/tree/73cf7a52aefd5f3b7023b7c5c8ab419600fcdc2e/testsuite/tests/driver/RecompUnfoldingArgs),
  renaming the argument leaves the client unchanged. Swapping two
  fields in the result makes GHC recompile the client.

## `e3f6746170` (2026-12-27, `hiVersion 106`)

- GHC 10.1.20261227 uses interface stamp `100120261227106`. Rebuild
  packages and GHC API clients when you change snapshots.
  [Installation instructions](/setup/).
- The native x86-64 code generator supports 29 more AVX-512 primitive
  operations. They include funnel shifts, conflict detection, permutations,
  ternary logic and AES rounds. See the [AVX-512 guide](https://github.com/TharkunAB/dependent-ghc/blob/e3f6746170cca0138a17638c0cdb8090f2616a6b/docs/users_guide/exts/avx512.rst)
  for the CPU features and compiler flags that each operation requires.
  The browser runs WebAssembly and cannot use these x86 instructions.

## `0efb28a1f5` (2026-12-22, `hiVersion 106`)

- GHC 10.1.20261222 uses interface stamp `100120261222106`. Rebuild
  packages and GHC API clients when switching from an earlier snapshot.
  [Installation instructions](/setup/).
- Experimental `-freuse-definitions` can reuse typechecking and desugaring
  results for eligible unchanged functions. The optional data stays inside
  `.hi` files and is decoded only when needed. GHC still checks totality
  and runs optimisation and code generation. The flag is off by default,
  including in the browser build.
- The totality checker no longer treats an imported `COMPLETE` pragma as
  proof that every case is covered. The new interface stamp rejects
  providers compiled before this correction.
- Native x86-64 code gains integer AVX-512 operations, gather and scatter,
  vector shifts and population counts, and more conversions and permutations.
  These operations require their CPU feature flags. They do not add AVX-512
  support to WebAssembly.

## `0a99d51e4b` (2026-12-20, `hiVersion 103`)

- GHC 10.1.20261220 uses interface stamp `100120261220103`. Rebuild
  packages and GHC API clients when you change snapshots.
  [Installation instructions](/setup/).
- A [logical argument](/system-de/) (`%L`) can now be a proof of an indexed
  type, such as `Lt k n`. The caller gives a tree of constructors, a variable
  that a logical arrow binds, or a constant of the same module.
- GHC no longer runs an operation that can fail, such as an array read, before
  a pattern match or a test that the source has around it. `requires#`
  connects an unsafe operation with the proof that makes it safe.
- `Logical` changes only defaults, as `Strict` does. With `LogicalTypes`,
  write `f :: %L ..` for a declaration that GHC checks as a proof.
- GHC compiles a module again only if something that it uses has changed.
- The totality checker refuses more false proofs, for example proofs that go
  through a class.
- Known problem: `Type :: Type` still allows Hurkens' paradox, and such a
  proof counts as total. The
  [release notes](https://github.com/TharkunAB/dependent-ghc/releases/tag/snapshot-2026-12-20-0a99d51e4b)
  describe the consequences.

## `1c05063e19` (2026-12-17, `hiVersion 98`)

- GHC 10.1.20261217 uses interface stamp `10012026121798`. Rebuild
  packages and GHC API clients when you change snapshots.
  [Installation instructions](/setup/).
- With `EmptyDataDecls`, GHCi reads a bare `data T` as a declaration
  when `T` is an unqualified binder. Use `(data T)` to evaluate the
  [data herald](/ambiguities/#prompt-data).
- GHC checks [promoted constructor arguments](/core/) against the
  promoted telescope when it reads an interface. STG beta reduction
  gives each new lazy binding a distinct identifier for code generation.
- Closed type family lookup can skip a search when the target is a bare
  variable and all branch heads at the indexed position are concrete.
  Wildcards still require ordinary matching. Demand and CPR analysis
  can reuse the shapes of nested constructor fields within one pass.
- The [four extension drafts](/roadmap/) now identify the remaining
  proof obligations. The compiler does not implement those proposals.
- The [library sources](/dependent-libraries/) include `dependent-math`
  `0.5.2.0`, with corrected substitution under linear HOL quantifiers,
  and `dependent-gpu` `0.2.1.1`, with full 32-bit keys for packed tables.
  [ObsEq](/plugins/#obs-eq) `0.2.1.0` adds an optional native batch
  backend. The browser build leaves it disabled.

## `12b7340f52` (2026-12-15, `hiVersion 98`)

- `GHC.Internal.Types`, `GHC.Types`, `GHC.Base`, `GHC.Exts`, and
  `GHC.Matchability` now export unticked type synonyms `type Matchable = 'Matchable`
  and `type Unmatchable = 'Unmatchable` alongside the term-level constructors,
  removing promotion ticks from `%Matchable` and `%Unmatchable` annotations
  under `-XModifiers -XNoDataKinds -Wunticked-promoted-constructors -Werror`
  while keeping `%M` and `%U` compatible.
- GHCi now keeps interactive prompt modules out of `imp_finsts`, preventing
  duplicate interactive family-instance state across prompts.
- Updated browser companion libraries to
  [`dependent-libraries` at `ed93c1e8da`](https://github.com/TharkunAB/dependent-libraries/tree/ed93c1e8dac470be6425cdecc7c63975ed0f18c3),
  upgrading `dependent-gpu` to `0.2.1.0` (plugin-free HOAS `Data.GPU.GoI`,
  GPU-offloaded conversion/typechecking, hybrid neural-symbolic `DeltaLoopedTP`,
  and AVX-512 / WGSL / CUDA emitters) alongside `dependent-math` `0.5.0.0` and
  [`dependent-plugins` at `74a4a0c071`](https://github.com/TharkunAB/dependent-plugins/tree/74a4a0c071b53930a30f0d9d1e5a4fe13a03cdfe).
- This release keeps interface stamp `10012026121398`. Use
  `ghc --print-project-git-commit-id` to check the revision and rebuild
  packages when switching snapshots.
  [Release notes](https://github.com/TharkunAB/dependent-ghc/releases/tag/snapshot-2026-12-15-12b7340f52)
  · [Install the compiler](/setup/).

## `8e0473d673` (2026-12-15, `hiVersion 98`)

- Installed proof validation now fingerprints every non-boot external unit
  library linked by closed compile-time evaluation and propagates those
  `(UnitId, Fingerprint)` pairs transitively in the optional extensible
  interface field `ghc.installed-proof-units.v1` without bumping `hiVersion`.
- Dependent Core optimization and soundness fixes include WorkWrap promotion of
  dead `foreach` indices, dropping unreferenced promoted `foreach` type
  variables after CPR or absence analysis, direct kept-argument substitution in
  `rewriteSelfCalls`, memoized variable traversals over shared `CoVar` DAGs,
  `SpecConstr` specialization and unrolling of static `foreach` constructor
  indices, `Simplify` known-constructor and HNF alias folding via `Refl` while
  preserving opaque call scrutinees, `CoreToStg` impossible-alternative
  pruning, `LiberateCase` guards for native index cases, temporary Given
  coercion inlining during type normalization, `CoVar` zonking in `ZonkTcM`,
  `piResultTy` guards in `appSpineProblems`, and totality subterm preservation
  under erased type applications.
- Added four design specifications (`Status: Not implemented`) under
  `docs/dependent-haskell/specs/`: `-XPropTypes`, `-XStratifiedTypes`,
  `-XNonComputableTypes`, and `-XCubicalTypes`.
- Updated browser companion libraries to
  [`dependent-libraries` at `09a0628527`](https://github.com/TharkunAB/dependent-libraries/tree/09a0628527b379132c3e630168129353cff00afc),
  bringing `dependent-math` `0.5.0.0` (Geometry of Interaction, Lafont
  interaction combinators, Scott lambda, adjoint logic, and realizability
  topoi) and `dependent-gpu` `0.1.0.0` (pure total GPU kernel IR with Core
  WebGPU 1.0 WGSL and CUDA emitters) into browser WebAssembly GHCi alongside
  [`dependent-plugins` at `74a4a0c071`](https://github.com/TharkunAB/dependent-plugins/tree/74a4a0c071b53930a30f0d9d1e5a4fe13a03cdfe).
- This release keeps interface stamp `10012026121398`. Use
  `ghc --print-project-git-commit-id` to check the revision and rebuild
  packages when switching snapshots.
  [Release notes](https://github.com/TharkunAB/dependent-ghc/releases/tag/snapshot-2026-12-15-8e0473d673)
  · [Install the compiler](/setup/).

## `10292aac79` (2026-12-15, `hiVersion 98`)

- Dependent Haskell98 records now support non-first and multi-field retained
  witnesses (including ordinary sibling fields in mixed records), with
  `OverloadedRecordDot`, `RecordWildCards`, and Template Haskell reification
  and quotation ([L10](/ambiguities/#l10)).
- Quantified constraints now work under `foreach` binders in function
  signatures and retained data constructors across module interfaces
  ([L12](/ambiguities/#l12)).
- Constraint-free, non-existential unidirectional, bidirectional, and pure
  certified view-pattern synonyms expand from their Core matchers and builders
  for source-table certification, with proof tracking and large-module node-cap
  bypass when no local helpers are present ([L14](/ambiguities/#l14)).
- Additional compiler fixes include nested retained GADT proof composition and
  `CoVar` kind-dependence checks, speculative constraint isolation and
  polymorphic recursive self-calls in `tcCheckExprHoleFit`, plugin-supplied
  hole-fit candidate preservation across dependent and plain holes, index-only
  negative arguments in kind-polymorphic recursive datatypes in the positivity
  checker ([L22](/ambiguities/#l22)), `TypeLitChar` encoding in `Typeable`,
  deferred Miller inversion for deeper unfilled meta-tyvars, and fast-path
  literal `build` lists in open evaluation.
- Published companion pins are
  [`dependent-libraries` at `31c1a715ad`](https://github.com/TharkunAB/dependent-libraries/tree/31c1a715ad1dff38d373e4d8357b9b2e629603f4)
  and
  [`dependent-plugins` at `74a4a0c071`](https://github.com/TharkunAB/dependent-plugins/tree/74a4a0c071b53930a30f0d9d1e5a4fe13a03cdfe).
- This release keeps interface stamp `10012026121398`. Use
  `ghc --print-project-git-commit-id` to check the revision and rebuild
  packages when switching snapshots. [Install the matching compiler](/setup/).

## `d894bd0c83` (2026-12-14, `hiVersion 98`)

- Lifted newtype domains now work in `foreach` binders, retained constructor
  fields, dependent records, and retained-result GADTs ([L11](/ambiguities/#l11)
  now **Partial**). Unbanged newtype patterns stay lazy without refining the
  index; matching an inner constructor or adding a strict bang introduces the
  nominal branch proof. Representational `coerce` stays distinct from nominal
  index equality.
- Mutually recursive large eliminations that pass mutual size-change
  termination certify in types, together with top-level worker-wrapper
  functions that use a local recursive helper and monomorphic recursive local
  closures capturing logical indices ([L14](/ambiguities/#l14)).
- Nominal function-domain equality now works on `DepFunTy`
  ([L12](/ambiguities/#l12)), multi-row nested retained patterns work before
  linear `%1` arguments ([L13](/ambiguities/#l13)), and grounded calls to
  uninterpreted term families reduce under Given equalities in the solver
  ([L14](/ambiguities/#l14)) with zero allocation overhead on non-dependent
  code.
- The WebAssembly dynamic loader (`utils/jsffi/dyld.mjs`, `b6ad684a47`) avoids
  Chromium's per-context 2 GiB `BlobStorage` limit when loading shared
  libraries across concurrent browser tabs.
- [`dependent-libraries` at `bcfae3b85b`](https://github.com/TharkunAB/dependent-libraries/tree/bcfae3b85b6b01d9c2deb127905bba6e5c9d88e4)
  updates `dependent-math` to `0.4.1.0` with finite equality-constrained tree
  automata (`ECTA`), untyped de Bruijn lambda calculus and Binary Lambda
  Calculus (BLC), Turner/MicroHs combinators and Iota, Hilbert and
  substructural logic, Edinburgh LF tree and DAG checkers, and Gödel System T
  normalization and confluence. The published plugin revision is
  [`dependent-plugins` at `12d07c025c`](https://github.com/TharkunAB/dependent-plugins/tree/12d07c025ceefc1e438897dda96e793c7299fd71).
- The site separates the [Overview](/overview/) front door from the
  15-module [Feature Tour](/tour/) and retires the legacy browser Liquid
  overlay in favor of bundled `Dependent.Plugin.Refined` with Z3 5.3.0.
- This release keeps interface stamp `10012026121398`. Use
  `ghc --print-project-git-commit-id` to check the revision and rebuild
  packages when switching snapshots. [Install the matching compiler](/setup/).

## `a0281a0b89` (2026-12-14, `hiVersion 98`)

- A local function can use several logical indices in its equations.
  A shared signature now checks each binding in dependency order.
- A callback can capture an abstract type variable. For example,
  `app (kon x) n` can reduce to `x` even when `n` is unknown.
  [Check both examples in the browser](/ambiguities/#local-equations).
- This release keeps the same numeric interface stamp. Use
  `ghc --print-project-git-commit-id` to distinguish the two builds.
  [Install the matching compiler](/setup/).

## `622d44f992` (2026-12-13, `hiVersion 98`)

- `GAcoDTs` adds codata declarations and equations written by observation.
  An observer evaluates the receiver to weak head normal form. Its projection
  leaves the other observation fields lazy, including under `StrictData`.
  Codata syntax alone gives no productivity guarantee. The compiler can
  check sized corecursion with `SizedTypes`.
  [Run both stream definitions in the browser](/sized-types/#gacodts).
  [GAcoDTs guide](https://github.com/TharkunAB/dependent-ghc/blob/622d44f99244ddd4566ab6b44ae7e3c9202d5660/docs/users_guide/exts/gacodts.rst)
- `Logical` defaults written value arrows and eligible leading retained
  binders to `%L`. The checker still verifies the premises, result type, and
  body. Interfaces distinguish results checked under their declared
  premises from results certified for finite inputs.
- GHC records the full interface fingerprints of installed dependencies used
  in source proofs. When a provider's stored Core changes, GHC can require
  downstream proofs to be rebuilt even if the package ID and ordinary ABI
  stay the same. Rebuild packages and GHC API clients for interface stamp
  `10012026121398`, including builds made with earlier snapshots that print
  the same stamp. Keep installed packages fixed during a compiler session.
- [`dependent-libraries` at `8b5829a5c3`](https://github.com/TharkunAB/dependent-libraries/tree/8b5829a5c3c3f5608191fbf8b1140fdeb8b2ec5b)
  includes `dependent-containers-0.5.1.0`. It adds the Stream observers
  `hd` and `tl` and retains `headS` and `tailS` as aliases. The overlay
  also adds Cabal-syntax 3.18.2.2, which recognizes `LogicalData`, `Logical`,
  and `GAcoDTs`, and Fourmolu 0.21.0.1, which formats copatterns and declaration
  modes.
- The native release passed 43 PLFH checks, all eight library law suites,
  and all twelve plugin suites. The published plugin pin is
  [`dependent-plugins` at `f7f1798acf`](https://github.com/TharkunAB/dependent-plugins/tree/f7f1798acffb1b195ec7a4a18815e2607cb04d71).
  [Native release notes](https://github.com/TharkunAB/dependent-ghc/releases/tag/snapshot-2026-12-13-622d44f992)

## `1552664bbf` (2026-12-08, `hiVersion 89`): Unified `Totality.SizeSummary`, certified total `%L` returns, partial-app/DAG totality fixes, and Tier-A `LIMITATIONS.md` fixes (`L21` Implemented, `L17` Partial)

- **Compiler (`bc432e45a7..1552664bbf`, `hiVersion 89`):**
  - **Unified `Totality.SizeSummary` &amp; totality fixes (`2493d8b3b9`–`1552664bbf`, `hiVersion 89`):**
    replaced `GHC.Tc.Gen.CallbackSubterms` with a unified cross-module
    `GHC.Tc.Gen.Totality.SizeSummary` analysis serialized in `.hi` interfaces,
    split `GHC.Tc.Gen.Totality` into six acyclic submodules (`Dict`,
    `PrimOps`, `Scan`, `Subterm`, `Types`, `Walk`), fixed partial-application
    calls and late-evidence `SizeSummary` fields (`6c97ad4ff3`), and made
    `certifyLogicalResultBinds` linear on local helper DAGs (`1552664bbf`).
  - **Built-in total `%L` return certification (`4ab3221763`):** certified
    built-in total recursive bindings for `%L` return values across module
    interfaces (`SystemDETotalLogicalReturn`).
  - **`COINDUCTIVE` gated on `-XSizedTypes` (`db0b565a82`):** removed the
    separate unsized syntactic guardedness checker and required `-XSizedTypes`
    for `{-# COINDUCTIVE T #-}` declarations.
  - **Tier-A `LIMITATIONS.md` fixes (`7610bef4fe`) &amp; solver fix (`457451992c`):**
    implemented constrained type families in `.hs-boot`/`.hsig` (`L21`
    **Implemented**); enabled `-flate-specialise`, `-fworker-wrapper-cbv`, and
    `-fspec-eval-dictfun` on native dependent Core (`L17` **Partial**);
    accepted `foreach` in expression signatures and `SPECIALISE` pragmas,
    higher-rank `forall` fields under `foreach` constructors, lifted data-kinded
    parameters on dependent records, type `case` in expression/class-method/
    lambda-pattern signatures plus nested retained constructor patterns,
    optional `let` equalities in dependent `case` refinement, stuck type
    families in existential payloads, `OpenWhnf` neutral newtype wraps, and
    solver inert kick-out after meta-tyvar promotion.
  - Performed a full `hiVersion 89` WebAssembly rebuild (`build-wasm-ghci.sh --full`,
    `deps-hi89`, `stage-plfh-bundle.sh`), synced [Dependent Core](/core/),
    [Roadmap Status](/roadmap/), [Sized Types &amp; Coinduction](/sized-types/),
    [System DE &amp; Logical Types](/system-de/), and
    [Ambiguities](/ambiguities/), and passed native `./scripts/check_plfh.sh`
    (43/43) and Headless Chromium verification.

## `bc432e45a7` (2026-12-07, `hiVersion 88`): `-XSizedTypes` &amp; `-XLogicalTypes` merged into `dependent-haskell`, Landings 4–5, `L17`, `L18`, Perf Phases A–B &amp; extension-interaction waves, and `dependent-libraries` (`068536b`)

- **Compiler (`c7d5574bd0..bc432e45a7`, `hiVersion 88`):**
  - **`-XSizedTypes` &amp; `{-# COINDUCTIVE T #-}` merged (`bc432e45a7`, `hiVersion 88`):**
    added `{-# COINDUCTIVE T #-}` greatest fixed-point datatypes with syntactic
    guardedness checking and `-XSizedTypes` (`GHC.Size` in `ghc-experimental`)
    with well-founded `Size`, Agda-aligned `ExtSize`/`Fin`/`Infty` (making
    `Infty <# Infty` ill-kinded by construction), zero-bit size constraints
    (`<#`, `<=#`, `SizeSub#`), difference solver and polarized variance
    inference (failing closed), rigid-size implicit subtyping in `tcSubType`,
    call-by-need `Delayed` thunks (`delay`/`force`), zero-cost `coerceSize`, and
    `closeCo` coinductive limits lowered to identities in `CoreToStg`, plus
    `SelCo`-through-`SubCo` and `etaInfoApp` cast-lambda fixes (`989d26eb47`).
  - **`-XLogicalTypes` (System DE) merged (`bc432e45a7`, `hiVersion 88`):**
    merged opt-in termination modes (`%L` logical / `%P` programmatic, implying
    `-XModifiers`), `GHC.TerminationMode.reflectEq`, Variant A inferred
    predicative universe stratification (`L0`/`L1`, placing `Size`/`ExtSize` in
    `L1` and rejecting `Type :: Type`, impredicative datatypes, `TRUSTED`/
    `TERMINATING` assumptions, and coinductive types in `%L`), unified
    strict-positivity core failing closed, cross-interface certification of
    nonrecursive logical return values, always-on pre-erasure Core Lint gated on
    interface bit 3, and zero-word `Var`/`IdInfo` flag bit-packing + hot-path
    trims (`7f474938bc`, `97e488392d`). See [System DE &amp; Logical Types](/system-de/)
    and [Ambiguities `E5`/`T3`/`X7`/`X8`](/ambiguities/#extensions).
  - **Sized primitive type literals (`L8` implemented, `hiVersion 87`):** under
    `-XDependentTypes` and `-XExtendedLiterals`, fixed-width primitive type
    literals (`Int8#`, `Int16#`, `Int32#`, `Int64#`, `Word8#`, `Word16#`,
    `Word32#`, and `Word64#`) promote with wrapping overflow semantics and read
    back across interfaces and open evaluation (`SizedPrimTyLit`,
    `SizedPrimTyLitO2`).
  - **Unified `TRUSTED` pragmas &amp; `-Wtotality-pragmas` (`L22` `C11` resolved):**
    added per-binding `{-# TRUSTED f #-}`, per-datatype `{-# TRUSTED T #-}`
    (bypasses strict-positivity rejection while propagating `TRUSTED (T)` across
    fields, matches, constructors, casts, and `.hi`), and module-header
    `module M {-# TRUSTED #-} where`, while keeping `{-# TOTAL f #-}` strictly
    assumption-free; grouped `-Wtrusted-pragmas` (`GHC-92845`) and
    `-Wterminating-pragmas` (`GHC-92843`) under `-Wtotality-pragmas`.
  - **Acyclic `.hs-boot` totality discharge (`L22` `C9`):** recorded
    `VerdictTotalPendingBoot` in `.hi` interfaces and discharged acyclic
    `SOURCE`-imported totality dependencies against real interfaces via
    cycle-checked DFS (`resolveBootVerdicts`), reaching `0` `source-import`
    unknowns in `ghc-internal` while rejecting mutual cycles and propagating
    upstream `TERMINATING`/`TRUSTED` assumptions.
  - **Retained matches, existentials, and constructor domains (Landings 4–5):**
    added computed-result retained constructors (`Tm (sortOf o)` + `CastTy`
    template `CoVar` in `Unify`), `exists` unpacking and inline lambda packing
    with `foreach`-function payloads, nested GADT-cast retained operands and
    partial source function inference, widened retained function equation shapes
    (`L13`), `DecSortedCase` dependent call-case refinement, retained matches
    split across interior constraints, leading required `forall` binders before
    `foreach` matches, refined retained constructor domains under Givens and
    type families, and constructor-before-variable GADT matrix dispatch.
  - **Compile-time performance &amp; CoreOpt hardening (Landing 4b):** reduced
    `SourceClosure`/`Rename`/`HsToCore.Match` compile time by `8.7%` to `32.3%`
    across all 5 dependent compiler benchmarks; limited `publicTableTypes` to
    local callee tables; added rule-checked `GHC.Internal.Base.build` list
    literal expansion at `-O1`/`-O2` (`GadtListLitO1Cert`); occurrence-analysed
    retained `DataCon` wrappers (`NestedConRetainedArg`); preserved join-jump
    validity under local retained `foreach` helpers (`LocalForEachJoinRec`);
    flattened `HEq#` coercion projections before `.hi` serialization; preserved
    `NativeCaseAlias` source tables across `pruneUnusedIndexedLookups`; and
    fixed `-O1` `simplLazyBind` type-abstraction of retained index floats
    (`PLFH.Part1.Connectives` `prodZeroRIso`) plus retained binder multiplicity
    scanning in `appliedTyVars` (`4b0c6fc271`).
  - **Extension-interaction fixes (`L18` / `L23`, `45be2245ad`):** kept
    unannotated dependent `foreach` binders lazy under `-XStrictData`, supported
    `-XNoFieldSelectors`, `-XDuplicateRecordFields`, `-XStrictData`, and inline
    `deriving anyclass` on Haskell98 dependent records (with dedicated
    diagnostics for unsupported clauses), added Template Haskell
    reify/quote/splice for Haskell98 dependent records, allowed higher-rank
    ground retained calls under `-XImpredicativeTypes`, and certified redundant
    bang patterns on strict constructor patterns.
  - **Perf Phase B — early Core proof erasure &amp; `ClassOp` rules (`4f3d513df6`):**
    erased proven-total zero-payload proofs early in the Core pipeline under
    `-ferase-total-proofs`, exposed `ClassOp` auto-rules for computational
    slots of dependent DFuns in `Tidy`/`Specialise`, eliminated redundant
    desugaring/SYB walks/cast checks in totality analysis, checked `RULES` per
    binding instead of whole module at `-O0`/`-fno-code`, and avoided shadowing
    runtime index binders in `seq` desugaring.
  - **Post-`L18` performance, diagnostics &amp; `L23` (`4c170be901`):** reduced
    redundant Core Lint, native scans, `OpenTypeEval` I/O, and PMC solver work;
    memoised parameterised algebraic `TyCon`s in `kindHoldsTypesState`;
    alpha-renamed shadowed retained binders before body rewriting; stripped
    transparent ticks on retained heads and scrutinees; fixed `foreach`
    modifier pretty-printing, `DependentTypes` `impliedXFlags`, and closed-eval
    diagnostics; and added the `L23` GHC extension-interaction catalog.
  - **Template Haskell (`L18` implemented, `140f77c46f`):** added `reify`
    support for scoped dictionaries (`DepDictTy`), `ClassAppTy`, `TermAppTy`,
    and opaque `TermVarTy`; enabled quotations in retained constructor
    equations via lexical aliasing; and added backwards-compatible wrapper
    constructors (`ClassMethodHeaderD`, `ModifiedD`, `ModifiedC`, `ModifiedP`)
    for `-XClassMethodHeaders` and general `-XModifiers` across `ghc-internal`,
    `base`, `ghc-boot-th`, and `template-haskell`.
  - **Compiler options &amp; profiling (`L17` partially closed, `c5b11eab9d`):**
    added native dependent Core support for `-fwrite-if-simplified-core`,
    profiling (`-prof`, `-fprof-auto*`, `-fprof-callers`, `-fprof-late*`, and
    manual `{-# SCC #-}` ticks), `-g` source notes, and opaque call refinement
    under `-fhpc`, `-prof`, or source notes (`NativeSimplifiedCore`,
    `NativeDependentProf`, `NativeWayProfLint`, `NativeOpaqueCallHpc`).
  - **Positivity edge cases (`L22` `C2`/`C3`/`C4`/`C13` resolved, `4b0c6fc271`):**
    accepted sealed equational-law existentials (`TotalitySealedLawPos`),
    `eq_spec`-bounded structural subterms in recursive positivity
    (`TotalityIndexedRecPos`), and local empty-equation certified source tables
    (`TotalityEmptyFamilyPos`).
- **Libraries (`TharkunAB/dependent-libraries@068536b`, Phases 5–8 + `0.1.4.0`/`0.4.0.0`) &amp; WebAssembly / Site:**
  - Upgraded all eight packages (`dependent-base` `0.1.4.0`, `dependent-linear`
    `0.1.1.1`, `dependent-math` `0.4.0.0`, `dependent-containers` `0.5.0.1`,
    `dependent-array` `0.2.0.1`, `dependent-transformers` `0.3.0.1`,
    `dependent-mtl` `0.3.0.1`, `dependent-stm` `0.2.1.2`):
    added reflected `Nat` equality, `Found`, and `NatTable` in `dependent-base`,
    added `Data.Syntax.DeBruijn.Dependent`, `Data.Codec.PrefixBit.Dependent`,
    `StarR`/Newman's lemma, `NatInf`, unified `Lookup`, `Neq`/thinning bridges,
    and preordered semirings in `dependent-math`, backed `Map`/`Set` with
    height-balanced `AVLMap` and `Trie` with balanced AVL `ChildMap` edges,
    specialized `Sequence` `consSeq`/`snocSeq`, split proof-free computational
    `*Core` superclasses and zero-cost `newtype` wrappers across
    `dependent-transformers` and `dependent-mtl` (reducing `-O2`
    transformer-stack allocation by `125x`–`568x`), extended
    `Data.Relation.WellFounded.Dependent` with `TOTAL` non-dependent,
    lexicographic, and sum-measure recursion combinators, added `Int`/`Word`
    `IsTotalOrder` witnesses, eliminated quadratic allocation in `reverseVec`/
    `lReverseVec`, `tabulateVec`/`lTabulateVec`/`tabulateAll`, `Queue`,
    `Sequence`, and `DTBQueue`, simplified `decAll2`, `weakenLeftist`,
    `mBindCong`/`mAssoc`, `meCatchCongR`/`meCatchAssoc`, `isoCongVec`, and
    Category `Reveal` witnesses, removed `cmpOrdW` via `DecSortedCase`, dropped
    the last `-fno-*` workarounds across all packages/tests, and inlined the
    `foreach` payload in `CertifiedArray` (removing `ArrayIndexSpec`).
  - Added the interactive [Sized Types &amp; Coinduction](/sized-types/) page,
    upgraded [System DE &amp; Logical Types](/system-de/) with live WebAssembly
    demos and a prominent experimental correctness disclaimer, added three new
    [Playground](/playground/) presets (`sized-mergesort`, `sized-streams`,
    `logical-types`), added live `E5`/`X8` widgets on
    [Ambiguities](/ambiguities/), and added a coinductive bisimulation pointer
    on [Bisimulation](/bisimulation/).
  - Performed a full `hiVersion 88` WebAssembly rebuild (`build-wasm-ghci.sh --full`,
    `lib:liquid-fixpoint`, `linear-base`, all 8 `dependent-libraries`, all 5
    plugins, and `plfh-book`), synced [Dependent Core](/core/),
    [Implementation Notes &amp; Errata](/ambiguities/) (`L8`, `L13`/`L16`/`L17`/`L18`/`L19`/`L22`/`L23`, `X3`, `X4`),
    [Roadmap Status](/roadmap/), [Dependent Libraries](/dependent-libraries/),
    and [System DE &amp; Logical Types [WIP]](/system-de/) (renamed
    `-XLogicalEquality` to `-XLogicalTypes` and added the target
    zero-bounds-check mutable array showcase from `system-de@24bebac794`).

## `c7d5574bd0` (2026-12-06, `hiVersion 86`): Landings 2–3 (`L20` pattern synonyms, per-method dictionary totality footprints, retained-constructor `case` refinement `C10`, nine totality fixes) and `dependent-libraries` Phases 3–4 (`606589f`)

- **Compiler (`240bbe92a7..c7d5574bd0`, Landings 2 &amp; 3, `hiVersion 86`):**
  - **Pattern synonym late contexts &amp; existentials (`L20` implemented, `hiVersion 86`):**
    added `PatSynLateStep` supporting interleaved value arguments, late
    universals, late existentials, and late provided contexts in signature
    order across `.hi` interfaces (`PatSynLateSteps`, `PatSynLateStepsO2`).
  - **Per-method dictionary totality footprints &amp; nine totality/positivity fixes (`L22`):**
    tracked per-method dictionary footprints across functions, parameterized
    instances, and superclass chains under `hiVersion 86` (`fromIntegral @Int @Integer`,
    `subtract @Int`, and `fmap` via `Monad IO` are now `total` even when
    unrelated dictionary methods are partial); also fixed promoted constructors
    in positive index positions (`C2`), empty closed/uninterpreted families
    (`C4`/`C13`), derived `Eq` totality (`C5`), equality-evidence
    wrappers/fields in size-change analysis (`C6`/`C7`), concrete parameter
    totality coverage (`C8`), total wired-in Ids and array-size primops (`C12`),
    and `-O1`/`TERMINATING`/`Unsatisfiable` verdict reporting (`C14`).
  - **Dependent `case` refinement &amp; retained arguments (`C10` / `L13` / `L16`):**
    matching on datatypes with retained constructors — plain retained
    constructors, post-field nominal equalities `(s ~ sortOf o) =>`, and
    homogeneous retained-result `EqSpec` constructors — now supplies the branch
    Given `t ~ 'C ...` and works directly as retained call arguments; added
    partial retained result indexing, erased GADT indices, open-family
    scrutinee normalization, `#guard:` selectors for non-recursive predicate
    guards, `FinalCoreSourceTable` preservation across CSE aliases, rule-free
    indexed projections under `-fenable-rewrite-rules`, and local coercion
    `EvBinds` inlining in `solve_nom_eq`.
  - **Plugins, TH, and existentials (`L17`–`L19`):** permitted `latePlugin` on
    native dependent Core, preserved `ForEachT` in `reify 'MkT` plus
    `foreach`/dependent `case`/type-`let` product patterns in TH quotations,
    and added existential-result pattern synonyms, `let type _ = n`, and
    monotype late binders (`AtM n (Just i)`).
- **Libraries (`TharkunAB/dependent-libraries@606589f`, Phases 3–4) &amp; WebAssembly:**
  - Upgraded all affected packages (`dependent-base` `0.1.2.0`,
    `dependent-array` `0.1.2.0`, `dependent-containers` `0.4.0.0`,
    `dependent-math` `0.3.0.0`, `dependent-transformers` `0.2.2.0`,
    `dependent-mtl` `0.2.1.0`, `dependent-stm` `0.2.1.0`): dropped `-fno-cse`
    and `-fno-enable-rewrite-rules` from `dependent-base` (leaving zero
    `OPTIONS_GHC` workarounds in `dependent-base/src/`), indexed `Sequence`,
    `Queue`, `Deque`, `HNode`, `RNode`, and `BNode` constructors directly by
    retained fields, removed the last singleton datatype (`SingNat`) from
    `NatLECat`, replaced closed families `UnSh`/`UnKleisli` with term functions
    `unSh`/`unKleisli`, dropped `PairView` and `sndSpec` (using open-family
    dependent `case`), and constructed `LawfulMonoid [a]` directly.
  - Across `dependent-libraries` at `-O1`, verified total bindings rose from
    `1,442` to `1,484`, with **0 non-positive datatypes in 6 of 8 packages**
    (`BST`, `AVL`, `RedBlack`, `Map`, `Set`, and `Sequence` 100% total).
  - Performed a full `hiVersion 86` WebAssembly rebuild (`build-wasm-ghci.sh --full`,
    `lib:liquid-fixpoint`, `linear-base`, all 8 `dependent-libraries`, all 5
    plugins, and `plfh-book`), and synced [Dependent Core](/core/),
    [Implementation Notes &amp; Errata](/ambiguities/) (`C10`, `L20`), [Roadmap Status](/roadmap/),
    and [Dependent Libraries](/dependent-libraries/).

## `240bbe92a7` (2026-12-06, `hiVersion 85`): retained-field source tables, matchability forgetfulness (`M2`), `LIMITATIONS.md` audit, and `dependent-libraries` 0.1.1 / 0.2.0 natural-style cleanup

- **Compiler (`d70a2b528a..240bbe92a7`, `hiVersion 85`):**
  - **Retained-constructor source tables (`C6`–`C9`):** promoted constructors
    with several retained fields; built large eliminations, `CharCase`
    classifiers, and indexed source tables over retained constructor
    telescopes, fixed-index GADT constructors, and visible `foreach` owners;
    supported telescope equality proofs and desugared-Core fallback rows for
    late indexed tables at `-O1`/`-O2`; enforced hereditary strict positivity
    in `retainedSourceDataType`.
  - **Matchability forgetfulness (`M2`):** accepted matchable functions at
    unmatchable arrow positions in promoted term-function parameters and
    visible promoted constructor arguments via module-local eta families that
    act as type lambda roots across modules.
  - **CoreOpt, Rewriter, and Interface fixes:** avoided unconditionally
    inlining live table-owning `Id`s in `RetainedCore`, checked reused binder
    `Unique`s in annotations and dependent `RULE` types, normalized named
    opaque values in runtime indices and substituted scrutinees, zonked
    rewritten types in `checkZappedRedn`, ignored multiplicities in the native
    unfolding type check (`lintEqType`), and kept local-family-instance
    candidates out of early batch `B0`.
  - **Specification &amp; Limitations sync:** synced [Dependent Core](/core/),
    [Roadmap Status](/roadmap/), and [Implementation Notes &amp; Errata](/ambiguities/)
    with `CORE.md`, `IMPLEMENTATION-NOTES.md` (`C6`–`C9`, `M2`), and the new
    `LIMITATIONS.md` (`L1`–`L22`) catalog; updated [System DE [WIP]](/system-de/)
    with the four logical soundness obligations and future `-XLogical` /
    `-XLogicalData` defaults from `system-de@6129655bc7`.
- **Libraries (`TharkunAB/dependent-libraries@8c28c58`) &amp; WebAssembly:**
  - Updated all eight preloaded `dependent-libraries` packages in the unified
    WebAssembly bundle (`dependent-base`/`dependent-linear`/`dependent-array`
    `0.1.1.0`, `dependent-math`/`dependent-containers`/`dependent-transformers`/
    `dependent-mtl`/`dependent-stm` `0.2.0.0`): merged 13 `.Internal` modules
    into their public modules, retained sizes directly in `Sequence` and rank
    in `HNode` without `SNat` witnesses, indexed `DTBQueue` directly by its
    retained capacity, and dropped redundant `-fwrite-source-equations` and
    `AllowAmbiguousTypes` pragmas (`-1,500` net LOC).
  - Re-synced `/source/dependent-base/` and [Dependent Libraries](/dependent-libraries/),
    and rebuilt both the `wasm32-wasi` cross-compiler and browser `rootfs.tar.gz`
    on `240bbe92a7`.

## `d70a2b528a` (Wave 22): Core/STG code-generation, simplification, and `CoreTidy` improvements

- **Compiler (`e396308254..d70a2b528a`, Wave 22, `hiVersion 85`):**
  - **`CoreTidy` &amp; `CorePrep`:** preserved top-level lambda arity and pruned
    dead native bindings before code generation.
  - **`HsToCore` &amp; `SimpleOpt`:** shared retained constructor rows during
    pattern-match desugaring, pruned unreachable GADT defaults, and cleaned up
    redundant casts.
  - **`CoreOpt` (`Simplify`, `OccurAnal`, `SetLevels`, `FloatOut`, `SpecConstr`):**
    improved retained-binder simplification, existential floating, and
    `SpecConstr` safety.
  - **`CoreToStg`:** folded trivial lifted aliases, lowered index-alias
    `DataCon` cases directly, and beta-reduced local lambdas.
- **WebAssembly:**
  - Rebuilt and deployed the unified WebAssembly bundle (`rootfs.tar.gz`) on
    `d70a2b528a` (`hiVersion 85`).

## `e396308254` (Waves 20–21, `hiVersion 85`): higher-order callback subterm summaries, major totality perf cache, dedicated `/plugins/` showcase (`dependent-productivity` + `dependent-refined` 0.2.1.0), and `[WIP]` System DE page

- **Compiler (`85da58eb0a..e396308254`, Waves 20–21, `hiVersion 85`):**
  - **Higher-order totality & callback subterm summaries (Wave 20, `hiVersion 85`):**
    added `GHC.Tc.Gen.CallbackSubterms` and recorded optional
    `CallbackSubtermSummary` metadata in `.hi` interfaces, tracking proper
    callback arguments across module boundaries and wrapper functions without
    requiring provider sources; handled non-recursive `AbsBinds` wrappers and
    irrefutable `do`-binds in totality; refined strict positivity for
    higher-order containers; added targeted min/max size-change rankings and
    thread-preserver fallback on closure overflow; and checked exposed
    unfoldings for untrusted rewrite rules during totality checking.
  - **Totality compile-time performance & `CorePrep` metadata (Wave 21, `e396308254`):**
    cached family reachability, kind walks, and positivity SCC checks in
    `GHC.Tc.Gen.Totality` for a large compile-time speedup on totality-checked
    modules, and preserved source and uninterpreted table metadata across
    trivial bindings in `CorePrep`.
  - **Core Lint & type-checker hardening:** checked dictionary occurrences and
    `forall` coercion arguments in Core Lint; skolemised free rigid variables
    in `checkPatternMatchability`; preserved source equations for inlined
    constructor-field calls; refreshed retained Gentle loop breakers before
    tidying; and suggested imports for stuck local closed calls.
- **Plugins, Libraries & Site:**
  - Added the dedicated **[Dependent Haskell Plugins](/plugins/)** showcase
    page with live WebAssembly demos for all five bundled plugins
    (`ProofSearch`, `ObsEq`, `EqSat`, `Refined` 0.2.1.0 with ADT ranking
    measures, and the newly bundled **`Dependent.Plugin.Productivity`** Core
    plugin for guarded lazy stream checks), plus a new Playground preset for
    `Dependent.Plugin.Productivity`.
  - Added the **`[WIP]` [System DE &amp; Logical Equality](/system-de/)** page
    introducing Liu &amp; Weirich's ICFP 2023 System DE paper, the
    experimental `system-de` branch, and the `-XLogicalEquality` proposal draft
    under consideration for adoption.
  - Rebuilt and deployed the unified WebAssembly bundle (`rootfs.tar.gz`) on
    `e396308254` (`hiVersion 85`) with `dependent-libraries@5a89e1c` (adding
    `Data.Stream.Dependent` lazy streams and finite bisimulation laws),
    `dependent-plugins@178c679`, and `-fwrite-totality` enabled across all
    eight `dependent-libraries` packages and all 31 `PLFH.*` book modules.

## `85da58eb0a` (Wave 19): compile-time performance fixes, scoped-dictionary partial applications & negative type numerals, and Haddock promoted-term links

- **Compiler (`72a72fbbf7..85da58eb0a`, Wave 19, `hiVersion 84`):**
  - **Compile-time performance (`DepMutualAstProof` benchmark):** cached native
    index domain checks, lazy `nativeIndexedGadtSpecs_maybe` on `DataCon`, and
    verified source-table uses; avoided cubic spine type recomputation in
    `RetainedCore`, exponential closed-family walks in implicit-existential
    pre-scans, and unnecessary pattern-match checks during speculative
    desugaring; and short-circuited `polySourceArgTypeWith` and
    `booleanSelector`.
  - **Type-checker & evaluation fixes:** kept scoped `Num` evidence in negative
    type numerals; instantiated scoped dictionaries in partial applications
    while keeping fresh dictionaries out of inferred partial-application types;
    normalized ground family applications in closed-eval operands before
    decoding; accepted function and unzonked-kind ranges for polymorphic
    retained binders in substitution; and linked promoted term names in Haddock
    to their value-namespace exports.
- **Libraries & WebAssembly:**
  - Rebuilt and deployed the unified WebAssembly bundle (`rootfs.tar.gz`) on
    `85da58eb0a` (`hiVersion 84`) with `dependent-libraries@bf6f7f5` (re-exporting
    `maybeSucc` and `maybeFS` from `Data.List.Thinning.Dependent`).

## `72a72fbbf7` (Waves 17–18): 51/56 roadmap closed (only 5 partial, 0 open!), `totalityCheckPlugin` (`hiVersion 84`), promoted unboxed sums & data families, `dependent-refined` totality hook, and direct section permalinks

- **Compiler (`dd81c9d3e2..72a72fbbf7`, Waves 17–18, `hiVersion 84`):**
  - **Roadmap milestone (`51/56` closed, `5/56` partial, `0/56` open!):**
    closed **7 more cards** on [Roadmap Status](/roadmap/) (`Dependent products`,
    `Dependent retained quantifiers`, `Promote literals`, `Promote unboxed types`,
    `Promote classes`, `Data family promotion`, and `Universal promotion`),
    leaving only 2 leaf cards (`Dependent Core language` and `Syntactic
    unification`, both tracking upstream GHC / separate mechanization work in
    [L9](/ambiguities/#l9)) plus their 3 aggregates partial.
  - **Wave 17 (`17a91696fa`, `hiVersion 84`) — `totalityCheckPlugin` &
    `TotalityProvenance` ([P2](/ambiguities/#p2), [X3](/ambiguities/#x3)):**
    added fallback `Plugin.totalityCheckPlugin` dispatch for `UnknownTotality`
    SCCs, four-way `TotalityVerdict` with `CoreTotalityProv` / transitive
    `PluginTotalityProv`, plugin-preserving coercions in `typeEvalPlugin`,
    open registered type numerals, dependent annotated type-lambda binders,
    and unmatchable arrows in TH reified kinds.
  - **Wave 18 (`72a72fbbf7`) — promotion, unpacking, literals, and classes:**
    promoted unlifted and retained data-family constructors across interfaces
    ([C5](/ambiguities/#c5)); unpacked indexed product payloads, equality
    evidence, and independent strict retained witnesses in positional
    constructors ([C1](/ambiguities/#c1), [C4](/ambiguities/#c4)); inferred
    unlifted kinds in closed families, added promoted unboxed sum arms
    (`(# x | #)`, [E4](/ambiguities/#e4)), and read back primitive `Int#`,
    `Word#`, `Char#`, `Float#`, `Double#` and boxed floating-point results
    ([L8](/ambiguities/#l8)); generalized polymorphic/negative numerals and
    standalone ground `IsString` (`Text`) literals ([L6](/ambiguities/#l6));
    and added curried/polymorphic scoped class calls, GADT-refined scoped
    arguments, and superclass dictionary observation ([L5](/ambiguities/#l5)).
- **Plugins, Site & WebAssembly:**
  - Added **[Tour Card 2.4 (`PromotedSugar`)](/tour/#card-promoted-sugar)** (type-level
    list comprehensions, ranges, `if`, `\case`, operator sections, and
    signed/float literals with zero `TypeFamilies`),
    **[Card 2.5 (`PromotedClasses`)](/tour/#card-promoted-classes)** (stock
    `deriving (Eq, Ord)` `compare`/`min`/`max` in types, polymorphic/constrained
    instances, boxed `Int` results, GADT-refined scoped class arguments,
    polymorphic `Functor` `fmap`, and `-XClassMethodHeaders`), and
    **[Card 2.6 (`UnboxedAndFamilies`)](/tour/#card-unboxed-families)** (unlifted kind
    inference, promoted unboxed sum arms `(# | 7# | #)`, open primitive
    readback across `Int#`/`Word#`/`Char#`/`Float#`/`Double#`, and promoted
    retained `data family` constructors), and added a live Z3-verified
    `{-# TOTAL countdown #-}` proof (`totalityCheckPlugin`) to
    **[Plugins: Refined](/plugins/#refined)** and the Playground preset.
  - Preloaded all eight [`dependent-libraries`](/dependent-libraries/) packages
    (`dependent-base`, `dependent-linear`, `dependent-math`,
    `dependent-containers`, `dependent-array`, `dependent-transformers`,
    `dependent-mtl`, and `dependent-stm`) directly into the browser WebAssembly
    Playground and exposed them by default in `ghci>`.
  - Updated bundled **`dependent-refined`** (`dependent-plugins@13ea160`) to
    wire its Z3 arithmetic termination checker directly onto GHC's new
    `totalityCheckPlugin` hook (`hiVersion 84`), alongside
    `dependent-libraries@37cef2b`.
  - Added clickable copy-URL `#` permalinks to every `h2`–`h4` heading across
    the site, short numeric aliases (`/overview/#5.5`, `/overview/#1.4`,
    `/core/#3.4`), deep-link tab activation on Overview, and Playground preset
    hash syncing (`/playground/#refined`), plus binary-cached GitHub Pages CI.
  - Synced [Roadmap Status](/roadmap/) (`51/56`), [Dependent Core](/core/),
    and [Notes & Errata](/ambiguities/) (adding [C5](/ambiguities/#c5),
    [E4](/ambiguities/#e4), [P2](/ambiguities/#p2), [L8](/ambiguities/#l8),
    and [L9](/ambiguities/#l9)).
  - Rebuilt and deployed the unified WebAssembly bundle (`rootfs.tar.gz`) on
    `72a72fbbf7` (`hiVersion 84`).

## `dd81c9d3e2` (Waves 13–16 + upstream merge): 44/56 roadmap closed (0/56 open!), `typeEvalPlugin`, Miller contraction, late-binder results, fork extensions (`X1`–`X6`), and zero-`TypeFamilies` `MonadIsMonoid`

- **Compiler (`0f45ea860f..dd81c9d3e2`, upstream `56abdcf4b1` merge + Waves 13–16, `hiVersion 83`):**
  - **Roadmap milestone (`44/56` closed, `12/56` partial, `0/56` open!):**
    closed [`Promote syntactic sugar`](/roadmap/#open-cards) (direct
    type-level `if`, left/right operator sections, `\case`/`\cases`, ranges
    with an end expression, and guarded list comprehensions such as
    `[b | b <- [False .. True], b]`), leaving zero unimplemented cards on
    Serokell's 56-card roadmap.
  - **Wave 16 fixes (`3f4bda2ef3..dd81c9d3e2`):** kept coercion zapping and
    ground stuck-free family caching active alongside `typeEvalPlugin`
    (`4b8f6ecb4d`, [P1](/ambiguities/#p1)); transported dependent domains of
    deferred retained arguments in `CorePrep` (`b5de29d1a5`); checked
    anonymous type lambdas against dependent kinds (`f1b1cd027f`); preserved
    `%U` arrows, `foreach` modifiers, and promoted primitive/fractional `HsLit`
    values in Haddock (`474b571d2c`, `bc6b0453db`); and documented all fork
    extensions beyond Proposal #378 (`00d1448101`, `426b09909f`).
  - **Whole GHC testsuite:** **11,517/11,517** PASS on `3f4bda2ef3` (0
    unexpected failures, 0 stat increases; `dep-normal` **1,577/1,577**,
    `dep-ghci` **226/226**; PLFH verified **43/43** on `dd81c9d3e2`).
  - **Type-evaluation plugins (`typeEvalPlugin`, [P1](/ambiguities/#p1), [X2](/ambiguities/#x2)):**
    added the `typeEvalPlugin` hook to `Plugin` and the `TcM` plugin lifecycle
    (`ba620f2897`..`114a2613cd`), letting plugins offer reductions for stuck
    saturated type-family applications with validated nominal evidence,
    finite plugin fuel, per-module state, and ordered recompilation tracking.
  - **Late-binder results & Hasochism telescopes ([C1](/ambiguities/#c1), [Dependent Core §3.4](/core/#contexts)):**
    allowed late erased and required type binders after retained fields to
    index constructor results when the resulting equality preserves the index
    kind (`8463087bfc`, `3f19b56972`, `9966e70d15`), supporting Hasochism-style
    generic ordered merges across module boundaries at `-O0` and `-O2`.
  - **Higher-order Miller pattern & forwarding-lambda contraction ([E3](/ambiguities/#e3)):**
    added Miller-pattern solving for unmatchable function metavariables and
    contraction of forwarding lambdas (`\a b -> f a b` and telescope forwarding,
    `f7b357cb37`, `85671fb981`).
  - **Joint dependency scheduling & `-O0` Gentle simplifier:** scheduled mixed
    type and value declaration groups (`a8688b2816`, `5fb97bcb94`), expanded
    safe closed global constants in post-Simplifier checks (`9e4c759716`), and
    ran the `-O0` retained Gentle simplifier when interface pragmas are kept
    (`5311429aba`).
  - **Pattern synonyms, Template Haskell `ForEachT`, and `UNPACK`:** added
    result-determined interleaved visible `forall` suffix binders in pattern
    synonyms (`8cbced9705`, `hiVersion 83` in `19689abc08`), preserved
    multiplicity and specificity on TH `ForEachT` (`338c7e66c7`), and extended
    `UNPACK` in retained constructors to index-independent product payloads and
    indexed newtypes (`061c8d564a`, `7f903690c3`, [C4](/ambiguities/#c4)).
  - **Data-family promotion, literals, classes, and SCT performance:**
    promoted fixed-representation fields (`Int#`, `Word#`) and retained fields
    in simple data-family instances (`37b9def566`, `675d5d8bb1`); added open
    `Char`, `Int#`, and `Word#` readback, closed overloaded strings, and
    negative integer literals at known `Num` kinds (`dd51f7e5b4`..`7c10f9b5fc`);
    promoted ground and scoped unary class methods with required/reordered
    specified class parameters (`99f1906e44`..`c749cf83c1`, [L5](/ambiguities/#l5));
    added candidate syntactic sugar support in types (`c2b087dbf1`..`13e80f9426`);
    and pruned acyclic `SctEq` edges in the Stage-0 structural SCT fast path
    (`8ff3ad7ad2`).
  - **Upstream GHC `56abdcf4b1` merge (`dd5962eb9c`):** merged upstream `ghc/ghc`
    `master` (including `mkModuleByteCodeLinkable`), synced with
    `dependent-libraries@b7c126c` and `dependent-plugins@00f31e8`.
- **Site & WebAssembly:**
  - Folded **`dependent-refined`** (`Dependent.Refined`,
    `Dependent.Plugin.Refined`), `liquid-fixpoint`, and **Z3 5.3.0** directly
    into the base WebAssembly GHCi bundle (dropping the 22 MB lazy
    `liquidhaskell-boot` overlay on [Plugins: Refined](/plugins/#refined) and in
    [Playground](/playground/)): native `a :| p` refinement types, path-sensitive
    `decide`, `typeEvalPlugin` predicate algebra, honest 64-bit `BitVec` overflow
    counterexamples, and Core Horn `refineChc` loop-invariant inference now run
    out of the box with zero extra download.
  - Rewrote **[Feature Tour (`MonadIsMonoid`)](/tour/#card-monad-endofunctors)**
    and the matching Playground preset in pure Dependent Haskell with **zero
    `TypeFamilies`** and **zero `DataKinds`**, using `data MonoidObj`,
    relational big-step `EvalObj`/`EvalMap`/`EvalEndo`/`EvalH` with promoted
    `plus` and `joinMaybe`, and first-class equivalence proofs `monadToMonoid`
    and `monoidToMonad`.
  - Synced [Dependent Core](/core/), [Roadmap Status](/roadmap/), and
    [Notes & Errata](/ambiguities/) (adding [P1](/ambiguities/#p1), the
    dedicated [Fork extensions beyond Proposal #378 (`X1`–`X6`)](/ambiguities/#extensions)
    inventory, and updated [B6](/ambiguities/#b6), [C1](/ambiguities/#c1),
    [C4](/ambiguities/#c4), [E3](/ambiguities/#e3), and [L5](/ambiguities/#l5)).
  - Rebuilt and deployed the WebAssembly bundle (`rootfs.tar.gz`) on
    `dd81c9d3e2` (`hiVersion 83`).

## `0f45ea860f` (Wave 12): Upstream `TypeMapG` soundness fix, polymorphic `ExprHoleFit`, `-ferase-total-proofs`, `Type.Reflection.Fun` (`B7`/`R1`), 43/56 roadmap reconciled, and first-principles `MonadIsMonoid`

- **Compiler (`e45530b2f9..0f45ea860f`, Wave 12, `hiVersion 82`):**
  - **Whole GHC testsuite:** **11,345** expected passes / 0 unexpected
    functional failures / 0 stat increases / **77 stat decreases**
    (`ManyAlternatives` **-63.7%** -> `666.8 MB`, `T13820` **-99.7%**,
    `T27383` **-17.8%**, `RecordUpdPerf` **-14.5%**, `NoDepBaseline`
    **-10.6%**; `dep-ghci` 210/210, `test-expr-hole-plugin + T4437` 2/2).
    PLFH verified at both `-O0` (**43/43 PASS**) and `-O2 -dcore-lint
    -dstg-lint` (**31/31** modules + **192/192** runtime assertions).
  - **Upstream GHC soundness bug discovered & fixed (`2bb8d70ba9`):** fixed a
    5-year-old upstream GHC constraint-loss bug in `GHC.Core.Map.Type`
    (`GenMap TypeMapX`, origin Nov 2021 `3639ad8ffb` `#20641`), where
    `SingletonMap` compared keys with `eqDeBruijnType` (checking outer `CastTy`
    kinds and `ForAllTy` visibility) while `TypeMapX` (`lkT`/`xtT`) stripped
    casts, silently overwriting and dropping unsolved Wanted coercion holes.
  - **Checked `ExprHoleFit` for polymorphic & linear holes (`1aa556eb1c1`):**
    handled `TcTvBndr` in `tcCheckExprHoleFit` and checked linear usage via
    `tcSubMult`. `Dependent.Plugin.EqSat` (`e1f9ea2`) now emits real,
    type-checked `ExprHoleFit`s even on polymorphic `forall a.` holes like
    `reassocVec` with zero `RawHoleFit` fallback.
  - **`-ferase-total-proofs` / `-fno-erase-total-proofs` (`c76537e759`, `49ea8e90fe`):**
    explicit opt-out flag for STG total-proof erasure (ON by default at
    `-O1`/`-O2`, citing Danielsson et al., POPL 2006), with warning flags
    strictly inert on code generation (`a4bc829f3f`).
  - **`Type.Reflection.Fun` restored to `U`-only (`7c2d11db93`, [B7](/ambiguities/#b7), [R1](/ambiguities/#r1)):**
    `Fun` keeps its stock `base` signature matching unrestricted unmatchable
    (`U`) arrows (`fun ~~ (arg -> res)`), while `Fun'` matches arrows of any
    matchability and exposes `TypeRep ma`.
  - **Soundness, interface, and tooling hardening:** closed strict-positivity
    and totality-checker soundness holes (`2853a46091`), hardened rewrite-rule
    trust and certified dictionary rewrites (`18abdd3436`), enforced lexical
    Givens and body withholding (`4fba253d33`, `a7091058ba`), pruned proof and
    `Typeable` bodies from `ghc.type-eval-bodies.v1` (`c8fe184735`), preserved
    `foreach` multiplicity and class method headers in Haddock (`f5b4bba93b`),
    and reconciled `ROADMAP.md` (56 cards: **43 closed**, **12 partial**, only
    **1 open**: `Promote syntactic sugar`).
- **Site & WebAssembly:**
  - Rewrote **[Feature Tour (`MonadIsMonoid`)](/tour/#card-monad-endofunctors)**
    and the matching Playground preset from first principles: defines a general
    `class MonoidObject` over any monoidal category (with open, injective,
    strictly-positive `data family EqMor`), builds `[C, C]` (`EndoMor base`)
    over any base category, proves both directions generically (`instance
    CatMonad => MonoidObject` and `monoidToMonad*`), and instantiates the exact
    same `MonoidObject` class on both `(Nat, 0, +)` and `Maybe`.
  - Synced [Dependent Core](/core/), [Roadmap Status](/roadmap/) (56 cards,
    43 closed / 12 partial / 1 open), and [Notes & Errata](/ambiguities/)
    (added [B7](/ambiguities/#b7) and updated [R1](/ambiguities/#r1) with live
    `Fun` + `Fun'` reflection demo).
  - Rebuilt and deployed both Wasm bundles (`rootfs.tar.gz` with Wave 12
    `0f45ea860f` + `dependent-eqsat` `e1f9ea2` and `liquid-rootfs.tar.gz`).

## `e45530b2f9` (Wave 9b + 9c + 10 + 11): Homogeneous equality, Dependent Core spec (`/core/`), 43/55 roadmap cards closed, zero-overhead proof erasure, `EqSat`, and `dependent-math` in Wasm

- **Compiler (`a8b0343c50..e45530b2f9`, Wave 9b + 9c + 10 + 11, `hiVersion 82`):**
  - **Whole GHC testsuite:** **11,343** expected passes / 0 unexpected functional
    failures (`dep-normal` 1,452/1,452, `dep-ghci` 203/203, `expr-hole-plugin`
    2/2).
  - **Roadmap closures (`ROADMAP.md` -> 43/55 closed):** closed
    [`Function promotion`](/roadmap/#dec-b1b6),
    [`Promote literals`](/roadmap/#closed-cards) (large `Integer`, `Double`,
    `Float`, polymorphic numerals),
    [`Promote unboxed types`](/roadmap/#closed-cards) (unlifted kinds &
    promoted unboxed tuples), and
    [`Existential quantification`](/roadmap/#closed-cards) (lazy implicit
    opening of qualified pairs `C /\ t`).
  - **Homogeneous Core equality & formal specification (`CORE.md`):** made
    Core primitive equality (`~#`, `~R#`, `~P#`) homogeneous (`#17368`) and
    published the formal Dependent Core typing, coercion, kinding, and erasure
    rules aligned with `GHC.Core.Lint`.
  - **Promotion, telescopes, classes, and rules:** promoted retained
    constructors with post-field equality/type telescopes ([C3](/ambiguities/#c3),
    [L1](/ambiguities/#l1)); added prefix contexts, prefix existentials, and
    post-field class constraints ([C1](/ambiguities/#c1)); implemented opaque
    `U:f` calls and equations ([L2](/ambiguities/#l2), [L3](/ambiguities/#l3));
    added equational verification of user `RULES` ([L4](/ambiguities/#l4));
    added polymorphic, constrained, and multi-parameter class method reduction
    ([L5](/ambiguities/#l5)); added dependent matches on retained data-family
    values; added bare 0-ary top-level constant unfolding ([L6](/ambiguities/#l6));
    added visible class variables (`-XClassMethodHeaders`) and visible `forall`
    in pattern synonyms; added `TOTAL`/`PARTIAL` pragmas and renamed
    `-Wtotality` to `-Wnon-total` ([T2](/ambiguities/#t2)); removed the
    3-module Hadrian `-fwrite-source-equations` bridge ([B6](/ambiguities/#b6));
    and added the Layer 1 checked compound hole-fit API (`ExprHoleFit`,
    `tcCheckExprHoleFit`, `tcCheckPsExprHoleFit`).
  - **Performance & automatic proof erasure (`W11-7`):** `DepSpectralFib -O2`
    runtime allocation dropped **-95.6%** (`35.75 MiB -> 1.57 MiB`, **`1.00x`**
    vs plain Haskell); Unicode char-table `.hi` files shrank **-92.9%**
    (`61.8 KiB -> 4.4 KiB`); `dependent-math` compile times improved **-17.9%**
    (`-O0`) / **-12.8%** (`-O2`); and `DHCore.Dep.{Par,Complete} -O2` dropped
    **-46.3%** / **-44.2%**.
- **Site & WebAssembly:**
  - Added the new top-level **[Dependent Core](/core/)** specification page and
    header tab presenting all 10 sections and 61 formal inference rules from
    `docs/dependent-haskell/CORE.md`.
  - Added **Card 5.4 (`Dependent.Plugin.EqSat`)** (now on
    [Plugins](/plugins/#eqsat)) and an **EqSat Proof Search & Insertion**
    preset in the [Playground](/playground/), bundling `cfta:egraph` and
    `dependent-eqsat` in the base WebAssembly GHCi image for zero-`UnivCo` Core
    proofs (`eqSat` / `castEqSat`) and one-click `ProofTree` surface proof
    insertion over typed holes `_` (using `ExprHoleFit` on monomorphic holes
    with a `TcTvBndr` fallback until Wave 12).
  - Preloaded **`dependent-math`** into the base WebAssembly GHCi image, added
    **Card 4.4 ("A monad is just a monoid in the category of endofunctors")**
    (now on [Feature Tour](/tour/#card-monad-endofunctors)) plus a matching
    Playground preset, and synced `reference/dependent-base` and
    [Dependent Libraries](/dependent-libraries/) with
    `TharkunAB/dependent-libraries` `ac8fee8` (`-4,797` LOC `dependent-base`
    trim, Slice 16a/16b category theory & topoi, and `AUDIT.md` fixes).
  - Updated plugin links across [Overview](/overview/),
    [Playground](/playground/), and [Setup](/setup/) for the consolidated
    [`TharkunAB/dependent-plugins`](https://github.com/TharkunAB/dependent-plugins)
    monorepo, synced [Roadmap Status](/roadmap/), [Notes & Errata](/ambiguities/),
    and [Chapter Coverage](/status/), and rebuilt both the base and Liquid + Z3
    WebAssembly bundles for `hiVersion 82`.

## `a8b0343c50` (Wave 9-Perf): 2x faster dependent `-O0` compilation, `ghcup` Linux `x86_64` bindist, and live `dh-hackage.tharkun.se`

- **Compiler (`b894f8af5a..a8b0343c50`, 4 commits):**
  - Enabled retained beta-reduction, narrowed optimizer guards, and peeled
    `DepFunTy` in Core optimization
    ([`6070da5618`](https://github.com/TharkunAB/dependent-ghc/commit/6070da5618)).
  - Eliminated quadratic scans in `CoreTidy`, `CorePrep`, and pattern-match
    checking, gating `CoreLint`-only coercion work and avoiding duplicate forced
    variable checks in `HsToCore.Match`
    ([`d7f21f898d`](https://github.com/TharkunAB/dependent-ghc/commit/d7f21f898d),
    [`3d9c924757`](https://github.com/TharkunAB/dependent-ghc/commit/3d9c924757)).
  - Measured wins: ~2x faster `-O0` compilation on large dependent proof modules
    (`CoreTidy` 8.4x faster, `Desugar/PMC` 2.15x faster), `-8.3%` runtime
    allocation on `DepSpectralVec`, `-7.9%` compile allocation on
    `DepFibOpenProof`, and `+0.0%` overhead on ordinary non-dependent Haskell.
  - Updated testsuite resolution for `dependent-libraries/dependent-base` and
    fixed `ForeachLinearArgDesugarLint`
    ([`a8b0343c50`](https://github.com/TharkunAB/dependent-ghc/commit/a8b0343c50)).
- **Distribution & Site:**
  - Published the first `ghcup`-ready Linux `x86_64` Stage 2 `-O1` binary
    distribution
    ([`snapshot-2026-12-02-a8b0343c50`](https://github.com/TharkunAB/dependent-ghc/releases/tag/snapshot-2026-12-02-a8b0343c50),
    92 MB, includes `ghc` and `haddock` 2.30.0) and added `ghcup` install
    instructions to [Setup](/setup/#ghcup).
  - [`https://dh-hackage.tharkun.se/`](https://dh-hackage.tharkun.se/) is now
    live, serving both the TUF-signed `dependent.head.hackage` overlay and
    generated Haddock documentation for all 8 `dependent-libraries` packages
    plus the 3 companion plugins.
  - Updated the WebAssembly GHCi compiler bundle (`wasm-ghc/` prefix on
    `cdn.tharkun.se`) and verified all 43 native PLFH checks and all 3 headless
    Chromium Wasm suites.

## `b894f8af5a` (Flip 8c + Wave 9a): 5 more roadmap cards closed (39/55), nested dependent record dots, strict retained constructors, `Word`/small `Integer` closed eval, and PRs `#9`/`#10`

- **Compiler (`86a68b2fbc..b894f8af5a`, 15 commits):**
  - Whole GHC testsuite: **11,229/11,229** expected passes with 0 unexpected
    failures and 0 performance regressions (12,790 tests).
  - Closed **5 more Serokell roadmap cards** (moving to **39/55 closed**: 14
    Implemented + 25 Upstream completed, 13 Partial, 3 Not implemented):
    [`Dependent sums`](/roadmap/#dec-c4), [`Closed term evaluator`](/roadmap/#dec-l6),
    [`Open term evaluator`](/roadmap/#dec-l4), [`Deprecate CUSKs`](/roadmap/#dec-cusks),
    and [`Syntactic unification`](/roadmap/#dec-ast).
  - Fixed two P1 panics (`CheckZappedRedn` in `DepFunTy`/`ExistsTy` rewriting
    and `SubstTyInvalidNativeHead` on retained constructors), plus sub-pattern
    structural recursion (`ThickFin`)
    ([`e5ad994545`](https://github.com/TharkunAB/dependent-ghc/commit/e5ad994545),
    [`da47a5dfe0`](https://github.com/TharkunAB/dependent-ghc/commit/da47a5dfe0)).
  - Added `let`-bound dependent record dot projections (`let i = b.inner in ...`),
    nested dot projections (`b.inner.letters`), and multi-constructor dependent
    records ([C4](/ambiguities/#c4))
    ([`3dd12ea88e`](https://github.com/TharkunAB/dependent-ghc/commit/3dd12ea88e),
    [`ace6890cbc`](https://github.com/TharkunAB/dependent-ghc/commit/ace6890cbc)).
  - Added strict `!` / `-XStrictData` bangs on retained constructors (forcing at
    runtime), multi-index GADT branches, and in-scope retained indices in kind
    signatures ([C1](/ambiguities/#c1))
    ([`1b4eecd52f`](https://github.com/TharkunAB/dependent-ghc/commit/1b4eecd52f),
    [`caa68a7a7f`](https://github.com/TharkunAB/dependent-ghc/commit/caa68a7a7f)).
  - Widened closed evaluation to `Word`, small `Integer` (`'IS n#`),
    `fromIntegral`, numeral-first `List Int` equalities, and certified guard/`if`
    `Num` instances, plus imported 0-ary opaque constant index unification
    ([L6](/ambiguities/#l6))
    ([`44a33e4e44`](https://github.com/TharkunAB/dependent-ghc/commit/44a33e4e44),
    [`b4976d36a4`](https://github.com/TharkunAB/dependent-ghc/commit/b4976d36a4)).
  - Deprecated `-XCUSKs` in favour of `-XStandaloneKindSignatures`
    ([E2](/ambiguities/#e2))
    ([`ffc46b6a86`](https://github.com/TharkunAB/dependent-ghc/commit/ffc46b6a86)),
    and merged community PRs `#9` (`Haddock.Convert`) and `#10` (optional
    catch-all on runtime `Type` cases with `GHC-61748` under
    `-Wincomplete-patterns`)
    ([`3c05532053`](https://github.com/TharkunAB/dependent-ghc/commit/3c05532053),
    [`b894f8af5a`](https://github.com/TharkunAB/dependent-ghc/commit/b894f8af5a)).
- **Site:**
  - Updated [Dependent Libraries](/dependent-libraries/) (tab, routes, and
    GitHub links) for `TharkunAB/dependent-libraries`, documenting all eight
    packages (`dependent-base`, `dependent-linear`, `dependent-math`,
    `dependent-containers`, `dependent-array`, `dependent-transformers`,
    `dependent-mtl`, and `dependent-stm`), Haddocks and overlay at
    [`dh-hackage.tharkun.se`](https://dh-hackage.tharkun.se/), the
    [`dependent-hackage`](/dependent-libraries/#dependent-hackage) Cabal
    overlay, and the searchable `dependent-base` API reference (with
    `/dependent-base/` redirecting cleanly).
  - Updated [Roadmap Status](/roadmap/) to **39 / 55 Closed** (`14` Implemented
    + `25` Upstream completed, `13` Partial, `3` Open) with 12 recorded
    decisions.
  - Updated [Notes &amp; Errata](/ambiguities/) with live WebAssembly checks for
    `C4` (nested &amp; `let`-bound dependent record dots), `E2` (`-XCUSKs`
    deprecation warning), `E3` (syntactic unification boundaries), and `L6`
    (`Word` and small `Integer` closed evaluation).

## `86a68b2fbc` (flip 8b): Mutual indexed SCCs, kind-poly retained results, importer-side instance methods (`B6a`), and `-Wterminating-pragmas`

- **Compiler (`6f2f019a75..86a68b2fbc`, 9 commits):**
  - Whole GHC testsuite: 11,202/11,202 expected passes with 0 unexpected
    failures, 1,293/1,293 in the dependent suite (`normal` and
    `-dcore-lint -dstg-lint`), and 176/176 in `ghci`.
  - Certified mutually recursive indexed SCCs and term-only imported callees
    (including accumulator-style `rev` at both `-O0` and `-O2`)
    ([`64690d1920`](https://github.com/TharkunAB/dependent-ghc/commit/64690d1920),
    [`2607f2c218`](https://github.com/TharkunAB/dependent-ghc/commit/2607f2c218)).
  - Added kind-polymorphic retained results, imported top-level constant
    indices (including nullary `Int` constants in closed calls, [L6](/ambiguities/#l6)),
    and unapplied visible `forall ->` result peeling
    ([`f6670ee449`](https://github.com/TharkunAB/dependent-ghc/commit/f6670ee449)).
  - Added a third totality verdict (`total assuming TERMINATING (...)`) and
    `-Wterminating-pragmas` (`GHC-92843`) under `-Wtotality` ([T2](/ambiguities/#t2))
    ([`7ee0fbb35e`](https://github.com/TharkunAB/dependent-ghc/commit/7ee0fbb35e)).
  - Added polymorphic retained-argument inference (`iso = MkIso u d du ud`
    without signature) and importer-side instance method / `bimap` certification
    ([`a4208e4476`](https://github.com/TharkunAB/dependent-ghc/commit/a4208e4476),
    [`2607f2c218`](https://github.com/TharkunAB/dependent-ghc/commit/2607f2c218),
    [`c0e37f78b2`](https://github.com/TharkunAB/dependent-ghc/commit/c0e37f78b2),
    [`86a68b2fbc`](https://github.com/TharkunAB/dependent-ghc/commit/86a68b2fbc)).
- **Site and Playground:**
  - Updated all repository, commit, and issue links from `TharkunAB/ghc` to
    `TharkunAB/dependent-ghc`.
  - Fixed module-less Playground snippets (omitting `module Playground where`
    no longer emits `import __default__`).
  - Added the [Roadmap Status](/roadmap/) page and tab tracking all 55 cards of
    Serokell's Dependent Haskell roadmap, resolved specification ambiguities,
    and upstream GHC issues.
  - Updated [Notes &amp; Errata](/ambiguities/) for `T2` (`-Wterminating-pragmas`),
    `L6` (nullary `Int` constants in closed calls), and bidirectional links to
    `/roadmap/` and upstream GHC issues.

## `6f2f019a75` (flips 7.4 and 8a): Whole-testsuite regression sweep, `GHC.Matchability` cleanup, `Type.Reflection`, and 10 targeted compiler fixes

- **Compiler (`79e8d2325e..6f2f019a75`, 62 commits):**
  - Cleared the whole GHC testsuite (real Stage 2 `-O1`, 12,767 tests):
    11,190/11,190 expected passes with 0 unexpected failures, 1,284/1,284 in the
    dependent suite (`normal` and `-dcore-lint -dstg-lint`), and 176/176 in
    `ghci`.
  - Defined matchability synonyms `M` and `U` only in `GHC.Matchability`
    (removing them from `GHC.Exts` and `GHC.Internal.Types` to avoid name
    clashes)
    ([`a7d2899a6e`](https://github.com/TharkunAB/dependent-ghc/commit/a7d2899a6e)).
  - Updated `Type.Reflection.Fun` to match an unrestricted arrow of any
    matchability ([R1](/ambiguities/#r1)), documented primitive `TyCon` module
    identity in `GHC.Internal.Prim` ([R2](/ambiguities/#r2)), emitted `Typeable`
    representations for promoted retained GADT constructors
    ([`43ae6aa3da`](https://github.com/TharkunAB/dependent-ghc/commit/43ae6aa3da)), and
    documented nominal matchability under `Coercible` ([M1](/ambiguities/#m1))
    ([`866f2a6b23`](https://github.com/TharkunAB/dependent-ghc/commit/866f2a6b23),
    [`4f531ee824`](https://github.com/TharkunAB/dependent-ghc/commit/4f531ee824),
    [`69f23f130f`](https://github.com/TharkunAB/dependent-ghc/commit/69f23f130f)).
  - Landed 10 targeted fixes in flip 8a: preserved retained-argument
    applications in the Simplifier (`42ab051e3c`) and quantifier/runtime-index
    scope in FloatOut (`0b519bcfd9`), instantiated constructor kinds in totality
    positivity checks and sanitized unexported `.hi` culprits (`3c28c3d0e6`),
    decoded retained constructor operands in closed evaluation (`5694aaa51b`),
    resolved same-module certified helpers in `SourceClosure` (`3587937971`),
    inlined non-recursive fail join points in `SourceTable` (`ffd3996308`), and
    included local source-table wrapper chains in early renamer batches
    (`6f2f019a75`).
  - Fixed Template Haskell quotation/reification for modifiers and constructor
    foralls, restored stock hole-fit and dump output without `-XDependentTypes`,
    and generalized kind arrow matchability defaulting across ordinary modules.
- **Book and site:**
  - Updated [Equality](/equality/) and [Denotational](/denotational/) to import
    `U` and `M` from `GHC.Matchability` instead of `GHC.Exts`.
  - Synced [Notes &amp; Errata](/ambiguities/) with new sections R (`R1`–`R2`)
    and M (`M1`) (24 live WebAssembly demos).

## `79e8d2325e` (flip 7.3) fixes a Playground hole-fit panic

With abstract refinement hole fits enabled, dependent composition could cause
GHCi to panic with `substTy: invalid native function head` while checking a
hole whose type calls retained functions, such as `from (to x) :~: x`. GHC now
skips the candidate that caused the panic and checks the other fits. The
Playground reports the typed hole. Abstract refinement still gives no fit for
dependent composition.

## `f5bca44629`: Importer-side source tables (`B6`), `Int` and `String` closed evaluation (`L6`), boot rewrite rules (`L4`), and telescope type binders (`C1`)

- **Compiler (`802864c67f..f5bca44629`):**
  - **Importer-side source tables for non-`DependentTypes` modules ([B6](/ambiguities/#b6)):**
    modules without `-XDependentTypes` now emit stock interfaces (no source
    tables unless `-fwrite-source-equations` is given). `-XDependentTypes`
    importers certify imported library functions on demand from unfoldings or
    boot-library simplified Core (`-fwrite-if-simplified-core`), including cleanly
    inside GHCi and `--make` interface lookups without touching the interactive
    context
    ([`0524320841`](https://github.com/TharkunAB/dependent-ghc/commit/0524320841),
    [`e6f92b22c3`](https://github.com/TharkunAB/dependent-ghc/commit/e6f92b22c3),
    [`9ed1d8f0a0`](https://github.com/TharkunAB/dependent-ghc/commit/9ed1d8f0a0),
    [`d107faa42c`](https://github.com/TharkunAB/dependent-ghc/commit/d107faa42c),
    [`f5bca44629`](https://github.com/TharkunAB/dependent-ghc/commit/f5bca44629)).
  - **Trusted boot rewrite rules ([L4](/ambiguities/#l4)):** proofs over
    `Prelude` functions such as `map` and `(++)` now compile with rewrite rules
    on (`-O1` and `-O2`), while user rules that can alter a call remain refused
    ([`a797886e50`](https://github.com/TharkunAB/dependent-ghc/commit/a797886e50),
    [`1fbf7857b8`](https://github.com/TharkunAB/dependent-ghc/commit/1fbf7857b8),
    [`e2901780fa`](https://github.com/TharkunAB/dependent-ghc/commit/e2901780fa)).
  - **Closed evaluation over `Int`, `List Int`, `String`, and bare `foldr []` ([L6](/ambiguities/#l6)):**
    closed calls taking or returning `Int` (including `length` and `[1, 2, 3]`
    at kind `List Int`), promoted string literals at kind `List Char`, and bare
    `foldr f z []` now reduce in types
    ([`ab3d5e7723`](https://github.com/TharkunAB/dependent-ghc/commit/ab3d5e7723),
    [`daeba445a4`](https://github.com/TharkunAB/dependent-ghc/commit/daeba445a4),
    [`2f8bf62973`](https://github.com/TharkunAB/dependent-ghc/commit/2f8bf62973),
    [`48afa05bc2`](https://github.com/TharkunAB/dependent-ghc/commit/48afa05bc2)).
  - **Constructor telescope type binders ([C1](/ambiguities/#c1)):**
    existential `forall` and required `forall b ->` binders after retained
    `foreach` fields, `@t` type patterns at their telescope position, CorePrep
    casts for erased kind arguments, dependent `case` refinement of
    kind-dependent values, and Template Haskell telescope reification
    ([`727a87cc2f`](https://github.com/TharkunAB/dependent-ghc/commit/727a87cc2f),
    [`17ed207918`](https://github.com/TharkunAB/dependent-ghc/commit/17ed207918),
    [`d50a68cc6a`](https://github.com/TharkunAB/dependent-ghc/commit/d50a68cc6a),
    [`abbf9c8beb`](https://github.com/TharkunAB/dependent-ghc/commit/abbf9c8beb),
    [`87652fe9f8`](https://github.com/TharkunAB/dependent-ghc/commit/87652fe9f8)).
  - Added `-Wcusks` to `-Wcompat`
    ([`2203937de2`](https://github.com/TharkunAB/dependent-ghc/commit/2203937de2)) and
    restored the 55-card
    [`ROADMAP.md`](https://github.com/TharkunAB/dependent-ghc/blob/dependent-haskell/docs/dependent-haskell/ROADMAP.md)
    audit.
- **Libraries and site:**
  - Synced `dependent-base` to
    [`d0d9551`](https://github.com/TharkunAB/dependent-libraries/commit/d0d9551)
    (re-exporting `base` list and `Bool` functions with `(..)` via B6) and
    `dependent-obs-eq` to
    [`eabd40e`](https://github.com/TharkunAB/dependent-obs-eq/commit/eabd40e).
  - Synced [Implementation Notes, Ambiguities, and Errata](/ambiguities/) with
    `B6`, updated `C1`, and `L3` through `L7` (22 live WebAssembly demos).

## `802864c67f`: Constructor telescopes (`#6`), `TERMINATING` pragma, opt-in `NoListTuplePuns`, and GADT case Givens

- **Compiler (`06c5df8c9a..802864c67f`):**
  - **Breaking extension change ([E1](/ambiguities/#e1)):** `-XDependentTypes`
    no longer implies `-XNoListTuplePuns`, so ordinary Haskell syntax such as
    `main :: IO ()`, `[a]`, and `(a, b)` keeps working unchanged. Modules that
    write un-ticked promoted lists or tuples in types add `NoListTuplePuns`
    explicitly (or use `'[x]`, `'(x, y)`)
    ([`6df04e1a00`](https://github.com/TharkunAB/dependent-ghc/commit/6df04e1a00)).
  - **Constructor telescopes (issue #6, [C1](/ambiguities/#c1), [C2](/ambiguities/#c2)):**
    accept `(~)` equality contexts after and between `foreach` constructor
    fields, as well as result indices computed directly from retained fields
    ([`0e7fef8a4c`](https://github.com/TharkunAB/dependent-ghc/commit/0e7fef8a4c),
    [`eec2a84644`](https://github.com/TharkunAB/dependent-ghc/commit/eec2a84644),
    [`037afa04e8`](https://github.com/TharkunAB/dependent-ghc/commit/037afa04e8)).
  - **Termination (`TERMINATING` pragma, [T1](/ambiguities/#t1), [T2](/ambiguities/#t2)):**
    added `{-# TERMINATING f #-}` under `-XDependentTypes` to publish checked
    equations without size-change termination (including over scope-indexed
    data), recorded totality verdicts in `.hi` interfaces, tightened
    size-change graphs, and expanded non-positivity and totality checks
    ([`43f6eef884`](https://github.com/TharkunAB/dependent-ghc/commit/43f6eef884),
    [`24dd1aca2e`](https://github.com/TharkunAB/dependent-ghc/commit/24dd1aca2e),
    [`755497baf5`](https://github.com/TharkunAB/dependent-ghc/commit/755497baf5),
    [`96d5b0217c`](https://github.com/TharkunAB/dependent-ghc/commit/96d5b0217c),
    [`cf264eadcb`](https://github.com/TharkunAB/dependent-ghc/commit/cf264eadcb)).
  - **Dependent `case` Givens and nested retained patterns:** a `case` on a
    dependent scrutinee now brings its case evidence into scope as a Given
    (reporting unreachable alternatives with standard `GHC-53633` /
    `GHC-62161`), and nested retained constructor patterns are checked in place
    ([`802864c67f`](https://github.com/TharkunAB/dependent-ghc/commit/802864c67f),
    [`5cadbbe637`](https://github.com/TharkunAB/dependent-ghc/commit/5cadbbe637)).
  - Added `-Wimplicit-function-quantification` (`GHC-52963`) warning when a
    `-XDependentTypes` signature implicitly quantifies a variable applied at a
    function kind
    ([`0ef6bdc8e8`](https://github.com/TharkunAB/dependent-ghc/commit/0ef6bdc8e8)).
- **Site and textbook:**
  - Enabled `NoListTuplePuns` in [Lists](/lists/), `PLFH.Part1.ListsProof`,
    and the `TypedSQL` / `FormValidation` showcase and Playground examples.
  - Simplified [Properties](/properties/) by removing `IsLam`, `IsSuc`, and 24
    now-redundant unreachable beta-case alternatives thanks to dependent `case`
    Givens.
  - Expanded [Implementation Notes, Ambiguities, and Errata](/ambiguities/)
    with live WebAssembly demos for new sections C (C1-C3), E (E1), and T
    (T1-T2), and updated L1 and L2.

## `06c5df8c9a`: Body-export warnings, `ghc-experimental` move, Implementation Notes page, and Playground issue reporter

- **Compiler (`1bf5e5c152..06c5df8c9a`):**
  - Added default-on `-Wmissing-body-imports` (`GHC-52962`) warning when a
    `-XDependentTypes` module uses the body of a function imported without
    `(..)` (`-Werror=missing-body-imports` enforces the thesis import rule;
    [`a34f8f4fda`](https://github.com/TharkunAB/dependent-ghc/commit/a34f8f4fda)).
  - Added default-on `-Wexported-body-uses-withheld` (`GHC-52961`) warning when
    an exported body or instance method calls a function whose body is withheld
    ([`544e9d83af`](https://github.com/TharkunAB/dependent-ghc/commit/544e9d83af)).
  - Blocked closed type-level evaluation of withheld functions via
    `WithheldBodyId` in `.hi` interfaces so opaque exports stay stuck on both
    open and closed calls
    ([`d6fb06cb38`](https://github.com/TharkunAB/dependent-ghc/commit/d6fb06cb38)).
  - Moved `GHC.Sigma`, `GHC.Sigma.Projection`, and `GHC.Exists` from `base` to
    `ghc-experimental` and stopped compiling boot library modules with
    `-XDependentTypes`
    ([`141ca5e6da`](https://github.com/TharkunAB/dependent-ghc/commit/141ca5e6da),
    [`8592955804`](https://github.com/TharkunAB/dependent-ghc/commit/8592955804)).
  - Fixed issue #7: a Given about a call of a retained function variable
    (`EQ ~ cmp x x`) now rewrites that call and `subst` over such calls no
    longer panics
    ([`4d6c64bead`](https://github.com/TharkunAB/dependent-ghc/commit/4d6c64bead),
    [`4fc1b4dcf2`](https://github.com/TharkunAB/dependent-ghc/commit/4fc1b4dcf2)).
  - Wrote closed-call `.gbc` byte code under `-fno-code -fwrite-interface`
    ([`26e31082ed`](https://github.com/TharkunAB/dependent-ghc/commit/26e31082ed))
    and skipped pattern-match checks during certification desugaring
    ([`95905a2d3e`](https://github.com/TharkunAB/dependent-ghc/commit/95905a2d3e)).
  - Renamed `docs/dependent-haskell/AMBIGUITIES.md` to
    `docs/dependent-haskell/IMPLEMENTATION-NOTES.md` and recorded known
    limitations L1 and L2
    ([`06c5df8c9a`](https://github.com/TharkunAB/dependent-ghc/commit/06c5df8c9a)).
- **`dependent-base` (`64ca5a8`):**
  - Added `Data.Char.Dependent` (certified case mappings replacing the
    removed `ghc-internal` tables), `Data.Ord.Dependent` (Peano `compareNat`
    laws), and `Data.Type.Ord.Dependent.Axioms` (audited `CmpNat`/`CmpSymbol`
    laws), and updated imports to `f (..)`.
- **Site and Playground:**
  - Added the live [Implementation Notes, Ambiguities, and Errata](/ambiguities/)
    page with runnable WebAssembly GHCi demonstrations for Proposal #378 A1,
    body-export rules B1-B5, and known limitations L1-L2.
  - Added a **Report issue** button in the [Playground](/playground/) that
    copies the current code, compiler/GHCi output, and exact Wasm GHC commit
    hash (`tmp/ghc-rev.txt` / `PLFH_WASM_GHC_REV`) and opens a pre-filled issue
    on `TharkunAB/dependent-ghc`.
  - Updated all PLFH chapter, Overview, and Playground import lists to `f (..)`
    for zero `-Wmissing-body-imports` warnings and added `-package ghc-experimental`
    to the Wasm GHCi worker flags.

## `1bf5e5c152`: Proposal #378 erratum resolution, `f (..)` body exports, Pmc retained coverage, and compiler sweep

- **Specification finding (GHC Proposal #378 erratum, [`c732071094`](https://github.com/TharkunAB/dependent-ghc/commit/c732071094)):**
  - Two sections of GHC Proposal #378 contradict each other on implicit
    quantification under an outermost invisible `foreach .`:
    - §4.8 gives `vReplicateImplicit :: foreach (n :: Nat). a -> Vec n a` with
      `vReplicateImplicit @Zero _ = Nil`, which requires `@Zero` to skip the
      implicit `a`.
    - §4.14 states for
      `quickLength :: forall (a :: Type). foreach (n :: Nat). Vec a n -> Nat`:
      *"The `forall a.` is necessary in `quickLength` is necessary because of
      the forall-or-nothing rule"*, which makes the §4.8 signature ill-formed.
  - Following accepted proposals #99, #155, #448, and #378 §4.4, `TharkunAB/dependent-ghc`
    settles the conflict in favour of §4.14: an outermost invisible `foreach .`
    follows the forall-or-nothing rule just like `forall .` and rejects
    implicit `a` with a hint to write
    `forall {a}. foreach (n :: Nat). a -> Vec n a` (or bind `a` explicitly).
    An outermost visible `foreach ->` keeps implicit variables first and
    specified, matching `forall ->`. See the full note and live WebAssembly
    examples on [Design Ambiguities and Errata](/ambiguities/#erratum-378-foreach)
    and [Dependent Haskell in GHC](/overview/#proposal-378-erratum).
- **Breaking syntax & library change (`f (..)` function-body exports):**
  - Export lists in `-XDependentTypes` modules now follow Eisenberg's thesis
    §4.4.6: `f` exports only the name and type of `f`, while `f (..)` also
    exports its certified equations for type-level reduction in importers
    ([`c94aea96fe`](https://github.com/TharkunAB/dependent-ghc/commit/c94aea96fe),
    [`d0a2948fec`](https://github.com/TharkunAB/dependent-ghc/commit/d0a2948fec)).
    Modules without an export list still export all bodies.
  - Updated `GHC.Sigma` (`first (..)`), `GHC.Internal.Data.Tuple` (`fst (..)`,
    `snd (..)`, `swap (..)`), `GHC.Internal.Unicode`, `dependent-base`
    (`f06435f`), `dependent-obs-eq` (`eabd40e`), and all PLFH textbook chapter
    export lists to use `f (..)` on certified type-level functions.
- **Compiler improvements (`6ba70ae659..1bf5e5c152`):**
  - Support `Int` numerals in types and as retained indices
    ([`6d9c8e0817`](https://github.com/TharkunAB/dependent-ghc/commit/6d9c8e0817),
    [`6d988021fb`](https://github.com/TharkunAB/dependent-ghc/commit/6d988021fb)).
  - Use retained Givens for congruence of source-table calls (including nested
    calls), lift retained Givens through checked equations and constructor
    terms with retained fields, refine `case` alternatives on calls of
    functions with checked equations, allow changed accumulators in recursive
    indexed source equations, and publish equations for non-recursive functions
    over indexed types
    ([`27ee0581ce`](https://github.com/TharkunAB/dependent-ghc/commit/27ee0581ce),
    [`9dec9f8d8b`](https://github.com/TharkunAB/dependent-ghc/commit/9dec9f8d8b),
    [`52ade43805`](https://github.com/TharkunAB/dependent-ghc/commit/52ade43805),
    [`b32b12ec7e`](https://github.com/TharkunAB/dependent-ghc/commit/b32b12ec7e),
    [`9a81579d29`](https://github.com/TharkunAB/dependent-ghc/commit/9a81579d29),
    [`5da5d4872f`](https://github.com/TharkunAB/dependent-ghc/commit/5da5d4872f),
    [`7f96a87ecd`](https://github.com/TharkunAB/dependent-ghc/commit/7f96a87ecd)).
  - Let GHC's pattern-match checker decide coverage of retained matches with
    flat patterns using known constructor values of retained arguments,
    reporting missing rows as `-Wincomplete-patterns` (`GHC-62161`) instead of
    `GHC-83605`
    ([`45d9df5f16`](https://github.com/TharkunAB/dependent-ghc/commit/45d9df5f16),
    [`cd757b0026`](https://github.com/TharkunAB/dependent-ghc/commit/cd757b0026)).
  - Extend type-level `let` and `where` syntax (parameterized synonyms,
    parenthesized product patterns, lower-case local synonyms, upper-case
    binders, and `where` blocks of type declarations), infer implicit
    existential function results, and pack qualified pairs against `c /\ t`
    ([`8c8551b753`](https://github.com/TharkunAB/dependent-ghc/commit/8c8551b753),
    [`faeef78acf`](https://github.com/TharkunAB/dependent-ghc/commit/faeef78acf),
    [`e51fe87a51`](https://github.com/TharkunAB/dependent-ghc/commit/e51fe87a51),
    [`6dc0ced919`](https://github.com/TharkunAB/dependent-ghc/commit/6dc0ced919),
    [`0921aa0f21`](https://github.com/TharkunAB/dependent-ghc/commit/0921aa0f21),
    [`e0494b9660`](https://github.com/TharkunAB/dependent-ghc/commit/e0494b9660)).
  - Infer invisible retained arguments from expected result types, support
    erased `forall` between invisible retained binders, check `let`/`where`
    bodies in `Type`-valued functions as equation RHSs, eta-expand promoted
    constructors and eta-reduced `Type`-valued definitions, make unreduced
    calls opaque in types, and reject `newtype` domains for `foreach` /
    retained constructor fields
    ([`d8952a56fc`](https://github.com/TharkunAB/dependent-ghc/commit/d8952a56fc),
    [`7e18ccb6e6`](https://github.com/TharkunAB/dependent-ghc/commit/7e18ccb6e6),
    [`8682e6aded`](https://github.com/TharkunAB/dependent-ghc/commit/8682e6aded),
    [`02c0ce8ee9`](https://github.com/TharkunAB/dependent-ghc/commit/02c0ce8ee9),
    [`a09d4bc3fa`](https://github.com/TharkunAB/dependent-ghc/commit/a09d4bc3fa),
    [`91e5a72358`](https://github.com/TharkunAB/dependent-ghc/commit/91e5a72358),
    [`97a152d1af`](https://github.com/TharkunAB/dependent-ghc/commit/97a152d1af)).
  - Let matchability-polymorphic family callback arguments take their
    matchability from the argument (#242), accept retained nested-list result
    indices, and report stock `GHC-27346` with an extension hint when a module
    without `UnsaturatedTypeFamilies` partially applies a type family
    ([`fd4f7e27eb`](https://github.com/TharkunAB/dependent-ghc/commit/fd4f7e27eb),
    [`d0ab5e4996`](https://github.com/TharkunAB/dependent-ghc/commit/d0ab5e4996),
    [`d90d0386c5`](https://github.com/TharkunAB/dependent-ghc/commit/d90d0386c5)).
  - Performance and incremental builds: run whole-program Core Lint of native
    dependent modules only on request (`-dcore-lint`), cache unloaded interface
    rule heads, skip unnecessary annotation and private-dictionary scans (~10%
    less compile-time allocation on PLFH), and write closed-call dependency
    byte code to `.gbc` files so no-change `ghc --make` rebuilds avoid
    recompiling them
    ([`adb2eb9e01`](https://github.com/TharkunAB/dependent-ghc/commit/adb2eb9e01),
    [`04c4b40fdc`](https://github.com/TharkunAB/dependent-ghc/commit/04c4b40fdc),
    [`3c90f6ba25`](https://github.com/TharkunAB/dependent-ghc/commit/3c90f6ba25),
    [`d930202329`](https://github.com/TharkunAB/dependent-ghc/commit/d930202329),
    [`aa14566604`](https://github.com/TharkunAB/dependent-ghc/commit/aa14566604)).

## `6ba70ae659`: Lambda-bound and variable-only large eliminations

- **Compiler:**
  - Certify single-clause lambda-bound, `\case`/`\cases`, and variable-only
    `Type`-returning definitions (such as `finSucc = \x -> Fin (Succ x)`,
    `finSucc x = Fin (Succ x)`, and `Type -> Type` identities) in
    `SourceTable` outside `-XStrict`, while rejecting self-recursive
    variable-only clauses
    ([`6ba70ae659`](https://github.com/TharkunAB/dependent-ghc/commit/6ba70ae659)).

## `f818a0f112`: `-Wtotality` warnings, yellow Playground warning badge, and Curry's Paradox preset

- **Compiler:**
  - Replaced `-freport-totality` with standard GHC warning and dump controls:
    `-Wnon-positive-datatypes` (`GHC-92841`), `-Wnon-total-bindings`
    (`GHC-92842`), the `-Wtotality` warning group (supporting
    `-Werror=totality` and `-Wno-totality`), and `-ddump-totality`
    ([`f818a0f112`](https://github.com/TharkunAB/dependent-ghc/commit/f818a0f112),
    motivated by [`TharkunAB/dependent-ghc#4`](https://github.com/TharkunAB/dependent-ghc/issues/4)).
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
    ([`154d529ba1`](https://github.com/TharkunAB/dependent-ghc/commit/154d529ba1)).
  - Update local `TermVarTy` types and multiplicities in `deepSubstTy` so
    `niFixSubst` terminates when a substitution maps a type variable inside a
    local term variable's type
    ([`725af0aa0d`](https://github.com/TharkunAB/dependent-ghc/commit/725af0aa0d)).
- **Tooling:**
  - Parallelized `scripts/check_plfh.sh` and `scripts/audit_ifaces.hs` for
    faster native chapter, interface, and negative-control verification.

## `98d1e295b0`: Visible type applications on source calls and changelog

- **Compiler and plugins:**
  - Support visible type applications (`@a`) and ground `Type` operands on
    promoted source calls
    ([`98d1e295b0`](https://github.com/TharkunAB/dependent-ghc/commit/98d1e295b0)).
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
    ([`27c5c24a1c`](https://github.com/TharkunAB/dependent-ghc/commit/27c5c24a1c)).
  - Keep peer type signatures in scope at typed holes in staged local bindings
    ([`45a3728c89`](https://github.com/TharkunAB/dependent-ghc/commit/45a3728c89)).
  - Infer existential witnesses by unification instead of retained matching
    ([`91d6ea34fe`](https://github.com/TharkunAB/dependent-ghc/commit/91d6ea34fe)).
  - Instantiate promoted constructor matchability from type application
    arguments and omit default `Matchable` kind arguments in `Typeable`
    rendering
    ([`2d9e2e23a1`](https://github.com/TharkunAB/dependent-ghc/commit/2d9e2e23a1)).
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
    browser), powering [Plugins: Refined](/plugins/#refined) and the
    `Liquid Haskell + Z3` preset in the [Playground](/playground/)
    ([`0352c8e`](https://github.com/TharkunAB/PLFH/commit/0352c8e)).
  - Fixed `wasm/dyld.mjs` to load the vendored local `./browser_wasi_shim.mjs`
    instead of an external `esm.sh` URL that stalled worker startup.
- **Compiler (Stackage-sweep compatibility fixes):**
  - Fixed `GHC-68947` matchability prefix reification, forward CSE alias
    unwrapping during closure certification, and `KindLevel` defaulting for
    promoted constructor kind-arrow fields
    ([`1c3e15b3ed`](https://github.com/TharkunAB/dependent-ghc/commit/1c3e15b3ed),
    [`a1b47e7510`](https://github.com/TharkunAB/dependent-ghc/commit/a1b47e7510),
    [`068588af05`](https://github.com/TharkunAB/dependent-ghc/commit/068588af05)).
  - Fixed coerced trailing value patterns in `findSatArity`, reflexive `CoPat`
    elimination, promoted constructor callback matchability, defunctionalization
    kind-arrow synonyms, and `Matchability` meta-variable quantification under
    `-XNoPolyKinds`
    ([`b1b9a0d10b`](https://github.com/TharkunAB/dependent-ghc/commit/b1b9a0d10b),
    [`61d618e058`](https://github.com/TharkunAB/dependent-ghc/commit/61d618e058),
    [`c934daeab5`](https://github.com/TharkunAB/dependent-ghc/commit/c934daeab5),
    [`0da9a2e59b`](https://github.com/TharkunAB/dependent-ghc/commit/0da9a2e59b),
    [`36f1d31480`](https://github.com/TharkunAB/dependent-ghc/commit/36f1d31480),
    [`8468575f59`](https://github.com/TharkunAB/dependent-ghc/commit/8468575f59)).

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
