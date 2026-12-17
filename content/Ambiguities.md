---
title: "Implementation Notes, Ambiguities, and Errata"
description: "Live record of GHC Proposal #378 errata, Dependent Haskell design ambiguities (B1-B7), constructor telescopes and source tables (C1-C11), extensions and unification boundaries (E1-E5), termination (T1-T4), runtime reflection (R1-R2), matchability and coercion (M1-M3), plugins (P1-P2), fork extensions beyond Proposal #378 (X1-X8), and known limitations (L1-L23), synced with docs/dependent-haskell/IMPLEMENTATION-NOTES.md and LIMITATIONS.md and runnable in WebAssembly GHCi."
prev: /changelog/
next: /status/
src: content/Ambiguities.md
playground: true
---

This page tracks specification errata, design ambiguities, constructor
telescopes, extension defaults, termination rules, runtime reflection,
matchability and coercion, and known limitations in Dependent Haskell for GHC.
It stays synced with
[`docs/dependent-haskell/IMPLEMENTATION-NOTES.md`](https://github.com/TharkunAB/dependent-ghc/blob/dependent-haskell/docs/dependent-haskell/IMPLEMENTATION-NOTES.md),
[`docs/dependent-haskell/LIMITATIONS.md`](https://github.com/TharkunAB/dependent-ghc/blob/dependent-haskell/docs/dependent-haskell/LIMITATIONS.md),
and
[`docs/dependent-haskell/PROPOSAL-378.md`](https://github.com/TharkunAB/dependent-ghc/blob/dependent-haskell/docs/dependent-haskell/PROPOSAL-378.md#5-inconsistencies-in-proposal-378-and-their-resolution)
in [`TharkunAB/dependent-ghc`](https://github.com/TharkunAB/dependent-ghc/tree/dependent-haskell).
For the 56-card tracker against Serokell's Dependent Haskell roadmap, see
[Roadmap Status](/roadmap/).

The notes below describe compiler snapshot `1c05063e19`. Runnable blocks use
the WebAssembly GHCi compiler loaded by this page. Click **Check in GHCi (Wasm)**
or **Verify Failure (Wasm)** to observe its behavior, or click **Edit** to
test variations directly in the browser.

## The `data` keyword at the GHCi prompt {#prompt-data}

With `EmptyDataDecls` and `ExplicitNamespaces`, a bare `data T` can name
a declaration or refer to a value. If `T` is an unqualified binder,
GHCi reads the input as an empty datatype declaration. To refer to the
value, write `(data T)`. Qualified names and built-in forms such as
`data Prelude.True`, `data ()` and `data []` remain expressions.
The [prompt regression test](https://github.com/TharkunAB/dependent-ghc/blob/1c05063e19c8c226d3cdc0df62a80ebe7e111feb/testsuite/tests/ghci/scripts/ghciDataDeclPrompt.script)
checks both readings.

## Source precedence

When sources conflict or omit a detail, `TharkunAB/dependent-ghc` applies this order of
precedence:

1. [GHC Proposal #378](https://github.com/ghc-proposals/ghc-proposals/blob/master/proposals/0378-dependent-type-design.rst)
   (*Design for Dependent Types*).
2. Accepted companion GHC proposals (`#99`, `#155`, `#281`, `#402`, `#448`, `#475`, `#547`, and others).
3. Richard A. Eisenberg's PhD thesis (2016) and the ICFP 2017 specification paper.
4. Established practice in other dependently typed languages.

When a detail of Eisenberg's thesis carries a high cost and other dependently
typed languages do not follow it, GHC follows
[Idris 2](https://idris2.readthedocs.io/en/latest/tutorial/modules.html) and the
[Lean 4 module system](https://lean-lang.org/doc/reference/4.25.0/The-Module-System/Visibility/).
GHC already deviates from the Agda default for function bodies (see [B1](#b1)).

## Summary

| ID | Topic | Roadmap &amp; upstream | Status | Live demo |
| :--- | :--- | :--- | :--- | :--- |
| [A1](#erratum-378-foreach) | Proposal #378 §4.8 vs §4.14: implicit quantification under `foreach .` | [Dependent products](/roadmap/#dec-a1) &middot; [Proposal `#378`](https://github.com/ghc-proposals/ghc-proposals/blob/master/proposals/0378-dependent-type-design.rst) | <span class="ambig-status ambig-status--implemented">Erratum resolved</span> | Rejected + fixed |
| [B1](#b1) | Default visibility of a function body (`f` vs `f (..)`) | [Function promotion](/roadmap/#dec-b1b6) &middot; [Proposal `#378`](https://github.com/ghc-proposals/ghc-proposals/blob/master/proposals/0378-dependent-type-design.rst) | <span class="ambig-status ambig-status--implemented">Implemented</span> | Syntax + opaque fail |
| [B2](#b2) | Import lists and bodies (`-Wmissing-body-imports`, `GHC-52962`) | [Function promotion](/roadmap/#dec-b1b6) &middot; [GHC `#21605`](https://gitlab.haskell.org/ghc/ghc/-/issues/21605) | <span class="ambig-status ambig-status--implemented">Implemented</span> | Warning + clean |
| [B3](#b3) | Exported body using a withheld function (`-Wexported-body-uses-withheld`, `GHC-52961`) | [Function promotion](/roadmap/#dec-b1b6) | <span class="ambig-status ambig-status--implemented">Implemented</span> | Warning demo |
| [B4](#b4) | Visibility of typeclass instance method bodies | [Function promotion](/roadmap/#dec-b1b6) | <span class="ambig-status ambig-status--implemented">Implemented</span> | Spec note |
| [B5](#b5) | Computation with a body that is not exported (`WithheldBodyId`) | [Function promotion](/roadmap/#dec-b1b6) | <span class="ambig-status ambig-status--implemented">Implemented</span> | Open + closed stuck |
| [B6](#b6) | Bodies of functions from modules without `DependentTypes` | [Function promotion](/roadmap/#dec-b1b6) | <span class="ambig-status ambig-status--implemented">Implemented</span> | Live Prelude Core |
| [B7](#b7) | `Type.Reflection.Fun` stays `U`-only (`Fun'` exposes matchability `ma`) | [Unsaturated type families](/roadmap/#dec-242) &middot; [Proposal `#242`](https://github.com/ghc-proposals/ghc-proposals/blob/master/proposals/0242-unsaturated-type-families.rst) | <span class="ambig-status ambig-status--implemented">Implemented</span> | Live `Fun` + `Fun'` |
| [C1](#c1) | Equality contexts and type binders after retained `foreach` fields (`#6`) | [Nested GADT quantification](/roadmap/#dec-c1c3) &middot; [Proposal `#402`](https://github.com/ghc-proposals/ghc-proposals/blob/master/proposals/0402-gadt-syntax.rst), [GHC `#18389`](https://gitlab.haskell.org/ghc/ghc/-/issues/18389) | <span class="ambig-status ambig-status--implemented">Implemented</span> | Live GADT + `forall ->` |
| [C2](#c2) | Result index computed directly from a retained field | [Nested GADT quantification](/roadmap/#dec-c1c3) &middot; [Proposal `#402`](https://github.com/ghc-proposals/ghc-proposals/blob/master/proposals/0402-gadt-syntax.rst) | <span class="ambig-status ambig-status--implemented">Implemented</span> | Live computed index |
| [C3](#c3) | Promotion of a constructor with a post-field telescope | [Nested GADT quantification](/roadmap/#dec-c1c3) &middot; [Proposal `#547`](https://github.com/ghc-proposals/ghc-proposals/blob/master/proposals/0547-no-constraints-in-kinds.rst) | <span class="ambig-status ambig-status--implemented">Implemented (L1)</span> | Live promote + `#547` boundary |
| [C4](#c4) | Dependent record projections &amp; multi-constructor sums | [Dependent sums](/roadmap/#dec-c4) &middot; [Proposal `#282`](https://github.com/ghc-proposals/ghc-proposals/blob/master/proposals/0282-record-dot-syntax.rst), [`#583`](https://github.com/ghc-proposals/ghc-proposals/blob/master/proposals/0583-hasfield-redesign.rst) | <span class="ambig-status ambig-status--implemented">Implemented</span> | Live nested dot |
| [C5](#c5) | Promotion of a data family instance constructor | [Data family promotion](/roadmap/#closed-cards) &middot; [Proposal `#547`](https://github.com/ghc-proposals/ghc-proposals/blob/master/proposals/0547-no-constraints-in-kinds.rst) | <span class="ambig-status ambig-status--implemented">Implemented</span> | Spec note |
| [C6](#c6) | Source tables over a retained constructor telescope | [Function promotion](/roadmap/#closed-cards) &middot; [Proposal `#378`](https://github.com/ghc-proposals/ghc-proposals/blob/master/proposals/0378-dependent-type-design.rst) | <span class="ambig-status ambig-status--implemented">Implemented</span> | Spec note |
| [C7](#c7) | Constructor with a fixed result index in a source table | [Function promotion](/roadmap/#closed-cards) | <span class="ambig-status ambig-status--implemented">Implemented</span> | Spec note |
| [C8](#c8) | Visible `foreach` argument in a source table | [Dependent products](/roadmap/#closed-cards) | <span class="ambig-status ambig-status--implemented">Implemented</span> | Spec note |
| [C9](#c9) | Rows from desugared Core for a late indexed table | [Open term evaluator](/roadmap/#closed-cards) | <span class="ambig-status ambig-status--implemented">Implemented</span> | Spec note |
| [C10](#c10) | Dependent match on a type with retained constructors | [Dependent products](/roadmap/#closed-cards) &middot; [Proposal `#378`](https://github.com/ghc-proposals/ghc-proposals/blob/master/proposals/0378-dependent-type-design.rst) | <span class="ambig-status ambig-status--implemented">Implemented</span> | Spec note |
| [C11](#c11) | A large elimination over an indexed datatype | [Implementation notes](#c11) | <span class="ambig-status ambig-status--implemented">Implemented</span> | Spec note |
| [E1](#e1) | `-XDependentTypes` does not imply `NoListTuplePuns` | [No list or tuple puns](/roadmap/#dec-e1) &middot; [Proposal `#475`](https://github.com/ghc-proposals/ghc-proposals/blob/master/proposals/0475-tuple-syntax.rst) | <span class="ambig-status ambig-status--implemented">Implemented</span> | Live `IO ()` + puns |
| [E2](#e2) | Deprecation of `-XCUSKs` (warns without removing in legacy editions) | [Deprecate CUSKs](/roadmap/#dec-cusks) &middot; [Proposal `#54`](https://github.com/ghc-proposals/ghc-proposals/blob/master/proposals/0054-kind-signatures.rst), [GHC `#12928`](https://gitlab.haskell.org/ghc/ghc/-/issues/12928) | <span class="ambig-status ambig-status--implemented">Implemented</span> | Live `-XCUSKs` warn |
| [E3](#e3) | Syntactic unification &amp; Miller-pattern / index unification boundaries | [Syntactic unification](/roadmap/#dec-ast) &middot; [GHC `#25121`](https://gitlab.haskell.org/ghc/ghc/-/issues/25121), [`#24159`](https://gitlab.haskell.org/ghc/ghc/-/issues/24159) | <span class="ambig-status ambig-status--partly">Partial</span> | Spec note |
| [E4](#e4) | Promoted unboxed-sum arm syntax (`(# x \| #)`) | [Promote unboxed types](/roadmap/#closed-cards) | <span class="ambig-status ambig-status--implemented">Implemented</span> | Spec note |
| [E5](#e5) | Logical equality &amp; dependent binders (`-XLogicalTypes`, `%L`/`%P`) | [System DE](/system-de/) &middot; [Fork extension X7](#x7) | <span class="ambig-status ambig-status--partly">Experimental</span> | Live `%L` + fail |
| [T1](#t1) | Function without a termination proof stays opaque in types | [Function promotion](/roadmap/#dec-t1t2) &middot; [Proposal `#378`](https://github.com/ghc-proposals/ghc-proposals/blob/master/proposals/0378-dependent-type-design.rst) | <span class="ambig-status ambig-status--implemented">Implemented</span> | Opaque stuck fail |
| [T2](#t2) | The `{-# TERMINATING f #-}` pragma | [Function promotion](/roadmap/#dec-t1t2) | <span class="ambig-status ambig-status--implemented">Implemented</span> | Live pragma proof |
| [T3](#t3) | Erasing a structural induction proof (`reflectEq`, branching induction) | [System DE](/system-de/) &middot; [Fork extension X7](#x7) | <span class="ambig-status ambig-status--partly">Experimental</span> | Spec note |
| [T4](#t4) | Closed calls in types run without a time limit | [Implementation notes](#t4) | <span class="ambig-status ambig-status--implemented">Implemented</span> | Spec note |
| [R1](#r1) | `Type.Reflection.Fun` pattern and arrow matchability | [Unsaturated type families](/roadmap/#dec-242) &middot; [Proposal `#242`](https://github.com/ghc-proposals/ghc-proposals/blob/master/proposals/0242-unsaturated-type-families.rst), [GHC `#23193`](https://gitlab.haskell.org/ghc/ghc/-/issues/23193) | <span class="ambig-status ambig-status--implemented">Implemented</span> | Live `Fun` + `Int64#` |
| [R2](#r2) | Module of a primitive `TyCon` (`GHC.Internal.Prim`) | [Unsaturated type families](/roadmap/#dec-242) | <span class="ambig-status ambig-status--implemented">Implemented</span> | Live `Fun` + `Int64#` |
| [M1](#m1) | Coercion between matchable (`M`) and unmatchable (`U`) functions | [Visibility coercions](/roadmap/#dec-m1) &middot; [Proposal `#242`](https://github.com/ghc-proposals/ghc-proposals/blob/master/proposals/0242-unsaturated-type-families.rst), [`#558`](https://github.com/ghc-proposals/ghc-proposals/issues/558), [GHC `#18863`](https://gitlab.haskell.org/ghc/ghc/-/issues/18863) | <span class="ambig-status ambig-status--implemented">Implemented (#242)</span> | Live `@U` VDQ coerce |
| [M2](#m2) | Matchable function at an unmatchable arrow (module-local eta families) | [Unsaturated type families](/roadmap/#dec-242) &middot; [Proposal `#242`](https://github.com/ghc-proposals/ghc-proposals/blob/master/proposals/0242-unsaturated-type-families.rst) | <span class="ambig-status ambig-status--implemented">Implemented</span> | Spec note |
| [M3](#m3) | Matchability in the kind of a datatype | [Implementation notes](#m3) | <span class="ambig-status ambig-status--implemented">Implemented</span> | Spec note |
| [P1](#p1) | Type-evaluation plugins (`typeEvalPlugin`) | [Fork extension X2](#x2) &middot; [Dependent Core](/core/) | <span class="ambig-status ambig-status--deviation">Fork extension (beyond #378)</span> | Spec note |
| [P2](#p2) | Totality-checking plugins (`totalityCheckPlugin`, `hiVersion 84`) | [Fork extension X3](#x3), [X4](#x4) &middot; [Plugins: Refined](/plugins/#refined) | <span class="ambig-status ambig-status--deviation">Fork extension (beyond #378)</span> | Spec note |
| [L1](#l1) | Promotion of a constructor with a post-field telescope | [Universal promotion](/roadmap/#open-gaps) &middot; [Proposal `#547`](https://github.com/ghc-proposals/ghc-proposals/blob/master/proposals/0547-no-constraints-in-kinds.rst) | <span class="ambig-status ambig-status--implemented">Implemented</span> | Live promote + class fail |
| [L2](#l2) | Function calling a non-certified helper in one equation | [Function promotion](/roadmap/#closed-cards) | <span class="ambig-status ambig-status--implemented">Implemented (`U:f`)</span> | Live `U:f` reduction |
| [L3](#l3) | Uncertified call as a retained argument (`U:f`) | [Dependent products](/roadmap/#closed-cards) &middot; [Proposal `#378`](https://github.com/ghc-proposals/ghc-proposals/blob/master/proposals/0378-dependent-type-design.rst) | <span class="ambig-status ambig-status--implemented">Implemented (`U:f`)</span> | Live retained `U:f` |
| [L4](#l4) | Rewrite rules under `-O1`/`-O2` (boot + verified user rules) | [Open term evaluator](/roadmap/#dec-l4) &middot; [GHC `#27413`](https://gitlab.haskell.org/ghc/ghc/-/issues/27413) | <span class="ambig-status ambig-status--implemented">Implemented</span> | Live `map` + `(++)` |
| [L5](#l5) | Class method with dictionary from a constraint (`ClassAppTy`) | [Promote classes](/roadmap/#closed-cards) | <span class="ambig-status ambig-status--implemented">Implemented</span> | Live constrained `Size a` |
| [L6](#l6) | Computation over numeric types, literals, &amp; constants | [Closed term evaluator](/roadmap/#dec-l6) &middot; [Proposal `#509`](https://github.com/ghc-proposals/ghc-proposals/pull/509) | <span class="ambig-status ambig-status--partly">Partial</span> | Live `Int`/`Word`/`Integer` |
| [L7](#l7) | Homogeneous equality (`~#`, upstream GHC `#17368`) | [Homogeneous equality](/roadmap/#closed-cards) &middot; [Dependent Core](/core/) &middot; [GHC `#17368`](https://gitlab.haskell.org/ghc/ghc/-/issues/17368) | <span class="ambig-status ambig-status--implemented">Implemented</span> | Spec note |
| [L8](#l8) | Unlifted kinds, primitive literal readback, &amp; sized primitive type literals (`Int8#`–`Word64#`) | [Promote unboxed types](/roadmap/#closed-cards) | <span class="ambig-status ambig-status--implemented">Implemented</span> | Spec note |
| [L9](#l9) | Items deferred to upstream GHC or separate work | [Partial cards](/roadmap/#partial-cards) &middot; [GHC `#25121`](https://gitlab.haskell.org/ghc/ghc/-/issues/25121), [`#24159`](https://gitlab.haskell.org/ghc/ghc/-/issues/24159), [`#27642`](https://gitlab.haskell.org/ghc/ghc/-/issues/27642) | <span class="ambig-status ambig-status--partly">Deferred</span> | Spec note |
| [L10–L23](#open-limitations) | Open compiler, syntax, existential, totality, and extension-interaction limits (`L17` partial; `L18`, `L20`, `L21` implemented) | [LIMITATIONS.md](https://github.com/TharkunAB/dependent-ghc/blob/dependent-haskell/docs/dependent-haskell/LIMITATIONS.md) &middot; [Roadmap open work](/roadmap/#open-gaps) | <span class="ambig-status ambig-status--partly">10 open, 1 partial</span> | Catalog |

### Summary: Fork extensions beyond Proposal #378 {#extensions-summary}

The capabilities below are **extensions added in `TharkunAB/dependent-ghc` beyond GHC Proposal #378 and Serokell's 56-card roadmap**. Each entry is documented in [Section X](#extensions).

| ID | Fork extension | Key flags, hooks, or APIs | Status |
| :--- | :--- | :--- | :--- |
| [X1](#x1) | Extended typed holes &amp; expression hole-fit plugin API | `ExprHoleFit`, `tcCheckExprHoleFit`, `tcCheckPsExprHoleFit`, `DependentCaseSplitHint` | <span class="ambig-status ambig-status--deviation">Fork extension</span> |
| [X2](#x2) | Open type-evaluation plugins &amp; `U:<name>` `TcPlugin` interop | `Plugin.typeEvalPlugin` ([P1](#p1)), `U:<name>` closed families | <span class="ambig-status ambig-status--deviation">Fork extension</span> |
| [X3](#x3) | Opt-in totality, strict-positivity, &amp; SCT analysis + pragmas | `-Wnon-total`, `-Wtotality-pragmas`, `-fwrite-totality`, `{-# TOTAL #-}`, `{-# PARTIAL #-}`, `{-# TERMINATING #-}`, `{-# TRUSTED #-}` | <span class="ambig-status ambig-status--deviation">Fork extension</span> |
| [X4](#x4) | Verified-total zero-payload proof erasure | `-ferase-total-proofs` / `-fno-erase-total-proofs` (on at `-O1`/`-O2`) | <span class="ambig-status ambig-status--deviation">Fork extension</span> |
| [X5](#x5) | Equational verification of user `RULES` pragmas | `openExprEqM`, transitive RHS closure, finite-type splitting ([L4](#l4)) | <span class="ambig-status ambig-status--deviation">Fork extension</span> |
| [X6](#x6) | Dependent-type diagnostic warnings &amp; `.hie` extensions | `-Wimplicit-function-quantification`, `-Wmissing-body-imports`, `-Wexported-body-uses-withheld` | <span class="ambig-status ambig-status--deviation">Fork extension</span> |
| [X7](#x7) | Logical termination modality &amp; checked equality reflection | `-XLogicalTypes`, `%L`/`%P`, `GHC.TerminationMode.reflectEq`, Variant A `L0`/`L1`, pre-erasure Core Lint ([E5](#e5), [T3](#t3), [System DE](/system-de/)) | <span class="ambig-status ambig-status--deviation">Fork extension (experimental)</span> |
| [X8](#x8) | Sized types &amp; coinductive datatypes | `-XSizedTypes`, `{-# COINDUCTIVE T #-}`, `GHC.Size` (`Size`/`ExtSize`/`Infty`, `<#`/`<=#`/`SizeSub#`, `Delayed`, `coerceSize`, `closeCo`) | <span class="ambig-status ambig-status--deviation">Fork extension (experimental)</span> |

---

## A. Specification errata (GHC Proposal #378)

### A1. Implicit quantification under an outermost invisible `foreach .` {#erratum-378-foreach}

<p class="ambig-meta"><span class="ambig-status ambig-status--implemented">Erratum resolved (c732071094)</span> <span class="ambig-links">Roadmap: <a href="/roadmap/#dec-a1">Dependent products (A1)</a> &middot; <a href="https://ghc.serokell.io/dh#dependent-products">Serokell card</a> &middot; <a href="https://github.com/ghc-proposals/ghc-proposals/blob/master/proposals/0378-dependent-type-design.rst">Proposal #378</a></span></p>

- **Sources:** Two sections of
  [GHC Proposal #378](https://github.com/ghc-proposals/ghc-proposals/blob/master/proposals/0378-dependent-type-design.rst)
  contradict each other:
  - **Section 4.8** writes `vReplicateImplicit :: foreach (n :: Nat). a -> Vec n a`
    with equations `vReplicateImplicit @Zero _ = Nil` and
    `vReplicateImplicit @(Succ _) x = x :> vReplicateImplicit x`. For `@Zero`
    to bind `n`, `@` must skip the implicit variable `a`.
  - **Section 4.14** gives
    `quickLength :: forall (a :: Type). foreach (n :: Nat). Vec a n -> Nat` and
    states: *"The `forall a.` is necessary in `quickLength` is necessary because
    of the forall-or-nothing rule"*. Under that rule, the §4.8 signature is
    ill-formed because `a` is not bound.
- **Resolution:** `TharkunAB/dependent-ghc` follows §4.14. A signature that starts with
  an outermost invisible `foreach .` binds no variables implicitly and rejects
  unbound `a` with a hint to write `forall {a}. foreach (n :: Nat). ...` (or
  bind `a` explicitly with `forall a.`). An outermost visible `foreach ->`
  keeps implicit variables first and specified, matching stock GHC for
  `forall ->`.
- **Reason:** Accepted companion proposals settle the conflict in favour of
  §4.14. Proposal #99 makes user-written type variables specified (only braces
  `{a}` make a binder inferred). Proposal #448 places implicit variables at the
  top of a signature. Proposal #155 binds only specified variables with `@`.
  Proposal #378 §4.4 classifies `foreach .` as invisible, so the
  forall-or-nothing rule applies to an outermost explicit invisible quantifier.
  The §4.8 example is an erratum in the proposal.
- **Status:** Implemented in
  [`c732071094`](https://github.com/TharkunAB/dependent-ghc/commit/c732071094). See
  `Note [Implicit quantification under an outermost foreach]` in `GHC.Hs.Utils`.

Click **Verify Failure (Wasm)** to see GHC reject the §4.8 signature with
`GHC-83605` and the explicit fix hint:

```{.haskell .fail data-expect="GHC-83605"}
{-# LANGUAGE DependentTypes #-}
module Erratum378Fail where

import Data.Nat.Dependent (Nat (..))
import Data.Vec.Dependent (Vec (..))

-- Proposal #378 §4.8 example: rejected under the §4.14 forall-or-nothing rule.
vReplicateImplicit :: foreach (n :: Nat). a -> Vec a n
vReplicateImplicit @Zero     _ = VNil
vReplicateImplicit @(Succ k) x = VCons x (vReplicateImplicit @k x)
```

Both corrected signatures compile and run cleanly in WebAssembly GHCi (try
evaluating `example1` or `example2` at the `ghci>` prompt):

```haskell
{-# LANGUAGE DependentTypes #-}
module Erratum378Fixed where

import Data.Nat.Dependent (Nat (..))
import Data.Vec.Dependent (Vec (..))

-- Fix 1: inferred forall {a}. before invisible foreach (n :: Nat).
vReplicateImplicit :: forall {a}. foreach (n :: Nat). a -> Vec a n
vReplicateImplicit @Zero     _ = VNil
vReplicateImplicit @(Succ k) x = VCons x (vReplicateImplicit @k x)

-- Fix 2: outermost visible foreach -> keeps implicit `a` first and specified.
vReplicateVisible :: foreach (n :: Nat) -> a -> Vec a n
vReplicateVisible Zero     _ = VNil
vReplicateVisible (Succ k) x = VCons x (vReplicateVisible k x)

example1 :: Vec Char 2
example1 = vReplicateImplicit @(Succ (Succ Zero)) 'a'

example2 :: Vec Char 2
example2 = vReplicateVisible (Succ (Succ Zero)) 'b'
```

---

## B. Function bodies and module boundaries

Eisenberg's thesis (§4.4.6) separates the type of a function from its body:

> If a user includes `pred` in an import/export list, only the name `pred` and
> its type are involved. On the other hand, writing `pred(..)` (with a literal
> `(..)` in the source code) in the import/export list also includes `pred`'s
> implementation.

Proposal #378 does not discuss this topic. The entries below record how GHC
resolves each boundary question (see the options summary on
[Roadmap Status: Function promotion](/roadmap/#dec-b1b6),
[Serokell card](https://ghc.serokell.io/dh#function-promotion), and
[GHC `#21605`](https://gitlab.haskell.org/ghc/ghc/-/issues/21605)).

### B1. Default visibility of a body {#b1}

<p class="ambig-meta"><span class="ambig-status ambig-status--implemented">Implemented</span></p>

- **Sources:** The thesis rule applies to items in an export list. Agda exports
  a body unless the definition is inside an `abstract` or `opaque` block.
  Idris 2 exports a body only for `public export`. Lean 4 exposes a `def` body
  only with `@[expose]`.
- **Resolution:** In a `-XDependentTypes` module with an export list, the item
  `f` exports only the name and type of `f`. The item `f (..)` also exports the
  body. A module without an export list exports all bodies, because Haskell
  exports all names in that case. A module without `-XDependentTypes` writes a
  stock interface with no source tables, and `-XDependentTypes` importers build
  tables from its Core on demand (see [B6](#b6)).
- **Reason:** The thesis rule, Idris 2, and Lean 4 agree. The rule for modules
  without an export list follows Haskell convention, matching a Lean 4
  `@[expose] public section`.
- **Status:** Implemented. See `Note [Exporting function bodies]` in
  `GHC.Tc.Gen.SourceTable`.

An explicit export list chooses per function whether to export equations:

```haskell
{-# LANGUAGE DependentTypes #-}
module B1ExportSyntax
  ( double (..)   -- exports name, type, and certified equations
  , opaqueDouble  -- exports name and type only
  ) where

import Data.Nat.Dependent (Nat (..))

double :: Nat -> Nat
double Zero     = Zero
double (Succ n) = Succ (Succ (double n))

opaqueDouble :: Nat -> Nat
opaqueDouble Zero     = Zero
opaqueDouble (Succ n) = Succ (Succ (opaqueDouble n))
```

In this textbook, [`PLFH.Part1.Naturals`](/naturals/) exports `fiveAtRuntime`
without `(..)`. Importers can still call `fiveAtRuntime` at runtime (its value
is `5`), but its body is withheld in types so `fiveAtRuntime :~: 5` fails with
`GHC-83865`:

```{.haskell .fail data-expect="GHC-83865"}
{-# LANGUAGE DependentTypes #-}
module B1OpaqueExport where

import Data.Type.Equality ((:~:) (Refl))
import Data.Nat.Dependent (Nat (..))
import PLFH.Part1.Naturals (fiveAtRuntime)

-- PLFH.Part1.Naturals exports `fiveAtRuntime` without `(..)`, so importers
-- see `fiveAtRuntime` as stuck in types.
opaqueStuck :: fiveAtRuntime :~: 5
opaqueStuck = Refl
```

### B2. Import lists and bodies {#b2}

<p class="ambig-meta"><span class="ambig-status ambig-status--implemented">Implemented (-Wmissing-body-imports)</span></p>

- **Sources:** The thesis rule names *"import/export list"*, so an import list
  can also remove a body. Idris 2 and Lean 4 control body visibility only at the
  definition site. Lean 4 has `import all`, which adds bodies and never removes
  them.
- **Resolution:** An import list cannot remove a body that the defining module
  exports: one `.hi` interface serves all importers, as in Idris 2 and Lean 4.
  The thesis import rule is a warning, **`-Wmissing-body-imports`**
  (`GHC-52962`), **on by default**. It fires when a `-XDependentTypes` module
  imports `f` without `(..)` and a type written by the module uses the body of
  `f` (either an equation reduction or a closed call). Passing
  `-Werror=missing-body-imports` gives the strict accept/reject behavior of the
  thesis.
- **Reason:** The thesis rule becomes a default-on warning while keeping Idris 2
  and Lean 4 semantics, so ordinary imports like `import Prelude ((.))` still
  reduce in types.
- **Status:** Implemented
  ([`a34f8f4fda`](https://github.com/TharkunAB/dependent-ghc/commit/a34f8f4fda)). See
  `Note [Exporting function bodies]` in `GHC.Tc.Gen.SourceTable`.
- **Scope for improvement:** Strict narrowing (making `import M (f)` hide the
  body of `f`) requires a per-module gate on family reduction and measured +2.0%
  allocation on the 43-module PLFH corpus (+0.2% on `dependent-base`, +0.15% on
  `parsec`).

Importing plain `plus` without `(..)` still reduces `plus (Succ Zero) n` to
`Succ n`, and triggers the yellow **`Warning ⚠`** (`GHC-52962`,
`-Wmissing-body-imports`). Click **Edit** and add `-Werror=missing-body-imports`
to reject it as an error:

```haskell
{-# LANGUAGE DependentTypes #-}
module B2MissingBodyImportWarn where

import Data.Type.Equality ((:~:) (Refl))
-- Plain import `plus` reduces, but warns with [GHC-52962] [-Wmissing-body-imports].
import PLFH.Part1.Naturals (Nat (..), plus)

stillReduces :: foreach (n :: Nat) -> plus (Succ Zero) n :~: Succ n
stillReduces _ = Refl
```

Importing `plus (..)` clears the warning completely:

```haskell
{-# LANGUAGE DependentTypes #-}
module B2WithBodyImport where

import Data.Type.Equality ((:~:) (Refl))
import PLFH.Part1.Naturals (Nat (..), plus (..))

reducesCleanly :: foreach (n :: Nat) -> plus (Succ Zero) n :~: Succ n
reducesCleanly _ = Refl
```

### B3. An exported body that uses a hidden name {#b3}

<p class="ambig-meta"><span class="ambig-status ambig-status--implemented">Implemented (-Wexported-body-uses-withheld)</span></p>

- **Sources:** The thesis does not discuss this case. Idris 2 specifies:
  *"`public export` definitions cannot use `private` or `export` names"*.
  Lean 4 specifies: *"No information from the private scope can be used in the
  public scope"*.
- **Resolution:** `f (..)` exports the implementation of `f` together with the
  unexported local helpers it uses, so an unexported helper keeps its body. A
  default-on warning, **`-Wexported-body-uses-withheld`** (`GHC-52961`), fires
  in a `-XDependentTypes` module with an export list when a published body uses
  a function `g` whose body is **withheld**: either a local `g` exported only as
  `g` (without `(..)`), or an imported `g` whose defining module withholds its
  body. Importers cannot reduce a call of `f` past `g`.
- **Reason:** This follows the thesis (*"`f (..)` also includes `pred`'s
  implementation"*) while warning where Idris 2 and Lean 4 reject. Passing
  `-Werror=exported-body-uses-withheld` enforces the Idris 2 rule.
- **Status:** Implemented
  ([`544e9d83af`](https://github.com/TharkunAB/dependent-ghc/commit/544e9d83af)). See
  `withheldBodyUses` and `Note [Exporting function bodies]` in
  `GHC.Tc.Gen.SourceTable`.

Click **Check in GHCi (Wasm)** to see the yellow **`Warning ⚠`** (`GHC-52961`)
when `publicAddTwo (..)` calls `opaqueInc` (exported without `(..)`):

```haskell
{-# LANGUAGE DependentTypes #-}
module B3WithheldBodyWarn (publicAddTwo (..), opaqueInc) where

import Data.Nat.Dependent (Nat (..))

-- Exported without `(..)`: its body is withheld from importers.
opaqueInc :: Nat -> Nat
opaqueInc n = Succ n

-- Exported with `(..)`, but calls withheld `opaqueInc` -> [GHC-52961] warning.
publicAddTwo :: Nat -> Nat
publicAddTwo n = opaqueInc (opaqueInc n)
```

### B4. Instance methods {#b4}

<p class="ambig-meta"><span class="ambig-status ambig-status--implemented">Implemented</span></p>

- **Sources:** The thesis does not discuss this case. Haskell exports all
  instances. Lean 4 always exposes the body of an `instance`, and a single field
  can be marked `private`. The Idris 2 documentation does not discuss the
  visibility of implementations.
- **Resolution:** GHC publishes the body of an instance method in the same way
  as an item `f (..)`, matching Lean 4. The B3 warning
  (`-Wexported-body-uses-withheld`, `GHC-52961`) also covers instance method
  bodies that call a withheld function.
- **Reason:** Haskell has no syntax to hide one method of an instance.
- **Status:** Implemented.

```{.haskell .spec}
-- B4: Haskell exports every instance automatically. GHC publishes instance
-- method bodies like `f (..)` and warns with [GHC-52961] if a method uses a
-- withheld function such as `opaqueHelper`.
module B4Example (Box (..), opaqueHelper) where

opaqueHelper :: Nat -> Nat
opaqueHelper n = Succ n

instance MyClass Box where
  step x = opaqueHelper x  -- warns [-Wexported-body-uses-withheld]
```

### B5. Computation with a body that is not exported {#b5}

<p class="ambig-meta"><span class="ambig-status ambig-status--implemented">Implemented (WithheldBodyId)</span></p>

- **Sources:** Eisenberg's thesis states: *"hiding the implementation of `pred`
  would prevent an importing module from writing `safeTail`"*. Idris 2 uses an
  `export` definition only by its type. Lean 4 states that a constant without an
  exposed body *"cannot be unfolded"*.
- **Resolution:** An importer treats a call of `f` as a stuck type when the body
  of `f` is not exported. GHC also refuses to run the compiled code of `f` to
  evaluate a closed call.
- **Reason:** Without blocking closed evaluation, a closed call such as `f 4`
  would still reveal the hidden body of `f`.
- **Status:** Implemented
  ([`d6fb06cb38`](https://github.com/TharkunAB/dependent-ghc/commit/d6fb06cb38)). Open
  calls stay stuck, and `.hi` interfaces mark withheld functions without source
  tables with `WithheldBodyId` (interface tag 12) so closed type evaluation
  refuses to run their compiled code. See `Note [Exporting function bodies]` in
  `GHC.Tc.Gen.SourceTable`.

In [`PLFH.Part2.Untyped`](/untyped/), `weakenClosed` is exported without `(..)`.
An open call `weakenClosed @Zero t` stays stuck in importers and fails with
`GHC-83865` (just as closed calls to withheld functions such as `fiveAtRuntime`
in [B1](#b1) are also blocked):

```{.haskell .fail data-expect="GHC-83865"}
{-# LANGUAGE DependentTypes #-}
module B5OpenCallStuck where

import Data.Type.Equality ((:~:) (Refl))
import Data.Nat.Dependent (Nat (..))
import PLFH.Part2.Untyped (UTerm (..), weakenClosed)

-- PLFH.Part2.Untyped exports `weakenClosed` without `(..)`.
openStuck :: foreach (t :: UTerm Zero) -> weakenClosed @Zero t :~: t
openStuck _ = Refl
```

### B6. Bodies of functions from modules without `DependentTypes` {#b6}

<p class="ambig-meta"><span class="ambig-status ambig-status--implemented">Implemented (importer-side tables)</span></p>

- **Sources:** The Opt-In Principle of Proposal #378 (*"Users who do not opt
  into dependent types will not be affected by them"*), and Eisenberg's thesis
  (§4.4.6): writing `pred(..)` in an export list *"also includes `pred`'s
  implementation"*.
- **Resolution:** A module without `-XDependentTypes` writes **no source
  tables** into its interface unless `-fwrite-source-equations` is passed.
  Instead, a `-XDependentTypes` module that uses an imported function `f` in a
  type builds the source table of `f` on demand from the unfolding of `f` in the
  defining module's interface. For another package/unit, Core can also come from
  simplified Core (`-fwrite-if-simplified-core`); GHC builds the boot libraries
  with this flag so recursive functions like `map` have Core available. Because
  importers build tables from the defining module's Core, a re-export `f (..)`
  needs no table of its own.
- **Reason:** Non-`-XDependentTypes` modules emit stock interfaces, so body
  edits at `-O0` do not recompile importers. Unfoldings participate in the
  interface ABI hash, so body edits at `-O1` recompile importers that use the
  table.
- **Instance methods:** Importer-side certification builds method tables for
  imported instances (for example `fmap`, `bimap`, and `foldr`) directly from
  boot-library Core, without requiring `-fwrite-source-equations` on
  non-`-XDependentTypes` boot modules.
- **Status:** Implemented for function case tables and imported instance method
  tables
  ([`0524320841`](https://github.com/TharkunAB/dependent-ghc/commit/0524320841),
  [`e6f92b22c3`](https://github.com/TharkunAB/dependent-ghc/commit/e6f92b22c3),
  [`9ed1d8f0a0`](https://github.com/TharkunAB/dependent-ghc/commit/9ed1d8f0a0),
  [`d107faa42c`](https://github.com/TharkunAB/dependent-ghc/commit/d107faa42c)). See
  `Note [Source tables of imported functions]` in `GHC.Tc.Gen.ImportedTable`.

Here, `Prelude` is compiled without `-XDependentTypes`; GHC certifies `map` and
`foldr` on the importer side from the boot library's Core:

```haskell
{-# LANGUAGE DependentTypes, NoListTuplePuns #-}
module B6PreludeFromCore where

import Data.List (List)
import Data.Type.Equality ((:~:) (Refl))

-- Prelude is compiled without -XDependentTypes; GHC builds source tables on
-- demand from the boot library's simplified Core (-fwrite-if-simplified-core).
mapCons :: forall (f :: Bool -> Bool) (x :: Bool) (xs :: List Bool).
           map f (x : xs) :~: (f x : map f xs)
mapCons = Refl

foldrNil :: forall (f :: Bool -> Bool -> Bool) (z :: Bool).
            foldr f z [] :~: z
foldrNil = Refl
```

### B7. The `Fun` pattern in `Type.Reflection` and arrow matchability {#b7}

<p class="ambig-meta"><span class="ambig-status ambig-status--implemented">Implemented (7c2d11db93)</span> <span class="ambig-links">Roadmap: <a href="/roadmap/#dec-242">Unsaturated type families</a> &middot; <a href="https://github.com/ghc-proposals/ghc-proposals/blob/master/proposals/0242-unsaturated-type-families.rst">Proposal #242</a> &middot; <a href="https://gitlab.haskell.org/ghc/ghc/-/issues/23193">GHC #23193</a></span></p>

- **Sources:** Proposal `#242` separates unmatchable term function arrows (`U`,
  written `a -> b`) from matchable constructor kind arrows (`M`, written
  `a %M -> b`), but does not specify the signature or matching behavior of
  `Type.Reflection.Fun`. The Opt-In Principle of Proposal `#378` requires
  existing code without `-XDependentTypes` to keep working.
- **Resolution:** `Fun` keeps its stock `base` signature and contract: it
  matches only unrestricted unmatchable (`U`) function arrows and provides
  `fun ~~ (arg -> res)`. Its builder `Fun arg res` constructs a `U`/`Many`
  arrow directly. The `Fun'` pattern matches an unrestricted arrow of any
  matchability and exposes `TypeRep ma`. Code that inspects constructor kind
  arrows (`M`) or arrows of arbitrary matchability uses `Fun'` (for example
  `Data.Typeable.funResultTy` and test `T19288`).
- **Reason:** Broad `Fun` (with existential `ma`) broke stock Haskell code that
  matches `Fun arg res` to apply a function (`f x`) and broke unannotated
  `Fun arg res` builder expressions. Narrow `U`-only `Fun` plus `Fun'`
  preserves stock `base` compatibility (symmetric with `App`/`App'` and
  `LinearTypes`, where `Fun` matches only `Many` arrows) and lets GHC warn via
  `-Woverlapping-patterns` when a static `M` arrow is matched against `Fun`.
- **Status:** Implemented
  ([`7c2d11db93`](https://github.com/TharkunAB/dependent-ghc/commit/7c2d11db93)).
  See [R1](#r1) and `Note [Matchability in reflection]` in
  `GHC.Internal.Data.Typeable.Internal`.

---

## C. Constructor telescopes

### C1. Equalities and type binders after retained fields {#c1}

<p class="ambig-meta"><span class="ambig-status ambig-status--implemented">Implemented (issue #6 + telescope binders)</span> <span class="ambig-links">Roadmap: <a href="/roadmap/#dec-c1c3">Nested quantification in GADTs</a> &middot; <a href="https://ghc.serokell.io/dh#nested-quantification-in-gadts">Serokell card</a> &middot; <a href="https://github.com/ghc-proposals/ghc-proposals/blob/master/proposals/0402-gadt-syntax.rst">Proposal #402</a> &middot; <a href="https://gitlab.haskell.org/ghc/ghc/-/issues/18389">GHC #18389</a>, <a href="https://gitlab.haskell.org/ghc/ghc/-/issues/27425">#27425</a>, <a href="https://gitlab.haskell.org/ghc/ghc/-/issues/27426">#27426</a></span></p>

- **Sources:** Eisenberg's thesis (§3.1) uses constructors with *"an equality
  constraint after a runtime argument"*, such as
  `Stepped :: Π (e' :: Expr '[] ty) → ('eval e ∼ 'eval e') ⇒ StepResult e`,
  and states that *"generalizing this form poses no real difficulty"*. In Pico
  (thesis §5), *"later binders may depend on earlier ones"*. In the ICFP 2017
  core language, a coercion abstraction can occur under a relevant abstraction.
  Proposal #402 permits *"a free order of quantifiers"*.
- **Resolution:** A constructor with a `foreach` field accepts `(~)`, `(~~)`,
  and ordinary class constraints after and between its fields, combined with
  prefix contexts or prefix existential type variables, plus `forall` type
  binders (both invisible existential `forall b.` and required `forall b ->`)
  after and between its fields. Later binders and constraints can mention
  earlier fields and prefix type variables. Type patterns bind an invisible
  binder at its position (`MkIx n @t q`), including with a kind signature that
  mentions an earlier field (`MkIx n @(t :: Tag n) q`). The worker binds prefix
  existentials and dictionaries before the fields, takes each post-field
  coercion or class dictionary at its position in the telescope, and pattern
  matching brings each group into scope as Givens at its position.
- **Reason:** Equalities, class constraints, and dependent kind binders can
  mention earlier fields, so they must appear after those fields in the
  telescope. Coercions carry no runtime representation; class dictionaries are
  ordinary lazy dictionary fields.
- **Status:** Implemented (including passing constructed indices such as
  `Succ Zero` through CorePrep at `-O0` and `-O2`, strictness bangs `!` /
  `-XStrictData`, multi-index GADT branches, in-scope retained indices in kind
  signatures, and `UNPACK` / `-funbox-small-strict-fields` on ordinary strict
  fields). A late type variable can now index the result when the result
  equality preserves the index's kind (`LateConstructorResult`,
  `HasochismOrderedMerge` per [Hasochism §4](https://personal.cis.strath.ac.uk/conor.mcbride/pub/hasochism.pdf#page=5);
  a refinement that changes the index's kind is rejected). Remaining
  boundaries: implicit parameters and non-class constraint variables are
  rejected in post-field contexts, and `UNPACK` on retained `foreach` fields,
  payloads with index-dependent product fields or post-field binders, and
  equality-bearing fields stays boxed. Template Haskell reifies telescope
  constructors as quotes (strict/unpacked fields after a telescope binder are
  not reified yet).

### C2. A result index computed from a retained field {#c2}

<p class="ambig-meta"><span class="ambig-status ambig-status--implemented">Implemented</span></p>

- **Sources:** Stock GHC accepts the singleton form
  `SNat z -> Cmp m (Plus m (S z))`.
- **Resolution:** A constructor result argument can be any type mentioning the
  retained fields, such as `Cmp m (plus m (Succ z))`. GHC introduces a fresh
  parameter and the equality `n ~ plus m (Succ z)`, just as for an ordinary
  GADT.
- **Reason:** Parity with stock GHC. Matching yields the equality without
  forcing the field to be inverted from the index.
- **Status:** Implemented
  ([`037afa04e8`](https://github.com/TharkunAB/dependent-ghc/commit/037afa04e8)).

### C3. Promotion of a constructor with a post-field telescope {#c3}

<p class="ambig-meta"><span class="ambig-status ambig-status--implemented">Implemented (Wave 10, see L1)</span></p>

- **Resolution:** GHC promotes retained constructors with post-field type or
  nominal equality binders (`dcTeleBndrs`) and retained constructors with a
  result equality (`dcEqSpec`) via inferred phantom `CoVar` binders. Constructors
  with prefix contexts or post-field class constraints stay unpromotable under
  GHC Proposal `#547`. See [L1](#l1).

Both **C1** (equality contexts and required `forall b ->` binders after a
`foreach` field) and **C2** (computed result index) compile and run live in
WebAssembly GHCi:

```haskell
{-# LANGUAGE DependentTypes #-}
module C1C2Telescopes where

import Data.Nat.Dependent (Nat (..), plus (..))

-- C1: equality context placed after a retained foreach field (issue #6).
data Cmp (m :: Nat) (n :: Nat) where
  LTNat :: foreach (z :: Nat) -> (n ~ plus m (Succ z)) => Cmp m n

ltZeroTwo :: Cmp Zero (Succ (Succ Zero))
ltZeroTwo = LTNat (Succ Zero)

-- Pattern matching on LTNat brings `n ~ plus m (Succ z)` into scope as a Given:
withDiff :: Cmp m n -> (foreach (z :: Nat) -> (n ~ plus m (Succ z)) => r) -> r
withDiff (LTNat z) k = k z

-- C1 (telescope binder): required forall after a retained field.
data Witness where
  MkW :: foreach (n :: Nat) -> forall b -> b -> Witness

sampleW :: Witness
sampleW = MkW Zero Int 42

-- C2: result index computed directly from the retained field.
data CmpA (m :: Nat) (n :: Nat) where
  LTNatA :: foreach (z :: Nat) -> CmpA m (plus m (Succ z))

ltZeroTwoA :: CmpA Zero (Succ (Succ Zero))
ltZeroTwoA = LTNatA (Succ Zero)
```

### C4. Dependent record projections and multi-constructor dependent sums {#c4}

<p class="ambig-meta"><span class="ambig-status ambig-status--implemented">Implemented (Wave 9a)</span> <span class="ambig-links">Roadmap: <a href="/roadmap/#dec-c4">Dependent sums</a> &middot; <a href="https://ghc.serokell.io/dh#dependent-sums">Serokell card</a> &middot; <a href="https://github.com/ghc-proposals/ghc-proposals/blob/master/proposals/0282-record-dot-syntax.rst">Proposal #282</a> &middot; <a href="https://github.com/ghc-proposals/ghc-proposals/blob/master/proposals/0583-hasfield-redesign.rst">Proposal #583</a></span></p>

- **Resolution:** Dependent record sums support single dot projections
  (`r.letters`), `let`-bound dot receivers without type signatures
  (`let i = b.inner in vlen i.letters`), nested dot projections
  (`b.inner.letters`), and multi-constructor records sharing dependent fields
  and record updates.
- **Boundaries:**
  - `let`-bound dot receivers must be non-cyclic.
  - Custom user `HasField` instances keep precedence over dependent selector
    rewriting.
  - `UNPACK` pragmas work on ordinary strict fields of retained constructors
    and on product payload types whose own fields are independent of earlier
    retained indices when the outer constructor has no post-field telescope
    (for example `CountedPayload n` unpacking an `Int#` at `-O2`,
    `UnpackRetainedCon`). Retained `foreach` fields, payloads with
    index-dependent product fields or references to post-field binders, and
    equality-bearing strict fields such as `!(a :~: b)` stay boxed (`!` and
    `-XStrictData` work; see [C1](#c1)).

Both `let`-bound and nested dependent dot projections compile and run live in
WebAssembly GHCi:

```haskell
{-# LANGUAGE DependentTypes, OverloadedRecordDot #-}
module C4NestedDot where

import Data.Nat.Dependent (Nat (..))
import Data.Vec.Dependent (Vec (..))

data Inner = MkInner { count :: Nat, letters :: Vec Char count }
data Outer = MkOuter { inner :: Inner }

vlen :: forall (n :: Nat). Vec Char n -> Nat
vlen VNil        = Zero
vlen (VCons _ v) = Succ (vlen v)

nestedLen :: Outer -> Nat
nestedLen b = vlen b.inner.letters

letDotLen :: Outer -> Nat
letDotLen b = let i = b.inner in vlen i.letters

sampleOuter :: Outer
sampleOuter = MkOuter (MkInner (Succ (Succ Zero)) (VCons 'a' (VCons 'b' VNil)))
```

### C5. Promotion of a data family instance constructor {#c5}

<p class="ambig-meta"><span class="ambig-status ambig-status--implemented">Implemented (Wave 18)</span> <span class="ambig-links">Roadmap: <a href="/roadmap/#closed-cards">Data family promotion</a> &middot; <a href="https://github.com/ghc-proposals/ghc-proposals/blob/master/proposals/0547-no-constraints-in-kinds.rst">Proposal #547</a></span></p>

- **Resolution:** Promoted data family instance constructors carry the public
  family application as their result kind, supporting poly-kinded instances,
  unlifted instances, and representation-polymorphic newtypes. Retained
  instance constructors can have existential binders, erased binders or nominal
  equalities after a field, and GADT result refinements.
- **Boundary:** The `DependentTypes` exception to Proposal #547 for post-field
  nominal equalities also applies to data family constructors, while written
  class constraints and prefix contexts remain unpromotable. Promoted
  positional telescopes require lazy fields; runtime constructors can still
  unpack strict indexed products before or after a post-field binder
  (`NativeRetainedFamilyField`, `NativeRetainedFamilyResult`).

### C6. Source tables over a retained constructor telescope {#c6}

<p class="ambig-meta"><span class="ambig-status ambig-status--implemented">Implemented (240bbe92a7)</span> <span class="ambig-links">Roadmap: <a href="/roadmap/#closed-cards">Function promotion</a> &middot; <a href="https://github.com/ghc-proposals/ghc-proposals/blob/master/proposals/0378-dependent-type-design.rst">Proposal #378</a></span></p>

- **Resolution:** A large elimination can match a constructor with a retained
  field even when a later field type mentions that field (such as
  `MkD :: foreach (n :: Nat) -> Vec n Bool -> D`). Its source table reads the
  fields as a telescope (`dataConSourceTelescope`), supporting mixed ordinary
  and retained constructors as well as indexed domains. A finite character
  classifier (`GHC.Core.CharCase`) can return such a constructor with a GADT
  value in a field (`checkedPromoted`), and a function whose result type has
  such a constructor (`mkD :: Bool -> D`) receives its table from the indexed
  builder (`RetainedLargeElim`, `RetainedConFlatFields`, `RetainedConResult`).

### C7. A constructor with a fixed result index in a source table {#c7}

<p class="ambig-meta"><span class="ambig-status ambig-status--implemented">Implemented (240bbe92a7)</span> <span class="ambig-links">Roadmap: <a href="/roadmap/#closed-cards">Function promotion</a></span></p>

- **Resolution:** A function whose body applies a GADT constructor with a fixed
  result index (such as `TVar :: Nat -> Tm STy` in `mkVar y = TVar y`) receives
  the equation `mkVar y = 'TVar y`, recovering user type variables by matching
  the original constructor result type against the function result type (with
  nominal, reflexive proofs on worker applications; `GadtFixedIndexTable`).
- **Boundary:** Constructors with a strict field, a context, or a retained
  field, and data family instance constructors, do not produce equations in
  this form (`GadtFixedIndexStrictFail`).

### C8. A visible `foreach` argument in a source table {#c8}

<p class="ambig-meta"><span class="ambig-status ambig-status--implemented">Implemented (240bbe92a7)</span> <span class="ambig-links">Roadmap: <a href="/roadmap/#closed-cards">Dependent products</a></span></p>

- **Resolution:** A function with a visible `foreach` argument such as
  `pick :: foreach (s :: Sort) -> Repl -> Tm s` receives an indexed source table
  `T:pick :: forall (s :: Sort) -> Repl -> Tm s` whose required binder replaces
  the `foreach` binder in later types (`ForeachResultIndexTable`).
- **Boundary:** A later argument mentioning the `foreach` binder, an unused
  `foreach` binder, or an ordinary function calling such a table does not yet
  produce a table.

### C9. Rows from desugared Core for a late indexed table {#c9}

<p class="ambig-meta"><span class="ambig-status ambig-status--implemented">Implemented (240bbe92a7)</span> <span class="ambig-links">Roadmap: <a href="/roadmap/#closed-cards">Open term evaluator</a></span></p>

- **Resolution:** A late indexed table (whose defining module never mentions
  the owner in a type) compiles the owner's final Core and falls back to
  desugared rows when the final RHS fails to compile to rows under the same
  soundness conditions as early tables (no HPC, no Core/late plugin, and no
  active local rewrite rule on the owner or a reachable helper). If final Core
  compiles to different rows (for example after CSE aliasing), the owner gets
  no table (`DesugaredRowsTable`, `DesugaredRowsNested`, `DesugaredRowsCse`,
  `DesugaredRowsRuleFail`, `RetainedSortPick`).

### C10. A dependent match on a type with retained constructors {#c10}

<p class="ambig-meta"><span class="ambig-status ambig-status--implemented">Implemented (d55a163b67 / c7d5574bd0)</span> <span class="ambig-links">Roadmap: <a href="/roadmap/#closed-cards">Dependent products</a> &middot; <a href="https://github.com/ghc-proposals/ghc-proposals/blob/master/proposals/0378-dependent-type-design.rst">Proposal #378</a></span></p>

- **Resolution:** Matching on a datatype mixing ordinary and retained
  constructors (such as `Con :: foreach (k :: Nat) -> Args (arity k) n -> Tm n`,
  post-field nominal equalities `(s ~ sortOf o) =>`, or homogeneous
  retained-result `EqSpec` constructors `Tm (sortOf o)`) gives each `case`
  branch and `foreach` function equation the Given `t ~ 'C ...`, and the same
  shapes work when passed directly as retained call arguments (reusing
  `IfaceGeneralIndexedCon`). GHC reuses opaque branch evidence and existing
  interface tags, checks later field types with earlier retained fields,
  threads interleaved post-field equality coercions, and casts homogeneous
  retained-result `EqSpec` branches by the inverse lifted result equality
  (`Note [Opaque evidence for retained constructors]` in `GHC.Core.DataCon`).
- **Boundary:** Retained constructors with late type binders, class-dictionary
  constraints, existentials, heterogeneous transported result proofs, or
  strict, unpacked, or unlifted fields do not supply the branch Given or
  construct a retained call argument.

### C11. A large elimination over an indexed datatype {#c11}

GHC uses the constructor pattern's equalities to refine each source-table row.
It omits impossible rows and keeps the source match order. If an expansion
over strict fields needs more than 256 rows, GHC declines the table.
[Implementation notes](https://github.com/TharkunAB/dependent-ghc/blob/1c05063e19c8c226d3cdc0df62a80ebe7e111feb/docs/dependent-haskell/IMPLEMENTATION-NOTES.md#c11-a-large-elimination-over-an-indexed-datatype)

---

## E. Extensions

### E1. `DependentTypes` and list and tuple puns {#e1}

<p class="ambig-meta"><span class="ambig-status ambig-status--implemented">Implemented</span> <span class="ambig-links">Roadmap: <a href="/roadmap/#dec-e1">No list or tuple puns</a> &middot; <a href="https://ghc.serokell.io/dh#no-list-or-tuple-puns">Serokell card</a> &middot; <a href="https://github.com/ghc-proposals/ghc-proposals/blob/master/proposals/0475-tuple-syntax.rst">Proposal #475</a> &middot; <a href="https://gitlab.haskell.org/ghc/ghc/-/issues/27180">GHC #27180</a></span></p>

- **Sources:** Proposal #378 is silent on whether `-XDependentTypes` implies
  `NoListTuplePuns` (GHC Proposal #475); it says only that *"DH programmers may
  find it convenient to avoid punning"*.
- **Resolution:** `-XDependentTypes` does **not** imply `NoListTuplePuns`. A
  module that writes lists or tuples as values in types enables
  `NoListTuplePuns` itself, or uses promoted ticked forms `'[x, y]` and
  `'(x, y)`.
- **Reason:** Consistency and least surprise. No other implied extension
  changes how existing Haskell code parses, so adding `-XDependentTypes` to a
  package keeps ordinary signatures such as `main :: IO ()`, `[a]`, and
  `(a, b)` working unchanged.
- **Status:** Implemented
  ([`6df04e1a00`](https://github.com/TharkunAB/dependent-ghc/commit/6df04e1a00)).

Ordinary `IO ()`, `[Int]`, and `(Int, Bool)` compile under `-XDependentTypes`
alone without needing `ListTuplePuns`:

```haskell
{-# LANGUAGE DependentTypes #-}
module E1ListTuplePuns where

import Data.Nat.Dependent (Nat (..), plus (..))
import Data.Type.Equality ((:~:) (Refl))

main :: IO ()
main = pure ()

ordinaryTypes :: [Int] -> (Int, Bool)
ordinaryTypes xs = (length xs, null xs)

dependentProof :: foreach (n :: Nat) -> plus Zero n :~: n
dependentProof _ = Refl
```

### E2. Deprecation of `-XCUSKs` {#e2}

<p class="ambig-meta"><span class="ambig-status ambig-status--implemented">Implemented (Wave 9a)</span> <span class="ambig-links">Roadmap: <a href="/roadmap/#dec-cusks">Deprecate CUSKs</a> &middot; <a href="https://ghc.serokell.io/dh#deprecate-cusks">Serokell card</a> &middot; <a href="https://github.com/ghc-proposals/ghc-proposals/blob/master/proposals/0054-kind-signatures.rst">Proposal #54</a> &middot; <a href="https://gitlab.haskell.org/ghc/ghc/-/issues/12928">GHC #12928</a></span></p>

- **Resolution:** Enabling `-XCUSKs` emits a deprecation warning pointing to
  `-XStandaloneKindSignatures`, while `-XNoCUSKs` stays silent and `-Wcusks` is
  part of `-Wcompat`.
- **Boundary:** Deprecation warns without removing CUSKs. `Haskell98` and
  `Haskell2010` keep `CUSKs` on for backward compatibility, while `GHC2021`,
  `GHC2024`, and `DependentTypes` keep `CUSKs` off.

Click **Check in GHCi (Wasm)** to see the yellow **`Warning ⚠`** on `-XCUSKs`:

```haskell
{-# LANGUAGE CUSKs #-}
module E2DeprecateCusksWarn where

import Data.Kind (Type)

data Box (a :: Type) = MkBox a
```

### E3. Syntactic unification and index unification boundaries {#e3}

<p class="ambig-meta"><span class="ambig-status ambig-status--partly">Partial (Waves 9a + 13–15)</span> <span class="ambig-links">Roadmap: <a href="/roadmap/#dec-ast">Syntactic unification</a> &middot; <a href="https://ghc.serokell.io/dh#syntactic-unification">Serokell card</a> &middot; <a href="https://gitlab.haskell.org/ghc/ghc/-/issues/25121">GHC #25121</a>, <a href="https://gitlab.haskell.org/ghc/ghc/-/issues/24159">#24159</a></span></p>

- **Resolution:** Surface term syntax accepts `Int -> Bool`, `foreach`, and `∏`
  as type arguments (`T2T`), and structural index unification works across
  retained indices, promoted constructors, and opaque `TermVarTy` constants
  (including imported 0-ary constants). For nominal wanted equalities, GHC can
  solve an unmatchable function metavariable applied to distinct, locally bound
  variables (checking scope and occurrence before reusing an existing function
  or building a closed type family), and can contract a forwarding lambda with
  a captured function (`\a b -> f a b` when `f` has the same kind and receives
  all remaining binders in order).
- **Boundaries:**
  - `exists` and `some` remain ordinary identifiers in term syntax (preserving
    `Control.Applicative.some`) and require the `type` herald there.
  - A type written outside an argument position (such as `f x = Int -> Int`)
    remains a parse error per upstream grammar design (`#24159`), and `HsExpr`
    and `HsType` remain separate internal ASTs (`#25121`).
  - The solver leaves repeated and non-variable pattern arguments unresolved by
    the Miller step and has no general flex-flex procedure for different
    metavariable applications. Call reduction uses the open-term and
    closed-term evaluators.

### E4. Promoted unboxed-sum arm syntax {#e4}

<p class="ambig-meta"><span class="ambig-status ambig-status--implemented">Implemented (Wave 18)</span> <span class="ambig-links">Roadmap: <a href="/roadmap/#closed-cards">Promote unboxed types</a> &middot; See also: <a href="#l8">L8</a></span></p>

- **Resolution:** With `-XDependentTypes` and `-XUnboxedSums`, promoted unboxed
  sum arms use the expression spelling `(# x | #)` or `(# | y #)` in types,
  Template Haskell, and interfaces. The renamer builds an application of the
  corresponding promoted built-in constructor while leaving ordinary sum types
  unchanged when `-XDependentTypes` is disabled (`NativePromotedUnboxedSumIface`).

### E5. Logical equality and dependent binders {#e5}

<p class="ambig-meta"><span class="ambig-status ambig-status--partly">Experimental (bc432e45a7)</span> <span class="ambig-links">See also: <a href="/system-de/">System DE &amp; Logical Types</a> &middot; <a href="#t3">T3</a> &middot; <a href="#x7">X7</a></span></p>

- **Sources:** The [`-XLogicalTypes` proposal](https://github.com/TharkunAB/dependent-ghc/blob/dependent-haskell/docs/dependent-haskell/specs/logical-equality.rst)
  and Liu &amp; Weirich's [System DE](https://doi.org/10.1145/3607852)
  distinguish logical (`%L`) from programmatic (`%P`) arguments. Proposal #378
  leaves equality reflection open.
- **Resolution:** Enable `-XLogicalTypes` (which implies `-XModifiers`,
  independent of `-XDependentTypes`) to write `%L`/`%P` termination modes or
  call `GHC.TerminationMode.reflectEq`. Combining `%L` with a retained `foreach`
  binder requires `-XDependentTypes` as well. With `LogicalTypes` alone,
  unannotated binders stay programmatic. The `Logical` extension defaults
  ordinary arrows to `%L`. Interfaces record modes so clients must satisfy
  `%L` obligations even without `-XLogicalTypes` enabled. A saturated unary
  call can observe a runtime Boolean under the [programmatic caller rule](/system-de/#runtime-bool).
  An ordinary `case` on
  `Refl` preserves normal lazy demand; only `reflectEq` (with
  `-fchecked-native-nat-transport` on the experimental native producer) requests
  checked reflection. See [System DE &amp; Logical Types](/system-de/)
  (including the experimental correctness disclaimer).

Click **Check in GHCi (Wasm)** to verify logical mode forwarding, and
**Verify Failure (Wasm)** to see GHC reject a programmatic argument in a
checked `Logical` declaration (`GHC-89317`).

```haskell
{-# LANGUAGE LogicalTypes #-}
module AmbigE5Pass where

truth :: Bool %L -> Bool
truth x = if x then True else False

forward :: Bool %L -> Bool
forward x = truth x

demoE5 :: (Bool, Bool)
demoE5 = (truth True, forward False)
```

```{.haskell .fail data-expect="GHC-89317" data-no-proof-search="1"}
{-# LANGUAGE Logical #-}
module AmbigE5Fail where

truth :: Bool -> Bool
truth x = if x then True else False

badCall :: Bool %P -> Bool
badCall x = truth x
```

---

## T. Termination of functions in types

GHC uses the equations of a function in types only when its certifier accepts
the function, including a termination proof. The entries below record what GHC
does without a proof and how a user asserts termination (see the options summary
on [Roadmap Status: Function promotion](/roadmap/#dec-t1t2) and
[Serokell card](https://ghc.serokell.io/dh#function-promotion)).

### T1. A function without a termination proof {#t1}

<p class="ambig-meta"><span class="ambig-status ambig-status--implemented">Implemented (default)</span></p>

- **Sources:** GHC Proposal #378 (§4.6) makes an unreduced term in a type a
  skolem *"equal only to itself"* with no termination requirement. Eisenberg's
  thesis (§4.4.7) relies on the reduction-depth limit. Lean 4 accepts a
  `partial def` without unfolding it in types. Agda rejects non-terminating
  definitions unless marked terminating.
- **Resolution:** A function that size-change termination cannot prove keeps
  its runtime meaning and stays **opaque in types**. A call of it in a type is
  equal only to itself, matching Lean 4's `partial def`. GHC does not reject
  the function.
- **Reason:** Satisfies Proposal #378 with no user action; opaque calls add no
  equalities, preserving soundness. See
  `Note [Fallback for uncertified local source functions]` in
  `GHC.Tc.Gen.SourceTable`.
- **Status:** Implemented (default).

Here, `countDown` recurses on `minus n Zero` rather than a syntactic subterm, so
size-change termination cannot prove it terminates and `countDown (Succ n)`
stays opaque in types (`GHC-83865`):

```{.haskell .fail data-expect="GHC-83865"}
{-# LANGUAGE DependentTypes #-}
module T1OpaqueWithoutProof where

import Data.Nat.Dependent (Nat (..), minus (..))
import Data.Type.Equality ((:~:) (Refl))

-- Recurses on `minus n Zero` (not a syntactic subterm): compiles at runtime,
-- stays opaque in types under T1.
countDown :: Nat -> Nat
countDown Zero     = Zero
countDown (Succ n) = countDown (minus n Zero)

opaqueStuck :: foreach (n :: Nat) -> countDown (Succ n) :~: countDown (minus n Zero)
opaqueStuck _ = Refl
```

### T2. The `TERMINATING` pragma {#t2}

<p class="ambig-meta"><span class="ambig-status ambig-status--implemented">Implemented</span></p>

- **Sources:** Eisenberg's thesis (§4.4.7): *"GHC counts reduction steps and
  halts with an error message if the count gets too high"*. Agda provides
  `{-# TERMINATING #-}` to skip the termination checker.
- **Resolution:** Under `-XDependentTypes`, `{-# TERMINATING f #-}` on a
  top-level function `f` publishes the checked equations of `f` without running
  the size-change termination check. Type-level reduction then relies on
  `-freduction-depth` so a false assertion stops with a reduction-stack
  overflow rather than hanging. All other certifier checks (complete
  constructor splits, apartness) still apply. For a mutual group, every member
  needs the pragma.
- **Soundness and totality:** Consistency does not depend on termination
  because rows come from complete, pairwise-apart constructor splits. The
  pragma is allowed under Safe Haskell (like `UndecidableInstances`). The
  advisory totality report classifies an asserted function (with no other
  totality failure) and its callers as `total assuming TERMINATING`, listing
  the assumed functions transitively. `-Wnon-total-bindings` and `-Wnon-total`
  accept these bindings, while the standalone audit flag `-Wterminating-pragmas`
  (`GHC-92843`) warns on each use so `-Werror=terminating-pragmas` enforces the
  pragma-free subset. Per-binding `{-# TOTAL f #-}` requires verified totality
  without `TERMINATING` assumptions, and `{-# PARTIAL f #-}` suppresses
  `-Wnon-total-bindings` on `f` while keeping `f` uncertified in types. Without
  `-XDependentTypes`, the lexer warns under `-Wunrecognised-pragmas` and ignores
  these pragmas.
- **Status:** Implemented in both certifiers (including mutual pairs such as
  `eval`/`apply` when every member carries the pragma;
  [`43f6eef884`](https://github.com/TharkunAB/dependent-ghc/commit/43f6eef884),
  [`24dd1aca2e`](https://github.com/TharkunAB/dependent-ghc/commit/24dd1aca2e),
  [`755497baf5`](https://github.com/TharkunAB/dependent-ghc/commit/755497baf5),
  [`7ee0fbb35e`](https://github.com/TharkunAB/dependent-ghc/commit/7ee0fbb35e)). See
  `Note [The TERMINATING pragma]` in `GHC.Tc.Gen.SourceTable`.

Adding `{-# TERMINATING countDown #-}` publishes the equations of `countDown`
so the exact same proof checks cleanly:

```haskell
{-# LANGUAGE DependentTypes #-}
module T2TerminatingPragma where

import Data.Nat.Dependent (Nat (..), minus (..))
import Data.Type.Equality ((:~:) (Refl))

-- T2: assert termination so GHC publishes checked equations.
{-# TERMINATING countDown #-}
countDown :: Nat -> Nat
countDown Zero     = Zero
countDown (Succ n) = countDown (minus n Zero)

stepReduces :: foreach (n :: Nat) -> countDown (Succ n) :~: countDown (minus n Zero)
stepReduces _ = Refl
```

### T3. Erasing a structural induction proof {#t3}

<p class="ambig-meta"><span class="ambig-status ambig-status--partly">Experimental (bc432e45a7)</span> <span class="ambig-links">See also: <a href="/system-de/">System DE &amp; Logical Types</a> &middot; <a href="#e5">E5</a> &middot; <a href="#x7">X7</a></span></p>

- **Question:** How can a library export a theorem at an erased index whose
  retained proof inspects the index, while separately compiled clients have no
  runtime copy of the index?
- **Resolution:** The experimental native producer (`-fchecked-native-nat-transport`)
  checks the retained source clauses and recursive calls; for branching
  datatypes (`Tree Bool`), it also invokes `GHC.Core.Lint.Induction` to verify
  the role, endpoints, and scope of each constructor branch coercion with
  per-field induction hypotheses and auxiliary checked lemmas before emitting a
  boxed `Refl` under a logical signature in `.hi`.
- **Scope:** Currently covers closed structural index kinds (`Nat`, `[Bool]`,
  `Tree Bool`) with total closed-family finite operands. See
  [System DE &amp; Logical Types](/system-de/).

### T4. A closed call that runs for a long time {#t4}

GHC runs a closed call in a type until it returns. After ten seconds GHC
prints a notice and continues. You can interrupt a call that does not return.
The browser has a separate time limit for the GHCi worker. See the [closed-call evaluation rules](https://github.com/TharkunAB/dependent-ghc/blob/1c05063e19c8c226d3cdc0df62a80ebe7e111feb/docs/dependent-haskell/IMPLEMENTATION-NOTES.md#t4-a-closed-call-that-runs-for-a-long-time).

---

## R. Runtime reflection

The entries below record where `Typeable` and `Type.Reflection` differ from
stock GHC because of arrow matchability and primitive `TyCon` module identity.

### R1. The `Fun` pattern and matchability {#r1}

<p class="ambig-meta"><span class="ambig-status ambig-status--implemented">Implemented (7c2d11db93)</span> <span class="ambig-links">Roadmap: <a href="/roadmap/#dec-242">Unsaturated type families</a> &middot; <a href="https://github.com/ghc-proposals/ghc-proposals/blob/master/proposals/0242-unsaturated-type-families.rst">Proposal #242</a> &middot; <a href="https://gitlab.haskell.org/ghc/ghc/-/issues/23193">GHC #23193</a></span></p>

- **Difference:** `Fun` in `Type.Reflection` matches only unrestricted
  unmatchable (`U`) function arrows (`fun ~~ (arg -> res)`). It does not match
  constructor kind arrows, which have matchability `M`. `Fun'` matches an
  unrestricted arrow of any matchability and exposes `TypeRep ma`.
- **Reason:** Keeping `Fun` at its stock `U`/`Many` signature preserves
  compatibility for dynamic function application and unannotated `Fun` builders,
  symmetric with `App`/`App'` and `LinearTypes`. Code that inspects constructor
  kind arrows (such as `Data.Typeable.funResultTy` and test `T19288`) uses
  `Fun'`.
- **Status:** Implemented
  ([`7c2d11db93`](https://github.com/TharkunAB/dependent-ghc/commit/7c2d11db93)).
  See [B7](#b7) and `Note [Matchability in reflection]` in
  `GHC.Internal.Data.Typeable.Internal`.

### R2. The module of a primitive type constructor {#r2}

<p class="ambig-meta"><span class="ambig-status ambig-status--implemented">Implemented (4f531ee824)</span></p>

- **Difference:** The `TyCon` of a primitive type such as `Int64#` or `TYPE`
  reports module `GHC.Internal.Prim`, whereas stock GHC reports
  `GHC.Internal.Types`.
- **Reason:** `GHC.Internal.Prim` defines these types and their fingerprints
  use it; storing a different module would change the fingerprint when a
  `TyCon` is read back from binary form.
- **Status:** Implemented
  ([`4f531ee824`](https://github.com/TharkunAB/dependent-ghc/commit/4f531ee824)). See
  `Note [Primitive Typeable module identity]` in `GHC.Tc.Instance.Typeable`.

Click **Check in GHCi (Wasm)** to test both `Fun` and `tyConModule` live (try
evaluating `arrowCheck` or `primMod` at the `ghci>` prompt):

```haskell
{-# LANGUAGE DependentTypes, MagicHash, TypeApplications #-}
module R1R2Reflection where

import GHC.Exts (Int64#)
import Type.Reflection

-- R1 / B7: `Fun` matches unrestricted `U` function arrows (providing `fun ~~ (arg -> res)`).
-- `Fun'` matches arrows of any matchability (`M` or `U`) and exposes `TypeRep ma`.
isFunArrow :: TypeRep a -> Bool
isFunArrow (Fun _ _) = True
isFunArrow _         = False

isAnyArrow :: TypeRep a -> Bool
isAnyArrow (Fun' _ _ _) = True
isAnyArrow _            = False

arrowCheck :: (Bool, Bool, Bool)
arrowCheck =
  ( isFunArrow (typeRep @(Int -> Bool))
  , isFunArrow (typeRep @Int)
  , isAnyArrow (typeRep @(Int -> Bool))
  )

-- R2: Primitive type constructors report module "GHC.Internal.Prim".
primMod :: String
primMod = tyConModule (typeRepTyCon (typeRep @Int64#))
```

---

## M. Matchability and coercion

### M1. Coercion between matchable and unmatchable function types {#m1}

<p class="ambig-meta"><span class="ambig-status ambig-status--implemented">Implemented (Proposal #242, 69f23f130f)</span> <span class="ambig-links">Roadmap: <a href="/roadmap/#dec-m1">Visibility coercions</a> &middot; <a href="https://ghc.serokell.io/dh#visibility-coercions">Serokell card</a> &middot; <a href="https://github.com/ghc-proposals/ghc-proposals/issues/558">Proposal #558</a> &middot; <a href="https://gitlab.haskell.org/ghc/ghc/-/issues/18863">GHC #18863</a>, <a href="https://gitlab.haskell.org/ghc/ghc/-/issues/22762">#22762</a></span></p>

- **Difference:** `Data.Coerce.coerce` rejects coercing an unmatchable function
  type (`U`) to a matchable one (`M`), even when the binder visibility differs
  only between invisible `forall t.` and visible `forall k ->` (`GHC-18872` in
  upstream test `CoerceToVDQ`).
- **Reason:** Under GHC Proposal #242, matchability equality in `ForAllCo` and
  `FunCo` is nominal even at `Representational` role (just like multiplicity).
  A data family kind fixes matchable `@M` arrows, while ordinary `forall t. t -> t`
  uses unmatchable `@U`, so solving `Coercible` requires `U ~N M`, which is
  false. Coercing to a visible `forall k ->` succeeds whenever both sides share
  `@U`.
- **Status:** Implemented
  ([`69f23f130f`](https://github.com/TharkunAB/dependent-ghc/commit/69f23f130f)).

Coercing `forall t. t -> t` to a visible `forall (k :: Type) -> @U (k %U -> k)`
compiles live when both sides share `@U`:

```haskell
{-# LANGUAGE DependentTypes, ImpredicativeTypes, TypeFamilies, UndecidableInstances #-}
module M1CoerceVDQUnmatchable where

import Data.Coerce (coerce)
import Data.Kind (Type)
import GHC.Matchability (U)

-- M1: coercing invisible `forall t.` to visible `forall k ->` succeeds when
-- both sides share unmatchable matchability `@U`.
type S0 = forall (k :: Type) -> @U (k %U -> k)

type family S0Inhabitant (k :: Type) (x :: k) :: k

type ArgKind :: Type -> Type
type family ArgKind a where
  ArgKind (_ (arg :: k)) = k

type S0Consumer :: S0 -> Type
newtype S0Consumer f = Con (f Type Bool)

type family S where
  S = ArgKind (S0Consumer S0Inhabitant)

coerceVisible :: S
coerceVisible = coerce @(forall t. t -> t) id
```

### M2. A matchable function at an unmatchable arrow {#m2}

<p class="ambig-meta"><span class="ambig-status ambig-status--implemented">Implemented (240bbe92a7)</span> <span class="ambig-links">Roadmap: <a href="/roadmap/#dec-242">Unsaturated type families</a> &middot; <a href="https://github.com/ghc-proposals/ghc-proposals/blob/master/proposals/0242-unsaturated-type-families.rst">Proposal #242</a></span></p>

- **Difference:** Proposal #242 has no subsumption between matchable (`M`) and
  unmatchable (`U`) arrows. GHC accepts a matchable function where an
  unmatchable arrow is expected in two places: a parameter of a promoted term
  function (`compM Fin Succ Zero`) and a visible argument of a promoted data
  constructor (`FNode S FLeaf`, where the field has type
  `foreach (g :: Nat -> Nat)`). The argument elaborates to a closed module-local
  eta family with unmatchable arrows, which acts as a type lambda root so a
  third module can equate identical types written in two modules. Ordinary type
  families and type synonyms keep Proposal #242's strict rule, and GHC always
  rejects `U` where `M` is expected (`Note [Matchability forgetfulness in
  visible type applications]` in `GHC.Tc.Gen.HsType`).
- **Reason:** Rule `Sub_Fun` of Eisenberg's thesis (§6.4.2) and Kiss et al.
  (ICFP 2019) justify eta-expanding a matchable constructor into an unmatchable
  function; going from `M` to `U` drops injectivity and generativity without
  adding assumptions.

### M3. A matchability in the kind of a datatype {#m3}

A datatype kind can quantify the matchability of an arrow in a parameter kind.
GHC infers it from the supplied argument when that argument determines it.
See the [defaults and retained-constructor boundary](https://github.com/TharkunAB/dependent-ghc/blob/1c05063e19c8c226d3cdc0df62a80ebe7e111feb/docs/dependent-haskell/IMPLEMENTATION-NOTES.md#m3-a-matchability-in-the-kind-of-a-datatype).

---

## P. Plugins

### P1. Type-evaluation plugins {#p1}

<p class="ambig-meta"><span class="ambig-status ambig-status--deviation">Fork extension (beyond #378) &middot; Waves 13–15, ba620f2897</span> <span class="ambig-links">See also: <a href="#x2">Fork extension X2</a> &middot; <a href="/core/">Dependent Core</a></span></p>

- **Resolution:** Under `-XDependentTypes`, `typeEvalPlugin` can offer a
  reduction for a saturated type family application after the built-in reducers
  stop. The solver tries the returned type within its reduction budget; a
  reflexive step leaves the expression unchanged.
- **Validation and soundness:** GHC checks the nominal role, endpoints, kind,
  and scope of the returned proof and type. The proof must be complete and
  retain its derivation. A named `PluginProv` records a trusted assertion whose
  equality the plugin author establishes.
- **Session and recompilation:** Hook state belongs to one module typechecking
  session. While hooks are active, the solver preserves plugin evidence when a
  hook accepts and keeps coercion zapping for native reductions when no hook
  accepts; the family-reduction cache stays active for ground reductions that
  do not visit a stuck family application so hook callbacks remain visible on
  stuck arguments. Recompilation tracks the resolved loaded plugin modules and
  their effective options in order. See `Note [Type-evaluation plugins]` in
  `GHC.Tc.Gen.OpenTypeEval` and
  `Note [Validating type-evaluation plugin evidence]` in `GHC.Core.Lint`
  (tests `TypeEvalPluginCase`, `EvalPluginMain`).

### P2. Totality-checking plugins (`totalityCheckPlugin`) {#p2}

<p class="ambig-meta"><span class="ambig-status ambig-status--deviation">Fork extension (beyond #378) &middot; Wave 17, hiVersion 84</span> <span class="ambig-links">See also: <a href="#x3">X3</a>, <a href="#x4">X4</a> &middot; <a href="/plugins/#refined">Plugins: Refined</a></span></p>

- **Fallback hook:** `Plugin.totalityCheckPlugin` (`GHC.Driver.Plugins`)
  installs a fallback checker (`TotalityCheckPlugin`, `TotalityCheckCtx`,
  `TotalityBinding`, `TotalityPluginResult`) for strongly connected components
  (SCCs) that GHC's built-in totality checker classifies as `UnknownTotality`.
  Plugins never override SCCs already classified as `Total`, `TotalAssuming`,
  or `NotTotal`.
- **Four-way `TotalityVerdict` and provenance (`hiVersion 84`):**
  - `VerdictTotal CoreTotalityProv` (`total`): verified by GHC's built-in
    coverage, strict-positivity, and SCT checks.
  - `VerdictTotal (PluginTotalityProv ps)` (`total (plugin [p1, ...])`):
    certified directly or transitively by one or more totality plugins (non-empty
    provenance label required; cannot forge `CoreTotalityProv`).
  - `VerdictTotalAssuming ns`: relies on explicit `TERMINATING` pragmas.
  - `VerdictNotTotal` (`PARTIAL`, unconditional bottom, or plugin refutation
    via `TotalityPluginNotTotal`) and `VerdictUnknown` (unverified SCT/coverage/
    branch-local failures or `TotalityPluginUnknown`).
- **Propagation & recompilation:** Plugin provenance propagates transitively
  across modules, satisfies `{-# TOTAL f #-}`, suppresses `-Wnon-total-bindings`,
  and permits `-ferase-total-proofs` erasure (matching `UnivCo (PluginProv _)`).
  Recompilation tracks active `totalityCheckPlugin` modules and options in order.

---

## L. Known limitations

The entries below track programs that the Dependent Haskell specification allows
but that `TharkunAB/dependent-ghc` does not yet accept, or accepts only in part.

### L1. Promotion of a constructor with a post-field telescope {#l1}

<p class="ambig-meta"><span class="ambig-status ambig-status--implemented">Implemented (Wave 10)</span> <span class="ambig-links">Roadmap: <a href="/roadmap/#dec-c1c3">Nested GADT quantification</a> &middot; <a href="https://github.com/ghc-proposals/ghc-proposals/blob/master/proposals/0547-no-constraints-in-kinds.rst">Proposal #547</a></span></p>

- **Former limit:** Constructors with a post-field equality context
  (`LTNat :: foreach (z :: Nat) -> (n ~ plus m (Succ z)) => Cmp m n`) or a
  single retained field with a computed result index could not be promoted.
- **Resolution:** GHC now promotes retained constructors with post-field type
  or nominal equality binders (`dcTeleBndrs`), retained constructors with a
  computed result equality (`dcEqSpec`), and constructors with several retained
  fields. Each post-field nominal equality becomes an inferred `CoVar` binder
  (`Phantom` role); type-level applications emit a Wanted nominal equality, and
  type-family LHS patterns bind a fresh pattern `CoVar` in `CoAxBranch.cab_cvs`.
- **Remaining boundary:** Constructors with prefix contexts, post-field
  **class** constraints (`Show a =>`), or strict positional fields remain
  unpromotable (see [Proposal `#547`](https://github.com/ghc-proposals/ghc-proposals/blob/master/proposals/0547-no-constraints-in-kinds.rst) and [L10](#l10)).

Promoting `LTNat` with a post-field nominal equality now compiles live in
WebAssembly GHCi:

```haskell
{-# LANGUAGE DependentTypes #-}
module L1PromoteFieldEqualityOk where

import Data.Nat.Dependent (Nat (..), plus (..))
import Data.Type.Equality ((:~:) (Refl))

-- C1 + C3/L1: post-field equality telescopes now promote cleanly!
data Cmp (m :: Nat) (n :: Nat) where
  LTNat :: foreach (z :: Nat) -> (n ~ plus m (Succ z)) => Cmp m n

goodPromote :: (LTNat Zero :: Cmp Zero (Succ Zero)) :~: LTNat Zero
goodPromote = Refl
```

### L2. A function that calls a function without a table {#l2}

<p class="ambig-meta"><span class="ambig-status ambig-status--implemented">Implemented (Wave 10, U:f)</span> <span class="ambig-links">Roadmap: <a href="/roadmap/#closed-cards">Function promotion</a> &middot; <a href="https://ghc.serokell.io/dh#function-promotion">Serokell card</a></span></p>

- **Former problem:** A function whose equation called a helper without checked
  equations (such as `stub = undefined`) received no table at all, so even
  equations that never touched `stub` stayed stuck.
- **Resolution:** `GHC.Tc.Gen.SourceTable.uninterpEquationTables` now publishes
  checked structural equations directly on the opaque head `U:f` (referencing
  uncertified callees via their opaque `U:g` families) without installing a
  `T:f` table. Closed calls still run `ClosedEval` first, and body withholding
  (`withholdSourceBodies`) still strips equations from `U:f` when the export
  list hides the body of `f`.

Even though the `Just` branch calls uncertified `fromInt` (which recurses on
`Int` and has no `T:fromInt` table), `orZero Nothing :~: Zero`, open
`orZero (Just k) :~: fromInt k`, and closed `orZero (Just 2) :~: 2` all reduce
live via `U:orZero`:

```haskell
{-# LANGUAGE DependentTypes #-}
module L2UninterpEquationsOk where

import Data.Nat.Dependent (Nat (..))
import Data.Type.Equality ((:~:) (Refl))

-- Uncertified recursion on Int (no T:fromInt table):
fromInt :: Int -> Nat
fromInt 0 = Zero
fromInt k = Succ (fromInt (k - 1))

orZero :: Maybe Int -> Nat
orZero Nothing  = Zero
orZero (Just k) = fromInt k

-- L2 (implemented): checked equations on `U:orZero` reduce both branches,
-- and closed calls still run ClosedEval first.
eqNothing :: orZero Nothing :~: Zero
eqNothing = Refl

eqJustRigid :: foreach (k :: Int) -> orZero (Just k) :~: fromInt k
eqJustRigid _ = Refl

eqJustClosed :: orZero (Just (2 :: Int)) :~: Succ (Succ Zero)
eqJustClosed = Refl
```

### L3. A call without checked equations as a retained argument {#l3}

<p class="ambig-meta"><span class="ambig-status ambig-status--implemented">Implemented (Wave 10, U:f)</span> <span class="ambig-links">Roadmap: <a href="/roadmap/#partial-cards">Dependent products</a> &middot; <a href="https://ghc.serokell.io/dh#dependent-products">Serokell card</a> &middot; <a href="https://github.com/ghc-proposals/ghc-proposals/blob/master/proposals/0378-dependent-type-design.rst">Proposal #378</a></span></p>

- **Former limit:** Passing an uncertified top-level call such as
  `vreplicate (fromInt k) 'x'` as a retained `foreach` argument failed with
  `GHC-83605`.
- **Resolution:** Under `-XDependentTypes`, a saturated call of a top-level
  function `g` without checked equations is accepted as a retained `foreach`
  argument with opaque index `U:g args` (`UninterpTableId`). Two distinct
  uncertified calls never unify, and body withholding (`WithheldBodyId`) stays
  preserved.

Passing `(fromInt k)` directly as a retained `foreach` argument now compiles
live in WebAssembly GHCi:

```haskell
{-# LANGUAGE DependentTypes #-}
module L3RetainedUncertifiedOk where

import Data.Nat.Dependent (Nat (..))
import Data.Vec.Dependent (Vec (..))

fromInt :: Int -> Nat
fromInt n
  | n <= 0    = Zero
  | otherwise = Succ (fromInt (n - 1))

vreplicate :: foreach (n :: Nat) -> a -> Vec a n
vreplicate Zero     _ = VNil
vreplicate (Succ k) x = VCons x (vreplicate k x)

-- L3 (implemented): saturated uncertified call `(fromInt k)` works as a retained argument via U:fromInt.
goodCall :: foreach (k :: Int) -> Vec Char (fromInt k)
goodCall k = vreplicate (fromInt k) 'x'
```

### L4. Prelude functions and user rewrite rules {#l4}

<p class="ambig-meta"><span class="ambig-status ambig-status--implemented">Implemented (boot + verified user rules)</span> <span class="ambig-links">Roadmap: <a href="/roadmap/#dec-l4">Open term evaluator</a> &middot; <a href="https://ghc.serokell.io/dh#open-term-evaluator">Serokell card</a> &middot; <a href="https://gitlab.haskell.org/ghc/ghc/-/issues/27413">GHC #27413</a></span></p>

- **Former limit:** With rewrite rules enabled (`-O1` and `-O2`), GHC previously
  refused proofs that used the equations of `Prelude` functions such as `map` or
  `(++)` (`GHC-83605`).
- **Resolution:** GHC trusts the rewrite rules of the GHC boot libraries (such
  as `base`) and also accepts user `RULES` pragmas whose left-hand and
  right-hand sides normalize to equivalent open Core expressions under
  `GHC.Core.OpenWhnf.openExprEqM` (including transitive RHS closure and
  exhaustive splitting on small finite datatypes such as `Bool`).
- **Still refused:** Unverified user `RULES` pragmas that can alter a call
  (such as `map f xs = []` or `double n = Succ (double n)`) remain refused with
  `GHC-83605`. See `Note [Equational verification of user rewrite rules]` in
  `GHC.Tc.Gen.SourceTable`.

Both `Prelude` equations compile live here (and natively at `-O1` and `-O2`
with rewrite rules enabled):

```haskell
{-# LANGUAGE DependentTypes, NoListTuplePuns #-}
module L4PreludeRewriteRules where

import Data.List (List)
import Data.Type.Equality ((:~:) (Refl))

-- L4 (resolved for boot rules): compiles at -O0, -O1, and -O2.
mapCons :: forall (f :: Bool -> Bool) (x :: Bool) (xs :: List Bool).
           map f (x : xs) :~: (f x : map f xs)
mapCons = Refl

appendCons :: foreach (x :: Bool) -> foreach (xs :: List Bool) -> foreach (ys :: List Bool) ->
              ((x : xs) ++ ys) :~: (x : (xs ++ ys))
appendCons _ _ _ = Refl
```

### L5. A class method with a dictionary from a constraint {#l5}

<p class="ambig-meta"><span class="ambig-status ambig-status--implemented">Implemented (Wave 10, ClassAppTy)</span> <span class="ambig-links">Roadmap: <a href="/roadmap/#partial-cards">Promote classes</a> &middot; <a href="https://ghc.serokell.io/dh#promote-classes">Serokell card</a></span></p>

- **Former limit:** Calling a polymorphic function whose type mentioned a class
  method (`g :: Size a => foreach (x :: a) -> Vec Char (size x) -> Int`) at a
  concrete argument (`g True v`) failed because `size @Bool $dSize True` stayed
  stuck.
- **Resolution:** `ClassAppTy` / `IfaceClassAppTy` support ground,
  polymorphic, constrained, and multi-parameter class instances, reducing class
  methods in types via certified instances and verified superclass dictionary
  projections. Checked unary methods can return boxed `I#` integer literals,
  support reordered specified and required class method headers
  (`NativePromotedClassHeader`, `NativeScopedRequiredHeader`), inspect
  same-module instances with superclass fields (`LocalOrdDefaults`), and refine
  rigid type arguments inside GADT equality branches before dictionary selection
  (`NativeScopedRigidHeader`). Curried scoped calls (`(==)`, `max`, `(<>)`;
  `NativeScopedBinary`) and polymorphic scoped methods (`fmap`;
  `NativeScopedHigher`) preserve abstract indices across interfaces.

Both the constrained polymorphic `g` and the concrete `Size Bool` call now
compile live in WebAssembly GHCi:

```haskell
{-# LANGUAGE DependentTypes #-}
module L5ClassMethodOk where

import Data.Nat.Dependent (Nat (..))
import Data.Vec.Dependent (Vec (..))

class Size a where
  size :: a -> Nat

instance Size Bool where
  size False = Zero
  size True  = Succ Zero

g :: Size a => foreach (x :: a) -> Vec Char (size x) -> Int
g _ _ = 0

-- L5 (implemented): constrained class method reduces cleanly at `Size Bool`.
goodMethod :: Vec Char (Succ Zero) -> Int
goodMethod v = g True v
```

### L6. Computation over numeric types and constants in types {#l6}

<p class="ambig-meta"><span class="ambig-status ambig-status--implemented">Implemented (Wave 9b + 10)</span> <span class="ambig-links">Roadmap: <a href="/roadmap/#dec-l6">Closed term evaluator</a> &middot; <a href="https://ghc.serokell.io/dh#closed-term-evaluator">Serokell card</a> &middot; <a href="https://github.com/ghc-proposals/ghc-proposals/pull/509">Proposal #509</a></span></p>

- **Former limit:** Functions over `Int`, `Word`, or `Integer` stayed stuck in
  types, and closed calls returning `Int` (such as `length [True, False, True]`)
  failed with `GHC-70565`.
- **Resolution:** The closed evaluator supports `Int`, `Word`, small and large
  `Integer` (`'IS`, `'IP`, `'IN`), `Double`, and `Float` values as arguments and
  results (including in lists), `fromIntegral`, numeral-first `List Int`
  equalities (`[2, 4, 6] :~: doubleAll [1, 2, 3]`), promoted string literals at
  kind `List Char` (`"abc"`), certified guard/`if` `Num` instances, bare and
  imported 0-ary top-level constants (`two :~: 2`, `addOne two :~: 3`,
  `double two`), `Num`-polymorphic specialization at `Natural`
  (`NaturalSpecialisedCall`), `NegativeLiteral` reduction at `Int`/`Word`/
  `Integer`/`Float`/`Double`, standalone overloaded strings (`pack` for `Text`),
  and calls of total functions returning dependent pairs (`DepPairInType`).
- **Still open / boundaries:** Specialization at a user `Num` instance stays
  unreduced (`GHC-70565`), because closed-call arguments require a literal of a
  supported kind.

Closed calls over `Int`, `Word`, small `Integer`, `length`, numeral-first
`List Int`, and `List Char` string literals all reduce live in WebAssembly GHCi:

```haskell
{-# LANGUAGE DependentTypes, NoListTuplePuns #-}
module L6IntClosedEval where

import Data.List (List)
import Data.Type.Equality ((:~:) (Refl))

addOne :: Int -> Int
addOne x = x + 1

incWord :: Word -> Word
incWord w = w + 1

addTen :: Integer -> Integer
addTen n = n + 10

doubleAll :: List Int -> List Int
doubleAll []       = []
doubleAll (x : xs) = (x + x) : doubleAll xs

-- L6 (resolved): closed calls over Int, Word, small Integer, List Int, and String reduce.
closedInt :: addOne 2 :~: 3
closedInt = Refl

closedWord :: incWord 4 :~: 5
closedWord = Refl

closedInteger :: addTen 32 :~: 42
closedInteger = Refl

closedLen :: length [True, False, True] :~: 3
closedLen = Refl

closedListInt :: [2, 4, 6] :~: doubleAll [1, 2, 3]
closedListInt = Refl

closedStr :: length ("abc" :: List Char) :~: 3
closedStr = Refl
```

### L7. Homogeneous equality {#l7}

<p class="ambig-meta"><span class="ambig-status ambig-status--implemented">Implemented (Wave 10, f167e34312)</span> <span class="ambig-links">Roadmap: <a href="/roadmap/#closed-cards">Homogeneous equality</a> &middot; <a href="/core/">Dependent Core</a> &middot; <a href="https://gitlab.haskell.org/ghc/ghc/-/issues/17368">GHC #17368</a></span></p>

- **Sources:** The ICFP 2017 specification paper uses homogeneous equality;
  upstream GHC tracks this in
  [GHC issue #17368](https://gitlab.haskell.org/ghc/ghc/-/issues/17368).
- **Resolution:** Wave 10 (`f167e34312`) made Core primitive equality (`~#`,
  `~R#`, `~P#`) homogeneous (`forall {k}. k -> k -> CONSTRAINT ZeroBitRep`),
  decoupled coercion equality/maps from `coercionType`, and enforced
  homogeneity in `GHC.Core.Lint`. See the formal rules in
  [Dependent Core](/core/).
- **Status:** Implemented and closed in `ROADMAP.md` (`45be2245ad`).

### L8. Unlifted kinds, primitive readback, and sized primitive type literals {#l8}

<p class="ambig-meta"><span class="ambig-status ambig-status--implemented">Implemented (Wave 18 + 433f7a2164)</span> <span class="ambig-links">Roadmap: <a href="/roadmap/#closed-cards">Promote unboxed types</a> &middot; See also: <a href="#e4">E4</a></span></p>

- **Resolution:** Under `-XDependentTypes`, closed family kind inference starts
  with a kind metavariable of sort `TYPE r` at unannotated parameters and
  results (defaulting unconstrained `r` to `LiftedRep`), inferring unlifted
  kinds over unboxed tuples, unboxed sums, and unlifted datatypes/newtypes
  (`RoadmapInferPromotedUnboxedKinds`). Open evaluation reads back primitive
  `Int#`, `Word#`, `Char#`, `Float#`, and `Double#` literals plus boxed `Float`
  and `Double` results including signed zero (`NativeOpenPrimitiveReadback`).
- **Sized primitive type literals (`433f7a2164`, `hiVersion 87`):** Under
  `-XDependentTypes` and `-XExtendedLiterals`, fixed-width sized primitive type
  literals (`Int8#`, `Int16#`, `Int32#`, `Int64#`, `Word8#`, `Word16#`,
  `Word32#`, and `Word64#`) use explicit `TyLit` and `IfaceTyLit` constructors
  with the same wrapping overflow semantics as `Int#` and `Word#`, and read
  back across interfaces and open evaluation (`SizedPrimTyLit`,
  `SizedPrimTyLitO2`).

### L9. Items deferred to upstream GHC or separate work {#l9}

<p class="ambig-meta"><span class="ambig-status ambig-status--partly">Deferred</span> <span class="ambig-links">Roadmap: <a href="/roadmap/#partial-cards">Partial cards (5)</a> &middot; <a href="https://gitlab.haskell.org/ghc/ghc/-/issues/25121">GHC #25121</a>, <a href="https://gitlab.haskell.org/ghc/ghc/-/issues/24159">#24159</a>, <a href="https://gitlab.haskell.org/ghc/ghc/-/issues/27642">#27642</a></span></p>

- **Internal AST unification and non-argument type syntax (`#25121`, `#24159`):**
  Merging `HsExpr` and `HsType` into one AST and allowing bare type syntax
  outside argument positions remain deferred to upstream GHC merges to avoid
  broad ecosystem and merge-conflict breakage (see [E3](#e3)).
- **Invisible `@a` binders in pattern synonyms (`#27642`):** Tracked upstream
  in GHC.
- **Dependent Core mechanization and termination modalities:** The mechanized
  soundness proof in `dependent-haskell-core` covers the core fragment;
  extensions beyond that kernel are tracked separately while `GHC.Core.Lint`
  validates the compiler IR.

### L10–L23. Open compiler and language limitations {#open-limitations}

The full, regularly audited catalog of open limitations lives in
[`docs/dependent-haskell/LIMITATIONS.md`](https://github.com/TharkunAB/dependent-ghc/blob/1c05063e19c8c226d3cdc0df62a80ebe7e111feb/docs/dependent-haskell/LIMITATIONS.md)
at snapshot `1c05063e19`. Each stable entry below links directly to its full
reproducer, compiler location, and workaround:

| Entry | Open limitation | Summary &amp; primary boundary |
| :--- | :--- | :--- |
| <span id="l10">[**L10**](https://github.com/TharkunAB/dependent-ghc/blob/1c05063e19c8c226d3cdc0df62a80ebe7e111feb/docs/dependent-haskell/LIMITATIONS.md#l10-promotion-of-a-retained-constructor-remaining-shapes)</span> | Promotion of a retained constructor: remaining shapes | Non-first and multi-witness dependent Haskell98 records (with ordinary sibling fields, `OverloadedRecordDot`, `RecordWildCards`, and TH) work (`10292aac79`). Strict positional fields (`GHC-83605`), class/prefix contexts (`GHC-28374`), and strict multi-constructor records with mismatched witness sets remain rejected. |
| <span id="l11">[**L11**](https://github.com/TharkunAB/dependent-ghc/blob/1c05063e19c8c226d3cdc0df62a80ebe7e111feb/docs/dependent-haskell/LIMITATIONS.md#l11-domains-of-retained-binders)</span> | Domains of retained binders | **Partial (`d894bd0c83`):** lifted newtype domains work in `foreach` binders, retained constructor fields, dependent records, and retained-result GADTs (lazy unbanged patterns stay non-refining; inner constructors or bangs refine nominally). Unboxed domains (`GHC-83605`), `Type` domains outside complete value signatures, and strict/unpacked annotations on scoping retained fields remain open. |
| <span id="l12">[**L12**](https://github.com/TharkunAB/dependent-ghc/blob/1c05063e19c8c226d3cdc0df62a80ebe7e111feb/docs/dependent-haskell/LIMITATIONS.md#l12-positions-that-do-not-accept-foreach)</span> | Positions that do not accept `foreach` | Resolved (`7610bef4fe`, `d894bd0c83`, `10292aac79`): quantified constraints under `foreach` binders, nominal function-domain equality on `DepFunTy`, complete expression `foreach` signatures, local `SPECIALISE` on `foreach` functions, higher-rank `forall` constructor fields under `foreach`, lifted data-kinded dependent record parameters, and type `case` in expression/class-method/lambda-pattern signatures. Remaining limits: kinds (`GHC-43582`), unannotated inferred bindings, type-family constraints on `foreach` indices, and unlifted/arrow/poly-kinded dependent record parameters. |
| <span id="l13">[**L13**](https://github.com/TharkunAB/dependent-ghc/blob/1c05063e19c8c226d3cdc0df62a80ebe7e111feb/docs/dependent-haskell/LIMITATIONS.md#l13-pattern-matching-on-retained-values)</span> | Pattern matching on retained values | Plain, post-field nominal-equality, and homogeneous `EqSpec` retained constructors refine ([C10](#c10)); multi-equation indexed-GADT matches, interior-constraint splits, leading required `forall` before `foreach`, `DecSortedCase`, Givens/type-family domain refinement, nested retained constructor patterns in type `case`, single-row and multi-row nested retained patterns before `%1` (`d894bd0c83`), and `-O1`/`-O2` list literals (`GadtListLitO1Cert`) work; literal/constructor patterns on opaque retained `Int` and overlapping nested linear patterns remain open. |
| <span id="l14">[**L14**](https://github.com/TharkunAB/dependent-ghc/blob/1c05063e19c8c226d3cdc0df62a80ebe7e111feb/docs/dependent-haskell/LIMITATIONS.md#l14-calls-in-types-that-do-not-reduce)</span> | Calls in types that do not reduce | [Local equations and scoped callbacks](#local-equations), mutually recursive large eliminations with mutual SCT, top-level worker-wrapper local helpers, recursive local closures capturing logical indices, grounded uninterpreted term family calls under Given equalities (`d894bd0c83`), and constraint-free non-existential pattern-synonym source certification (`10292aac79`) now reduce. Remaining limits include computed-index field matches without explicit equality telescopes, constrained/existential/GADT pattern synonyms, open calls to constrained functions or source-table-less `Data.Char` functions, and non-structural local functions under `-XStrict`/`-fhpc`/`SPECIALISE` (soundness gate). |
| <span id="l15">[**L15**](https://github.com/TharkunAB/dependent-ghc/blob/1c05063e19c8c226d3cdc0df62a80ebe7e111feb/docs/dependent-haskell/LIMITATIONS.md#l15-closed-evaluation-and-imported-tables)</span> | Closed evaluation and imported tables | Closed calls inside typed quotations or under `ExplicitLevelImports` (`GHC-70565`), JS external interpreter same-module closed calls, importer orphan rules vs provider closed calls. In hi98, GHC rejects stale installed proofs after a provider change. An incremental build can report `GHC-61689` at the import. |
| <span id="l16">[**L16**](https://github.com/TharkunAB/dependent-ghc/blob/dependent-haskell/docs/dependent-haskell/LIMITATIONS.md#l16-retained-arguments)</span> | Retained arguments | Plain, indexed, and computed-result retained constructors, nested GADT-cast retained operands, partial source function inference, and intermediate `let`-bound indexed calls carrying `NativeLetAlias` equalities into dependent `case` refinement (`7610bef4fe`) work ([C10](#c10)); prior GHCi command bindings, immediate lambdas under `-XStrict`, and complex unindexed beta steps remain open. |
| <span id="l17">[**L17**](https://github.com/TharkunAB/dependent-ghc/blob/dependent-haskell/docs/dependent-haskell/LIMITATIONS.md#l17-compiler-options-and-backends)</span> | Compiler options and backends | **Partial (`c5b11eab9d`–`7610bef4fe`):** `-flate-specialise`, `-fworker-wrapper-cbv`, `-fspec-eval-dictfun`, `-fwrite-if-simplified-core`, profiling (`-prof`, `-fprof-auto*`, `-fprof-callers`, `-fprof-late*`, `{-# SCC #-}`), `-g` source notes, `latePlugin`, and opaque call refinement under `-fhpc`/`-prof`/source notes are now supported on native dependent Core; only the JS backend and Core simplification without code generation remain rejected (`GHC-47213`). |
| <span id="l18">[**L18**](https://github.com/TharkunAB/dependent-ghc/blob/dependent-haskell/docs/dependent-haskell/LIMITATIONS.md#l18-template-haskell)</span> | Template Haskell | **Implemented (`140f77c46f`–`45be2245ad`):** quotations support `foreach`, dependent `case`, retained constructor equations via lexical aliasing, and `type let` patterns; `reify`/quote/splice cover Haskell98 dependent records (`45be2245ad`), `ForEachT`, scoped dictionaries (`DepDictTy`), `ClassAppTy`, `TermAppTy`, and opaque `TermVarTy`; wrapper constructors (`ClassMethodHeaderD`, `ModifiedD`/`C`/`P`) cover `-XClassMethodHeaders` and general `-XModifiers`; genuine cross-stage index capture (`RetainedStaging`) remains rejected. |
| <span id="l19">[**L19**](https://github.com/TharkunAB/dependent-ghc/blob/1c05063e19c8c226d3cdc0df62a80ebe7e111feb/docs/dependent-haskell/LIMITATIONS.md#l19-existential-types)</span> | Existential types | Existential-result pattern synonyms, `let type _ = n`, monotype late binders (`AtM n (Just i)`), stuck type families in existential package payloads (`7610bef4fe`), and `exists` unpacking/inline lambda packing with `foreach`-function payloads work (`d55a163b67`–`7610bef4fe`). Hi98 also accepts a non-recursive lazy constructor pattern that opens an erased package. The witness stays local. `Witness` on expressions, non-`Type` `exists` bodies, and `@Pack` with `(/\#)` remain open. |
| <span id="l20">[**L20**](https://github.com/TharkunAB/dependent-ghc/blob/dependent-haskell/docs/dependent-haskell/LIMITATIONS.md#l20-visible-forall-in-pattern-synonyms)</span> | Visible `forall` in pattern synonyms | **Implemented (`c7d5574bd0`, `hiVersion 86`):** `PatSynLateStep` supports late universals, late existentials, and late provided contexts after value arrows across interfaces; non-injective family-determined late universals remain rejected (`GHC-83607`). |
| <span id="l21">[**L21**](https://github.com/TharkunAB/dependent-ghc/blob/dependent-haskell/docs/dependent-haskell/LIMITATIONS.md#l21-boot-and-signature-files)</span> | Boot and signature files | **Implemented (`7610bef4fe`):** associated, standalone open, closed, and abstract constrained type families are accepted in `.hs-boot` files and Backpack `.hsig` signatures with constraint-premise matching in `checkBootTyCon`. |
| <span id="l22">[**L22**](https://github.com/TharkunAB/dependent-ghc/blob/dependent-haskell/docs/dependent-haskell/LIMITATIONS.md#l22-the-totality-and-positivity-checks)</span> | Totality and positivity checks | Resolved `C2`–`C8`, `C12`–`C14` (`4b0c6fc271`), per-method dictionary footprints (`c7d5574bd0`), **acyclic `.hs-boot` totality discharge** (`C9`, `0` `source-import` unknowns in `ghc-internal`), **unified `{-# TRUSTED ... #-}` pragmas + `-Wtotality-pragmas`** (`C11`, `hiVersion 87`), and **unified `Totality.SizeSummary`** replacing `CallbackSubterms` across interfaces (`c3eae3df34`, `hiVersion 89`); open type families (`C1`), coinductive productivity (`C10`, addressed by `-XSizedTypes` and `Dependent.Plugin.Productivity`), and remaining partial/IO/Show bindings (`C9`) / unchecked primops (`C12`) remain open. |
| <span id="l23">[**L23**](https://github.com/TharkunAB/dependent-ghc/blob/dependent-haskell/docs/dependent-haskell/LIMITATIONS.md#l23-interactions-with-other-ghc-extensions)</span> | Interactions with other GHC extensions | Cataloged and refined (`4c170be901`–`45be2245ad`): `-XDependentTypes` implies its 13 companion extensions via `impliedXFlags` (`GHC2024` baseline); unannotated dependent `foreach` fields stay lazy under `-XStrictData`, dependent records work with `-XNoFieldSelectors`/`-XDuplicateRecordFields`/`-XStrictData`/inline `deriving anyclass`, higher-rank ground retained calls work under `-XImpredicativeTypes`, and redundant bang patterns on strict constructors certify; documents remaining boundaries with stock `deriving` (`GHC-16437`), `-XOverloadedLists`, `-XRebindableSyntax`, partial type signatures, `Typeable`/`StaticPointers`, unboxed sums, and `TypeData`. |

---

### Local equations and open callbacks {#local-equations}

The two arguments of `choose` have the same type. How does GHC know
which one `pick` returns? It checks the local equations with both
indices in scope. The first call selects `x` and the second selects `y`.
Try changing `pick False = y` to `pick False = x`. The two indices can
differ, so `Refl` can no longer prove the stated order.

```{.haskell data-no-proof-search="1"}
{-# LANGUAGE DataKinds, DependentTypes, GADTs, LogicalTypes, ScopedTypeVariables #-}
module LocalEquations where

import Data.Proxy (Proxy (..))
import Data.Type.Equality ((:~:) (Refl))

data Nat = Z | S Nat

-- | Keep the two indices in their original order.
choose :: foreach (x %L :: Nat) (y %L :: Nat) -> Proxy '(x, y)
choose x y =
  let pick :: Bool -> Nat
      pick True = x
      pick False = y

      order :: '(pick True, pick False) :~: '(x, y)
      order = Refl
   in case order of Refl -> Proxy

-- | Apply a callback to one argument.
app :: (Nat -> Nat) -> Nat -> Nat
app f n = f n

-- | Return the first argument without inspecting the second.
kon :: Nat -> Nat -> Nat
kon x _ = x

-- | The result is independent of the argument supplied to the callback.
keep :: forall (x :: Nat) (n :: Nat). Proxy x -> Proxy n -> app (kon x) n :~: x
keep _ _ = Refl
```

In `keep`, GHC can reduce `app (kon x) n` to `kon x n` and then to
`x`. No step needs to know whether `x` is `Z` or `S n`. A callback
that must inspect `x` can still block reduction. An imported callback
also needs the relevant equations in its interface.

## X. Extensions beyond Proposal #378 {#extensions}

`TharkunAB/dependent-ghc` includes eight compiler capabilities that go **beyond
GHC Proposal #378 and Serokell's 56-card Dependent Haskell roadmap**. These
extensions support interactive proof development, external equality plugins,
opt-in totality auditing, and zero-overhead proof erasure while keeping stock
Haskell behavior unchanged when disabled.

### X1. Extended typed holes and expression hole-fit plugin API {#x1}

<p class="ambig-meta"><span class="ambig-status ambig-status--deviation">Fork extension (beyond #378)</span> <span class="ambig-links">Live demos: <a href="/overview/#card-agda-mode">Overview (ProofSearch)</a> &middot; <a href="/plugins/#eqsat">Plugins (EqSat)</a></span></p>

- **Structured expression hole fits (`ExprHoleFit`):** Extends `HoleFit` in
  `GHC.Tc.Errors.Hole.FitTypes` (re-exported by `GHC.Plugins`) with
  `ExprHoleFit`, carrying a compound `LHsExpr GhcRn`, its zonked `ehfType`,
  sub-hole `ehfMatches`, and optional `ehfDoc`.
- **Speculative checking (`tcCheckExprHoleFit` / `tcCheckPsExprHoleFit`):**
  Exposes speculative compound-expression hole-fit checking in
  `GHC.Tc.Errors.Hole` with `TcGblEnv` rollback, polymorphic `TcTvBndr`
  scoping, and linear usage checking via `tcSubMult`. This powers both
  `Dependent.Plugin.ProofSearch` and `Dependent.Plugin.EqSat` (synthesizing
  standalone surface proof terms directly over typed holes `_`).
- **Dependent hole fits and case-split hints:** Extends
  `-frefinement-level-hole-fits` and `-fabstract-refinement-hole-fits` across
  `TermVarTy`, `foreach`, and `forall a ->`, and emits
  `DependentCaseSplitHint` diagnostics suggesting case splits on unsplit
  variables blocking certified source-table calls.

### X2. Open type-evaluation plugins (`typeEvalPlugin`) and `U:<name>` `TcPlugin` interop {#x2}

<p class="ambig-meta"><span class="ambig-status ambig-status--deviation">Fork extension (beyond #378)</span> <span class="ambig-links">See also: <a href="#p1">P1</a> &middot; <a href="/plugins/#refined">Plugins: Refined</a></span></p>

- **Open `typeEvalPlugin` hook ([P1](#p1)):** Adds `Plugin.typeEvalPlugin`
  (`TypeEvalPlugin`, `TypeEvalCtx`, `TypeEvalResult`) so plugins can propose
  reductions for stuck saturated type-family applications. GHC validates the
  nominal role, endpoints, kind, and scope of returned evidence in
  `GHC.Core.Lint`, enforces finite plugin fuel even under
  `-freduction-depth=0`, and tracks resolved plugin modules and options in
  order for recompilation. This powers the pure predicate algebra in
  `dependent-refined`.
- **`U:<name>` `TcPlugin` interop:** Exposes deterministic equationless
  `U:<name>` closed families for uncertified term calls under
  `-XDependentTypes` so `TcPluginSolver` and `TcPluginRewriter` plugins
  (`ObsEq`, `EqSat`, and `Refined`) can inspect and discharge equalities
  involving opaque calls without changing GHC's core solver.

### X3. Opt-in totality, strict-positivity, and SCT termination analysis + pragmas {#x3}

<p class="ambig-meta"><span class="ambig-status ambig-status--deviation">Fork extension (beyond #378)</span> <span class="ambig-links">See also: <a href="#t1">T1</a>, <a href="#t2">T2</a> &middot; <a href="/playground/">Playground (Curry's Paradox)</a></span></p>

- **Opt-in warning and metadata flags (off by default, not in `-Wall` or
  `-XDependentTypes`):** `-Wnon-total` (enabling `-Wnon-positive-datatypes`
  `GHC-92841` and `-Wnon-total-bindings` `GHC-92842`), `-Wtotality-pragmas`
  (grouping `-Wterminating-pragmas` `GHC-92843` and `-Wtrusted-pragmas`
  `GHC-92845`), `-ddump-totality`, and `-fwrite-totality` (serializing
  cross-module `TotalityInfo` into `.hi` interfaces, including
  `VerdictTotalPendingBoot` for acyclic `.hs-boot` discharge under
  `hiVersion 87`, and exposing it via `tec_lookup_totality`).
- **Totality and trust pragmas under `-XDependentTypes`:** `{-# TOTAL f #-}`
  (hard error `GHC-92844` if `f` is unverified or transitively assumes
  `TERMINATING` or `TRUSTED`), `{-# PARTIAL f #-}` (suppresses
  `-Wnon-total-bindings` while keeping `f` opaque in types),
  `{-# TERMINATING f #-}` ([T2](#t2)), and unified `{-# TRUSTED ... #-}`
  pragmas (`433f7a2164`): per-binding `{-# TRUSTED f #-}`, per-datatype
  `{-# TRUSTED T #-}` (bypasses strict-positivity rejection while propagating
  `TRUSTED (T)` across fields, matches, constructors, casts, and `.hi`), and
  module-header `module M {-# TRUSTED #-} where`.
- **Termination analyzer & `totalityCheckPlugin` ([P2](#p2)):** Combines a
  Stage-0 structural/lexicographic SCT fast path with bounded Lee-Jones-Ben-Amram
  (POPL 2001) size-change termination (`GHC.Tc.Gen.SizeChange`,
  `GHC.Tc.Gen.Totality`), four-way `TotalityVerdict` with `CoreTotalityProv` /
  `PluginTotalityProv` (`hiVersion 84`), and fallback `Plugin.totalityCheckPlugin`
  dispatch for `UnknownTotality` SCCs.

### X4. Verified-total zero-payload proof erasure (`-ferase-total-proofs`) {#x4}

<p class="ambig-meta"><span class="ambig-status ambig-status--deviation">Fork extension (beyond #378)</span> <span class="ambig-links">See also: <a href="/core/#erasure">Dependent Core §9 (Erasure)</a> &middot; <a href="#p2">P2</a></span></p>

- **Automatic Core &amp; STG erasure at `-O1`/`-O2`:** Enabled by default under `-O1` and
  `-O2` with explicit opt-out via `-fno-erase-total-proofs`. `GHC.Core.Opt.Pipeline`
  (added in `4f3d513df6`) and `GHC.CoreToStg` erase saturated `case` scrutinees calling statically verified `VerdictTotal`
  functions (`CoreTotalityProv` or `PluginTotalityProv`, matching the trust
  model of `UnivCo (PluginProv _)`) that return zero-payload coercion-carrying
  proofs (`:~:`, `:~~:`, `Eq#`), exposing dead proof terms to earlier Core
  simplification and avoiding runtime allocations.
- **Soundness contract:** Justified by fast-and-loose reasoning (Danielsson,
  Hughes, Jansson, and Gibbons, POPL 2006). GHC never erases unverified,
  `NotTotal`, `TERMINATING`-assumed, or `unsafeCoerce` proofs, and warning/dump
  flags remain strictly inert on code generation.

### X5. Equational verification of user `RULES` pragmas {#x5}

<p class="ambig-meta"><span class="ambig-status ambig-status--deviation">Fork extension (beyond #378)</span> <span class="ambig-links">See also: <a href="#l4">L4</a></span></p>

- **Verified user rewrite rules:** Extends [L4](#l4) beyond boot-library trust
  by checking user `RULES` pragmas at `-O1`/`-O2` with
  `GHC.Core.OpenWhnf.openExprEqM`, transitive RHS closure, and exhaustive
  splitting on small finite datatypes. Verified user rules coexist with open
  and closed type-level evaluation while unverified rules that can alter a
  call are refused.

### X6. Dependent-type diagnostic warnings and `.hie` extensions {#x6}

<p class="ambig-meta"><span class="ambig-status ambig-status--deviation">Fork extension (beyond #378)</span> <span class="ambig-links">See also: <a href="#b2">B2</a>, <a href="#b3">B3</a></span></p>

- **Default-on `-XDependentTypes` warnings:** `-Wimplicit-function-quantification`
  (`GHC-52963`), `-Wmissing-body-imports` (`GHC-52962`, [B2](#b2)), and
  `-Wexported-body-uses-withheld` (`GHC-52961`, [B3](#b3)).
- **Extended `.hie` information:** Records retained `foreach` binders and
  opaque call indices in `.hie` files for tooling and IDE support.

### X7. Logical termination modality &amp; checked equality reflection (`-XLogicalTypes`) {#x7}

<p class="ambig-meta"><span class="ambig-status ambig-status--deviation">Fork extension (experimental, bc432e45a7)</span> <span class="ambig-links">See also: <a href="/system-de/">System DE &amp; Logical Types</a> &middot; <a href="#e5">E5</a> &middot; <a href="#t3">T3</a></span></p>

- **Merged into `dependent-haskell` (`bc432e45a7`, `hiVersion 88`):** Opt-in
  System DE termination modality (`%L` logical vs. `%P` programmatic, implying
  `-XModifiers`), `GHC.TerminationMode.reflectEq`, Variant A inferred
  predicative universe stratification (`L0`/`L1`, placing `Size`/`ExtSize` in
  `L1` and rejecting `Type :: Type`, impredicative datatypes, `TRUSTED`/
  `TERMINATING` assumptions, and coinductive datatypes in `%L`), unified
  strict-positivity core failing closed, cross-interface certification of
  nonrecursive and built-in total recursive logical return values (`4ab3221763`),
  and always-on pre-erasure Core Lint gated
  by interface bit 3 (zero overhead on non-logical modules). **Note:** this is
  an experimental research prototype and our implementation may not be sound
  yet. Full details, caveats, and live demos live on
  [System DE &amp; Logical Types](/system-de/) and in
  [`specs/logical-equality.rst`](https://github.com/TharkunAB/dependent-ghc/blob/dependent-haskell/docs/dependent-haskell/specs/logical-equality.rst).

### X8. Sized types &amp; coinductive datatypes (`-XSizedTypes`, `{-# COINDUCTIVE #-}`) {#x8}

<p class="ambig-meta"><span class="ambig-status ambig-status--deviation">Fork extension (experimental, bc432e45a7)</span> <span class="ambig-links">Guide: <a href="/sized-types/">Sized Types &amp; Coinduction</a> &middot; Spec: <a href="https://github.com/TharkunAB/dependent-ghc/blob/dependent-haskell/docs/dependent-haskell/specs/sized-types.rst"><code>specs/sized-types.rst</code></a> &middot; See also: <a href="#x3">X3</a>, <a href="#x7">X7</a></span></p>

- **Merged into `dependent-haskell` (`bc432e45a7`–`c3eae3df34`, `hiVersion 89`):**
  Adds `-XSizedTypes` with `{-# COINDUCTIVE T #-}` (gated on `-XSizedTypes`,
  `db0b565a82`) and `GHC.Size` (in `ghc-experimental`), providing the abstract well-founded `Size` kind and
  Agda-aligned `ExtSize` / `Fin` / `Infty` layer (making `Infty <# Infty`
  ill-kinded by construction), unboxed zero-bit size constraints (`<#`, `<=#`,
  `SizeSub#`), difference solver and polarized size variance inference (failing
  closed), rigid-size implicit subtyping in `tcSubType`, call-by-need `Delayed`
  thunks (`delay`/`force`), zero-cost `coerceSize`, and `closeCo` coinductive
  limits lowered to identities in `CoreToStg`. Composes with SCT totality
  ([X3](#x3)) for modular termination (`mergeSort`, rose trees) and productive
  corecursion (`fibs`, coinduction up-to), while keeping ordinary Haskell
  partial by default. Full walkthrough on [Sized Types &amp; Coinduction](/sized-types/).

Click **Check in GHCi (Wasm)** to verify a closed `Stream Infty` producer via
`closeCo`, and **Verify Failure (Wasm)** to see `Infty <# Infty` rejected at
kind-checking time (`GHC-83865`):

```haskell
{-# LANGUAGE DependentTypes, SizedTypes, ScopedTypeVariables, TypeApplications #-}
module AmbigX8Pass where

import GHC.Size

{-# COINDUCTIVE Stream #-}
data Stream (s :: ExtSize) a = SCons
  { shead :: a
  , stail :: Delayed s (\j -> Stream (Fin j) a)
  }

{-# TOTAL repeatAt #-}
repeatAt :: forall (i :: Size) a. a -> Stream (Fin i) a
repeatAt x = SCons x (delay @(Fin i) (\ @j -> repeatAt @j x))

{-# TOTAL repeatInf #-}
repeatInf :: forall a. a -> Stream Infty a
repeatInf x = closeCo @(\t -> Stream t a) (\ @i -> repeatAt @i x)

demoX8 :: Int
demoX8 = shead (repeatInf 42)
```

```{.haskell .fail data-expect="GHC-83865"}
{-# LANGUAGE DependentTypes, SizedTypes, DataKinds, PolyKinds #-}
module AmbigX8Fail where

import GHC.Size

badInftyLtInfty :: (Infty <# Infty) => Bool
badInftyLtInfty = True
```
