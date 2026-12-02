---
title: "Implementation Notes, Ambiguities, and Errata"
description: "Live record of GHC Proposal #378 errata, Dependent Haskell design ambiguities (B1-B6), constructor telescopes and dependent sums (C1-C4), extensions and unification boundaries (E1-E3), termination (T1-T2), runtime reflection (R1-R2), matchability and coercion (M1), and known limitations (L1-L7), synced with docs/dependent-haskell/IMPLEMENTATION-NOTES.md and runnable in WebAssembly GHCi."
prev: /changelog/
next: /status/
src: content/Ambiguities.md
playground: true
---

This page tracks specification errata, design ambiguities, constructor
telescopes, extension defaults, termination rules, runtime reflection,
matchability and coercion, and known limitations in Dependent Haskell for GHC.
It stays synced with
[`docs/dependent-haskell/IMPLEMENTATION-NOTES.md`](https://github.com/TharkunAB/dependent-ghc/blob/dependent-haskell/docs/dependent-haskell/IMPLEMENTATION-NOTES.md)
and
[`docs/dependent-haskell/PROPOSAL-378.md`](https://github.com/TharkunAB/dependent-ghc/blob/dependent-haskell/docs/dependent-haskell/PROPOSAL-378.md#5-inconsistencies-in-proposal-378-and-their-resolution)
in [`TharkunAB/dependent-ghc`](https://github.com/TharkunAB/dependent-ghc/tree/dependent-haskell).
For the 55-card tracker against Serokell's Dependent Haskell roadmap, see
[Roadmap Status](/roadmap/).

Every runnable block on this page executes live against the shipped WebAssembly
GHCi compiler (`a8b0343c50`). Click **Check in GHCi (Wasm)** or
**Verify Failure (Wasm)** to observe the live behavior, or click **Edit** to
test variations directly in the browser.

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
| [C1](#c1) | Equality contexts and type binders after retained `foreach` fields (`#6`) | [Nested GADT quantification](/roadmap/#dec-c1c3) &middot; [Proposal `#402`](https://github.com/ghc-proposals/ghc-proposals/blob/master/proposals/0402-gadt-syntax.rst), [GHC `#18389`](https://gitlab.haskell.org/ghc/ghc/-/issues/18389) | <span class="ambig-status ambig-status--implemented">Implemented</span> | Live GADT + `forall ->` |
| [C2](#c2) | Result index computed directly from a retained field | [Nested GADT quantification](/roadmap/#dec-c1c3) &middot; [Proposal `#402`](https://github.com/ghc-proposals/ghc-proposals/blob/master/proposals/0402-gadt-syntax.rst) | <span class="ambig-status ambig-status--implemented">Implemented</span> | Live computed index |
| [C3](#c3) | Promotion of a constructor with a field equality | [Nested GADT quantification](/roadmap/#dec-c1c3) &middot; [Proposal `#547`](https://github.com/ghc-proposals/ghc-proposals/blob/master/proposals/0547-no-constraints-in-kinds.rst) | <span class="ambig-status ambig-status--open">Limitation (L1)</span> | See [L1](#l1) |
| [C4](#c4) | Dependent record projections &amp; multi-constructor sums | [Dependent sums](/roadmap/#dec-c4) &middot; [Proposal `#282`](https://github.com/ghc-proposals/ghc-proposals/blob/master/proposals/0282-record-dot-syntax.rst), [`#583`](https://github.com/ghc-proposals/ghc-proposals/blob/master/proposals/0583-hasfield-redesign.rst) | <span class="ambig-status ambig-status--implemented">Implemented</span> | Live nested dot |
| [E1](#e1) | `-XDependentTypes` does not imply `NoListTuplePuns` | [No list or tuple puns](/roadmap/#dec-e1) &middot; [Proposal `#475`](https://github.com/ghc-proposals/ghc-proposals/blob/master/proposals/0475-tuple-syntax.rst) | <span class="ambig-status ambig-status--implemented">Implemented</span> | Live `IO ()` + puns |
| [E2](#e2) | Deprecation of `-XCUSKs` (warns without removing in legacy editions) | [Deprecate CUSKs](/roadmap/#dec-cusks) &middot; [Proposal `#54`](https://github.com/ghc-proposals/ghc-proposals/blob/master/proposals/0054-kind-signatures.rst), [GHC `#12928`](https://gitlab.haskell.org/ghc/ghc/-/issues/12928) | <span class="ambig-status ambig-status--implemented">Implemented</span> | Live `-XCUSKs` warn |
| [E3](#e3) | Syntactic unification &amp; index unification boundaries | [Syntactic unification](/roadmap/#dec-ast) &middot; [GHC `#25121`](https://gitlab.haskell.org/ghc/ghc/-/issues/25121), [`#24159`](https://gitlab.haskell.org/ghc/ghc/-/issues/24159) | <span class="ambig-status ambig-status--implemented">Implemented</span> | Spec note |
| [T1](#t1) | Function without a termination proof stays opaque in types | [Function promotion](/roadmap/#dec-t1t2) &middot; [Proposal `#378`](https://github.com/ghc-proposals/ghc-proposals/blob/master/proposals/0378-dependent-type-design.rst) | <span class="ambig-status ambig-status--implemented">Implemented</span> | Opaque stuck fail |
| [T2](#t2) | The `{-# TERMINATING f #-}` pragma | [Function promotion](/roadmap/#dec-t1t2) | <span class="ambig-status ambig-status--implemented">Implemented</span> | Live pragma proof |
| [R1](#r1) | `Type.Reflection.Fun` pattern and arrow matchability | [Unsaturated type families](/roadmap/#dec-242) &middot; [Proposal `#242`](https://github.com/ghc-proposals/ghc-proposals/blob/master/proposals/0242-unsaturated-type-families.rst), [GHC `#23193`](https://gitlab.haskell.org/ghc/ghc/-/issues/23193) | <span class="ambig-status ambig-status--implemented">Implemented</span> | Live `Fun` + `Int64#` |
| [R2](#r2) | Module of a primitive `TyCon` (`GHC.Internal.Prim`) | [Unsaturated type families](/roadmap/#dec-242) | <span class="ambig-status ambig-status--implemented">Implemented</span> | Live `Fun` + `Int64#` |
| [M1](#m1) | Coercion between matchable (`M`) and unmatchable (`U`) functions | [Visibility coercions](/roadmap/#dec-m1) &middot; [Proposal `#242`](https://github.com/ghc-proposals/ghc-proposals/blob/master/proposals/0242-unsaturated-type-families.rst), [`#558`](https://github.com/ghc-proposals/ghc-proposals/issues/558), [GHC `#18863`](https://gitlab.haskell.org/ghc/ghc/-/issues/18863) | <span class="ambig-status ambig-status--implemented">Implemented (#242)</span> | Live `@U` VDQ coerce |
| [L1](#l1) | Promotion of a constructor with an equality after a retained field | [Universal promotion](/roadmap/#open-gaps) &middot; [Proposal `#547`](https://github.com/ghc-proposals/ghc-proposals/blob/master/proposals/0547-no-constraints-in-kinds.rst) | <span class="ambig-status ambig-status--open">Open</span> | Rejected + workaround |
| [L2](#l2) | Function calling a non-certified helper in one equation | [Function promotion](/roadmap/#partial-cards) | <span class="ambig-status ambig-status--partly">Under investigation</span> | Stuck + workaround |
| [L3](#l3) | Uncertified call as a retained argument (`GHC-83605`) | [Dependent products](/roadmap/#partial-cards) &middot; [Proposal `#378`](https://github.com/ghc-proposals/ghc-proposals/blob/master/proposals/0378-dependent-type-design.rst) | <span class="ambig-status ambig-status--open">Open</span> | Rejected demo |
| [L4](#l4) | Prelude functions with rewrite rules (`-O1`/`-O2`) | [Open term evaluator](/roadmap/#dec-l4) &middot; [GHC `#27413`](https://gitlab.haskell.org/ghc/ghc/-/issues/27413) | <span class="ambig-status ambig-status--implemented">Resolved (boot rules)</span> | Live `map` + `(++)` |
| [L5](#l5) | Class method with dictionary from a constraint | [Promote classes](/roadmap/#partial-cards) | <span class="ambig-status ambig-status--open">Open</span> | Rejected + workaround |
| [L6](#l6) | Computation over numeric types (`Int`, `Word`, small `Integer`) &amp; constants | [Closed term evaluator](/roadmap/#dec-l6) &middot; [Proposal `#509`](https://github.com/ghc-proposals/ghc-proposals/pull/509) | <span class="ambig-status ambig-status--implemented">Resolved (closed eval)</span> | Live `Int`/`Word`/`Integer` |
| [L7](#l7) | Homogeneous equality (`~#`, upstream GHC `#17368`) | [Homogeneous equality](/roadmap/#open-cards) &middot; [GHC `#17368`](https://gitlab.haskell.org/ghc/ghc/-/issues/17368) | <span class="ambig-status ambig-status--open">Open</span> | Spec note |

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
- **Bridge:** Importer-side certification now builds method tables for imported
  instances (for example `fmap`, `bimap`, and `foldr`). Hadrian still passes
  `-fwrite-source-equations` to three `ghc-internal` modules
  (`GHC.Internal.Base`, `GHC.Internal.Data.Either`, and
  `GHC.Internal.Data.Foldable`) until that build setting is removed.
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
- **Resolution:** A constructor with a `foreach` field accepts `(~)` equality
  contexts and `forall` type binders (both invisible existential `forall b.` and
  required `forall b ->`) after and between its fields. Later binders and
  constraints can mention earlier fields. Type patterns bind an invisible binder
  at its position (`MkIx n @t q`), including with a kind signature that mentions
  an earlier field (`MkIx n @(t :: Tag n) q`). The worker takes each binder and
  coercion at its position in the telescope, and pattern matching brings it into
  scope after the earlier field patterns.
- **Reason:** Equalities and dependent kind binders mention earlier fields, so
  they must appear after those fields in the telescope. Coercions carry no
  runtime representation.
- **Status:** Implemented
  ([`0e7fef8a4c`](https://github.com/TharkunAB/dependent-ghc/commit/0e7fef8a4c),
  [`eec2a84644`](https://github.com/TharkunAB/dependent-ghc/commit/eec2a84644),
  [`727a87cc2f`](https://github.com/TharkunAB/dependent-ghc/commit/727a87cc2f),
  [`17ed207918`](https://github.com/TharkunAB/dependent-ghc/commit/17ed207918),
  [`d50a68cc6a`](https://github.com/TharkunAB/dependent-ghc/commit/d50a68cc6a),
  [`87652fe9f8`](https://github.com/TharkunAB/dependent-ghc/commit/87652fe9f8)). Retained
  constructor fields also support strictness annotations (`!`) and `-XStrictData`,
  multi-index GADT branches, and in-scope retained indices in kind signatures.
  Class constraints after a field, a type variable bound after a field appearing
  in the result type, telescope binders combined with a prefix context or prefix
  existential, and `UNPACK` on retained constructor fields are not supported yet. CorePrep cannot yet pass a constructed
  index (such as `Succ Zero`) to a field whose later type binder mentions it in
  its kind (a variable index works). Template Haskell reifies telescope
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

### C3. Promotion of a constructor with a field equality {#c3}

<p class="ambig-meta"><span class="ambig-status ambig-status--open">Limitation (see L1)</span></p>

- **Resolution:** GHC rejects promoting a constructor that has an equality
  context after its fields. See [L1](#l1) for sources, reason, and workaround.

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
  - `UNPACK` pragmas on retained constructor fields are not supported yet (`!`
    and `-XStrictData` work; see [C1](#c1)).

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

<p class="ambig-meta"><span class="ambig-status ambig-status--implemented">Implemented (Wave 9a)</span> <span class="ambig-links">Roadmap: <a href="/roadmap/#dec-ast">Syntactic unification</a> &middot; <a href="https://ghc.serokell.io/dh#syntactic-unification">Serokell card</a> &middot; <a href="https://gitlab.haskell.org/ghc/ghc/-/issues/25121">GHC #25121</a>, <a href="https://gitlab.haskell.org/ghc/ghc/-/issues/24159">#24159</a></span></p>

- **Resolution:** Surface term syntax accepts `Int -> Bool`, `foreach`, and `∏`
  as type arguments (`T2T`), and first-order structural index unification works
  across retained indices, promoted constructors, and opaque `TermVarTy`
  constants (including imported 0-ary constants).
- **Boundaries:**
  - `exists` and `some` remain ordinary identifiers in term syntax (preserving
    `Control.Applicative.some`) and require the `type` herald there.
  - A type written outside an argument position (such as `f x = Int -> Int`)
    remains a parse error per upstream grammar design (`#24159`), and `HsExpr`
    and `HsType` remain separate internal ASTs (`#25121`).
  - Structural index unification does not perform higher-order Miller pattern
    unification for type lambdas or partially applied functions, and does not
    reduce calls beyond the open-term and closed-term evaluators.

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
  the assumed functions transitively. `-Wnon-total-bindings` accepts these
  bindings, while `-Wterminating-pragmas` (`GHC-92843`, included in
  `-Wtotality`) warns on each use so `-Werror=totality` enforces the
  pragma-free subset. Without `-XDependentTypes`, the lexer warns under
  `-Wunrecognised-pragmas` and ignores it.
- **Status:** Implemented in both certifiers
  ([`43f6eef884`](https://github.com/TharkunAB/dependent-ghc/commit/43f6eef884),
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

---

## R. Runtime reflection

The entries below record where `Typeable` and `Type.Reflection` differ from
stock GHC because of arrow matchability and primitive `TyCon` module identity.

### R1. The `Fun` pattern and matchability {#r1}

<p class="ambig-meta"><span class="ambig-status ambig-status--implemented">Implemented (866f2a6b23)</span> <span class="ambig-links">Roadmap: <a href="/roadmap/#dec-242">Unsaturated type families</a> &middot; <a href="https://github.com/ghc-proposals/ghc-proposals/blob/master/proposals/0242-unsaturated-type-families.rst">Proposal #242</a> &middot; <a href="https://gitlab.haskell.org/ghc/ghc/-/issues/23193">GHC #23193</a></span></p>

- **Difference:** `Fun` in `Type.Reflection` matches an unrestricted arrow of
  **any** matchability. Matching provides `fun ~~ FUN @ma 'Many arg res` and
  `Typeable ma` for an existential `ma`, rather than `fun ~~ (arg -> res)`.
- **Reason:** Constructor kind arrows have matchability `M`, while ordinary
  function arrows have matchability `U`. Code that inspects kinds with `Fun`
  continues to work; code that uses the matched equality as an ordinary function
  must compare `ma` with `U` first (for example via `Fun'`), failing at compile
  time rather than runtime if it omits the check. Constructing `Fun arg res`
  requires a known result type so the builder obtains `ma` from `Typeable`.
- **Status:** Implemented
  ([`866f2a6b23`](https://github.com/TharkunAB/dependent-ghc/commit/866f2a6b23)). See
  `Note [Matchability in reflection]` in `GHC.Internal.Data.Typeable.Internal`.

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

-- R1: `Fun` matches an unrestricted arrow of any matchability (M or U).
isArrow :: TypeRep a -> Bool
isArrow (Fun _ _) = True
isArrow _         = False

arrowCheck :: (Bool, Bool)
arrowCheck = (isArrow (typeRep @(Int -> Bool)), isArrow (typeRep @Int))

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

---

## L. Known limitations

The entries below track programs that the Dependent Haskell specification allows
but that `TharkunAB/dependent-ghc` does not yet accept, or accepts only in part.

### L1. Promotion of a constructor with an equality after a retained field {#l1}

<p class="ambig-meta"><span class="ambig-status ambig-status--open">Open</span> <span class="ambig-links">Roadmap: <a href="/roadmap/#dec-c1c3">Nested GADT quantification</a> &middot; <a href="/roadmap/#open-gaps">Open gaps</a> &middot; <a href="https://github.com/ghc-proposals/ghc-proposals/blob/master/proposals/0547-no-constraints-in-kinds.rst">Proposal #547</a></span></p>

- **Limit:** Although [C1](#c1) accepts declaring
  `LTNat :: foreach (z :: Nat) -> (n ~ plus m (Succ z)) => Cmp m n`, `LTNat`
  cannot be used as a **promoted constructor** in a type.
- **Reason:** The kind of the promoted constructor would contain the equality.
  Accepted GHC Proposal #547 removed constraints from kinds, so such a kind
  needs a coercion argument to a promoted constructor, for which GHC has no
  design. Erasing the coercion from the kind is expected to be unsound together
  with evaluating functions in types.
- **Workaround:** Use an explicit propositional equality field (`:~:`) instead
  of an equality context when the constructor must be promoted.
- **Related limit:** GHC also does not promote a constructor with exactly one
  retained field and a computed result index, such as
  `LTNatA :: foreach (z :: Nat) -> CmpA m (plus m (Succ z))`, even though its
  kind needs no coercion.
- **Status:** Open. A solution needs its own design under the Proposal #547
  constraint.

Click **Verify Failure (Wasm)** to see C1 accept `data Cmp`, while promoting
`LTNat` in a type is rejected with `GHC-83605` (*"A constructor with an equality
context after its fields cannot be promoted. A kind cannot contain
constraints."*):

```{.haskell .fail data-expect="GHC-83605"}
{-# LANGUAGE DependentTypes #-}
module L1PromoteFieldEqualityFail where

import Data.Nat.Dependent (Nat (..), plus (..))
import Data.Type.Equality ((:~:) (Refl))

-- C1 accepts this constructor declaration:
data Cmp (m :: Nat) (n :: Nat) where
  LTNat :: foreach (z :: Nat) -> (n ~ plus m (Succ z)) => Cmp m n

-- L1 / C3: promoting LTNat in a type is rejected (#547).
badPromote :: (LTNat Zero :: Cmp Zero (Succ Zero)) :~: LTNat Zero
badPromote = Refl
```

Using an explicit `:~:` field instead compiles cleanly:

```haskell
{-# LANGUAGE DependentTypes #-}
module L1EqFieldWorkaround where

import Data.Nat.Dependent (Nat (..), plus (..))
import Data.Type.Equality ((:~:) (Refl))

-- Workaround for L1: store equality as an explicit `:~:` field.
data Cmp (m :: Nat) (n :: Nat) where
  LTNat :: foreach (z :: Nat) -> (n :~: plus m (Succ z)) -> Cmp m n

ltZeroOne :: Cmp Zero (Succ Zero)
ltZeroOne = LTNat Zero Refl
```

### L2. A function that calls a function without a table {#l2}

<p class="ambig-meta"><span class="ambig-status ambig-status--partly">Under investigation</span> <span class="ambig-links">Roadmap: <a href="/roadmap/#partial-cards">Function promotion</a> &middot; <a href="https://ghc.serokell.io/dh#function-promotion">Serokell card</a></span></p>

- **Sources:** Eisenberg's thesis (§3.3.3): *"Idris embraces partiality, but
  then refuses to evaluate partial functions during type-checking. Dependent
  Haskell, on the other hand, does not care about totality."* Proposal #378
  makes an unreduced call equal only to itself.
- **Problem:** A function whose equation calls a helper without checked
  equations (for example, a `Type`-returning stub defined as `undefined`) gets
  no table at all. A data declaration sees only the opaque head `U:f`, and no
  equation of `f` reduces, including equations that never make the call.
- **Intended rule:** `f` gets its table, and only the uncertified call becomes
  the opaque head `U:g`. The closed evaluator still runs first, with the table
  as fallback.
- **Workaround:** Give the helper checked equations, or move the uncovered case
  into a separate function.
- **Status:** Under investigation. A first attempt installed the incomplete
  table as `T:f`; the next design places the equations on the opaque head `U:f`
  instead.

Here, the `Succ` branch calls `stub = undefined`, so `myTy` receives no checked
equations and even `myTy Zero :~: Int` stays stuck (`GHC-83865`):

```{.haskell .fail data-expect="GHC-83865"}
{-# LANGUAGE DependentTypes #-}
module L2WholeFunctionStuck where

import Data.Kind (Type)
import Data.Nat.Dependent (Nat (..))
import Data.Type.Equality ((:~:) (Refl))

stub :: Nat -> Type
stub = undefined

myTy :: Nat -> Type
myTy Zero     = Int
myTy (Succ k) = stub k

-- Even though `myTy Zero` does not touch `stub`, `myTy` has no equations (L2).
stuckOnZero :: myTy Zero :~: Int
stuckOnZero = Refl
```

Giving `stub` checked equations restores reduction for `myTy`:

```haskell
{-# LANGUAGE DependentTypes #-}
module L2Workaround where

import Data.Kind (Type)
import Data.Nat.Dependent (Nat (..))
import Data.Type.Equality ((:~:) (Refl))

stub :: Nat -> Type
stub _ = Bool

myTy :: Nat -> Type
myTy Zero     = Int
myTy (Succ k) = stub k

zeroChecks :: myTy Zero :~: Int
zeroChecks = Refl
```

### L3. A call without checked equations as a retained argument {#l3}

<p class="ambig-meta"><span class="ambig-status ambig-status--open">Open</span> <span class="ambig-links">Roadmap: <a href="/roadmap/#partial-cards">Dependent products</a> &middot; <a href="https://ghc.serokell.io/dh#dependent-products">Serokell card</a> &middot; <a href="https://github.com/ghc-proposals/ghc-proposals/blob/master/proposals/0378-dependent-type-design.rst">Proposal #378</a></span></p>

- **Sources:** GHC Proposal #378 (*"Dependent application and the Static
  Subset"*) allows `f (reverse xs)` as a retained argument because *"reverse
  equals only itself and xs equals only itself"*.
- **Limit:** A retained argument cannot be a call of a function that has no
  checked source equations. For example, `fromInt :: Int -> Nat` recurses on
  `Int`; GHC rejects `vreplicate (fromInt k) 'x'` with `GHC-83605` (*"No
  checked source equations are available for 'fromInt' in this retained
  argument"*). The `TERMINATING` pragma does not help here.
- **Reason:** Without a type-checker plugin, GHC uses a call in a retained
  argument only through its checked equations. A type signature still accepts
  the same call as a type equal only to itself (see [T1](#t1)).
- **Workaround:** Bind the call to a local variable
  (`let n = fromInt k in vreplicate n 'x'`) when the result type does not name
  the call. When the signature names `Vec Char (fromInt k)`, the local variable
  `n` does not match `fromInt k` (`GHC-83865`).
- **Status:** Open.

Click **Verify Failure (Wasm)** to see GHC reject `vreplicate (fromInt k) 'x'`
with `GHC-83605`:

```{.haskell .fail data-expect="GHC-83605"}
{-# LANGUAGE DependentTypes #-}
module L3RetainedUncertifiedFail where

import Data.Nat.Dependent (Nat (..))
import Data.Vec.Dependent (Vec (..))

fromInt :: Int -> Nat
fromInt n
  | n <= 0    = Zero
  | otherwise = Succ (fromInt (n - 1))

vreplicate :: foreach (n :: Nat) -> a -> Vec a n
vreplicate Zero     _ = VNil
vreplicate (Succ k) x = VCons x (vreplicate k x)

-- L3: `fromInt` has no checked source equations, so passing `(fromInt k)`
-- directly as a retained argument is rejected with GHC-83605.
badCall :: Int -> Vec Char (fromInt 2)
badCall k = vreplicate (fromInt k) 'x'
```

### L4. Prelude functions with rewrite rules {#l4}

<p class="ambig-meta"><span class="ambig-status ambig-status--implemented">Resolved for boot rules (a797886e50, e2901780fa)</span> <span class="ambig-links">Roadmap: <a href="/roadmap/#dec-l4">Open term evaluator</a> &middot; <a href="https://ghc.serokell.io/dh#open-term-evaluator">Serokell card</a> &middot; <a href="https://gitlab.haskell.org/ghc/ghc/-/issues/27413">GHC #27413</a></span></p>

- **Former limit:** With rewrite rules enabled (`-O1` and `-O2`), GHC previously
  refused proofs that used the equations of `Prelude` functions such as `map` or
  `(++)` (`GHC-83605`).
- **Resolution:** GHC now trusts the rewrite rules of the GHC boot libraries
  (such as `base`) in source proofs and closed calls, so proofs over `map` and
  `(++)` compile cleanly at `-O0`, `-O1`, and `-O2`. A trusted boot rule can
  make a call diverge or throw where its equations give a value, but never
  returns a different value, preserving soundness up to divergence.
- **Still refused:** A user `RULES` pragma outside the boot libraries that can
  alter a call (either directly on the function or transitively through an
  unfolding or the right-hand side of an active rule, such as a user rule on
  `build` when `map` rewrites to `build`). Checked user `map` rules in
  identity, cons, and composition shapes are accepted.
- **Status:** Implemented for boot library rules
  ([`a797886e50`](https://github.com/TharkunAB/dependent-ghc/commit/a797886e50),
  [`1fbf7857b8`](https://github.com/TharkunAB/dependent-ghc/commit/1fbf7857b8),
  [`e2901780fa`](https://github.com/TharkunAB/dependent-ghc/commit/e2901780fa)). See
  `Note [Rewrite rules and final-Core tables]` in `GHC.Tc.Gen.SourceTable`.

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

<p class="ambig-meta"><span class="ambig-status ambig-status--open">Open</span> <span class="ambig-links">Roadmap: <a href="/roadmap/#partial-cards">Promote classes</a> &middot; <a href="https://ghc.serokell.io/dh#promote-classes">Serokell card</a></span></p>

- **Limit:** GHC does not reduce a class method in a type when the method gets
  its dictionary from a class constraint (such as
  `g :: Size a => foreach (x :: a) -> Vec Char (size x) -> Int`). Calling
  `g True v` is rejected with `GHC-83605`; binding `let t = True` fails with
  `GHC-83865` because `size @Bool $dSize t` stays stuck.
- **Workaround:** Specialize to a known instance (`foreach (x :: Bool) -> ...`),
  where the method reduces cleanly.
- **Status:** Open.

Click **Verify Failure (Wasm)** to observe `GHC-83605` on the constrained method
call:

```{.haskell .fail data-expect="GHC-83605"}
{-# LANGUAGE DependentTypes #-}
module L5ClassMethodFail where

import Data.Nat.Dependent (Nat (..))
import Data.Vec.Dependent (Vec (..))

class Size a where
  size :: a -> Nat

instance Size Bool where
  size False = Zero
  size True  = Succ Zero

g :: Size a => foreach (x :: a) -> Vec Char (size x) -> Int
g _ _ = 0

-- L5: method dictionary comes from a constraint -> rejected with GHC-83605.
badMethod :: Vec Char (Succ Zero) -> Int
badMethod v = g True v
```

Specializing the signature to the known `Bool` instance compiles cleanly:

```haskell
{-# LANGUAGE DependentTypes #-}
module L5KnownInstanceWorkaround where

import Data.Nat.Dependent (Nat (..))
import Data.Vec.Dependent (Vec (..))

class Size a where
  size :: a -> Nat

instance Size Bool where
  size False = Zero
  size True  = Succ Zero

-- Workaround for L5: specialize to a known instance (Bool).
h :: foreach (x :: Bool) -> Vec Char (size x) -> Int
h _ _ = 0

goodMethod :: Vec Char (Succ Zero) -> Int
goodMethod v = h True v
```

### L6. Computation over numeric types and constants in types {#l6}

<p class="ambig-meta"><span class="ambig-status ambig-status--implemented">Resolved for closed evaluation (Wave 9a)</span> <span class="ambig-links">Roadmap: <a href="/roadmap/#dec-l6">Closed term evaluator</a> &middot; <a href="https://ghc.serokell.io/dh#closed-term-evaluator">Serokell card</a> &middot; <a href="https://github.com/ghc-proposals/ghc-proposals/pull/509">Proposal #509</a></span></p>

- **Former limit:** Functions over `Int`, `Word`, or `Integer` stayed stuck in
  types, and closed calls returning `Int` (such as `length [True, False, True]`)
  failed with `GHC-70565`.
- **Resolution:** The closed evaluator supports `Int`, `Word`, and small
  `Integer` values (`'IS n#`) as arguments and results (including in lists),
  `fromIntegral`, numeral-first `List Int` equalities
  (`[2, 4, 6] :~: doubleAll [1, 2, 3]`), promoted string literals at kind
  `List Char` (`"abc"`), certified guard/`if` `Num` instances, and nullary `Int`
  constants as arguments to closed calls (`addOne two` reduces to `3`). Imported
  0-ary top-level constants work as opaque retained indices (`TermVarTy`) with
  structural unification.
- **Still open / boundaries:** Large arbitrary-precision `Integer` literals
  outside `Int#` range (`IP`/`IN`) and arbitrary uncertified `Num` instances
  stay outside closed evaluation. A bare top-level constant in a type signature
  (`two` gives `GHC-45510`) and body unfolding of a 0-ary algebraic top-level
  constant (`double two` stays stuck) remain open under `Function promotion`.
- **Status:** Implemented for closed evaluation
  ([`ab3d5e7723`](https://github.com/TharkunAB/dependent-ghc/commit/ab3d5e7723),
  [`daeba445a4`](https://github.com/TharkunAB/dependent-ghc/commit/daeba445a4),
  [`48afa05bc2`](https://github.com/TharkunAB/dependent-ghc/commit/48afa05bc2),
  [`f6670ee449`](https://github.com/TharkunAB/dependent-ghc/commit/f6670ee449),
  [`44a33e4e44`](https://github.com/TharkunAB/dependent-ghc/commit/44a33e4e44)). See
  `Note [Int values in closed calls]` in `GHC.Tc.Gen.ClosedEval`.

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

<p class="ambig-meta"><span class="ambig-status ambig-status--open">Open (upstream GHC #17368)</span> <span class="ambig-links">Roadmap: <a href="/roadmap/#open-cards">Homogeneous equality</a> &middot; <a href="https://ghc.serokell.io/dh#homogeneous-equality">Serokell card</a> &middot; <a href="https://gitlab.haskell.org/ghc/ghc/-/issues/17368">GHC #17368</a></span></p>

- **Sources:** The ICFP 2017 specification paper uses homogeneous equality;
  upstream GHC tracks this in
  [GHC issue #17368](https://gitlab.haskell.org/ghc/ghc/-/issues/17368).
- **Limit:** Primitive equality `~#` in Core remains heterogeneous
  (`forall k1 k2. k1 -> k2 -> CONSTRAINT ZeroBitRep`). GADT matches and
  constructor wrappers locally pair coercions with kind coercions when the two
  kinds differ, without making `~#` itself homogeneous.
- **Status:** Open upstream.
