---
title: "Implementation Notes, Ambiguities, and Errata"
description: "Live record of GHC Proposal #378 errata, Dependent Haskell design ambiguities (B1-B5), constructor telescopes (C1-C3), extensions (E1), termination (T1-T2), and known limitations (L1-L2), synced with docs/dependent-haskell/IMPLEMENTATION-NOTES.md and runnable in WebAssembly GHCi."
prev: /changelog/
next: /status/
src: content/Ambiguities.md
playground: true
---

This page tracks specification errata, design ambiguities, constructor
telescopes, extension defaults, termination rules, and known limitations in
Dependent Haskell for GHC. It stays synced with
[`docs/dependent-haskell/IMPLEMENTATION-NOTES.md`](https://github.com/TharkunAB/ghc/blob/dependent-haskell/docs/dependent-haskell/IMPLEMENTATION-NOTES.md)
and
[`docs/dependent-haskell/PROPOSAL-378.md`](https://github.com/TharkunAB/ghc/blob/dependent-haskell/docs/dependent-haskell/PROPOSAL-378.md#5-inconsistencies-in-proposal-378-and-their-resolution)
in [`TharkunAB/ghc`](https://github.com/TharkunAB/ghc/tree/dependent-haskell).

Every runnable block on this page executes live against the shipped WebAssembly
GHCi compiler (`802864c67f`). Click **Check in GHCi (Wasm)** or
**Verify Failure (Wasm)** to observe the live behavior, or click **Edit** to
test variations directly in the browser.

## Source precedence

When sources conflict or omit a detail, `TharkunAB/ghc` applies this order of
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

| ID | Topic | Status | Live demo |
| :--- | :--- | :--- | :--- |
| [A1](#erratum-378-foreach) | Proposal #378 §4.8 vs §4.14: implicit quantification under `foreach .` | <span class="ambig-status ambig-status--implemented">Erratum resolved</span> | Rejected + fixed |
| [B1](#b1) | Default visibility of a function body (`f` vs `f (..)`) | <span class="ambig-status ambig-status--implemented">Implemented</span> | Syntax + opaque fail |
| [B2](#b2) | Import lists and bodies (`-Wmissing-body-imports`, `GHC-52962`) | <span class="ambig-status ambig-status--implemented">Implemented</span> | Warning + clean |
| [B3](#b3) | Exported body using a withheld function (`-Wexported-body-uses-withheld`, `GHC-52961`) | <span class="ambig-status ambig-status--implemented">Implemented</span> | Warning demo |
| [B4](#b4) | Visibility of typeclass instance method bodies | <span class="ambig-status ambig-status--implemented">Implemented</span> | Spec note |
| [B5](#b5) | Computation with a body that is not exported (`WithheldBodyId`) | <span class="ambig-status ambig-status--implemented">Implemented</span> | Open + closed stuck |
| [C1](#c1) | Equality contexts after and between retained `foreach` fields (`#6`) | <span class="ambig-status ambig-status--implemented">Implemented</span> | Live GADT + Given |
| [C2](#c2) | Result index computed directly from a retained field | <span class="ambig-status ambig-status--implemented">Implemented</span> | Live computed index |
| [C3](#c3) | Promotion of a constructor with a field equality | <span class="ambig-status ambig-status--open">Limitation (L1)</span> | See [L1](#l1) |
| [E1](#e1) | `-XDependentTypes` does not imply `NoListTuplePuns` | <span class="ambig-status ambig-status--implemented">Implemented</span> | Live `IO ()` + puns |
| [T1](#t1) | Function without a termination proof stays opaque in types | <span class="ambig-status ambig-status--implemented">Implemented</span> | Opaque stuck fail |
| [T2](#t2) | The `{-# TERMINATING f #-}` pragma | <span class="ambig-status ambig-status--implemented">Implemented</span> | Live pragma proof |
| [L1](#l1) | Promotion of a constructor with an equality after a retained field | <span class="ambig-status ambig-status--open">Open</span> | Rejected + workaround |
| [L2](#l2) | Function calling a non-certified helper in one equation | <span class="ambig-status ambig-status--partly">Under investigation</span> | Stuck + workaround |

---

## A. Specification errata (GHC Proposal #378)

### A1. Implicit quantification under an outermost invisible `foreach .` {#erratum-378-foreach}

<p class="ambig-meta"><span class="ambig-status ambig-status--implemented">Erratum resolved (c732071094)</span></p>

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
- **Resolution:** `TharkunAB/ghc` follows §4.14. A signature that starts with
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
  [`c732071094`](https://github.com/TharkunAB/ghc/commit/c732071094). See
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
resolves each boundary question.

### B1. Default visibility of a body {#b1}

<p class="ambig-meta"><span class="ambig-status ambig-status--implemented">Implemented</span></p>

- **Sources:** The thesis rule applies to items in an export list. Agda exports
  a body unless the definition is inside an `abstract` or `opaque` block.
  Idris 2 exports a body only for `public export`. Lean 4 exposes a `def` body
  only with `@[expose]`.
- **Resolution:** In a `-XDependentTypes` module with an export list, the item
  `f` exports only the name and type of `f`. The item `f (..)` also exports the
  body. A module without an export list exports all bodies, because Haskell
  exports all names in that case. A module without `-XDependentTypes` exports
  all bodies (the Opt-In Principle).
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
  ([`a34f8f4fda`](https://github.com/TharkunAB/ghc/commit/a34f8f4fda)). See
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
  ([`544e9d83af`](https://github.com/TharkunAB/ghc/commit/544e9d83af)). See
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
  ([`d6fb06cb38`](https://github.com/TharkunAB/ghc/commit/d6fb06cb38)). Open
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

---

## C. Constructor telescopes

### C1. An equality after a retained field {#c1}

<p class="ambig-meta"><span class="ambig-status ambig-status--implemented">Implemented (issue #6)</span></p>

- **Sources:** Eisenberg's thesis (§3.1) uses constructors with *"an equality
  constraint after a runtime argument"*, such as
  `Stepped :: Π (e' :: Expr '[] ty) → ('eval e ∼ 'eval e') ⇒ StepResult e`,
  and states that *"generalizing this form poses no real difficulty"*. In Pico
  (thesis §5), *"later binders may depend on earlier ones"*. In the ICFP 2017
  core language, a coercion abstraction can occur under a relevant abstraction.
  Proposal #402 permits *"a free order of quantifiers"*.
- **Resolution:** A constructor with a `foreach` field accepts `(~)` equality
  contexts after its fields, and also between fields. The constraints can
  mention earlier fields. The worker takes each coercion at its position in the
  telescope, and pattern matching brings it into scope as a Given after the
  earlier field patterns.
- **Reason:** The equality mentions a field, so its evidence must come after
  that field. The coercions carry no runtime representation.
- **Status:** Implemented
  ([`0e7fef8a4c`](https://github.com/TharkunAB/ghc/commit/0e7fef8a4c),
  [`eec2a84644`](https://github.com/TharkunAB/ghc/commit/eec2a84644)). A class
  constraint after a field, a `forall` after a field, and such a context paired
  with a prefix context or existential are not supported yet.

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
  ([`037afa04e8`](https://github.com/TharkunAB/ghc/commit/037afa04e8)).

### C3. Promotion of a constructor with a field equality {#c3}

<p class="ambig-meta"><span class="ambig-status ambig-status--open">Limitation (see L1)</span></p>

- **Resolution:** GHC rejects promoting a constructor that has an equality
  context after its fields. See [L1](#l1) for sources, reason, and workaround.

Both **C1** (equality context after a `foreach` field) and **C2** (computed
result index) compile and run live in WebAssembly GHCi:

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

-- C2: result index computed directly from the retained field.
data CmpA (m :: Nat) (n :: Nat) where
  LTNatA :: foreach (z :: Nat) -> CmpA m (plus m (Succ z))

ltZeroTwoA :: CmpA Zero (Succ (Succ Zero))
ltZeroTwoA = LTNatA (Succ Zero)
```

---

## E. Extensions

### E1. `DependentTypes` and list and tuple puns {#e1}

<p class="ambig-meta"><span class="ambig-status ambig-status--implemented">Implemented</span></p>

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
  ([`6df04e1a00`](https://github.com/TharkunAB/ghc/commit/6df04e1a00)).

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

---

## T. Termination of functions in types

GHC uses the equations of a function in types only when its certifier accepts
the function, including a termination proof. The entries below record what GHC
does without a proof and how a user asserts termination.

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
  pragma is allowed under Safe Haskell (like `UndecidableInstances`). Under
  `-Wtotality`, an asserted function and its callers are reported as unknown
  totality because termination was asserted rather than proved. Without
  `-XDependentTypes`, the lexer warns under `-Wunrecognised-pragmas` and
  ignores it.
- **Status:** Implemented in both certifiers
  ([`43f6eef884`](https://github.com/TharkunAB/ghc/commit/43f6eef884),
  [`24dd1aca2e`](https://github.com/TharkunAB/ghc/commit/24dd1aca2e),
  [`755497baf5`](https://github.com/TharkunAB/ghc/commit/755497baf5)). See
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

## L. Known limitations

The entries below track programs that the Dependent Haskell specification allows
but that `TharkunAB/ghc` does not yet accept, or accepts only in part.

### L1. Promotion of a constructor with an equality after a retained field {#l1}

<p class="ambig-meta"><span class="ambig-status ambig-status--open">Open</span></p>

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

<p class="ambig-meta"><span class="ambig-status ambig-status--partly">Under investigation</span></p>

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
