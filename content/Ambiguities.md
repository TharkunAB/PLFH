---
title: "Implementation Notes, Ambiguities, and Errata"
description: "Live record of GHC Proposal #378 errata, Dependent Haskell design ambiguities (B1-B5), and known limitations (L1-L2), synced with docs/dependent-haskell/IMPLEMENTATION-NOTES.md and runnable in WebAssembly GHCi."
prev: /changelog/
next: /status/
src: content/Ambiguities.md
playground: true
---

This page tracks specification errata, design ambiguities, and known
limitations in Dependent Haskell for GHC. It stays synced with
[`docs/dependent-haskell/IMPLEMENTATION-NOTES.md`](https://github.com/TharkunAB/ghc/blob/dependent-haskell/docs/dependent-haskell/IMPLEMENTATION-NOTES.md)
and
[`docs/dependent-haskell/PROPOSAL-378.md`](https://github.com/TharkunAB/ghc/blob/dependent-haskell/docs/dependent-haskell/PROPOSAL-378.md#5-inconsistencies-in-proposal-378-and-their-resolution)
in [`TharkunAB/ghc`](https://github.com/TharkunAB/ghc/tree/dependent-haskell).

Every runnable block on this page executes live against the shipped WebAssembly
GHCi compiler (`06c5df8c9a`). Click **Check in GHCi (Wasm)** or
**Verify Failure (Wasm)** to observe the live behavior, or click **Edit** to
test variations directly in the browser.

## Source precedence

When sources conflict or omit a detail, `TharkunAB/ghc` applies this order of
precedence:

1. [GHC Proposal #378](https://github.com/ghc-proposals/ghc-proposals/blob/master/proposals/0378-dependent-type-design.rst)
   (*Design for Dependent Types*).
2. Accepted companion GHC proposals (`#99`, `#155`, `#281`, `#448`, `#547`, and others).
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

## L. Known limitations

The entries below track programs that the Dependent Haskell specification allows
but that `TharkunAB/ghc` does not yet accept, or accepts only in part.

### L1. Promotion of a constructor with an equality after a retained field {#l1}

<p class="ambig-meta"><span class="ambig-status ambig-status--open">Open</span></p>

- **Limit:** A constructor whose context after a retained field contains an
  equality, such as
  `LTNat :: foreach (z :: Nat) -> (n ~ plus m (Succ z)) => Cmp m n`, cannot be
  used as a promoted constructor in a type (and a context after a `foreach`
  field is currently rejected with `GHC-83605`).
- **Reason:** The kind of the promoted constructor would contain the equality.
  Accepted GHC Proposal #547 removed constraints from kinds, so such a kind
  needs a coercion argument to a promoted constructor, for which GHC has no
  design. Erasing the coercion from the kind is expected to be unsound together
  with evaluating functions in types.
- **Workaround:** Use an explicit propositional equality field (`:~:`) instead
  of an equality context when the constructor must be used or promoted.
- **Related limit:** GHC also does not promote a constructor with a single
  retained field and a computed result index, such as
  `LTNatA :: foreach (z :: Nat) -> CmpA m (plus m (Succ z))`, even though its
  kind needs no coercion.
- **Status:** Open. A solution needs its own design under the Proposal #547
  constraint.

Click **Verify Failure (Wasm)** to see GHC reject an equality context placed
after a `foreach` field (`GHC-83605`):

```{.haskell .fail data-expect="GHC-83605"}
{-# LANGUAGE DependentTypes #-}
module L1EqContextAfterField where

import Data.Nat.Dependent (Nat (..), plus (..))

data Cmp (m :: Nat) (n :: Nat) where
  LTNat :: foreach (z :: Nat) -> (n ~ plus m (Succ z)) => Cmp m n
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

### L2. A call of a function without equations in one equation {#l2}

<p class="ambig-meta"><span class="ambig-status ambig-status--partly">Under investigation</span></p>

- **Limit:** If one equation of a function calls a helper that has no checked
  equations (for example, a `Type`-returning stub defined as `undefined`), GHC
  publishes no equations for the entire function. Calls of that function in
  types stay stuck even on arguments covered by the other equations.
- **Reason:** Source-table certification currently accepts or rejects the whole
  function at once. Under GHC Proposal #378 (§4.6), an unreduced call is an
  opaque type equal only to itself, so only the equation that makes the
  uncertified call needs to stay stuck.
- **Workaround:** Give the helper real checked equations, or move the uncovered
  case into a separate function.
- **Status:** Under investigation.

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
