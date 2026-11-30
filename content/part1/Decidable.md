---
title: "Decidable: Booleans and decision procedures"
prev: /quantifiers/
next: /lists/
src: content/part1/Decidable.md
module: PLFH.Part1.Decidable
plfaChapter: https://plfa.inf.ed.ac.uk/Decidable/
---

We have a choice as to how to represent relations and predicates:

- As an inductive GADT of **evidence** that the relation holds (like `LE m n`
  in [Relations](/relations/)).
- As a function that **computes** a `Bool` (`True` or `False`).

In this chapter we explore the relationship between evidence and computation,
and introduce **decidable propositions** (`Dec p`), which combine the best of
both worlds: a decision procedure *computes* whether a proposition holds and
simultaneously *returns proof evidence* (`Yes p` or `No (Not p)`) certifying
its answer.

## Imports

We import `Type`, `(:~:)`, `Void`, `GHC.Sigma`, `Nat` and `plus`, `cong` from
[Induction](/induction/), `Iff` from [Isomorphism](/isomorphism/), `Not` from
[Negation](/negation/), `Bin` from [Naturals](/naturals/), and our inductive
relations from [Relations](/relations/).

```haskell
{-# LANGUAGE DependentTypes, ListTuplePuns #-}
module PLFH.Part1.Decidable
  ( Not
  , leBool (..)
  , tBool (..)
  , leBoolToLE
  , leToLeBool
  , Dec (..)
  , eraseDec (..)
  , toWitness
  , fromWitness
  , decNot
  , decAnd
  , decOr
  , decImp
  , decIff
  , zeroNeqSucc
  , decEqNat
  , decLeNat
  , decLtNat
  , decEven
  , decOdd
  , decEqBin
  , decOne
  , decCan
  , Reflects (..)
  , reflectsToDec
  , Sigma (..)
  , NatWitness
  , mkNatWitness
  , plusExists
  ) where

import Data.Kind (Type)
import Data.Type.Equality ((:~:) (Refl))
import Data.Void (Void, absurd)
import GHC.Sigma (Sigma (Pair))
import Data.Nat.Dependent (Nat (..), minus (..), plus (..))
import PLFH.Part1.Induction (cong)
import PLFH.Part1.Isomorphism (Iff (..))
import PLFH.Part1.Naturals (Bin (..))
import PLFH.Part1.Negation (Not)
import PLFH.Part1.Relations (Can (..), Even (..), LE (..), LT' (..), Odd (..), One (..), invSleS)
```

## Evidence vs. Computation

A Boolean-valued function such as `leBool :: Nat -> Nat -> Bool` (`_≤ᵇ_` in
PLFA) returns a single bit (`True` or `False`). To turn a Boolean back into a
proposition, we write a term-to-`Type` large elimination `tBool :: Bool -> Type`
mapping `True` to unit `()` and `False` to `Void`. We can then prove soundness
(`leBoolToLE`) and completeness (`leToLeBool`) directly between `tBool (leBool m n)`
and the inductive relation `LE m n`:

```haskell
-- | Test whether a natural number is zero.
isZeroNat :: Nat -> Bool
isZeroNat Zero     = True
isZeroNat (Succ _) = False

-- | Boolean less-than-or-equal test (`_≤ᵇ_`), defined via truncated subtraction.
leBool :: Nat -> Nat -> Bool
leBool Zero     _ = True
leBool (Succ m) n = isZeroNat (minus (Succ m) n)

-- | Lift a `Bool` to a proposition (`T` in PLFA) via term-to-`Type` large elimination.
tBool :: Bool -> Type
tBool True  = type ()
tBool False = type Void

-- | Soundness helper over `isZeroNat (minus m n)`.
minusZeroToLE :: foreach (m n :: Nat) -> tBool (isZeroNat (minus m n)) -> LE m n
minusZeroToLE Zero     _        () = ZleN
minusZeroToLE (Succ _) Zero     v  = absurd v
minusZeroToLE (Succ m) (Succ n) t  = SleS (minusZeroToLE m n t)

-- | Soundness of `leBool`: if `leBool m n` is `True`, then `LE m n` holds (`≤ᵇ→≤`).
leBoolToLE :: foreach (m n :: Nat) -> tBool (leBool m n) -> LE m n
leBoolToLE Zero     _ () = ZleN
leBoolToLE (Succ m) n t  = minusZeroToLE (Succ m) n t

-- | Completeness helper over `isZeroNat (minus m n)`.
leToMinusZero :: foreach (m n :: Nat) -> LE m n -> tBool (isZeroNat (minus m n))
leToMinusZero Zero     _        ZleN     = ()
leToMinusZero (Succ m) (Succ n) (SleS p) = leToMinusZero m n p

-- | Completeness of `leBool`: if `LE m n` holds, then `leBool m n` is `True` (`≤→≤ᵇ`).
leToLeBool :: foreach (m n :: Nat) -> LE m n -> tBool (leBool m n)
leToLeBool Zero     _ ZleN = ()
leToLeBool (Succ m) n p    = leToMinusZero (Succ m) n p
```

Conversely, inductive evidence like `LE m n` explains *why* the relation holds
(and lets us skip impossible cases in proofs) but forces the caller to build
derivations like `SleS (SleS ZleN)` by hand.

### Peano's postulate

Using `Not` from [Negation](/negation/), Peano's postulate states that `Zero`
is never equal to `Succ n`:

```haskell
-- | Peano's postulate: Zero is never equal to any successor.
zeroNeqSucc :: Not (Zero :~: Succ n)
zeroNeqSucc eq = case eq of {}
```

## The best of both worlds: `Dec`

A proposition `p :: Type` is **decidable** (`Dec p`) if we can construct
either a proof of `p` (`Yes`) or a refutation `Not p` (`No`). Erasing a
decision (`eraseDec`, written `⌊_⌋` in PLFA) yields a `Bool`, and `toWitness` /
`fromWitness` bridge `tBool (eraseDec d)` back to `p`:

```haskell
-- | Evidence that a proposition `p` is decidable.
data Dec (p :: Type) where
  Yes :: p     -> Dec p
  No  :: Not p -> Dec p

-- | Erase a decision to its underlying `Bool` (`⌊_⌋`).
eraseDec :: Dec p -> Bool
eraseDec (Yes _) = True
eraseDec (No  _) = False

-- | Extract evidence `p` when `eraseDec d` computes to `True` (`toWitness`).
toWitness :: foreach (d :: Dec p) -> tBool (eraseDec d) -> p
toWitness d = case d of
  Yes p -> \_ -> p
  No  _ -> \v -> absurd v

-- | Witness that `eraseDec d` is `True` whenever `p` holds (`fromWitness`).
fromWitness :: foreach (d :: Dec p) -> p -> tBool (eraseDec d)
fromWitness d = case d of
  Yes _  -> \_ -> ()
  No  np -> \p -> np p
```

Like `Bool`, `Dec p` has two constructors, so we can branch on it at runtime
in ordinary Haskell programs; unlike `Bool`, each branch delivers a
machine-checked proof (`p` or `Not p`) directly into scope. As PLFA puts it:
*a decision procedure proves itself correct, as attested by its type.*

### Logical connectives for decidables

Every Boolean connective (`not`, `&&`, `||`, implication, bi-implication)
lifts directly to decidable propositions:

```haskell
-- | Decidable propositions are closed under negation, conjunction, disjunction,
-- implication, and bi-implication.
decNot :: Dec p -> Dec (Not p)
decNot (Yes p)  = No (\np -> np p)
decNot (No  np) = Yes np

decAnd :: Dec p -> Dec q -> Dec (p, q)
decAnd (Yes p) (Yes q) = Yes (p, q)
decAnd (No np) _       = No (\(p, _) -> np p)
decAnd _       (No nq) = No (\(_, q) -> nq q)

decOr :: Dec p -> Dec q -> Dec (Either p q)
decOr (Yes p) _       = Yes (Left p)
decOr _       (Yes q) = Yes (Right q)
decOr (No np) (No nq) = No (either np nq)

decImp :: Dec p -> Dec q -> Dec (p -> q)
decImp (No np) _       = Yes (\p -> absurd (np p))
decImp _       (Yes q) = Yes (const q)
decImp (Yes p) (No nq) = No (\f -> nq (f p))

decIff :: Dec p -> Dec q -> Dec (Iff p q)
decIff dp dq = case decAnd (decImp dp dq) (decImp dq dp) of
  Yes (f, g) -> Yes (Iff f g)
  No nfg     -> No (\(Iff f g) -> nfg (f, g))
```

Notice that just as in PLFA's discussion of overlapping equations, when both
`dp` and `dq` are `No` in `decAnd` (or both `Yes` in `decOr`), Haskell's
top-to-bottom clause ordering deterministically selects the first matching
clause, both choices are equally valid proofs.

### Decidable equality (`_≟_`) and ordering (`_≤?_`, `_<?_`) on `Nat`

With `foreach`, `EmptyCase`, and unified `cong Succ`, decidable equality,
weak inequality, and strict inequality on natural numbers are all direct
structural recursions:

```haskell
-- | Decidable propositional equality on Nat (`_≡ℕ?_`).
decEqNat :: foreach (m n :: Nat) -> Dec (m :~: n)
decEqNat Zero     Zero     = Yes Refl
decEqNat Zero     (Succ _) = No (\case {})
decEqNat (Succ _) Zero     = No (\case {})
decEqNat (Succ m) (Succ n) = case decEqNat m n of
  Yes eq -> Yes (cong Succ eq)
  No neq -> No (\Refl -> neq Refl)

-- | Decidable less-than-or-equal relation on Nat (`_≤?_`).
decLeNat :: foreach (m n :: Nat) -> Dec (LE m n)
decLeNat Zero     _        = Yes ZleN
decLeNat (Succ _) Zero     = No (\case {})
decLeNat (Succ m) (Succ n) = case decLeNat m n of
  Yes p -> Yes (SleS p)
  No np -> No (\p -> np (invSleS p))

-- | Decidable strict less-than relation on Nat (`_<?_`).
decLtNat :: foreach (m n :: Nat) -> Dec (LT' m n)
decLtNat Zero     Zero     = No (\case {})
decLtNat Zero     (Succ _) = Yes ZltS
decLtNat (Succ _) Zero     = No (\case {})
decLtNat (Succ m) (Succ n) = case decLtNat m n of
  Yes p -> Yes (SltS p)
  No np -> No (\case SltS q -> np q)
```

### Decidable parity, Boolean reflection (`Reflects`), and `Bin-decidable`

Parity (`decEven`, `decOdd`) is decided by direct two-step structural recursion
on `Nat` (`Zero`, `Succ Zero`, `Succ (Succ n)`). And
whenever we *do* wish to bridge a Boolean `b :: Bool` back to a proposition
`p`, the standard **`Reflects p b`** GADT packages `OfTrue :: p -> Reflects p True`
and `OfFalse :: Not p -> Reflects p False`, from which `reflectsToDec` immediately produces `Dec p`.

Finally, as a bonus extension beyond PLFA's `Decidable` chapter, we also prove
decidability for the binary-numeral predicates introduced in
[Naturals](/naturals/) and [Relations](/relations/): propositional equality
(`decEqBin`), positive canonical form (`decOne`), and canonical form
(`decCan`) are all decidable on `Bin`.

```haskell
-- | Decidable evenness predicate on Nat.
decEven :: foreach (n :: Nat) -> Dec (Even n)
decEven Zero            = Yes EvenZ
decEven (Succ Zero)     = No (\case EvenS o -> case o of {})
decEven (Succ (Succ n)) = case decEven n of
  Yes ev  -> Yes (EvenS (OddS ev))
  No  nev -> No (\case EvenS (OddS ev) -> nev ev)

-- | Decidable oddness predicate on Nat.
decOdd :: foreach (n :: Nat) -> Dec (Odd n)
decOdd Zero            = No (\case {})
decOdd (Succ Zero)     = Yes (OddS EvenZ)
decOdd (Succ (Succ n)) = case decOdd n of
  Yes od  -> Yes (OddS (EvenS od))
  No  nod -> No (\case OddS (EvenS od) -> nod od)

-- | Boolean reflection: ties a proposition `p` to a promoted `Bool` `b`.
data Reflects (p :: Type) (b :: Bool) where
  OfTrue  :: p -> Reflects p True
  OfFalse :: Not p -> Reflects p False

-- | Reflecting a Boolean yields a decision procedure.
reflectsToDec :: foreach (b :: Bool) -> Reflects p b -> Dec p
reflectsToDec True  (OfTrue p)   = Yes p
reflectsToDec False (OfFalse np) = No np

-- | Decidable equality on binary numbers (`Bin`).
decEqBin :: foreach (a b :: Bin) -> Dec (a :~: b)
decEqBin Nil    Nil    = Yes Refl
decEqBin Nil    (X0 _) = No (\case {})
decEqBin Nil    (X1 _) = No (\case {})
decEqBin (X0 _) Nil    = No (\case {})
decEqBin (X0 _) (X1 _) = No (\case {})
decEqBin (X0 a) (X0 b) = case decEqBin a b of
  Yes Refl -> Yes Refl
  No  neq  -> No (\Refl -> neq Refl)
decEqBin (X1 _) Nil    = No (\case {})
decEqBin (X1 _) (X0 _) = No (\case {})
decEqBin (X1 a) (X1 b) = case decEqBin a b of
  Yes Refl -> Yes Refl
  No  neq  -> No (\Refl -> neq Refl)

-- | Decidable `One` predicate (`One?`).
decOne :: foreach (b :: Bin) -> Dec (One b)
decOne Nil         = No (\case {})
decOne (X0 b)      = case decOne b of
  Yes o  -> Yes (OneX0 o)
  No  no -> No (\case OneX0 o -> no o)
decOne (X1 Nil)    = Yes OneX1
decOne (X1 (X0 b)) = case decOne (X0 b) of
  Yes o  -> Yes (OneX1' o)
  No  no -> No (\case OneX1' o -> no o)
decOne (X1 (X1 b)) = case decOne (X1 b) of
  Yes o  -> Yes (OneX1' o)
  No  no -> No (\case OneX1' o -> no o)

-- | Decidable canonical-form predicate (`Can?`).
decCan :: foreach (b :: Bin) -> Dec (Can b)
decCan Nil         = No (\case CanOne o -> case o of {})
decCan (X0 Nil)    = Yes CanZ
decCan (X0 (X0 b)) = case decOne (X0 b) of
  Yes o  -> Yes (CanOne (OneX0 o))
  No  no -> No (\case CanOne (OneX0 o) -> no o)
decCan (X0 (X1 b)) = case decOne (X1 b) of
  Yes o  -> Yes (CanOne (OneX0 o))
  No  no -> No (\case CanOne (OneX0 o) -> no o)
decCan (X1 b)      = case decOne (X1 b) of
  Yes o  -> Yes (CanOne o)
  No  no -> No (\case CanOne o -> no o)
```

## Witness-carrying dependent pairs (`Sigma`)

In Agda, the `From-yes` / `T` combinator lets proof-carrying code turn a
decidable test on closed values (such as `2 ≤? 4`) into an implicit proof
discharged automatically during type checking.

In Dependent Haskell, type-class / constraint solving plays the analogous role
of automatically discharging statically known invariants, while at runtime
we carry existential witnesses directly using retained dependent pairs
`GHC.Sigma.Sigma` (`some (x :: a) | p x`, constructed with `Pair x px`):

```haskell
-- | A dependent pair carrying a runtime natural `k` and evidence that Zero <= k.
type NatWitness = some (k :: Nat) | LE Zero k

-- | Package any runtime natural with its proof of Zero <= k.
mkNatWitness :: Nat -> NatWitness
mkNatWitness k = Pair k ZleN

-- | Inline retained dependent sum returned directly from a `foreach` function.
plusExists :: foreach (m n :: Nat)
           -> some (k :: Nat) | k :~: plus m n
plusExists m n = Pair (plus m n) Refl
```

## Exercises

### Exercise `iff-erasure` (practice)

Prove that erasing `decAnd`, `decOr`, `decNot`, and `decIff` agrees with the
corresponding Boolean operators on `Bool`, for example
`eraseDec (decAnd dp dq) :~: (eraseDec dp && eraseDec dq)`.

```{.haskell .exercise data-verify="__plfh_c :: (forall p q. Dec p -> Dec q -> Bool) -> Bool ;; __plfh_c f = f (Yes True) (Yes True) && f (No (\\v -> v)) (Yes True) && f (Yes True) (No (\\v -> v)) && f (No (\\v -> v)) (No (\\v -> v)) ;; __plfh_use = __plfh_c eraseDecAndOk" data-verify-eval="__plfh_use" data-verify-hint="Define eraseDecAndOk :: Dec p -> Dec q -> Bool checking eraseDec (decAnd dp dq) == (eraseDec dp && eraseDec dq) by pattern matching on dp and dq."}
eraseDecAndOk :: Dec p -> Dec q -> Bool
eraseDecAndOk = _
```

```{.haskell .solution}
eraseDecAndOk :: Dec p -> Dec q -> Bool
eraseDecAndOk dp dq = eraseDec (decAnd dp dq) == (eraseDec dp && eraseDec dq)
```

### Exercise `guarded-minus` (practice)

Using `LE n m`, define a guarded subtraction function
`guardedMinus :: foreach (m :: Nat) -> foreach (n :: Nat) -> LE n m -> Nat`
that subtracts `n` from `m` only when given evidence that `n ≤ m`, with an
absurd `case p of {}` in the impossible `Zero` / `Succ` branch.

```{.haskell .exercise data-verify-flags="-fno-enable-rewrite-rules -fplugin=Dependent.Plugin.ObsEq -fplugin-opt=Dependent.Plugin.ObsEq:tests=30" data-verify-imports="import Dependent.ObsEq (ObsConfig, checkObsEq, setMaxSize, setTests, totalObsConfig) ;; import PLFH.Part1.Naturals (monus (..))" data-verify="__plfh_cfg :: ObsConfig ;; __plfh_cfg = setMaxSize 8 (setTests 30 totalObsConfig) ;; __plfh_run :: Nat -> Nat -> Nat ;; __plfh_run m n = case decLeNat n m of { Yes p -> guardedMinus m n p; No _ -> Zero } ;; __plfh_ref :: Nat -> Nat -> Nat ;; __plfh_ref m n = case decLeNat n m of { Yes _ -> monus m n; No _ -> Zero } ;; __plfh_check :: foreach (m n :: Nat) -> __plfh_run m n :~: __plfh_ref m n ;; __plfh_check _ _ = checkObsEq __plfh_cfg" data-verify-hint="Define guardedMinus :: foreach (m :: Nat) -> foreach (n :: Nat) -> LE n m -> Nat matching monus m n (checked with ObsEq)."}
guardedMinus :: foreach (m :: Nat) -> foreach (n :: Nat) -> LE n m -> Nat
guardedMinus = _
```

```{.haskell .solution}
guardedMinus :: foreach (m :: Nat) -> foreach (n :: Nat) -> LE n m -> Nat
guardedMinus m        Zero     _        = m
guardedMinus Zero     (Succ _) p        = case p of {}
guardedMinus (Succ m) (Succ n) (SleS p) = guardedMinus m n p
```

## Changes from PLFA

- Uses `Data.Void.Void`, `EmptyCase`, and retained `foreach` witnesses to write constructive decision procedures (`Dec`), `Reflects`, and `some` pairs directly.
