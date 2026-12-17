---
title: "Dependent Haskell Feature Tour"
description: "Hands-on 15-module interactive tour of -XDependentTypes in GHC 10.1: retained foreach, dependent pairs and records, runtime Type matching, type-level case/let/lambdas, matchability, promoted classes, erased existentials, and a zero-TypeFamilies proof that a monad is a monoid in the category of endofunctors."
src: content/Tour.md
playground: true
---

This tour walks through the core language building blocks of `-XDependentTypes`
across 15 runnable WebAssembly modules. Fourteen of the 15 modules use zero
`TypeFamilies`; Card 2.6 demonstrates `data family` promotion and unlifted kind
inference. For domain-oriented applications (web routes, typed SQL, effect
stacks, linear protocols, neural networks, codecs, units, and `printf`), see the
[Overview](/overview/). For compiler plugins (`ProofSearch`, `ObsEq`, `EqSat`,
`Refined`, and `Productivity`), see [Plugins](/plugins/).

::::: {.plfh-showcase-act id="act-1" data-act-num="1" data-act-title="Quantifiers & Data"}

## 1. Retained quantifiers, dependent pairs, records, and runtime types

This part introduces the core data and quantifier primitives of
`-XDependentTypes`: retained `foreach` (written `∏` under `-XUnicodeSyntax`),
dependent pairs (`some`), dependent records, runtime `Type` matching, and GADT
refutation.

### 1.1 Retained `foreach`, Peano arithmetic, and decimal numerals {#card-nat data-short-title="1.1 Peano & foreach"}

<div class="showcase-credits">
  <strong>Proposals:</strong>
  <a href="https://ghc-proposals.readthedocs.io/en/latest/proposals/0378-dependent-type-design.html#quantifiers">#378 §4.4–4.5 Quantifiers</a> &middot;
  <a href="https://ghc-proposals.readthedocs.io/en/latest/proposals/0364-unify-natural.html">#364 Unify <code>Nat</code> &amp; <code>Natural</code></a>
</div>

When a function takes `foreach (m :: Nat) -> plus m Zero :~: m`, pattern
matching on `m` refines `m` inside the return type. In the `Zero` clause, GHC
reduces `plus Zero Zero` to `Zero`, so `Refl` checks directly. In the `Succ m`
clause, GHC reduces `plus (Succ m) Zero` to `Succ (plus m Zero)`, and the
recursive call proves the inner equality. Ordinary Peano functions (`plus`) and
decimal literals (`2 + 3`) work at both the term and type levels without a
separate `type family` or singleton copy.

```haskell
{-# LANGUAGE DependentTypes #-}
module Peano where

import Data.Nat.Dependent (Nat (..), natToInt, plus (..), type (+))
import Data.Type.Equality.Dependent ((:~:) (Refl), cong)

-- Decimal numerals and (+) reduce directly at the type level:
twoPlusThree :: (2 + 3 :: Nat) :~: 5
twoPlusThree = Refl

-- Pattern matching on a retained `foreach` argument refines the return type:
plusIdentityR :: foreach (m :: Nat) -> plus m Zero :~: m
plusIdentityR Zero     = Refl
plusIdentityR (Succ m) = cong Succ (plusIdentityR m)

-- Multi-binder `foreach (m n p :: Nat)` quantifies three retained naturals at once:
plusAssoc :: foreach (m n p :: Nat) -> plus (plus m n) p :~: plus m (plus n p)
plusAssoc Zero     _ _ = Refl
plusAssoc (Succ m) n p = cong Succ (plusAssoc m n p)

five :: Int
five = natToInt (plus 2 3)
```

### 1.2 Dependent pairs (`some` / `Sigma`) and `OverloadedRecordDot` {#card-sigma data-short-title="1.2 Pairs & record dot"}

<div class="showcase-credits">
  <strong>Proposals:</strong>
  <a href="https://ghc-proposals.readthedocs.io/en/latest/proposals/0378-dependent-type-design.html#erasure">#378 §4.2 Predictable Erasure</a> &middot;
  <a href="https://ghc-proposals.readthedocs.io/en/latest/proposals/0282-record-dot-syntax.html">#282 Record Dot Syntax</a>
</div>

A dependent pair type `some (x :: a) | p x` (backed by `GHC.Sigma.Sigma`) pairs
a runtime value `x :: a` with a second value whose type `p x` mentions `x`. For
example, `EvenSigma 6 = some (k :: Nat) | plus k k :~: 6` packages the half `3`
together with the proof that `3 + 3 = 6`, and `SomeVec Char = some (n :: Nat) |
Vec Char n` packages a vector together with its runtime length.

Unlike erased `Exists` (shown in [Card 3.1](#card-exists)), a `some` pair keeps
its first component at runtime. Callers can read `p.first` directly, and a
function that takes a retained pair (`foreach (p :: SomeVec a)`) can project
`p.second` at type `Vec a (first p)`.

```haskell
{-# LANGUAGE DependentTypes, ListTuplePuns, OverloadedRecordDot, UndecidableInstances #-}
module DependentPairs where

import Data.Nat.Dependent (Nat (..), natToInt, plus (..))
import Data.Sigma.Dependent (Sigma (Pair), first)
import Data.Type.Equality ((:~:) (Refl))
import Data.Vec.Dependent (SomeVec, Vec (..), toListVec)
import GHC.Sigma.Projection (second)

-- A dependent pair carrying a witness `k` and a proof that `k + k == n`:
type EvenSigma (n :: Nat) = some (k :: Nat) | plus k k :~: n

halfOfSix :: EvenSigma 6
halfOfSix = Pair 3 Refl

-- Matching `Pair k Refl` exposes both the runtime witness `k` and its equality:
extractHalf :: Int
extractHalf = case halfOfSix of
  Pair k Refl -> natToInt k

-- `SomeVec Char` is `some (n :: Nat) | Vec Char n`: length and payload stay paired.
packedChars :: SomeVec Char
packedChars = Pair 3 (VCons 'd' (VCons 'e' (VCons 'p' VNil)))

-- Because `p` is bound with `foreach`, `p.second` has the dependent type `Vec a (first p)`:
projectVec :: forall a. foreach (p :: SomeVec a) -> Vec a (first p)
projectVec p = p.second

sigmaDemo :: (Int, Int, String)
sigmaDemo = (extractHalf, natToInt packedChars.first, toListVec (projectVec packedChars))
```

### 1.3 Dependent records and type-changing updates {#card-records data-short-title="1.3 Dependent records"}

<div class="showcase-credits">
  <strong>Proposals:</strong>
  <a href="https://ghc-proposals.readthedocs.io/en/latest/proposals/0282-record-dot-syntax.html">#282 Record Dot Syntax</a> &middot;
  <a href="https://ghc-proposals.readthedocs.io/en/latest/proposals/0378-dependent-type-design.html">#378 Dependent Types</a>
</div>

Dependent records generalize `Sigma` to named fields: later fields can mention
earlier fields in their types (`rowItems :: Vec a rowLen`), projections work
with `.field`, and record updates can change a type parameter (`SizedRow Int`
to `SizedRow String`) while preserving the stored length `rowLen`.

```haskell
{-# LANGUAGE DependentTypes, ListTuplePuns, OverloadedRecordDot #-}
module DependentRecords where

import Data.Nat.Dependent (Nat (..), natToInt)
import Data.Vec.Dependent (Vec (..), mapVec, toListVec)

data SizedRow a = SizedRow
  { rowLen   :: Nat
  , rowItems :: Vec a rowLen
  }

initialRow :: SizedRow Int
initialRow = SizedRow 3 (VCons 10 (VCons 20 (VCons 30 VNil)))

-- Type-changing record update that keeps `rowLen` intact:
mapRow :: (a -> b) -> SizedRow a -> SizedRow b
mapRow f r = r { rowItems = mapVec f (rowItems r) }

shownRow :: SizedRow String
shownRow = mapRow (show . (* 2)) initialRow

rowSummary :: (Int, [String])
rowSummary = (natToInt shownRow.rowLen, toListVec shownRow.rowItems)
```

### 1.4 Runtime `Type` pattern matching: type-directed JSON {#card-typecase data-short-title="1.4 Runtime Type JSON"}

<div class="showcase-credits">
  <strong>Proposal:</strong>
  <a href="https://ghc-proposals.readthedocs.io/en/latest/proposals/0378-dependent-type-design.html#phase-distinction">#378 §4.9 Phase Distinction</a>
</div>

A `foreach (a :: Type)` argument retains a type representation at runtime.
Matching on `a` with an ordinary `case` handles both atomic (`Int`, `Bool`)
and compound (`[Char]`, `Maybe Int`, `(Int, Bool)`) type patterns, refining `v
:: a` in every branch without `Typeable` casts, `eqT` pyramids, or type classes.

```haskell
{-# LANGUAGE DependentTypes, ListTuplePuns #-}
module RuntimeTypeJson where

import Data.Kind (Type)

-- Type-directed JSON serializer with compound Type patterns (no Typeable or classes):
toJson :: foreach (a :: Type) -> a -> String
toJson a v = case a of
  Int         -> show v
  Bool        -> if v then "true" else "false"
  [Char]      -> "\"" ++ v ++ "\""
  Maybe Int   -> maybe "null" show v
  (Int, Bool) -> "[" ++ show (fst v) ++ "," ++ toJson Bool (snd v) ++ "]"
  _           -> "\"<opaque>\""

jsonDemo :: [String]
jsonDemo =
  [ toJson Int         42
  , toJson Bool        True
  , toJson [Char]      "dependent haskell"
  , toJson (Maybe Int) (Just 7)
  , toJson (Int, Bool) (3, False)
  , toJson Double      3.14
  ]
```

### 1.5 Off-diagonal GADT refutation (`zipEqualVec`) {#card-refute data-short-title="1.5 GADT refutation"}

<div class="showcase-credits">
  <strong>Proposals:</strong>
  <a href="https://ghc-proposals.readthedocs.io/en/latest/proposals/0378-dependent-type-design.html#dependent-pattern-match">#378 §4.5</a> &middot;
  <a href="https://ghc-proposals.readthedocs.io/en/latest/proposals/0402-gadt-syntax.html">#402 GADT Syntax</a>
</div>

When two retained lengths `m` and `n` are tied by `m :~: n`, GHC's pattern
match checker refutes the off-diagonal `Zero`/`Succ` and `Succ`/`Zero` cases.
Only the two diagonal equations need to be written.

```haskell
{-# LANGUAGE DependentTypes, ListTuplePuns #-}
module ZipEqual where

import Data.Nat.Dependent (Nat (..))
import Data.Type.Equality ((:~:) (Refl))
import Data.Vec.Dependent (Vec (..), toListVec)

zipEqualVec :: foreach (m n :: Nat)
            -> Vec a m -> Vec b n -> (m :~: n) -> Vec (a, b) m
zipEqualVec Zero      Zero      VNil         VNil         Refl = VNil
zipEqualVec (Succ m') (Succ n') (VCons x xs) (VCons y ys) Refl =
  VCons (x, y) (zipEqualVec m' n' xs ys Refl)

zippedDemo :: [(Int, Char)]
zippedDemo =
  let two = Succ (Succ Zero)
      xs  = VCons (1 :: Int) (VCons 2 VNil)
      ys  = VCons 'a' (VCons 'b' VNil)
  in toListVec (zipEqualVec two two xs ys Refl)
```

:::::

::::: {.plfh-showcase-act id="act-2" data-act-num="2" data-act-title="Types as Code"}

## 2. Term promotion, type-level expressions, and matchability

Under `-XDependentTypes`, ordinary functions compute inside types alongside
inline `case`, `let`, local `type` synonyms inside term `let`/`where` blocks,
type-level lambdas, explicit matchability (`%M` / `%U` / `%m`), promoted
syntactic sugar (list comprehensions, ranges, `if`, `\case`, operator sections),
promoted classes, signed/floating literals, unlifted kinds, promoted unboxed
sums, and retained `data family` constructors. Cards 2.1–2.5 use zero
`TypeFamilies`; Card 2.6 showcases `data family` promotion and unlifted kind
inference.

### 2.1 Stock `Prelude` lists and open function evaluation {#card-lists data-short-title="2.1 Promoted Prelude lists"}

<div class="showcase-credits">
  <strong>Proposals:</strong>
  <a href="https://github.com/ghc-proposals/ghc-proposals/pull/509">#509 Type-Level Functions</a> &middot;
  <a href="https://ghc-proposals.readthedocs.io/en/latest/proposals/0475-tuple-syntax.html">#475 Non-Punning List &amp; Tuple Syntax</a>
</div>

Ordinary functions on `Prelude` lists (`(++)`, `map`, `Data.List.Dependent.size`)
publish checked source equations in `.hi` interfaces and reduce symbolically
over unknown `foreach` variables. With `NoListTuplePuns` enabled, `[]` and `:`
work directly in types without promotion ticks.

```haskell
{-# LANGUAGE DependentTypes, NoListTuplePuns #-}
{-# OPTIONS_GHC -fno-enable-rewrite-rules #-}
module ListLaws where

import Data.List.Dependent (size (..))
import Data.Nat.Dependent (Nat (..), natToInt, plus (..))
import Data.Type.Equality.Dependent ((:~:) (Refl), cong)
import GHC.Types (List)

appendAssoc :: forall a. foreach (xs ys zs :: List a)
            -> ((xs ++ ys) ++ zs) :~: (xs ++ (ys ++ zs))
appendAssoc []       _  _  = Refl
appendAssoc (x : xs) ys zs = cong (x :) (appendAssoc xs ys zs)

lengthAppend :: forall a. foreach (xs ys :: List a)
             -> size (xs ++ ys) :~: plus (size xs) (size ys)
lengthAppend []       _  = Refl
lengthAppend (_ : xs) ys = cong Succ (lengthAppend xs ys)

lengthMap :: forall a b. foreach (f :: a -> b) -> foreach (xs :: List a)
          -> size (map f xs) :~: size xs
lengthMap _ []       = Refl
lengthMap f (_ : xs) = cong Succ (lengthMap f xs)

demoLen :: Int
demoLen = natToInt (size ("dependent" ++ " haskell"))
```

### 2.2 Type-level `case`, type-level `let`, and local `type` synonyms {#card-type-case-let data-short-title="2.2 Type case & let"}

<div class="showcase-credits">
  <strong>Proposal:</strong>
  <a href="https://github.com/ghc-proposals/ghc-proposals/pull/523">#523 Extended <code>let</code></a>
</div>

Type expressions support inline `case` matching (`case isNumeric of True ->
Int; False -> String`) and ordered `let` bindings (`let slot = Maybe a in
(slot, Either String slot)`). Inside term `let` and `where` blocks, non-recursive
local `type` synonyms can capture retained `foreach` variables in scope.

```haskell
{-# LANGUAGE DependentTypes, ListTuplePuns #-}
module TypeCaseLet where

import Data.Nat.Dependent (Nat (..))
import Data.Vec.Dependent (Vec (..))

-- 1. Type-level `case`: branch on a promoted value directly inside a type.
type FieldType (isNumeric :: Bool) = case isNumeric of
  True  -> Int
  False -> String

defaultField :: foreach (isNumeric :: Bool) -> FieldType isNumeric
defaultField True  = 42
defaultField False = "default"

-- 2. Type-level `let`: name an intermediate type and reuse it in the result.
type SyncedPair a =
  let slot = Maybe a
  in (slot, Either String slot)

sampleSynced :: SyncedPair Int
sampleSynced = (Just 7, Right (Just 7))

-- 3. Local `type` synonyms inside term `let` / `where` blocks (#523),
--    capturing the retained `foreach` variable `n`.
localTypeSynDemo :: (Int, String, SyncedPair Int, Int)
localTypeSynDemo =
  let type PairOf a = (a, a)
      p :: PairOf Int
      p = (20, 22)
  in (defaultField True, defaultField False, sampleSynced, addPair (Succ Zero) p)
  where
    addPair :: foreach (n :: Nat) -> (Int, Int) -> Int
    addPair n (u, v) =
      let v1 :: LocalVec Int
          v1 = VCons (u + v) (replicateZero n)
      in case v1 of
           VCons total _ -> total
      where
        type LocalVec b = Vec b (Succ n)
        replicateZero :: foreach (m :: Nat) -> Vec Int m
        replicateZero Zero     = VNil
        replicateZero (Succ k) = VCons 0 (replicateZero k)
```

### 2.3 Type-level lambdas, higher-order forms, and matchability (`%M`, `%U`, `%m`) {#card-type-lambda data-short-title="2.3 Lambdas & %M/%U"}

<div class="showcase-credits">
  <strong>Proposals &amp; paper:</strong>
  <a href="https://ghc-proposals.readthedocs.io/en/latest/proposals/0242-unsaturated-type-families.html">#242 Unsaturated Type Families</a>
  (Kiss et al., <a href="https://doi.org/10.1145/3341706">ICFP 2019</a>) &middot;
  <a href="https://ghc-proposals.readthedocs.io/en/latest/proposals/0281-visible-forall.html">#281 Visible <code>forall</code></a> &middot;
  <a href="https://ghc-proposals.readthedocs.io/en/latest/proposals/0370-modifiers.html">#370 Modifiers</a>
</div>

GHC distinguishes two kinds of type-level arrows. A **matchable** arrow (`a %M
-> b`) is injective and generative, such as `Maybe` or `Succ`: if `f x ~ f y`,
GHC concludes `x ~ y`. An **unmatchable** arrow (`a %U -> b`) allows arbitrary
computation, including type-level lambdas (`\t -> Either String (Maybe t)`) and
partially applied promoted functions (`plus 1`).

In higher-kinded data libraries (`barbies`, `vinyl`, `singletons`), passing a
composed wrapper to a record requires `Compose`/`Identity` newtypes or
`TyFun`/`@@` defunctionalization because standard `Type -> Type` is restricted
to matchable constructors. Here `Form (f :: Type %U -> Type)` accepts inline
type-level lambdas directly, `Prelude.map (plus 1)` promotes without a
`type family`, and matchability-polymorphic `cong` (`a %m -> b`) handles `%M`,
`%U`, and operator sections uniformly.

```haskell
{-# LANGUAGE DependentTypes, NoListTuplePuns #-}
{-# OPTIONS_GHC -fno-enable-rewrite-rules #-}
module FormValidation where

import Data.Kind (Type)
import Data.Nat.Dependent (Nat (..), plus (..))
import Data.Type.Equality.Dependent ((:~:) (Refl), cong)
import GHC.Matchability (M, U)
import GHC.Types (List)

-- Ordinary Prelude.map promotes with partial applications and inline type lambdas (no type family):
type Incremented = map (plus 1) [Zero, Succ Zero, Succ (Succ Zero)]
type Doubled     = map (\n -> plus n n) [Zero, Succ Zero, Succ (Succ Zero)]
type ConstLabels = map (\_ -> String) [Int, Bool, Char]

incProof :: Incremented :~: [Succ Zero, Succ (Succ Zero), Succ (Succ (Succ Zero))]
incProof = Refl

dblProof :: Doubled :~: [Zero, Succ (Succ Zero), Succ (Succ (Succ (Succ Zero)))]
dblProof = Refl

constProof :: ConstLabels :~: [String, String, String]
constProof = Refl

-- `%U` (unmatchable): accepts inline type-level lambdas directly, with no Compose/TyFun:
data Form (f :: Type %U -> Type) (ts :: List Type) where
  FNil  :: Form f []
  FCons :: f t -> Form f ts -> Form f (t : ts)

type OptField    = \t -> Maybe t
type ValidField  = \t -> Either String t
type StagedField = \t -> Either String (Maybe t)

type PartialForm   ts = Form OptField ts
type ValidatedForm ts = Form ValidField ts
type StagedForm    ts = Form StagedField ts

type UserFields = [String, Int, Bool]

requireFields :: List String -> PartialForm ts -> ValidatedForm ts
requireFields _        FNil            = FNil
requireFields (l : ls) (FCons mv rest) =
  FCons (maybe (Left ("Missing " ++ l)) Right mv) (requireFields ls rest)
requireFields []       (FCons mv rest) =
  FCons (maybe (Left "Missing field") Right mv) (requireFields [] rest)

sampleValidated :: ValidatedForm UserFields
sampleValidated =
  requireFields ["name", "age", "active"]
    (FCons (Just "Ada") (FCons Nothing (FCons (Just True) FNil)))

sampleStaged :: StagedForm UserFields
sampleStaged =
  FCons (Right (Just "Ada")) (FCons (Left "invalid") (FCons (Right Nothing) FNil))

-- `%M` (matchable): accepts injective constructors (`Maybe`), rejects lambdas.
data BoxM (f :: Type %M -> Type) (a :: Type) = MkBoxM (f a)

boxedMaybe :: BoxM Maybe Int
boxedMaybe = MkBoxM (Just 42)

-- Matchability-polymorphic `cong` (`a %m -> b`) handles `%M`, `%U`, and sections uniformly:
congMatchable :: forall (m n :: Nat). m :~: n -> Succ m :~: Succ n
congMatchable eq = cong Succ eq

congUnmatchable :: forall (n p :: Nat). foreach (m :: Nat)
                -> n :~: p -> plus m n :~: plus m p
congUnmatchable m eq = cong (plus m) eq

congConsLeft :: forall a (x :: a) (ys1 ys2 :: List a).
                ys1 :~: ys2 -> (x : ys1) :~: (x : ys2)
congConsLeft eq = cong (x :) eq
```

### 2.4 Promoted syntactic sugar and signed/floating literals {#card-promoted-sugar data-short-title="2.4 Promoted sugar & literals"}

<div class="showcase-credits">
  <strong>Roadmap cards:</strong>
  <a href="https://ghc.serokell.io/dh#promote-syntactic-sugar">Promote syntactic sugar</a> &middot;
  <a href="https://ghc.serokell.io/dh#promote-literals">Promote literals</a> &middot;
  Zero <code>TypeFamilies</code>
</div>

GHC's type evaluator closes **Promote syntactic sugar** and **Promote literals**
(see [Roadmap Status](/roadmap/)). Types directly evaluate guarded list
comprehensions (`[b | b <- [False .. True], b]`), ranges, `if`, operator
sections, and `\case` (`-XLambdaCase`), alongside negative `Int` and `Double`
literals — all without `TypeFamilies`.

```haskell
{-# LANGUAGE DependentTypes, LambdaCase, NegativeLiterals, NoListTuplePuns #-}
module PromotedSugar where

import Data.List (List)
import Data.Type.Equality ((:~:) (Refl))

-- 1. Type-level list comprehensions, ranges, guards, `if`, sections, and `\case` (no TypeFamilies!):
type Selected = [b | b <- [False .. True], b]

onlyTrue :: Selected :~: [True]
onlyTrue = Refl

boolOr :: Bool -> Bool -> Bool
boolOr True  _ = True
boolOr False b = b

leftSection :: forall (b :: Bool). (False `boolOr`) b :~: b
leftSection = Refl

openCaseVsIf ::
  foreach (b :: Bool) ->
  ((\case { True -> False; False -> True }) b) :~: (if b then False else True)
openCaseVsIf True  = Refl
openCaseVsIf False = Refl

-- 2. Signed and floating-point literals in types:
negIntEq :: (-7 :: Int) :~: (-7 :: Int)
negIntEq = Refl

negDoubleEq :: (-3.5 :: Double) :~: (-3.5 :: Double)
negDoubleEq = Refl

demoSugar :: List Bool
demoSugar = [b | b <- [False .. True], b]
```

### 2.5 Promoted type classes, `deriving (Eq, Ord)`, and `-XClassMethodHeaders` {#card-promoted-classes data-short-title="2.5 Promoted classes"}

<div class="showcase-credits">
  <strong>Roadmap cards:</strong>
  <a href="https://ghc.serokell.io/dh#promote-classes">Promote classes</a> &middot;
  <a href="https://ghc.serokell.io/dh#visible-class-variables">Visible class variables</a> (<code>-XClassMethodHeaders</code>, #267) &middot;
  <a href="/ambiguities/#l5">L5</a> &middot;
  Zero <code>TypeFamilies</code>
</div>

Stock `deriving (Eq, Ord)` methods (`compare`, `min`, `max`), polymorphic and
constrained instances (`Weight a => Weight (Maybe a)`), boxed `Int` class
results, GADT-refined scoped class arguments, and polymorphic `Functor` `fmap`
all reduce directly in types with zero `TypeFamilies`, alongside
`-XClassMethodHeaders` for visible type parameters directly in method signatures
(no `Proxy` or `AllowAmbiguousTypes`).

```haskell
{-# LANGUAGE ClassMethodHeaders, DependentTypes, ListTuplePuns #-}
module PromotedClasses where

import Data.Nat.Dependent (Nat (..))
import Data.Type.Equality ((:~:) (Refl))

-- 1. Stock `deriving (Eq, Ord)` methods (`compare`, `min`, `max`) compute directly in types:
data Color = Red | Green | Blue
  deriving (Eq, Ord, Show)

compareColorProof :: compare Red Blue :~: LT
compareColorProof = Refl

minColorProof :: min Green Blue :~: Green
minColorProof = Refl

maxColorProof :: max Green Red :~: Green
maxColorProof = Refl

-- 2. Polymorphic and constrained instances promote without TypeFamilies:
class Weight a where
  weight :: a -> Nat

instance Weight Bool where
  weight False = Succ Zero
  weight True  = Succ (Succ Zero)

instance Weight a => Weight (Maybe a) where
  weight Nothing  = Zero
  weight (Just x) = Succ (weight x)

maybeWeightProof :: weight (Just True) :~: 3
maybeWeightProof = Refl

-- 3. Boxed `Int` class results and GADT-refined scoped class arguments:
class Labelled a where
  labelCost :: a -> Int

instance Labelled Bool where
  labelCost False = 4
  labelCost True  = 12

labelCostProof :: labelCost True :~: 12
labelCostProof = Refl

data IsBool a where
  YesBool :: IsBool Bool

data Budget (n :: Int) = MkBudget Int

refinedClassCall ::
  Labelled a =>
  IsBool a ->
  foreach (b :: a) ->
  Budget (labelCost b) ->
  Int
refinedClassCall YesBool b (MkBudget x) = case b of
  True  -> x + 1
  False -> x

-- 4. Polymorphic `Functor` `fmap` computes in types across `Maybe` and `[]`:
fmapMaybeProof :: fmap not (Just True) :~: Just False
fmapMaybeProof = Refl

fmapListProof :: fmap not [True, False] :~: [False, True]
fmapListProof = Refl

-- 5. `-XClassMethodHeaders` (provisional Proposal #267): visible class parameter directly in the method header:
class TypeBits a where
  typeBits a :: Int

instance TypeBits Bool where
  typeBits Bool = 1

instance TypeBits Int where
  typeBits Int = 64

instance TypeBits a => TypeBits (Maybe a) where
  typeBits (Maybe a) = typeBits a + 1

demoClasses :: (Int, Int, Ordering, (Int, Int, Int))
demoClasses =
  ( refinedClassCall YesBool True (MkBudget 11)
  , refinedClassCall YesBool False (MkBudget 4)
  , compare Red Blue
  , (typeBits Bool, typeBits Int, typeBits (Maybe Int))
  )
```

### 2.6 Unlifted kinds, promoted unboxed sums, primitive readback, and retained data families {#card-unboxed-families data-short-title="2.6 Unlifted & data families"}

<div class="showcase-credits">
  <strong>Roadmap cards:</strong>
  <a href="https://ghc.serokell.io/dh#promote-unboxed-types">Promote unboxed types</a> &middot;
  <a href="https://ghc.serokell.io/dh#data-family-promotion">Data family promotion</a> &middot;
  <a href="/ambiguities/#c5">C5</a>, <a href="/ambiguities/#e4">E4</a>, <a href="/ambiguities/#l8">L8</a>
</div>

Closed type families infer unlifted kinds (`UnliftedType`, `TYPE IntRep`)
automatically; promoted unboxed sums use expression-arm syntax (`(# | 7# | #)`);
open functions read back primitive `Int#`, `Word#`, `Char#`, `Float#`, and
`Double#` literals (including signed `-0.0##`); and retained `data family`
constructors with `foreach` fields, late existential binders, and refined GADT
results promote directly into types.

```haskell
{-# LANGUAGE DependentTypes, MagicHash, TypeFamilies #-}
{-# LANGUAGE UnboxedSums, UnboxedTuples, UnliftedDatatypes, UnliftedNewtypes #-}
module UnboxedAndFamilies where

import Data.Kind (Type)
import Data.Type.Equality ((:~:) (Refl))
import GHC.Exts (Char#, Double#, Float#, Int#, RuntimeRep (IntRep), TYPE, UnliftedType, Word#)

-- Representation-polymorphic propositional equality for unlifted kinds:
type EqU :: forall {r} {k :: TYPE r}. k -> k -> Type
data EqU x y where
  ReflU :: forall {r} {k :: TYPE r} {x :: k}. EqU x x

-- 1. Unlifted datatypes, unlifted newtypes, and unlifted kind inference in closed families:
newtype UBox :: TYPE IntRep where
  UBox :: Int# -> UBox

type family Unbox x where
  Unbox ('UBox n) = n

unboxProof :: EqU (Unbox ('UBox 42#)) 42#
unboxProof = ReflU

data UNat :: UnliftedType where
  UZero :: UNat
  USucc :: UNat -> UNat

type family UPred x where
  UPred (USucc n) = n

unliftedProof :: EqU (UPred (USucc UZero)) UZero
unliftedProof = ReflU

-- 2. Promoted unboxed sum arm syntax `(# x | #)` and `(# | y | #)` in types:
type Ternary = (# Bool | Int# | Char# #)

type family IsSeven (v :: Ternary) :: Bool where
  IsSeven (# | 7# | #) = True
  IsSeven _            = False

middleSumProof :: IsSeven (# | 7# | #) :~: True
middleSumProof = Refl

-- 3. Open primitive literal readback across Int#, Word#, Char#, Float#, Double#:
signedPrim :: Bool -> Int#
signedPrim _ = -7#

unsignedPrim :: Bool -> Word#
unsignedPrim _ = 8##

charPrim :: Bool -> Char#
charPrim _ = 'q'#

floatPrim :: Bool -> Float#
floatPrim _ = 1.5#

negZeroPrim :: Bool -> Double#
negZeroPrim _ = -0.0##

primReadbackProof ::
  forall (b :: Bool).
  (EqU (signedPrim b) -7#, EqU (unsignedPrim b) 8##, EqU (charPrim b) 'q'#, EqU (floatPrim b) 1.5#, EqU (negZeroPrim b) -0.0##)
primReadbackProof = (ReflU, ReflU, ReflU, ReflU, ReflU)

-- 4. Promoted retained data-family constructors with existential/late binders & refined results:
data family Tagged a
data instance Tagged (Maybe a) where
  Fixed :: foreach (b :: Bool) -> Tagged (Maybe Int)
  Entry :: foreach (b :: Bool) -> forall a. a -> Tagged (Maybe a)

type TagFlag :: forall a. Tagged (Maybe a) -> Bool
type family TagFlag t where
  TagFlag ('Fixed b)    = b
  TagFlag ('Entry b _x) = b

familyFlagProof :: TagFlag ('Fixed True) :~: True
familyFlagProof = Refl

entryFlagProof :: TagFlag ('Entry False 'True) :~: False
entryFlagProof = Refl

readEntry :: Tagged (Maybe Int) -> Int
readEntry (Fixed True)    = 1
readEntry (Fixed False)   = 0
readEntry (Entry True n)  = n
readEntry (Entry False n) = negate n

demoUnboxed :: (Int, Int)
demoUnboxed = (readEntry (Fixed True), readEntry (Entry True 42))
```

:::::

::::: {.plfh-showcase-act id="act-3" data-act-num="3" data-act-title="Exists & Libraries"}

## 3. Erased existentials, `dependent-base`, and `dependent-math`

[`TharkunAB/dependent-libraries`](https://github.com/TharkunAB/dependent-libraries)
(documented in [Dependent Libraries](/dependent-libraries/)) builds a
standard library directly on stock `Prelude` types (`Bool`, `Maybe`, `Either`,
`(,)`, `[a]`, `(:~:)`, `Void`) and compiles `.hi` interfaces that ordinary
`Haskell2010` modules can import without enabling `-XDependentTypes`. Nine
packages (`dependent-base`, `dependent-linear`, `dependent-math`,
`dependent-containers`, `dependent-array`, `dependent-transformers`,
`dependent-mtl`, `dependent-stm`, and `dependent-gpu`) are preloaded in the
browser WebAssembly bundle.

### 3.1 Erased existentials (`GHC.Exists` & `Data.Exists.Dependent`) {#card-exists data-short-title="3.1 Erased existentials"}

<div class="showcase-credits">
  <strong>Proposals:</strong>
  <a href="https://github.com/ghc-proposals/ghc-proposals/pull/473">#473 Existential Types</a> &middot;
  <a href="https://ghc-proposals.readthedocs.io/en/latest/proposals/0581-namespace-specified-imports.html">#581 Namespace-Specified Imports</a>
</div>

Proposal `#473` separates retained dependent pairs (`some` / `Sigma`) from
erased existential packages (`Exists p = exists x | p x`). In an `Exists`
package, the hidden witness is erased before runtime: callers can use a packed
type class dictionary (`Show a /\ a`) or apply a polymorphic transformation
(`mapExists`), but cannot branch on the hidden type or read a runtime length
tag.

```haskell
{-# LANGUAGE DependentTypes, ListTuplePuns #-}
module ExistsDemo where

import Data.Char (toUpper)
import Data.Exists.Dependent
  ( Witness (Witness)
  , data Pack
  , mapExists
  , type (/\) (MkCPair)
  , withEvidence
  , withExists
  )
import Data.Nat.Dependent (Nat (..))
import Data.Vec.Dependent (Vec (..), mapVec, toListVec)
import GHC.Exists (Exists)

-- Pack a value together with its `Show` dictionary under an erased type `a`.
-- At runtime only the dictionary and value exist; the type `a` is erased.
newtype ShowEntry a = ShowEntry (Show a /\ a)
newtype AnyShow = AnyShow (Exists ShowEntry)

packShow :: forall a. Show a => a -> AnyShow
packShow x = AnyShow (Pack (type a) (ShowEntry (MkCPair x)))

renderShow :: AnyShow -> String
renderShow (AnyShow item) =
  withExists item (\_ (ShowEntry paired) -> withEvidence paired show)

-- Compare erased `Exists (Vec Char)` with retained `SomeVec Char` (`Sigma`):
-- the length `2` is erased at runtime, yet `mapExists` still transforms the vector.
hiddenWord :: Exists (Vec Char)
hiddenWord = Pack (type (Succ (Succ Zero))) (VCons 'o' (VCons 'k' VNil))

shoutWord :: Exists (Vec Char)
shoutWord = mapExists (\_ xs -> mapVec toUpper xs) hiddenWord

existsDemo :: ([String], String, Bool)
existsDemo =
  let items = [packShow (42 :: Int), packShow True, packShow "haskell"]
      witOk = case Witness @Nat of Witness -> True
  in (map renderShow items, withExists shoutWord (\_ xs -> toListVec xs), witOk)
```

### 3.2 First-class dependent composition `(.)` {#card-dep-compose data-short-title="3.2 Dependent (.)"}

<div class="showcase-credits">
  <strong>Package:</strong>
  <a href="https://github.com/TharkunAB/dependent-libraries"><code>TharkunAB/dependent-libraries</code></a> &middot;
  <a href="/dependent-libraries/#datafunctiondependent"><code>Data.Function.Dependent</code></a>
</div>

`Data.Function.Dependent.(.)` generalizes `Prelude.(.)` to dependent consumers
whose return type mentions `f x`. The same `(.)` composes equality proofs
(`plusZero . Succ`), indexed vector producers (`(.) zeros (plus 1)`), functions
passed to `cong` (`cong (Succ . plus m)`), and ordinary `Int -> Int` functions.

```haskell
{-# LANGUAGE DependentTypes, ListTuplePuns #-}
{-# OPTIONS_GHC -fno-enable-rewrite-rules #-}
module DepCompose where

import Prelude hiding ((.))
import Data.Function.Dependent ((.))
import Data.Nat.Dependent (Nat (..), natToInt, plus (..))
import Data.Nat.Dependent.Properties (plusZero)
import Data.Type.Equality.Dependent ((:~:) (Refl), cong)
import Data.Vec.Dependent (Vec (..), toListVec)

zeros :: foreach (n :: Nat) -> Vec Nat n
zeros Zero     = VNil
zeros (Succ n) = VCons Zero (zeros n)

-- Dependent vector producer composed with ordinary arithmetic:
zerosPlus1 :: foreach (n :: Nat) -> Vec Nat (plus 1 n)
zerosPlus1 = (.) zeros (plus 1)

-- Dependent equality proof composed directly with `Succ`:
plusIdSucc :: foreach (n :: Nat) -> plus (Succ n) Zero :~: Succ n
plusIdSucc = plusZero . Succ

-- Composed function passed directly to matchability-polymorphic `cong`:
congSuccPlus :: foreach (m :: Nat)
             -> forall (x y :: Nat). x :~: y -> Succ (plus m x) :~: Succ (plus m y)
congSuccPlus m eq = cong (Succ . plus m) eq

-- Ordinary non-dependent composition uses the same `(.)`:
ordinaryCompose :: (Int -> Int) -> (Int -> Int) -> Int -> Int
ordinaryCompose g f = g . f

composeDemo :: ([Int], Int)
composeDemo = (map natToInt (toListVec (zerosPlus1 2)), ordinaryCompose (* 2) (+ 1) 20)
```

### 3.3 Length-indexed `Vec` and bounded `Fin` indexing {#card-vec-fin data-short-title="3.3 Vec & Fin indexing"}

<div class="showcase-credits">
  <strong>Package:</strong>
  <a href="https://github.com/TharkunAB/dependent-libraries"><code>TharkunAB/dependent-libraries</code></a> &middot;
  <a href="/dependent-libraries/#datavecdependent"><code>Data.Vec.Dependent</code></a> &middot;
  <a href="/dependent-libraries/#datafindependent"><code>Data.Fin.Dependent</code></a>
</div>

`Data.Vec.Dependent` and `Data.Fin.Dependent` pair length-checked operations
(`appendVec`, `zipVec`, total `lookupVec`) with runtime list conversions
(`packListVec`, `toListVec`). `Fin` keeps distinct constructors `FZ` and `FS`
(no partial `Num` instance) while offering compile-time bounds-checked numerals
via `fin 1` and `#2` (`-XOverloadedLabels`): out-of-bounds literals fail at
compile time.

```haskell
{-# LANGUAGE DependentTypes, ListTuplePuns, OverloadedLabels #-}
module VecFin where

import Data.Fin.Dependent (Fin (..), fin)
import Data.Nat.Dependent (Nat (..), natToInt)
import Data.Sigma.Dependent (Sigma (Pair))
import Data.Vec.Dependent
  ( Vec (..)
  , appendVec
  , headVec
  , lookupVec
  , mapVec
  , packListVec
  , toListVec
  , zipVec
  )

left :: Vec String 2
left = VCons "dependent" (VCons "haskell" VNil)

right :: Vec String 1
right = VCons "works" VNil

combined :: Vec String 3
combined = appendVec left right

-- Bounds-checked Fin numerals (`fin 1`, `#2` via OverloadedLabels) alongside `FS FZ`:
secondWord :: String
secondWord = lookupVec (fin 1) combined

thirdWord :: String
thirdWord = lookupVec #2 combined

tagged :: Vec (String, Int) 3
tagged = zipVec combined (mapVec length combined)

packAndRead :: [a] -> (Int, [a])
packAndRead xs = case packListVec xs of
  Pair n v -> (natToInt n, toListVec v)

firstAndPacked :: (String, (Int, String))
firstAndPacked = (headVec combined, packAndRead "plfh")
```

### 3.4 A monad is just a monoid in the category of endofunctors {#card-monad-endofunctors data-short-title="3.4 Monad is a Monoid"}

<div class="showcase-credits">
  <strong>Self-contained proof</strong> &middot;
  <a href="/playground/?preset=monad-endofunctors">Open in Playground</a> &middot;
  Full library:
  <a href="https://github.com/TharkunAB/dependent-libraries/blob/main/dependent-math/src/Data/Category/Monad/Dependent.hs"><code>Data.Category.Monad.Dependent</code></a>
  (<code>dependent-math</code>, preloaded) &middot;
  <a href="/dependent-libraries/#dependent-math">Dependent Libraries</a>
</div>

Haskell's favorite folklore slogan, proved from first principles in one file
with **zero `TypeFamilies`**, **zero `DataKinds`**, and **zero postulates**. We
define `data MonoidObj` once, generically over **any** monoidal category `hom`
(passing morphism constructors directly as kind parameters, with a
strictly-positive extensional equality `eqMor`), and build the monoidal category
of endofunctors `[C, C]` (`EndoMor`, unit `IdE`, tensor `CompE`) over **any**
base category `base` via relational big-step evaluation (`EvalObj`, `EvalMap`,
`EvalEndo`). Two first-class Dependent Haskell functions, `monadToMonoid` and
`monoidToMonad`, prove the two-way equivalence between `CatMonad` on `base` and
`MonoidObj` in `[base, base]`. Ordinary promoted functions (`plus` and
`joinMaybe`) drive `EvalH`, and the exact same `MonoidObj` type holds both
`(Nat, 0, +)` in `(Type, (), (,))` and `monadToMonoid haskLaws maybeFunctor
maybeMonad` for `Maybe` in `[Hask, Hask]`. Expand below to check and run
`demoMonoids` at `ghci>`, or [open it in the Playground](/playground/?preset=monad-endofunctors).

:::: {.tour-long-code data-summary="Expand full self-contained proof (450 lines, zero TypeFamilies) — or click Check Part 3 above"}

```haskell
{-# LANGUAGE AllowAmbiguousTypes, DependentTypes, GADTs, ListTuplePuns,
             PolyKinds, RankNTypes, StandaloneKindSignatures,
             TypeApplications #-}
module MonadIsMonoid where

import Data.Kind (Type)
import Data.Nat.Dependent (Nat (..), natToInt, plus (..))
import Data.Nat.Dependent.Properties (plusAssoc, plusZero)
import Data.Type.Equality.Dependent ((:~:) (Refl), cong)

-- --------------------------------------------------------------------------
-- 1. MonoidObject in ANY monoidal category (zero TypeFamilies, zero DataKinds)
-- --------------------------------------------------------------------------

type MonoidObj ::
  forall {obj :: Type}.
  forall (hom :: obj -> obj -> Type) (unit :: obj) (tens :: obj -> obj -> obj) ->
  (forall a. hom a a) ->
  (forall b c a. hom b c -> hom a b -> hom a c) ->
  (forall a c b d. hom a c -> hom b d -> hom (tens a b) (tens c d)) ->
  (forall a. hom (tens unit a) a) ->
  (forall a. hom (tens a unit) a) ->
  (forall a b c. hom (tens (tens a b) c) (tens a (tens b c))) ->
  (forall (a :: obj) (b :: obj) -> hom a b -> hom a b -> Type) ->
  forall (m :: obj) -> hom unit m -> hom (tens m m) m -> Type
data MonoidObj hom unit tens idM compM tensM lUnitM rUnitM assocM eqMor m eta mu = MkMonoidObj
  { monoidLUnit :: eqMor (tens unit m) m (compM mu (tensM eta idM)) lUnitM
  , monoidRUnit :: eqMor (tens m unit) m (compM mu (tensM idM eta)) rUnitM
  , monoidAssoc :: eqMor (tens (tens m m) m) m
                     (compM mu (tensM mu idM))
                     (compM mu (compM (tensM idM mu) assocM))
  }

-- --------------------------------------------------------------------------
-- 2. The monoidal category of endofunctors [C, C] over ANY base category C
-- --------------------------------------------------------------------------

data Endo = IdE | BaseE | CompE Endo Endo

data EndoMor (f :: Endo) (g :: Endo) where
  EtaN   :: EndoMor IdE BaseE
  MuN    :: EndoMor (CompE BaseE BaseE) BaseE
  IdN    :: EndoMor f f
  CompN  :: EndoMor g h -> EndoMor f g -> EndoMor f h
  TensN  :: EndoMor f h -> EndoMor g k -> EndoMor (CompE f g) (CompE h k)
  LUnitN :: EndoMor (CompE IdE f) f
  RUnitN :: EndoMor (CompE f IdE) f
  AssocN :: EndoMor (CompE (CompE f g) h) (CompE f (CompE g h))

-- Relational action of endofunctors on objects, morphisms, and components:
type EvalObj :: forall {obj :: Type}. (obj -> obj) -> Endo -> obj -> obj -> Type
data EvalObj fObj e a b where
  ObjId   :: EvalObj fObj IdE a a
  ObjBase :: EvalObj fObj BaseE a (fObj a)
  ObjComp :: EvalObj fObj h a b -> EvalObj fObj g b c -> EvalObj fObj (CompE g h) a c

type EvalMap ::
  forall {obj :: Type}. forall (base :: obj -> obj -> Type) (fObj :: obj -> obj) ->
  (forall a b. base a b -> base (fObj a) (fObj b)) ->
  Endo -> forall {a} {b} {fa} {fb}. base a b -> base fa fb -> Type
data EvalMap base fObj fMap e m r where
  MapId   :: forall {obj} {base :: obj -> obj -> Type} {fObj}
                    {fMap :: forall x y. base x y -> base (fObj x) (fObj y)} {a} {b} {m :: base a b}.
             EvalMap base fObj fMap IdE m m
  MapBase :: forall {obj} {base :: obj -> obj -> Type} {fObj}
                    {fMap :: forall x y. base x y -> base (fObj x) (fObj y)} {a} {b} {m :: base a b}.
             EvalMap base fObj fMap BaseE m (fMap m)
  MapComp :: forall {obj} {base :: obj -> obj -> Type} {fObj}
                    {fMap :: forall x y. base x y -> base (fObj x) (fObj y)}
                    {g} {h} {a} {b} {a1} {b1} {a2} {b2} {m :: base a b} {r1 :: base a1 b1} {r2 :: base a2 b2}.
             EvalMap base fObj fMap h m r1 -> EvalMap base fObj fMap g r1 r2 ->
             EvalMap base fObj fMap (CompE g h) m r2

-- Horizontal composition: (beta (x) alpha)_a = beta_{K a} . F(alpha_a)
type EvalEndo ::
  forall {obj :: Type}. forall (base :: obj -> obj -> Type) (fObj :: obj -> obj) ->
  (forall a. base a a) -> (forall b c a. base b c -> base a b -> base a c) ->
  (forall a b. base a b -> base (fObj a) (fObj b)) ->
  (forall a. base a (fObj a)) -> (forall a. base (fObj (fObj a)) (fObj a)) ->
  forall {f} {g}. EndoMor f g -> obj -> forall {fa} {ga}. base fa ga -> Type
data EvalEndo base fObj idB compB fMap etaB muB phi a r where
  EvalEtaN   :: forall {obj} {base :: obj -> obj -> Type} {fObj}
                       {idB :: forall x. base x x} {compB :: forall y z x. base y z -> base x y -> base x z}
                       {fMap :: forall x y. base x y -> base (fObj x) (fObj y)}
                       {etaB :: forall x. base x (fObj x)} {muB :: forall x. base (fObj (fObj x)) (fObj x)} {a}.
                EvalEndo base fObj idB compB fMap etaB muB EtaN a (etaB @a)
  EvalMuN    :: forall {obj} {base :: obj -> obj -> Type} {fObj}
                       {idB :: forall x. base x x} {compB :: forall y z x. base y z -> base x y -> base x z}
                       {fMap :: forall x y. base x y -> base (fObj x) (fObj y)}
                       {etaB :: forall x. base x (fObj x)} {muB :: forall x. base (fObj (fObj x)) (fObj x)} {a}.
                EvalEndo base fObj idB compB fMap etaB muB MuN a (muB @a)
  EvalIdN    :: forall {obj} {base :: obj -> obj -> Type} {fObj}
                       {idB :: forall x. base x x} {compB :: forall y z x. base y z -> base x y -> base x z}
                       {fMap :: forall x y. base x y -> base (fObj x) (fObj y)}
                       {etaB :: forall x. base x (fObj x)} {muB :: forall x. base (fObj (fObj x)) (fObj x)}
                       {f} {a} {fa}.
                EvalObj fObj f a fa ->
                EvalEndo base fObj idB compB fMap etaB muB (IdN @f) a (idB @fa)
  EvalCompN  :: forall {obj} {base :: obj -> obj -> Type} {fObj}
                       {idB :: forall x. base x x} {compB :: forall y z x. base y z -> base x y -> base x z}
                       {fMap :: forall x y. base x y -> base (fObj x) (fObj y)}
                       {etaB :: forall x. base x (fObj x)} {muB :: forall x. base (fObj (fObj x)) (fObj x)}
                       {f} {g} {h} {a} {fa} {ga} {ha} {p :: EndoMor f g} {q :: EndoMor g h}
                       {m1 :: base fa ga} {m2 :: base ga ha}.
                EvalEndo base fObj idB compB fMap etaB muB p a m1 ->
                EvalEndo base fObj idB compB fMap etaB muB q a m2 ->
                EvalEndo base fObj idB compB fMap etaB muB (CompN q p) a (compB m2 m1)
  EvalTensN  :: forall {obj} {base :: obj -> obj -> Type} {fObj}
                       {idB :: forall x. base x x} {compB :: forall y z x. base y z -> base x y -> base x z}
                       {fMap :: forall x y. base x y -> base (fObj x) (fObj y)}
                       {etaB :: forall x. base x (fObj x)} {muB :: forall x. base (fObj (fObj x)) (fObj x)}
                       {f} {h} {g} {k} {a} {ga} {ka} {fga} {fka} {hka}
                       {beta :: EndoMor f h} {alpha :: EndoMor g k}
                       {m1 :: base ga ka} {fm1 :: base fga fka} {m2 :: base fka hka}.
                EvalEndo base fObj idB compB fMap etaB muB alpha a m1 ->
                EvalMap  base fObj fMap f m1 fm1 ->
                EvalEndo base fObj idB compB fMap etaB muB beta ka m2 ->
                EvalEndo base fObj idB compB fMap etaB muB (TensN beta alpha) a (compB m2 fm1)
  EvalLUnitN :: forall {obj} {base :: obj -> obj -> Type} {fObj}
                       {idB :: forall x. base x x} {compB :: forall y z x. base y z -> base x y -> base x z}
                       {fMap :: forall x y. base x y -> base (fObj x) (fObj y)}
                       {etaB :: forall x. base x (fObj x)} {muB :: forall x. base (fObj (fObj x)) (fObj x)}
                       {f} {a} {fa}.
                EvalObj fObj f a fa ->
                EvalEndo base fObj idB compB fMap etaB muB (LUnitN @f) a (idB @fa)
  EvalRUnitN :: forall {obj} {base :: obj -> obj -> Type} {fObj}
                       {idB :: forall x. base x x} {compB :: forall y z x. base y z -> base x y -> base x z}
                       {fMap :: forall x y. base x y -> base (fObj x) (fObj y)}
                       {etaB :: forall x. base x (fObj x)} {muB :: forall x. base (fObj (fObj x)) (fObj x)}
                       {f} {a} {fa}.
                EvalObj fObj f a fa ->
                EvalEndo base fObj idB compB fMap etaB muB (RUnitN @f) a (idB @fa)
  EvalAssocN :: forall {obj} {base :: obj -> obj -> Type} {fObj}
                       {idB :: forall x. base x x} {compB :: forall y z x. base y z -> base x y -> base x z}
                       {fMap :: forall x y. base x y -> base (fObj x) (fObj y)}
                       {etaB :: forall x. base x (fObj x)} {muB :: forall x. base (fObj (fObj x)) (fObj x)}
                       {f} {g} {h} {a} {ha} {gha} {fgha}.
                EvalObj fObj h a ha -> EvalObj fObj g ha gha -> EvalObj fObj f gha fgha ->
                EvalEndo base fObj idB compB fMap etaB muB (AssocN @f @g @h) a (idB @fgha)

type EndoEq ::
  forall {obj :: Type}. forall (base :: obj -> obj -> Type) (fObj :: obj -> obj) ->
  (forall a. base a a) -> (forall b c a. base b c -> base a b -> base a c) ->
  (forall a b. base a b -> base (fObj a) (fObj b)) ->
  (forall a. base a (fObj a)) -> (forall a. base (fObj (fObj a)) (fObj a)) ->
  (forall (a :: obj) (b :: obj) -> base a b -> base a b -> Type) ->
  forall (f :: Endo) (g :: Endo) -> EndoMor f g -> EndoMor f g -> Type
newtype EndoEq base fObj idB compB fMap etaB muB eqB f g alpha beta = MkEndoEq
  (forall a {fa} {ga} (m1 :: base fa ga) (m2 :: base fa ga).
     EvalObj fObj f a fa -> EvalObj fObj g a ga ->
     EvalEndo base fObj idB compB fMap etaB muB alpha a m1 ->
     EvalEndo base fObj idB compB fMap etaB muB beta  a m2 ->
     eqB fa ga m1 m2)

-- --------------------------------------------------------------------------
-- 3. Theorem: in ANY category C, a Monad IS a MonoidObj in [C, C]
-- --------------------------------------------------------------------------

type CatLaws :: forall {obj :: Type}. forall (base :: obj -> obj -> Type) ->
  (forall a. base a a) -> (forall b c a. base b c -> base a b -> base a c) ->
  (forall (a :: obj) (b :: obj) -> base a b -> base a b -> Type) -> Type
data CatLaws base idB compB eqB = MkCatLaws
  { symE   :: forall {a} {b} {f :: base a b} {g :: base a b}. eqB a b f g -> eqB a b g f
  , transE :: forall {a} {b} {f :: base a b} {g :: base a b} {h :: base a b}.
              eqB a b f g -> eqB a b g h -> eqB a b f h
  , congL  :: forall {a} {b} {c} (g :: base b c) {f1 :: base a b} {f2 :: base a b}.
              eqB a b f1 f2 -> eqB a c (compB g f1) (compB g f2)
  , idL    :: forall {a} {b} (f :: base a b). eqB a b (compB idB f) f
  , idR    :: forall {a} {b} (f :: base a b). eqB a b (compB f idB) f
  }

type FunctorLaws :: forall {obj :: Type}. forall (base :: obj -> obj -> Type) (fObj :: obj -> obj) ->
  (forall a. base a a) -> (forall a b. base a b -> base (fObj a) (fObj b)) ->
  (forall (a :: obj) (b :: obj) -> base a b -> base a b -> Type) -> Type
data FunctorLaws base fObj idB fMap eqB = MkFunctorLaws
  { fId   :: forall a. eqB (fObj a) (fObj a) (fMap (idB @a)) (idB @(fObj a))
  , fCong :: forall {a} {b} {m1 :: base a b} {m2 :: base a b}.
             eqB a b m1 m2 -> eqB (fObj a) (fObj b) (fMap m1) (fMap m2)
  }

type CatMonad :: forall {obj :: Type}. forall (base :: obj -> obj -> Type) (fObj :: obj -> obj) ->
  (forall a. base a a) -> (forall b c a. base b c -> base a b -> base a c) ->
  (forall a b. base a b -> base (fObj a) (fObj b)) ->
  (forall a. base a (fObj a)) -> (forall a. base (fObj (fObj a)) (fObj a)) ->
  (forall (a :: obj) (b :: obj) -> base a b -> base a b -> Type) -> Type
data CatMonad base fObj idB compB fMap etaB muB eqB = MkCatMonad
  { monadLUnit :: forall a. eqB (fObj a) (fObj a) (compB muB etaB) idB
  , monadRUnit :: forall a. eqB (fObj a) (fObj a) (compB muB (fMap etaB)) idB
  , monadAssoc :: forall a. eqB (fObj (fObj (fObj a))) (fObj a) (compB muB muB) (compB muB (fMap muB))
  }

-- Direction 1: every CatMonad on ANY category base IS a MonoidObj in [base, base]!
monadToMonoid ::
  forall {obj} {base :: obj -> obj -> Type} {fObj :: obj -> obj}
         {idB :: forall a. base a a} {compB :: forall b c a. base b c -> base a b -> base a c}
         {fMap :: forall a b. base a b -> base (fObj a) (fObj b)}
         {etaB :: forall a. base a (fObj a)} {muB :: forall a. base (fObj (fObj a)) (fObj a)}
         {eqB :: forall (a :: obj) (b :: obj) -> base a b -> base a b -> Type}.
  CatLaws base idB compB eqB ->
  FunctorLaws base fObj idB fMap eqB ->
  CatMonad base fObj idB compB fMap etaB muB eqB ->
  MonoidObj EndoMor IdE CompE IdN CompN TensN LUnitN RUnitN AssocN
            (EndoEq base fObj idB compB fMap etaB muB eqB) BaseE EtaN MuN
monadToMonoid cat fun mnd = MkMonoidObj
  { monoidLUnit = MkEndoEq (\ @a (ObjComp ObjBase ObjId) ObjBase
      (EvalCompN (EvalTensN (EvalIdN ObjBase) MapId EvalEtaN) EvalMuN) (EvalLUnitN ObjBase) ->
      transE cat (congL cat @(muB @a) (idR cat @(etaB @(fObj a)))) (monadLUnit mnd @a))
  , monoidRUnit = MkEndoEq (\ @a (ObjComp ObjId ObjBase) ObjBase
      (EvalCompN (EvalTensN EvalEtaN MapBase (EvalIdN ObjBase)) EvalMuN) (EvalRUnitN ObjBase) ->
      transE cat (congL cat @(muB @a) (idL cat @(fMap (etaB @a)))) (monadRUnit mnd @a))
  , monoidAssoc = MkEndoEq (\ @a (ObjComp ObjBase (ObjComp ObjBase ObjBase)) ObjBase
      (EvalCompN (EvalTensN (EvalIdN ObjBase) (MapComp MapBase MapBase) EvalMuN) EvalMuN)
      (EvalCompN (EvalCompN (EvalAssocN ObjBase ObjBase ObjBase)
                            (EvalTensN EvalMuN MapBase (EvalIdN ObjBase))) EvalMuN) ->
      let ffId = transE cat (fCong fun (fId fun @(fObj a))) (fId fun @(fObj (fObj a)))
          lhs  = congL cat @(muB @a) (transE cat (congL cat @(muB @(fObj a)) ffId) (idR cat @(muB @(fObj a))))
          rhs  = congL cat @(muB @a)
                   (transE cat (idR cat @(compB (idB @(fObj (fObj a))) (fMap (muB @a))))
                               (idL cat @(fMap (muB @a))))
      in transE cat lhs (transE cat (monadAssoc mnd @a) (symE cat rhs)))
  }

-- Direction 2: every MonoidObj in [base, base] recovers all three CatMonad laws!
monoidToMonad ::
  forall {obj} {base :: obj -> obj -> Type} {fObj :: obj -> obj}
         {idB :: forall a. base a a} {compB :: forall b c a. base b c -> base a b -> base a c}
         {fMap :: forall a b. base a b -> base (fObj a) (fObj b)}
         {etaB :: forall a. base a (fObj a)} {muB :: forall a. base (fObj (fObj a)) (fObj a)}
         {eqB :: forall (a :: obj) (b :: obj) -> base a b -> base a b -> Type}.
  CatLaws base idB compB eqB ->
  FunctorLaws base fObj idB fMap eqB ->
  MonoidObj EndoMor IdE CompE IdN CompN TensN LUnitN RUnitN AssocN
            (EndoEq base fObj idB compB fMap etaB muB eqB) BaseE EtaN MuN ->
  CatMonad base fObj idB compB fMap etaB muB eqB
monoidToMonad cat fun (MkMonoidObj (MkEndoEq lLaw) (MkEndoEq rLaw) (MkEndoEq aLaw)) = MkCatMonad
  { monadLUnit = \ @a ->
      transE cat (symE cat (congL cat @(muB @a) (idR cat @(etaB @(fObj a)))))
                 (lLaw @a (ObjComp ObjBase ObjId) ObjBase
                    (EvalCompN (EvalTensN (EvalIdN ObjBase) MapId EvalEtaN) EvalMuN) (EvalLUnitN ObjBase))
  , monadRUnit = \ @a ->
      transE cat (symE cat (congL cat @(muB @a) (idL cat @(fMap (etaB @a)))))
                 (rLaw @a (ObjComp ObjId ObjBase) ObjBase
                    (EvalCompN (EvalTensN EvalEtaN MapBase (EvalIdN ObjBase)) EvalMuN) (EvalRUnitN ObjBase))
  , monadAssoc = \ @a ->
      let ffId = transE cat (fCong fun (fId fun @(fObj a))) (fId fun @(fObj (fObj a)))
          lhs  = congL cat @(muB @a) (transE cat (congL cat @(muB @(fObj a)) ffId) (idR cat @(muB @(fObj a))))
          rhs  = congL cat @(muB @a)
                   (transE cat (idR cat @(compB (idB @(fObj (fObj a))) (fMap (muB @a))))
                               (idL cat @(fMap (muB @a))))
      in transE cat (symE cat lhs)
           (transE cat (aLaw @a (ObjComp ObjBase (ObjComp ObjBase ObjBase)) ObjBase
                          (EvalCompN (EvalTensN (EvalIdN ObjBase) (MapComp MapBase MapBase) EvalMuN) EvalMuN)
                          (EvalCompN (EvalCompN (EvalAssocN ObjBase ObjBase ObjBase)
                                                (EvalTensN EvalMuN MapBase (EvalIdN ObjBase))) EvalMuN))
                       rhs)
  }

-- --------------------------------------------------------------------------
-- 4. Instantiate in Hask: (Nat, 0, +) AND Maybe share the SAME MonoidObj!
-- --------------------------------------------------------------------------

data HaskMor a b where
  IdH        :: HaskMor a a
  CompH      :: HaskMor b c -> HaskMor a b -> HaskMor a c
  TensH      :: HaskMor a c -> HaskMor b d -> HaskMor (a, b) (c, d)
  LUnitH     :: HaskMor ((), a) a
  RUnitH     :: HaskMor (a, ()) a
  AssocH     :: HaskMor ((a, b), c) (a, (b, c))
  ZeroH      :: HaskMor () Nat
  PlusH      :: HaskMor (Nat, Nat) Nat
  MapMaybeH  :: HaskMor a b -> HaskMor (Maybe a) (Maybe b)
  RetMaybeH  :: HaskMor a (Maybe a)
  JoinMaybeH :: HaskMor (Maybe (Maybe a)) (Maybe a)

-- Ordinary Dependent Haskell function (automatically promoted to types!):
joinMaybe :: Maybe (Maybe a) -> Maybe a
joinMaybe Nothing  = Nothing
joinMaybe (Just m) = m

-- Big-step evaluation relation for HaskMor (uses promoted plus and joinMaybe):
type EvalH :: forall {a} {b}. HaskMor a b -> a -> b -> Type
data EvalH m x y where
  EvalId    :: EvalH IdH x x
  EvalComp  :: EvalH f x y -> EvalH g y z -> EvalH (CompH g f) x z
  EvalTens  :: EvalH f x x' -> EvalH g y y' -> EvalH (TensH f g) '(x, y) '(x', y')
  EvalLUnit :: EvalH LUnitH '( '(), x) x
  EvalRUnit :: EvalH RUnitH '(x, '()) x
  EvalAssoc :: EvalH AssocH '( '(x, y), z) '(x, '(y, z))
  EvalZero  :: EvalH ZeroH '() Zero
  EvalPlus  :: EvalH PlusH '(m, n) (plus m n)
  EvalMapN  :: EvalH (MapMaybeH f) Nothing Nothing
  EvalMapJ  :: EvalH f x y -> EvalH (MapMaybeH f) (Just x) (Just y)
  EvalRetM  :: EvalH RetMaybeH x (Just x)
  EvalJoinM :: EvalH JoinMaybeH mm (joinMaybe mm)

-- Evaluation is deterministic (proved once by induction on EvalH):
evalDet :: forall {a} {b} {m :: HaskMor a b} {x :: a} {y1 :: b} {y2 :: b}.
           EvalH m x y1 -> EvalH m x y2 -> y1 :~: y2
evalDet EvalId EvalId = Refl
evalDet (EvalComp p1 q1) (EvalComp p2 q2) = case evalDet p1 p2 of Refl -> evalDet q1 q2
evalDet (EvalTens p1 q1) (EvalTens p2 q2) = case (evalDet p1 p2, evalDet q1 q2) of (Refl, Refl) -> Refl
evalDet EvalLUnit EvalLUnit = Refl
evalDet EvalRUnit EvalRUnit = Refl
evalDet EvalAssoc EvalAssoc = Refl
evalDet EvalZero EvalZero = Refl
evalDet EvalPlus EvalPlus = Refl
evalDet EvalMapN EvalMapN = Refl
evalDet (EvalMapJ p1) (EvalMapJ p2) = cong Just (evalDet p1 p2)
evalDet EvalRetM EvalRetM = Refl
evalDet EvalJoinM EvalJoinM = Refl

-- Extensional equality of Hask morphisms: identical evaluation on every input:
data HaskEq (a :: Type) (b :: Type) (f :: HaskMor a b) (g :: HaskMor a b) = MkHaskEq
  { eqFwd :: foreach (x :: a) -> forall (y :: b). EvalH f x y -> EvalH g x y
  , eqBwd :: foreach (x :: a) -> forall (y :: b). EvalH g x y -> EvalH f x y
  }

haskLaws :: CatLaws HaskMor IdH CompH HaskEq
haskLaws = MkCatLaws
  { symE   = \(MkHaskEq fwd bwd) -> MkHaskEq bwd fwd
  , transE = \(MkHaskEq f1 b1) (MkHaskEq f2 b2) ->
               MkHaskEq (\x e -> f2 x (f1 x e)) (\x e -> b1 x (b2 x e))
  , congL  = \(MkHaskEq fwd bwd) ->
               MkHaskEq (\x (EvalComp ef eg) -> EvalComp (fwd x ef) eg)
                        (\x (EvalComp ef eg) -> EvalComp (bwd x ef) eg)
  , idL    = MkHaskEq (\_ (EvalComp ef EvalId) -> ef) (\_ ef -> EvalComp ef EvalId)
  , idR    = MkHaskEq (\_ (EvalComp EvalId ef) -> ef) (\_ ef -> EvalComp EvalId ef)
  }

-- Instance A: ordinary Haskell monoid (Nat, 0, +) in (Type, (), (,))
natLUnitF :: foreach (p :: ((), Nat)) -> forall y.
             EvalH (CompH PlusH (TensH ZeroH IdH)) p y -> EvalH LUnitH p y
natLUnitF ((), _) (EvalComp (EvalTens EvalZero EvalId) EvalPlus) = EvalLUnit
natLUnitB :: foreach (p :: ((), Nat)) -> forall y.
             EvalH LUnitH p y -> EvalH (CompH PlusH (TensH ZeroH IdH)) p y
natLUnitB ((), _) EvalLUnit = EvalComp (EvalTens EvalZero EvalId) EvalPlus

natRUnitF :: foreach (p :: (Nat, ())) -> forall y.
             EvalH (CompH PlusH (TensH IdH ZeroH)) p y -> EvalH RUnitH p y
natRUnitF (n, ()) (EvalComp (EvalTens EvalId EvalZero) EvalPlus) = case plusZero n of Refl -> EvalRUnit
natRUnitB :: foreach (p :: (Nat, ())) -> forall y.
             EvalH RUnitH p y -> EvalH (CompH PlusH (TensH IdH ZeroH)) p y
natRUnitB (n, ()) EvalRUnit = case plusZero n of Refl -> EvalComp (EvalTens EvalId EvalZero) EvalPlus

natAssocF :: foreach (p :: ((Nat, Nat), Nat)) -> forall y.
             EvalH (CompH PlusH (TensH PlusH IdH)) p y ->
             EvalH (CompH PlusH (CompH (TensH IdH PlusH) AssocH)) p y
natAssocF ((m, n), k) (EvalComp (EvalTens EvalPlus EvalId) EvalPlus) =
  case plusAssoc m n k of Refl -> EvalComp (EvalComp EvalAssoc (EvalTens EvalId EvalPlus)) EvalPlus
natAssocB :: foreach (p :: ((Nat, Nat), Nat)) -> forall y.
             EvalH (CompH PlusH (CompH (TensH IdH PlusH) AssocH)) p y ->
             EvalH (CompH PlusH (TensH PlusH IdH)) p y
natAssocB ((m, n), k) (EvalComp (EvalComp EvalAssoc (EvalTens EvalId EvalPlus)) EvalPlus) =
  case plusAssoc m n k of Refl -> EvalComp (EvalTens EvalPlus EvalId) EvalPlus

natMonoid :: MonoidObj HaskMor () (,) IdH CompH TensH LUnitH RUnitH AssocH HaskEq Nat ZeroH PlusH
natMonoid = MkMonoidObj (MkHaskEq natLUnitF natLUnitB)
                        (MkHaskEq natRUnitF natRUnitB)
                        (MkHaskEq natAssocF natAssocB)

-- Instance B: Maybe monad -> AUTOMATICALLY a MonoidObj in [Hask, Hask]!
maybeIdF :: foreach (mx :: Maybe a) -> forall y. EvalH (MapMaybeH IdH) mx y -> EvalH IdH mx y
maybeIdF Nothing  EvalMapN          = EvalId
maybeIdF (Just _) (EvalMapJ EvalId) = EvalId
maybeIdB :: foreach (mx :: Maybe a) -> forall y. EvalH IdH mx y -> EvalH (MapMaybeH IdH) mx y
maybeIdB Nothing  EvalId = EvalMapN
maybeIdB (Just _) EvalId = EvalMapJ EvalId

maybeCong :: forall {a} {b} {m1 :: HaskMor a b} {m2 :: HaskMor a b}.
             (foreach (x :: a) -> forall y. EvalH m1 x y -> EvalH m2 x y) ->
             foreach (mx :: Maybe a) -> forall y.
             EvalH (MapMaybeH m1) mx y -> EvalH (MapMaybeH m2) mx y
maybeCong _ Nothing  EvalMapN     = EvalMapN
maybeCong f (Just x) (EvalMapJ p) = EvalMapJ (f x p)

maybeFunctor :: FunctorLaws HaskMor Maybe IdH MapMaybeH HaskEq
maybeFunctor = MkFunctorLaws (MkHaskEq maybeIdF maybeIdB)
                             (\(MkHaskEq fwd bwd) -> MkHaskEq (maybeCong fwd) (maybeCong bwd))

maybeRUnitF :: foreach (mx :: Maybe a) -> forall y.
               EvalH (CompH JoinMaybeH (MapMaybeH RetMaybeH)) mx y -> EvalH IdH mx y
maybeRUnitF Nothing  (EvalComp EvalMapN EvalJoinM)            = EvalId
maybeRUnitF (Just _) (EvalComp (EvalMapJ EvalRetM) EvalJoinM) = EvalId
maybeRUnitB :: foreach (mx :: Maybe a) -> forall y.
               EvalH IdH mx y -> EvalH (CompH JoinMaybeH (MapMaybeH RetMaybeH)) mx y
maybeRUnitB Nothing  EvalId = EvalComp EvalMapN EvalJoinM
maybeRUnitB (Just _) EvalId = EvalComp (EvalMapJ EvalRetM) EvalJoinM

maybeAssocF :: foreach (mmm :: Maybe (Maybe (Maybe a))) -> forall y.
               EvalH (CompH JoinMaybeH JoinMaybeH) mmm y ->
               EvalH (CompH JoinMaybeH (MapMaybeH JoinMaybeH)) mmm y
maybeAssocF Nothing         (EvalComp EvalJoinM EvalJoinM) = EvalComp EvalMapN EvalJoinM
maybeAssocF (Just Nothing)  (EvalComp EvalJoinM EvalJoinM) = EvalComp (EvalMapJ EvalJoinM) EvalJoinM
maybeAssocF (Just (Just _)) (EvalComp EvalJoinM EvalJoinM) = EvalComp (EvalMapJ EvalJoinM) EvalJoinM
maybeAssocB :: foreach (mmm :: Maybe (Maybe (Maybe a))) -> forall y.
               EvalH (CompH JoinMaybeH (MapMaybeH JoinMaybeH)) mmm y ->
               EvalH (CompH JoinMaybeH JoinMaybeH) mmm y
maybeAssocB Nothing         (EvalComp EvalMapN EvalJoinM)             = EvalComp EvalJoinM EvalJoinM
maybeAssocB (Just Nothing)  (EvalComp (EvalMapJ EvalJoinM) EvalJoinM) = EvalComp EvalJoinM EvalJoinM
maybeAssocB (Just (Just _)) (EvalComp (EvalMapJ EvalJoinM) EvalJoinM) = EvalComp EvalJoinM EvalJoinM

maybeMonad :: CatMonad HaskMor Maybe IdH CompH MapMaybeH RetMaybeH JoinMaybeH HaskEq
maybeMonad = MkCatMonad
  { monadLUnit = MkHaskEq (\_ (EvalComp EvalRetM EvalJoinM) -> EvalId)
                          (\_ EvalId -> EvalComp EvalRetM EvalJoinM)
  , monadRUnit = MkHaskEq maybeRUnitF maybeRUnitB
  , monadAssoc = MkHaskEq maybeAssocF maybeAssocB
  }

maybeMonoid :: MonoidObj EndoMor IdE CompE IdN CompN TensN LUnitN RUnitN AssocN
                         (EndoEq HaskMor Maybe IdH CompH MapMaybeH RetMaybeH JoinMaybeH HaskEq)
                         BaseE EtaN MuN
maybeMonoid = monadToMonoid haskLaws maybeFunctor maybeMonad

maybeMonadRoundTrip :: CatMonad HaskMor Maybe IdH CompH MapMaybeH RetMaybeH JoinMaybeH HaskEq
maybeMonadRoundTrip = monoidToMonad haskLaws maybeFunctor maybeMonoid

-- Witness both MonoidObj values and the round-trip back to CatMonad in ghci>:
demoMonoids :: (Int, Maybe Int)
demoMonoids =
  let two   = Succ (Succ Zero)
      three = Succ two
      natSum = case natMonoid of
        MkMonoidObj l r a ->
          let p1 = evalDet (eqFwd l ((), two) (EvalComp (EvalTens EvalZero EvalId) EvalPlus)) EvalLUnit
              p2 = evalDet (eqFwd r (two, ()) (EvalComp (EvalTens EvalId EvalZero) EvalPlus)) EvalRUnit
              p3 = evalDet (eqFwd a ((two, three), two) (EvalComp (EvalTens EvalPlus EvalId) EvalPlus))
                           (EvalComp (EvalComp EvalAssoc (EvalTens EvalId EvalPlus)) EvalPlus)
          in case (p1, p2, p3) of
               (Refl, Refl, Refl) -> natToInt (plus two three)
      joined = case (maybeMonoid, maybeMonadRoundTrip) of
        (MkMonoidObj (MkEndoEq l) (MkEndoEq r) (MkEndoEq a), MkCatMonad _ _ rt) ->
          let l' = l @Nat (ObjComp ObjBase ObjId) ObjBase
                     (EvalCompN (EvalTensN (EvalIdN ObjBase) MapId EvalEtaN) EvalMuN) (EvalLUnitN ObjBase)
              r' = r @Nat (ObjComp ObjId ObjBase) ObjBase
                     (EvalCompN (EvalTensN EvalEtaN MapBase (EvalIdN ObjBase)) EvalMuN) (EvalRUnitN ObjBase)
              a' = a @Nat (ObjComp ObjBase (ObjComp ObjBase ObjBase)) ObjBase
                     (EvalCompN (EvalTensN (EvalIdN ObjBase) (MapComp MapBase MapBase) EvalMuN) EvalMuN)
                     (EvalCompN (EvalCompN (EvalAssocN ObjBase ObjBase ObjBase)
                                           (EvalTensN EvalMuN MapBase (EvalIdN ObjBase))) EvalMuN)
              q1 = evalDet (eqFwd l' (Just two) (EvalComp (EvalComp EvalId EvalRetM) EvalJoinM)) EvalId
              q2 = evalDet (eqFwd r' (Just two) (EvalComp (EvalComp (EvalMapJ EvalRetM) EvalId) EvalJoinM)) EvalId
              q3 = evalDet (eqFwd a' (Just (Just (Just two)))
                             (EvalComp (EvalComp (EvalMapJ (EvalMapJ EvalId)) EvalJoinM) EvalJoinM))
                           (EvalComp (EvalComp EvalId (EvalComp (EvalMapJ EvalJoinM) EvalId)) EvalJoinM)
              q4 = evalDet (eqFwd (rt @Nat) (Just (Just (Just two))) (EvalComp EvalJoinM EvalJoinM))
                           (EvalComp (EvalMapJ EvalJoinM) EvalJoinM)
          in case (q1, q2, q3, q4) of
               (Refl, Refl, Refl, Refl) -> joinMaybe (Just (Just 42))
  in (natSum, joined)
```

::::

:::::

<div class="tour-next-strip">
  <p><strong>Continue exploring:</strong></p>
  <p>
    <a href="/overview/">Overview &amp; Domain Showcase</a> &middot;
    <a href="/plugins/">Companion Plugins</a> (ProofSearch, ObsEq, Four-Color, EqSat, Refined + Z3, Productivity) &middot;
    <a href="/sized-types/#gacodts">Sized Types &amp; GAcoDTs</a> &middot;
    <a href="/system-de/">System DE [WIP]</a> &middot;
    <a href="/">The 25-Chapter Book</a>
  </p>
</div>
