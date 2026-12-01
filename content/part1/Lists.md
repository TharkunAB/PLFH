---
title: "Lists: Lists and higher-order functions"
prev: /decidable/
next: /lambda/
src: content/part1/Lists.md
module: PLFH.Part1.Lists
plfaChapter: https://plfa.inf.ed.ac.uk/Lists/
---

This chapter discusses the **list** datatype. It brings together the
techniques we have developed throughout Part 1, induction, congruence,
rewriting, decidability, and indexed predicates, and applies them to
polymorphic data structures and **higher-order functions** (`map`, `foldr`,
monoids, and the list quantifiers `All`, `Any`, and membership `In`).

In Dependent Haskell, **ordinary Prelude lists**, **Prelude `(++)`**,
**Prelude `map`**, and **Prelude `reverse`** already have checked open source
equations: so we prove classic list laws directly over standard Haskell lists
with no shadow `List` datatype. Enabling `-XNoListTuplePuns` alongside
`-XDependentTypes` and importing `List` from `GHC.Types` lets us write the
promoted empty list `[]`, cons `x : xs`, and list literals `[0, 1, 0]` at the
type level **without a single leading `'` tick**.

## Imports

We import `Type`, `(:~:)` and `gcastWith`, `Void`, `List` from `GHC.Types`,
`Matchability` and `rewrite` from `Data.Type.Equality.Dependent`, `size` and
`foldr` from `Data.List.Dependent`, `lengthReverse` from
`Data.List.Dependent.Properties`, `Nat` and `plus` from `Data.Nat.Dependent`,
`plusZero` from `Data.Nat.Dependent.Properties`, `Dec`/`Not` from
[Decidable](/decidable/), and `Iff` from [Isomorphism](/isomorphism/).

```haskell
{-# LANGUAGE AllowAmbiguousTypes, DependentTypes, NoListTuplePuns #-}
{-# OPTIONS_GHC -fno-enable-rewrite-rules #-}
module PLFH.Part1.Lists
  ( appendAssoc
  , appendNilR
  , lengthAppendLaw
  , lengthMapLaw
  , lengthReverseLaw
  , mapAppend
  , mapCompose
  , mapId
  , shunt (..)
  , shuntAppend
  , rev (..)
  , revAppend
  , revInvolutive
  , shuntRev
  , reverses
  , downFrom (..)
  , zeros (..)
  , lengthDownFrom
  , lengthZeros
  , MonoidLaws (..)
  , foldrMonoidSeed
  , foldrMonoidAppend
  , plusMonoid
  , timesMonoid
  , appendMonoid
  , foldrPlusSeed
  , foldrPlusAppend
  , foldrTimesSeed
  , foldrTimesAppend
  , All (..)
  , Any (..)
  , In
  , allAppend
  , allAppendInv
  , allMap
  , anyAppendL
  , anyAppendR
  , anyAppendInv
  , notAnyToAllNot
  , allNotToNotAny
  , notAnyIffAllNot
  , allToIn
  , inToAll
  , AnyWitness (..)
  , anyToWitness (..)
  , witnessToAny (..)
  , anyIffWitness
  , memberValue
  , decAll
  , decAny
  , decIn
  , zeroInList
  , threeNotInList
  ) where

import Prelude hiding (foldr)
import Data.Kind (Type)
import Data.List.Dependent (foldr (..), size (..))
import Data.List.Dependent.Properties (lengthReverse)
import Data.Nat.Dependent (Nat (..), plus (..))
import Data.Nat.Dependent.Properties (plusZero)
import Data.Type.Equality ((:~:) (Refl), gcastWith, sym, trans)
import Data.Type.Equality.Dependent (Matchability, rewrite)
import Data.Void (Void)
import GHC.Tuple (Tuple2)
import GHC.Matchability (U)
import GHC.Types (List)
import PLFH.Part1.Decidable (Dec (..), Not)
import PLFH.Part1.Induction (cong, plusAssoc, timesAssoc, timesZeroR)
import PLFH.Part1.Isomorphism (Iff (..), Iso (MkIso))
import PLFH.Part1.Naturals (times (..))
```

## Lists and Append (`++`)

In Haskell, a list of elements of type `a` has type `List a` (ordinarily
written `[a]`, which puns the term-level list bracket syntax; with
`-XNoListTuplePuns` we write the type constructor as `List a` so that `[]`,
`:`, and `[0, 1, 0]` refer unambiguously to the data constructors even in
types). As PLFA observes, *"A list is a strange beast: it has a head and a
tail, nothing in between, and the tail is itself another list."*

Prelude `(++)` appends two lists in time linear in the length of the first
list:

```text
[]       ++ ys = ys
(x : xs) ++ ys = x : (xs ++ ys)
```

Using Prelude `(++)` directly in both types and terms, we prove that append
is associative (`appendAssoc`) and has `[]` as its right identity
(`appendNilR`; left identity `[] ++ xs :~: xs` holds immediately by `Refl`).
Together, `(++)` and `[]` form a **monoid** over lists:

```haskell
-- | Associativity of Prelude list append: (xs ++ ys) ++ zs = xs ++ (ys ++ zs).
appendAssoc :: forall a. foreach (xs ys zs :: List a)
            -> ((xs ++ ys) ++ zs) :~: (xs ++ (ys ++ zs))
appendAssoc []       _  _  = Refl
appendAssoc (_ : xs) ys zs = rewrite (appendAssoc xs ys zs) Refl

-- | Right identity of Prelude list append: xs ++ [] = xs.
appendNilR :: forall a. foreach (xs :: List a) -> (xs ++ []) :~: xs
appendNilR []       = Refl
appendNilR (_ : xs) = rewrite (appendNilR xs) Refl
```

## Length laws (`size`)

PLFA defines `length` and proves `length (xs ++ ys) ≡ length xs + length ys`,
along with length preservation for `map` and `reverse`. Using
[`Data.List.Dependent.size`](/dependent-libraries/#datalistdependent) (`size :: List a -> Nat`) over
ordinary Prelude `(++)` and `map`, we prove `lengthAppendLaw` and
`lengthMapLaw` directly by structural induction on `xs` (the same proofs are
also exported by [`Data.List.Dependent.Properties`](/dependent-libraries/#datalistdependentproperties) as `lengthAppend` and
`lengthMap`, alongside `lengthReverse` for Prelude's tail-recursive `reverse`):

```haskell
-- | Length of append: size (xs ++ ys) = size xs + size ys.
lengthAppendLaw :: forall a. foreach (xs ys :: List a)
                -> size (xs ++ ys) :~: plus (size xs) (size ys)
lengthAppendLaw []       _  = Refl
lengthAppendLaw (_ : xs) ys = cong Succ (lengthAppendLaw xs ys)

-- | Length of map: size (map f xs) = size xs.
lengthMapLaw :: forall a b. foreach (f :: a -> b) -> foreach (xs :: List a)
             -> size (map f xs) :~: size xs
lengthMapLaw _ []       = Refl
lengthMapLaw f (_ : xs) = cong Succ (lengthMapLaw f xs)

-- | Length of Prelude reverse (proved via accumulator in Data.List.Dependent.Properties.lengthReverse).
lengthReverseLaw :: forall a. foreach (xs :: List a)
                 -> size (reverse xs) :~: size xs
lengthReverseLaw = lengthReverse
```

<div class="note-box">
<strong>Rewrite rules and <code>-O2</code>:</strong>
Modules that prove laws about stock <code>Prelude.map</code> (such as
<code>lengthMap</code> and <code>mapAppend</code>) pass
<code>-fno-enable-rewrite-rules</code>. At <code>-O2</code>, stock list-fusion
rules (<code>build</code>/<code>augment</code>/<code>map</code>) can change
strictness on partial inputs, so GHC keeps those fusion rules off when
certifying equational laws over <code>map</code>.
</div>

## Higher-order list laws: `map`

`map` is a **higher-order function**, it takes a function `f :: a -> b` as an
argument and applies `f` to every element of a list. Because
`foreach (f :: a -> b)` retains an arbitrary unknown Haskell function, we can
prove the append-homomorphism and functor laws (`mapAppend`, `mapCompose`,
`mapId`) for **ordinary Prelude `map`** and **`()`**:

```haskell
-- | Map distributes over append: map f (xs ++ ys) = map f xs ++ map f ys.
mapAppend :: forall a b. foreach (f :: a -> b) -> foreach (xs :: List a) -> foreach (ys :: List a)
          -> map f (xs ++ ys) :~: (map f xs ++ map f ys)
mapAppend _ []       _  = Refl
mapAppend f (_ : xs) ys = gcastWith (mapAppend f xs ys) Refl

-- | Functor composition law: map (g . f) xs = map g (map f xs).
mapCompose :: forall a b c. foreach (g :: b -> c) -> foreach (f :: a -> b) -> foreach (xs :: List a)
           -> map (g . f) xs :~: map g (map f xs)
mapCompose _ _ []       = Refl
mapCompose g f (_ : xs) = gcastWith (mapCompose g f xs) Refl

-- | Functor identity law: map id xs = xs.
mapId :: forall a. foreach (xs :: List a) -> map id xs :~: xs
mapId []       = Refl
mapId (_ : xs) = gcastWith (mapId xs) Refl
```

## Faster reverse (`shunt`), countdown lists (`downFrom`, `zeros`), and `foldr`

Naive list reversal (`rev (x : xs) = rev xs ++ [x]`) takes **quadratic**
time because each step appends to the end of the growing reversed tail.
PLFA introduces the accumulating helper **`shunt`**, whose second argument
grows as its first argument shrinks: so `shunt xs []` reverses a list in
**linear** time. *"Generalising on an auxiliary argument, which becomes
larger as the argument on which we recurse or induct becomes smaller, is a
common trick. It belongs in your quiver of arrows, ready to slay the right
problem."*

Both `shunt` / `shuntAppend` and PLFA's `downFrom` / `zeros` countdown lists
check directly:

```haskell
-- | Accumulating linear-time list reversal helper `shunt`.
shunt :: List a -> List a -> List a
shunt []     ys = ys
shunt (x:xs) ys = shunt xs (x : ys)

-- | Distributivity of `shunt` over append (`shunt-++`).
shuntAppend :: forall a. foreach (xs ys zs :: List a)
            -> shunt (xs ++ ys) zs :~: shunt ys (shunt xs zs)
shuntAppend []     _  _  = Refl
shuntAppend (x:xs) ys zs = shuntAppend xs ys (x : zs)

-- | Naive quadratic list reversal (`reverse` in PLFA).
rev :: List a -> List a
rev []     = []
rev (x:xs) = rev xs ++ [x]

-- | Reversal distributes contravariantly over append (`reverse-++-distrib`).
revAppend :: forall a. foreach (xs ys :: List a)
          -> rev (xs ++ ys) :~: (rev ys ++ rev xs)
revAppend []     ys = sym (appendNilR @a (rev ys))
revAppend (x:xs) ys =
  case revAppend xs ys of
    Refl -> case appendAssoc (rev ys) (rev xs) [x] of
      Refl -> Refl

-- | Reversing a list twice returns the original list (`reverse-involutive`).
revInvolutive :: forall a. foreach (xs :: List a) -> rev (rev xs) :~: xs
revInvolutive []     = Refl
revInvolutive (x:xs) =
  case revAppend (rev xs) [x] of
    Refl -> case revInvolutive xs of
      Refl -> Refl

-- | Relating `shunt` to naive `rev` (`shunt-reverse`): `shunt xs ys = rev xs ++ ys`.
shuntRev :: forall a. foreach (xs ys :: List a)
         -> shunt xs ys :~: (rev xs ++ ys)
shuntRev []     _  = Refl
shuntRev (x:xs) ys =
  case shuntRev xs (x : ys) of
    Refl -> case appendAssoc (rev xs) [x] ys of
      Refl -> Refl

-- | Fast linear-time reversal `shunt xs []` agrees with naive `rev xs` (`reverses`)!
reverses :: forall a. foreach (xs :: List a) -> shunt xs [] :~: rev xs
reverses xs =
  case shuntRev xs [] of
    Refl -> appendNilR (rev xs)

-- | Countdown list from `n - 1` down to `0` (`downFrom`).
downFrom :: Nat -> List Nat
downFrom Zero     = []
downFrom (Succ n) = n : downFrom n

-- | A list of `n` copies of `Zero`.
zeros :: Nat -> List Nat
zeros Zero     = []
zeros (Succ n) = Zero : zeros n

-- | Length of `downFrom n` equals `n`.
lengthDownFrom :: foreach (n :: Nat) -> size (downFrom n) :~: n
lengthDownFrom Zero     = Refl
lengthDownFrom (Succ n) = case lengthDownFrom n of { Refl -> Refl }

-- | Length of `zeros n` equals `n`.
lengthZeros :: foreach (n :: Nat) -> size (zeros n) :~: n
lengthZeros Zero     = Refl
lengthZeros (Succ n) = case lengthZeros n of { Refl -> Refl }
```

### Right folds and monoid homomorphisms (`foldr`, `MonoidLaws`)

Using `Data.List.Dependent.foldr`, we package the monoid laws (`assoc`,
`idL`, `idR`) in `MonoidLaws op z` (`IsMonoid` in PLFA) and prove the generic
fold-homomorphism theorems `foldrMonoidSeed` (`foldr-monoid`) and
`foldrMonoidAppend` (`foldr-monoid-++`) once for *every* monoid. Instantiating
them with `plusMonoid`, `timesMonoid`, and `appendMonoid` immediately yields
the specialized laws for `(Nat, plus, 0)`, `(Nat, times, 1)`, and
`(List a, (++), [])`:

```haskell
-- | Monoid laws for a binary operation `f` and identity element `z` (`IsMonoid`).
data MonoidLaws (f :: a %U -> a %U -> a) (z :: a) where
  MkMonoidLaws
    :: (foreach (x y w :: a) -> f (f x y) w :~: f x (f y w))
    -> (foreach (x :: a) -> f z x :~: x)
    -> (foreach (x :: a) -> f x z :~: x)
    -> MonoidLaws f z

-- | Generic seed law: `foldr f w xs = f (foldr f z xs) w` (`foldr-monoid`).
foldrMonoidSeed
  :: forall a. foreach (f :: a -> a -> a) -> foreach (z :: a)
  -> MonoidLaws f z
  -> foreach (xs :: List a) -> foreach (w :: a)
  -> foldr f w xs :~: f (foldr f z xs) w
foldrMonoidSeed _ _ (MkMonoidLaws _     idL _) []       w = sym (idL w)
foldrMonoidSeed f z m@(MkMonoidLaws assoc _ _) (x : xs) w =
  rewrite (foldrMonoidSeed f z m xs w) (sym (assoc x (foldr f z xs) w))

-- | Generic fold homomorphism: `foldr f z (xs ++ ys) = f (foldr f z xs) (foldr f z ys)`.
foldrMonoidAppend
  :: forall a. foreach (f :: a -> a -> a) -> foreach (z :: a)
  -> MonoidLaws f z
  -> foreach (xs ys :: List a)
  -> foldr f z (xs ++ ys) :~: f (foldr f z xs) (foldr f z ys)
foldrMonoidAppend f z (MkMonoidLaws _     idL _) []       ys = sym (idL (foldr f z ys))
foldrMonoidAppend f z m@(MkMonoidLaws assoc _ _) (x : xs) ys =
  rewrite (foldrMonoidAppend f z m xs ys) (sym (assoc x (foldr f z xs) (foldr f z ys)))

-- | Monoid witnesses for `(Nat, plus, 0)`, `(Nat, times, 1)`, and `(List a, (++), [])`.
plusMonoid :: MonoidLaws plus Zero
plusMonoid = MkMonoidLaws plusAssoc (\_ -> Refl) plusZero

timesOneR :: foreach (n :: Nat) -> times n 1 :~: n
timesOneR Zero     = Refl
timesOneR (Succ n) = cong Succ (timesOneR n)

timesMonoid :: MonoidLaws times 1
timesMonoid = MkMonoidLaws timesAssoc plusZero timesOneR

appendMonoid :: forall a. MonoidLaws ((++) @a) ([] @a)
appendMonoid = MkMonoidLaws appendAssoc (\_ -> Refl) appendNilR

-- | Specialized fold laws for addition and multiplication:
foldrPlusSeed :: foreach (xs :: List Nat) -> foreach (z :: Nat)
              -> foldr plus z xs :~: plus (foldr plus Zero xs) z
foldrPlusSeed = foldrMonoidSeed plus Zero plusMonoid

foldrPlusAppend :: foreach (xs ys :: List Nat)
                -> foldr plus Zero (xs ++ ys)
               :~: plus (foldr plus Zero xs) (foldr plus Zero ys)
foldrPlusAppend = foldrMonoidAppend plus Zero plusMonoid

foldrTimesSeed :: foreach (xs :: List Nat) -> foreach (z :: Nat)
               -> foldr times z xs :~: times (foldr times 1 xs) z
foldrTimesSeed = foldrMonoidSeed times 1 timesMonoid

foldrTimesAppend :: foreach (xs ys :: List Nat)
                 -> foldr times 1 (xs ++ ys)
                :~: times (foldr times 1 xs) (foldr times 1 ys)
foldrTimesAppend = foldrMonoidAppend times 1 timesMonoid
```

## Predicates on lists: `All`, `Any`, and membership (`∈`)

We now define the two fundamental indexed predicates over lists:

- **`All p xs`**: predicate `p` holds for *every* element of `xs`.
- **`Any p xs`**: predicate `p` holds for *at least one* element of `xs`.
- **List membership `In x xs`** (`x ∈ xs`): defined concisely as
  `Any ((:~:) x) xs`, some element of `xs` equals `x`.

By quantifying both `All` and `Any` over `{m :: Matchability}` (`p :: a %m -> Type`),
they accept **both** matchable GADT predicates (like `Even` or `(:~:) x`) **and**
unmatchable inline type-level lambdas (like `\x -> Not (p x)` for De Morgan's
law below), and with `-XNoListTuplePuns`, `[]`, `:`, and `[0, 1, 0]` all
appear without a single tick.

```haskell
-- | Matchability-polymorphic universal list predicate: `p` holds for every element of `xs`.
type All :: forall {a} {m :: Matchability}. (a %m -> Type) -> List a -> Type
data All p xs where
  AllNil  :: forall {a} {m :: Matchability} {p :: a %m -> Type}. All p []
  AllCons :: forall {a} {m :: Matchability} {p :: a %m -> Type} {x} {xs}.
             p x -> All p xs -> All p (x : xs)

-- | Matchability-polymorphic existential list predicate: `p` holds for some element of `xs`.
type Any :: forall {a} {m :: Matchability}. (a %m -> Type) -> List a -> Type
data Any p xs where
  Here  :: forall {a} {m :: Matchability} (p :: a %m -> Type) (x :: a) (xs :: List a).
           p x -> Any p (x : xs)
  There :: forall {a} {m :: Matchability} (p :: a %m -> Type) (xs :: List a) (x :: a).
           Any p xs -> Any p (x : xs)

-- | List membership (`_∈_`): `x` appears in `xs`.
type In (x :: a) (xs :: List a) = Any ((:~:) x) xs
```

### `All`, `Any`, and append (`++`)

A predicate holds for every element of `xs ++ ys` if and only if it holds for
every element of `xs` and every element of `ys` (`allAppend` / `allAppendInv`).
Dually, a predicate holds for *some* element of `xs ++ ys` if and only if it
holds for some element of `xs` or some element of `ys` (`anyAppendL`,
`anyAppendR`, `anyAppendInv`):

```haskell
-- | If `p` holds for all of `xs` and all of `ys`, it holds for `xs ++ ys`.
allAppend :: forall {a} {m :: Matchability} {p :: a %m -> Type} {xs} {ys}.
             All p xs -> All p ys -> All p (xs ++ ys)
allAppend AllNil           pys = pys
allAppend (AllCons px pxs) pys = AllCons px (allAppend pxs pys)

-- | Transforming element proofs under `All`.
allMap :: forall {a} {m1 :: Matchability} {m2 :: Matchability}
                 {p :: a %m1 -> Type} {q :: a %m2 -> Type} {xs}.
          (forall x. p x -> q x) -> All p xs -> All q xs
allMap _ AllNil           = AllNil
allMap f (AllCons px pxs) = AllCons (f px) (allMap f pxs)

-- | Inversion of `All` over append: `All p (xs ++ ys)` splits into `All p xs` and `All p ys`.
allAppendInv :: forall {a} {m :: Matchability} {p :: a %m -> Type} {ys}.
                foreach (xs :: List a) -> All p (xs ++ ys) -> Tuple2 (All p xs) (All p ys)
allAppendInv []     ays            = (AllNil, ays)
allAppendInv (_:xs) (AllCons px r) =
  case allAppendInv xs r of
    (axs, ays) -> (AllCons px axs, ays)

-- | Left introduction for `Any` over append.
anyAppendL :: forall a {m :: Matchability} (p :: a %m -> Type) (xs :: List a) (ys :: List a).
              Any p xs -> Any p (xs ++ ys)
anyAppendL (Here px) = Here px
anyAppendL (There r) = There (anyAppendL @a @p @_ @ys r)

-- | Right introduction for `Any` over append.
anyAppendR :: forall a {m :: Matchability} (p :: a %m -> Type) (ys :: List a).
              foreach (xs :: List a) -> Any p ys -> Any p (xs ++ ys)
anyAppendR []     ays = ays
anyAppendR (x:xs) ays = There @p @(xs ++ ys) @x (anyAppendR @a @p @ys xs ays)

-- | Inversion of `Any` over append: `Any p (xs ++ ys)` comes from `xs` or `ys`.
anyAppendInv :: forall {a} {m :: Matchability} {p :: a %m -> Type} {ys}.
                foreach (xs :: List a) -> Any p (xs ++ ys) -> Either (Any p xs) (Any p ys)
anyAppendInv []     ays       = Right ays
anyAppendInv (_:_)  (Here px) = Left (Here px)
anyAppendInv (_:xs) (There r) =
  case anyAppendInv xs r of
    Left  axs -> Left (There axs)
    Right ays -> Right ays
```

### De Morgan's Law for `Any` and `All` (`¬Any ⇔ All ¬`)

Because `All` and `Any` are matchability-polymorphic (`p :: a %m -> Type`),
PLFA's De Morgan equivalence between `Not (Any p xs)` and
`All (\x -> Not (p x)) xs` checks directly using an inline type-level lambda.

```haskell
mkNotHere :: forall {a} {m :: Matchability} {p :: a %m -> Type} {x} {xs}.
             Not (Any p (x : xs)) -> Not (p x)
mkNotHere nany px = nany (Here px)

-- | De Morgan forward: `¬(Any p xs) -> All (¬ ∘ p) xs` using an inline type lambda!
notAnyToAllNot :: forall {a} {m :: Matchability} (p :: a %m -> Type).
                  foreach (xs :: List a) -> Not (Any p xs) -> All (\x -> Not (p x)) xs
notAnyToAllNot []     _    = AllNil
notAnyToAllNot (_:xs) nany =
  AllCons (mkNotHere nany) (notAnyToAllNot @p xs (\anyXs -> nany (There anyXs)))

-- | De Morgan backward: `All (¬ ∘ p) xs -> ¬(Any p xs)`.
allNotToNotAny :: forall {a} {m :: Matchability} (p :: a %m -> Type) (xs :: List a).
                  All (\x -> Not (p x)) xs -> Not (Any p xs)
allNotToNotAny (AllCons npx _) (Here px) = npx px
allNotToNotAny (AllCons _ nxs) (There r) = allNotToNotAny @p nxs r

-- | Full De Morgan bi-implication (`¬Any⇔All¬`): `Not (Any p xs) ⇔ All (\x -> Not (p x)) xs`.
notAnyIffAllNot :: forall {a} {m :: Matchability} (p :: a %m -> Type).
                   foreach (xs :: List a) -> Iff (Not (Any p xs)) (All (\x -> Not (p x)) xs)
notAnyIffAllNot [] = Iff (\_ -> AllNil) (\_ anyNil -> case anyNil of {})
notAnyIffAllNot (_:xs) = case notAnyIffAllNot @p xs of
  Iff toTail fromTail ->
    Iff (\nany -> AllCons (mkNotHere nany) (toTail (\r -> nany (There r))))
        (\case AllCons npx nxs -> \case { Here px -> npx px; There r -> fromTail nxs r })
```

### An explicit witness for `Any` (`Any-∃`)

An `Any p xs` proof marks a position in `xs` and carries evidence for the
element at that position. We can unpack this proof into an existential index
`x`, a proof that `x` occurs in `xs`, and a proof of `p x`. Because the
membership proof remembers *which* occurrence we selected, `memberValue`
recovers that element from the list without comparing elements:

```haskell
-- | Evidence that a member of the list satisfies the predicate.
type AnyWitness :: forall {a} {m :: Matchability}. (a %m -> Type) -> List a -> Type
data AnyWitness p xs where
  MkAnyWitness :: forall {a} {m :: Matchability} {p :: a %m -> Type} {x} {xs}.
                  In x xs -> p x -> AnyWitness p xs

anyToWitness :: forall {a} {m :: Matchability} {p :: a %m -> Type} {xs}.
                Any p xs -> AnyWitness p xs
anyToWitness (Here px) = MkAnyWitness (Here Refl) px
anyToWitness (There r) = case anyToWitness r of
  MkAnyWitness member px -> MkAnyWitness (There member) px

witnessToAny :: forall {a} {m :: Matchability} {p :: a %m -> Type} {xs}.
                AnyWitness p xs -> Any p xs
witnessToAny (MkAnyWitness (Here Refl) px) = Here px
witnessToAny (MkAnyWitness (There member) px) =
  There (witnessToAny (MkAnyWitness member px))

-- | `Any` holds exactly when a list member satisfies the predicate (`Any-∃`).
anyIffWitness :: forall {a} {m :: Matchability} (p :: a %m -> Type) (xs :: List a).
                 Iff (Any p xs) (AnyWitness p xs)
anyIffWitness = Iff anyToWitness witnessToAny

-- | Read the element at the position selected by a membership proof.
memberValue :: forall a (x :: a). foreach (xs :: List a) -> In x xs -> a
memberValue []       r           = case r of {}
memberValue (x : _)  (Here Refl) = x
memberValue (_ : xs) (There r)   = memberValue xs r
```

### Decidability of `All` and `Any` (`All?`, `Any?`), and concrete examples

If a predicate `p` is decidable (`foreach (x :: a) -> Dec (p x)`), then both
`All p xs` and `Any p xs` are decidable for every finite list `xs`:

```haskell
-- | Pointwise characterization of `All`: if `p` holds for all elements of `xs`
-- and `x ∈ xs`, then `p x` (`All-to-∈`).
allToIn :: forall {a} {m :: Matchability} {p :: a %m -> Type} {x} {xs}.
           All p xs -> In x xs -> p x
allToIn (AllCons px _)   (Here Refl) = px
allToIn (AllCons _  pxs) (There r)   = allToIn pxs r

-- | Converse (`∈-to-All`): if `p x` holds for every member `x ∈ xs`, then `All p xs`.
inToAll :: forall {a} {m :: Matchability} {p :: a %m -> Type}.
           foreach (xs :: List a) -> (forall (x :: a). In x xs -> p x) -> All p xs
inToAll []       _ = AllNil
inToAll (x : xs) f = AllCons (f @x (Here Refl)) (inToAll xs (\r -> f (There r)))

-- | Decidability of universal list quantification `All p xs` (`All?`).
decAll :: forall {a} {m :: Matchability} {p :: a %m -> Type}.
          (foreach (x :: a) -> Dec (p x)) -> foreach (xs :: List a) -> Dec (All p xs)
decAll _ []       = Yes AllNil
decAll d (x : xs) = case d x of
  No npx -> No (\case AllCons px _ -> npx px)
  Yes px -> case decAll d xs of
    Yes axs -> Yes (AllCons px axs)
    No naxs -> No (\case AllCons _ axs -> naxs axs)

-- | Decidability of existential list quantification `Any p xs` (`Any?`).
decAny :: forall {a} {m :: Matchability} {p :: a %m -> Type}.
          (foreach (x :: a) -> Dec (p x)) -> foreach (xs :: List a) -> Dec (Any p xs)
decAny _ []       = No (\case {})
decAny d (x : xs) = case d x of
  Yes px  -> Yes (Here px)
  No  npx -> case decAny d xs of
    Yes axs -> Yes (There axs)
    No naxs -> No (\case Here px -> npx px; There axs -> naxs axs)

-- | Decidability of list membership `In x xs` given decidable element equality (`∈?`).
decIn :: forall {a}.
         (foreach (x y :: a) -> Dec (x :~: y))
      -> foreach (x :: a) -> foreach (xs :: List a) -> Dec (In x xs)
decIn _     _ []       = No (\case {})
decIn decEq x (y : ys) = case decEq x y of
  Yes Refl -> Yes (Here Refl)
  No  neq  -> case decIn decEq x ys of
    Yes iys -> Yes (There iys)
    No niys -> No (\case { Here eq -> neq eq; There r -> niys r })

-- | Concrete membership proof: 0 ∈ [0, 1, 0].
zeroInList :: In (0 :: Nat) [0 :: Nat, 1 :: Nat, 0 :: Nat]
zeroInList = Here Refl

-- | Concrete non-membership proof: 3 ∉ [0, 1, 0, 2].
threeNotInList :: Not (In (3 :: Nat) [0 :: Nat, 1 :: Nat, 0 :: Nat, 2 :: Nat])
threeNotInList (Here eq)                          = case eq of {}
threeNotInList (There (Here eq))                  = case eq of {}
threeNotInList (There (There (Here eq)))          = case eq of {}
threeNotInList (There (There (There (Here eq))))  = case eq of {}
threeNotInList (There (There (There (There p))))  = case p of {}
```

## Exercises

### Exercise `map-Tree` and `fold-Tree` (practice)

Define binary trees `data Tree a b = Leaf a | Node (Tree a b) b (Tree a b)`
and write `mapTree :: (a -> c) -> (b -> d) -> Tree a b -> Tree c d` and
`foldTree :: (a -> c) -> (c -> b -> c -> c) -> Tree a b -> c`.

```{.haskell .exercise data-verify-flags="-fno-enable-rewrite-rules -fplugin=Dependent.Plugin.ObsEq -fplugin-opt=Dependent.Plugin.ObsEq:tests=25" data-verify-imports="import Dependent.ObsEq (ObsConfig, checkObsEq, setMaxSize, setTests, totalObsConfig)" data-verify="__plfh_cfg :: ObsConfig ;; __plfh_cfg = setMaxSize 6 (setTests 25 totalObsConfig) ;; __plfh_mkTree :: Nat -> Tree Nat Nat ;; __plfh_mkTree Zero = Leaf Zero ;; __plfh_mkTree (Succ Zero) = Node (Leaf Zero) (Succ Zero) (Leaf (Succ Zero)) ;; __plfh_mkTree (Succ (Succ k)) = Node (__plfh_mkTree k) (Succ k) (Leaf k) ;; __plfh_refFold :: (a -> c) -> (c -> b -> c -> c) -> Tree a b -> c ;; __plfh_refFold fl _ (Leaf x) = fl x ;; __plfh_refFold fl fn (Node l y r) = fn (__plfh_refFold fl fn l) y (__plfh_refFold fl fn r) ;; __plfh_refMap :: (a -> c) -> (b -> d) -> Tree a b -> Tree c d ;; __plfh_refMap fa fb (Leaf x) = Leaf (fa x) ;; __plfh_refMap fa fb (Node l y r) = Node (__plfh_refMap fa fb l) (fb y) (__plfh_refMap fa fb r) ;; __plfh_evalUser :: Nat -> Nat ;; __plfh_evalUser n = foldTree (\\x -> x) (\\l y r -> plus l (plus y r)) (mapTree Succ (plus 2) (__plfh_mkTree n)) ;; __plfh_evalRef :: Nat -> Nat ;; __plfh_evalRef n = __plfh_refFold (\\x -> x) (\\l y r -> plus l (plus y r)) (__plfh_refMap Succ (plus 2) (__plfh_mkTree n)) ;; __plfh_check :: foreach (n :: Nat) -> __plfh_evalUser n :~: __plfh_evalRef n ;; __plfh_check _ = checkObsEq __plfh_cfg" data-verify-hint="Define mapTree and foldTree structurally on Leaf and Node (checked with ObsEq)."}
data Tree a b = Leaf a | Node (Tree a b) b (Tree a b)

mapTree :: (a -> c) -> (b -> d) -> Tree a b -> Tree c d
mapTree = _

foldTree :: (a -> c) -> (c -> b -> c -> c) -> Tree a b -> c
foldTree = _
```

```{.haskell .solution}
data Tree a b = Leaf a | Node (Tree a b) b (Tree a b)

mapTree :: (a -> c) -> (b -> d) -> Tree a b -> Tree c d
mapTree fa _  (Leaf x)     = Leaf (fa x)
mapTree fa fb (Node l y r) = Node (mapTree fa fb l) (fb y) (mapTree fa fb r)

foldTree :: (a -> c) -> (c -> b -> c -> c) -> Tree a b -> c
foldTree fl _  (Leaf x)     = fl x
foldTree fl fn (Node l y r) = fn (foldTree fl fn l) y (foldTree fl fn r)
```

### Exercise `sum-downFrom` (recommended)

Define `sumList = foldr plus Zero` and prove
`times 2 (sumList (downFrom n)) :~: times n (monus n 1)` by induction on `n`.

```{.haskell .exercise data-verify="__plfh_c :: (foreach (n :: Nat) -> times 2 (sumList (downFrom n)) :~: times n (monus n 1)) -> Bool ;; __plfh_c f = case f 0 of Refl -> case f 1 of Refl -> case f 3 of Refl -> True ;; __plfh_use = __plfh_c sumDownFrom" data-verify-eval="__plfh_use" data-verify-hint="Define sumList structurally and prove sumDownFrom by induction on n."}
import PLFH.Part1.Naturals (monus (..))

sumList :: List Nat -> Nat
sumList []       = Zero
sumList (x : xs) = plus x (sumList xs)

sumDownFrom :: foreach (n :: Nat)
            -> times 2 (sumList (downFrom n)) :~: times n (monus n 1)
sumDownFrom = _
```

```{.haskell .solution}
import PLFH.Part1.Induction (plusComm, timesSuccR)
import PLFH.Part1.Naturals (monus (..))

sumList :: List Nat -> Nat
sumList []       = Zero
sumList (x : xs) = plus x (sumList xs)

doublePlus :: foreach (m n :: Nat)
           -> times 2 (plus m n) :~: plus (times 2 m) (times 2 n)
doublePlus m n =
  rewrite (plusZero (plus m n))
    (rewrite (plusZero m)
      (rewrite (plusZero n)
        (plusAssoc m n (plus m n)
          `trans` cong (plus m)
            (sym (plusAssoc n m n)
              `trans` cong (\x -> plus x n) (plusComm n m)
              `trans` plusAssoc m n n)
          `trans` sym (plusAssoc m m (plus n n)))))

sumDownFrom :: foreach (n :: Nat)
            -> times 2 (sumList (downFrom n)) :~: times n (monus n 1)
sumDownFrom Zero        = Refl
sumDownFrom (Succ Zero) = Refl
sumDownFrom (Succ (Succ k)) =
  doublePlus (Succ k) (sumList (downFrom (Succ k)))
    `trans` rewrite (sumDownFrom (Succ k))
      (rewrite (plusZero (Succ k))
        (plusAssoc (Succ k) (Succ k) (times (Succ k) k)
          `trans` rewrite (timesSuccR (Succ k) k) Refl))
```

### Exercise `All-++-≃` (recommended)

Prove an equivalence `Iff (All p (xs ++ ys)) (Tuple2 (All p xs) (All p ys))` by structural
induction on `xs` (and upgrade it to `Iso` by proving the two round-trip laws).

```{.haskell .exercise data-verify="data PlfhP (x :: Nat) = PlfhMkP ;; __plfh_use = case allAppendIff @Nat @PlfhP [] [] of Iff g h -> case g AllNil of (AllNil, AllNil) -> case h (AllNil, AllNil) of AllNil -> True" data-verify-eval="__plfh_use" data-verify-hint="Define allAppendIff by structural induction on xs using Iff."}
allAppendIff :: forall a (p :: a -> Type).
                foreach (xs ys :: List a)
             -> Iff (All p (xs ++ ys)) (Tuple2 (All p xs) (All p ys))
allAppendIff = _
```

```{.haskell .solution}
splitAll :: forall a (p :: a -> Type).
            foreach (xs ys :: List a)
         -> All p (xs ++ ys) -> Tuple2 (All p xs) (All p ys)
splitAll []       _  pys                = (AllNil, pys)
splitAll (_ : xs) ys (AllCons px pxsys) = case splitAll xs ys pxsys of
  (pxs, pys) -> (AllCons px pxs, pys)

joinAll :: forall a (p :: a -> Type).
           foreach (xs ys :: List a)
        -> Tuple2 (All p xs) (All p ys) -> All p (xs ++ ys)
joinAll []       _  (AllNil, pys)         = pys
joinAll (_ : xs) ys (AllCons px pxs, pys) = AllCons px (joinAll xs ys (pxs, pys))

allAppendIff :: forall a (p :: a -> Type).
                foreach (xs ys :: List a)
             -> Iff (All p (xs ++ ys)) (Tuple2 (All p xs) (All p ys))
allAppendIff xs ys = Iff (splitAll xs ys) (joinAll xs ys)
```

### Exercise `split` (stretch)

Using `decAll`, `decAny`, and an inductive `Merge xs ys zs` relation
(`MergeNil`, `MergeL`, `MergeR`), design a certified list-filtering function
that splits a list `zs` into the elements satisfying `p` and those satisfying
`\x -> Not (p x)` together with a `Merge` proof.

## Changes from PLFA

- Uses stock `Prelude` `List a`, `(++)`, `map`, and `Data.List.Dependent.foldr` directly rather than defining a separate list datatype.
- Disables list-fusion rewrite rules (`-fno-enable-rewrite-rules`) so equational proofs over `Prelude.map` remain sound at `-O2`.
