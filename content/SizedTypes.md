---
title: "Sized Types & Coinduction"
description: "Live WebAssembly guide to -XGAcoDTs and -XSizedTypes in TharkunAB/dependent-ghc (0a99d51e4b, hiVersion 103): GHC.Size, ExtSize/Infty, call-by-need Delayed streams, mergeSort, rose trees, fibs, and coinductive bisimulation."
prev: /core/
next: /system-de/
src: content/SizedTypes.md
playground: true
---

<div class="roadmap-credit">
  <strong>Experimental Opt-In Extension — Merged into <code>dependent-haskell</code> (<code>0a99d51e4b</code>, <code>hiVersion 103</code>):</strong>
  <code>-XSizedTypes</code> (and <code>{-# COINDUCTIVE T #-}</code>, which
  requires <code>-XSizedTypes</code>) with <code>GHC.Size</code> in
  <code>ghc-experimental</code> are live in the browser WebAssembly GHCi
  runtime below. Ordinary Haskell remains partial by default.
</div>

<div class="hero-actions">
  <a class="hero-btn hero-btn--primary" href="/playground/?preset=sized-mergesort">Open MergeSort in Playground</a>
  <a class="hero-btn" href="/playground/?preset=sized-streams">Open Sized Streams in Playground</a>
  <a class="hero-btn" href="https://github.com/TharkunAB/dependent-ghc/blob/dependent-haskell/docs/dependent-haskell/specs/sized-types.rst">Read <code>-XSizedTypes</code> Spec</a>
  <a class="hero-btn" href="/system-de/">System DE &amp; Logical Types</a>
</div>

## 1. Why sized types?

GHC's opt-in totality checker ([X3](/ambiguities/#x3)) uses Size-Change
Termination (SCT) and a single-callback syntactic summary. Syntactic checks
work well for direct structural recursion, but they reject five common classes
of total and productive programs:

1. **Size-preserving helpers across call boundaries (`mergeSort`):** SCT drops
   the size relationship across `split`, so recursive calls on `split`'s outputs
   fail termination checking. `-XSizedTypes` records size preservation in
   `split`'s type.
2. **Higher-order recursion over containers (`Rose` trees):** passing a
   recursive function through ordinary `map` and `filter` escapes syntactic
   subterm analysis. With `-XSizedTypes`, polymorphic list combinators preserve
   `Rose j a` by parametricity with zero size annotations on `map` or `filter`.
3. **Corecursive streams through combinators (`fibs`):** `{-# COINDUCTIVE #-}`
   syntactic guardedness accepts direct constructor-guarded streams like
   `ones = SCons 1 ones`, but rejects `fibs = 0 : 1 : zipWith (+) fibs (tail fibs)`.
   `-XSizedTypes` checks `fibs` compositionally while preserving `O(n)`
   call-by-need sharing via `Delayed`.
4. **Distinguishing productive vs. non-productive stream transformers:**
   size-preserving `zipWithS` checks at `i -> i -> i`, while size-consuming
   `evens` is rejected at `i -> i` (preventing unguarded diverging streams).
5. **Composed coinductive proofs ("coinduction up-to"):** chaining lemmas with
   coinductive hypotheses (`bisimTrans`) fails syntactic guardedness, but checks
   cleanly when `bisimTrans` preserves size `i`.

The interactive blocks run in WebAssembly GHCi (`-package ghc-experimental` is
preloaded). Click **Check in GHCi (Wasm)** or **Verify Failure (Wasm)**, or
click **Edit** to experiment.

## 2. Inductive termination across helpers (`mergeSort` and `Rose`)

With `GHC.Size`, an inductive datatype takes a covariant `Size` index and
carries a zero-bit witness `(j <# i) =>` on recursive fields. Because `split`
returns `(SList i a, SList i a)` at the **same** size bound `i`, GHC verifies
`{-# TOTAL mergeSort #-}` by transitivity of `<#`:

```haskell
{-# LANGUAGE DependentTypes, SizedTypes, ScopedTypeVariables, TypeApplications, GADTs #-}
module SizedMergeSortDemo where

import GHC.Size

data SList (i :: Size) a where
  SNil  :: forall (i :: Size) a. SList i a
  SCons :: forall (i :: Size) (j :: Size) a. (j <# i) => a -> SList j a -> SList i a

{-# TOTAL split #-}
split :: forall (i :: Size) a. SList i a -> (SList i a, SList i a)
split SNil = (SNil, SNil)
split (SCons @_ @j x SNil) = (SCons @i @j x SNil, SNil)
split (SCons @_ @j x (SCons @_ @k y xs)) =
  let (l, r) = split @k xs
  in (SCons @i @k x l, SCons @i @k y r)

{-# TOTAL merge #-}
merge :: Ord a => [a] -> [a] -> [a]
merge [] ys = ys
merge xs [] = xs
merge (x:xs) (y:ys)
  | x <= y    = x : merge xs (y:ys)
  | otherwise = y : merge (x:xs) ys

{-# TOTAL mergeSort #-}
mergeSort :: forall (i :: Size) a. Ord a => SList i a -> [a]
mergeSort SNil           = []
mergeSort (SCons x SNil) = [x]
mergeSort (SCons @_ @j x (SCons @_ @k y xs)) =
  let (l, r) = split @k xs
  in merge (mergeSort @j (SCons @j @k x l))
           (mergeSort @j (SCons @j @k y r))

data SomeSList a where
  SomeSList :: forall (i :: Size) a. SList i a -> SomeSList a

toSized :: [a] -> SomeSList a
toSized []     = SomeSList @Size0 SNil
toSized (x:xs) = case toSized xs of
  SomeSList @j ys -> SomeSList @(SizeUp j) (SCons @(SizeUp j) @j x ys)

demoSort :: [Int]
demoSort = case toSized [5, 2, 8, 1, 9, 3, 7, 4, 6] of
  SomeSList @i sxs -> mergeSort @i sxs
```

Higher-order recursion over rose trees passes `roseSize @j keep` directly into
ordinary `Prelude.map` and `Prelude.filter` — no sized `map` or `filter` is
needed:

```haskell
{-# LANGUAGE DependentTypes, SizedTypes, ScopedTypeVariables, TypeApplications, GADTs, RankNTypes #-}
module SizedRoseDemo where

import GHC.Size

data Rose (i :: Size) a where
  RNode :: forall (i :: Size) (j :: Size) a. (j <# i) => a -> [Rose j a] -> Rose i a

{-# TOTAL sumInt #-}
sumInt :: [Int] -> Int
sumInt []     = 0
sumInt (x:xs) = x + sumInt xs

{-# TOTAL roseMap #-}
roseMap :: forall (i :: Size) a b. (a -> b) -> Rose i a -> Rose i b
roseMap f (RNode @_ @j x ts) = RNode @i @j (f x) (map (roseMap @j f) ts)

{-# TOTAL roseSize #-}
roseSize :: forall (i :: Size) a.
            (forall (k :: Size). Rose k a -> Bool) -> Rose i a -> Int
roseSize keep (RNode @_ @j _ ts) =
  1 + sumInt (map (roseSize @j keep) (filter (keep @j) ts))

roseRoot :: Rose i a -> a
roseRoot (RNode x _) = x

demoRose :: (Int, Int, Int)
demoRose =
  let leaf :: forall (i :: Size). Int -> Rose (SizeUp i) Int
      leaf x = RNode @(SizeUp i) @i x []
      tree :: Rose (SizeUp (SizeUp Size0)) Int
      tree = RNode @(SizeUp (SizeUp Size0)) @(SizeUp Size0) 1
               [leaf @Size0 2, leaf @Size0 3, leaf @Size0 4]
      mapped = roseMap (* 10) tree
  in ( roseRoot mapped
     , roseSize (\_ -> True) mapped
     , roseSize (\t -> roseRoot t >= 30) mapped
     )
```

## 3. Call-by-need coinductive streams, `ExtSize`/`Infty`, and `closeCo`

### Define a stream by its observations {#gacodts}

What is the second letter of the stream `a, b, a, b, …`? Ask for its tail
with `tl`, then ask for the head of that tail with `hd`.

With [`GAcoDTs`](https://github.com/TharkunAB/dependent-ghc/blob/0a99d51e4b58e93889dfcf637278a94f546e49cc/docs/users_guide/exts/gacodts.rst),
we can use those same questions to **define** the stream. Each equation
has an observation on the left. We call this a *copattern*.

Click **Check in GHCi (Wasm)**. In the GHCi window, try
`hd (tl (alternate 'a' 'b'))`.

```haskell
{-# LANGUAGE GAcoDTs #-}
module Alternating where

data Stream a where
  hd :: Stream a -> a
  tl :: Stream a -> Stream a

-- | Alternate two values, starting with the first.
alternate :: a -> a -> Stream a
hd (alternate x _) = x
tl (alternate x y) = alternate y x
```

The tail equation swaps the letters, so the expression becomes
`hd (alternate 'b' 'a')`. The head equation returns `'b'`.
Try `hd (tl (tl (alternate 'a' 'b')))` to read the third letter.

### Give the tail a smaller size

The first example runs, but GHC reports `unknown` for `alternate`.
Swapping two arguments gives the checker no evidence of progress.
In the next module, `delay` lets us ask for the next letter
at a size `j` smaller than `i`. The tail equation makes its recursive
call at `j`.

```haskell
{-# LANGUAGE DependentTypes, GAcoDTs, SizedTypes #-}
module SizedAlternating where

import GHC.Size

data Stream (s :: ExtSize) a where
  hd :: Stream s a -> a
  tl :: Stream s a -> Delayed s (\j -> Stream (Fin j) a)

-- | Alternate two values at any finite observation depth.
{-# TOTAL alternateAt #-}
alternateAt :: forall (i :: Size) a. a -> a -> Stream (Fin i) a
hd (alternateAt x _) = x
tl (alternateAt x y) = delay @(Fin i) (\ @j -> alternateAt @j y x)

-- | Make the stream available at every finite depth.
letters :: Stream Infty Char
letters = closeCo @(\s -> Stream s Char) (\ @i -> alternateAt @i 'a' 'b')

-- | Observe one tail at each requested depth.
tailInf :: forall a. Stream Infty a -> Stream Infty a
tailInf s = closeCo @(\t -> Stream t a) (\ @i -> force @Infty @i (tl s))
```

Try `hd letters` and `hd (tailInf letters)`. You get `'a'` and `'b'`.
The observer `tl` gives us a delayed tail. The function `tailInf`
uses `force` to read it at the requested depth.

The `TOTAL` pragma asks GHC to check the definition. It reports
`productive` for `alternateAt`. Try replacing the right-hand side of
the tail equation with `tl (alternateAt @i y x)`. This call stays at
the same size, and GHC rejects it.

### Compare the constructor definition

We can also pair the first letter with the delayed tail in a constructor,
`SCons`. Compare the single equation for `alternateAt` below with the two
observation equations above.

`{-# COINDUCTIVE Stream #-}` marks a greatest fixed point, and `Delayed s f`
represents an updatable call-by-need thunk indexed by `s :: ExtSize`.
`closeCo` closes a uniformly sized family `forall (i :: Size). Stream (Fin i) a`
to its first-class limit `Stream Infty a` (lowered to the identity in
`CoreToStg`), while implicit contravariant subtyping narrows `Stream Infty a`
back to `Stream (Fin i) a` with zero wrapper allocations.

Click **Check in GHCi (Wasm)** and try `takeInf 6 letters`. You should
get `"ababab"`. Then try `demoFibs` to see the first twelve Fibonacci
numbers and the value at index 300.

```haskell
{-# LANGUAGE DependentTypes, SizedTypes, ScopedTypeVariables, TypeApplications, GADTs, MagicHash #-}
module SizedFibsDemo where

import GHC.Exts (Int (..), (+#))
import GHC.Size

{-# COINDUCTIVE Stream #-}
data Stream (s :: ExtSize) a = SCons
  { shead :: a
  , stail :: Delayed s (\j -> Stream (Fin j) a)
  }

-- | Each delayed tail swaps the two letters.
{-# TOTAL alternateAt #-}
alternateAt :: forall (i :: Size) a. a -> a -> Stream (Fin i) a
alternateAt x y = SCons x (delay @(Fin i) (\ @j -> alternateAt @j y x))

-- | Close the sized stream so we can take any finite prefix.
letters :: Stream Infty Char
letters = closeCo @(\s -> Stream s Char) (\ @i -> alternateAt @i 'a' 'b')

{-# TOTAL addInt #-}
addInt :: Int -> Int -> Int
addInt (I# a) (I# b) = I# (a +# b)

{-# TOTAL tailS #-}
tailS :: forall (s :: ExtSize) (j :: Size) a. (j <# s) => Stream s a -> Stream (Fin j) a
tailS s = force @s @j (stail s)

{-# TOTAL tailInf #-}
tailInf :: forall a. Stream Infty a -> Stream Infty a
tailInf s = closeCo @(\t -> Stream t a) (\ @i -> force @Infty @i (stail s))

{-# TOTAL zipWithS #-}
zipWithS :: forall (s :: ExtSize) a b c.
            (a -> b -> c) -> Stream s a -> Stream s b -> Stream s c
zipWithS f xs ys = SCons
  (f (shead xs) (shead ys))
  (delay @s (\ @j -> zipWithS @(Fin j) f (tailS @s @j xs) (tailS @s @j ys)))

{-# TOTAL fibsIntAt #-}
fibsIntAt :: forall (i :: Size). Stream (Fin i) Int
fibsIntAt = SCons (I# 0#) (delay @(Fin i) (\ @j ->
              SCons (I# 1#) (delay @(Fin j) (\ @k ->
                zipWithS @(Fin k) addInt (fibsIntAt @k) (tailS @(Fin j) @k (fibsIntAt @j))))))

{-# TOTAL fibsInt #-}
fibsInt :: Stream Infty Int
fibsInt = closeCo @(\t -> Stream t Int) (\ @i -> fibsIntAt @i)

fibsBigAt :: forall (i :: Size). Stream (Fin i) Integer
fibsBigAt = SCons 0 (delay @(Fin i) (\ @j ->
              SCons 1 (delay @(Fin j) (\ @k ->
                zipWithS @(Fin k) (+) (fibsBigAt @k) (tailS @(Fin j) @k (fibsBigAt @j))))))

fibsBig :: Stream Infty Integer
fibsBig = closeCo @(\t -> Stream t Integer) (\ @i -> fibsBigAt @i)

-- Implicit contravariant narrowing: Stream Infty a -> Stream (Fin i) a:
{-# TOTAL narrowStream #-}
narrowStream :: forall (i :: Size) a. Stream Infty a -> Stream (Fin i) a
narrowStream s = s

takeInf :: Int -> Stream Infty a -> [a]
takeInf n _ | n <= 0 = []
takeInf n s          = shead s : takeInf (n - 1) (tailInf s)

nthInf :: Int -> Stream Infty a -> a
nthInf 0 s = shead s
nthInf n s = nthInf (n - 1) (tailInf s)

demoFibs :: ([Int], Integer)
demoFibs = (takeInf 12 fibsInt, nthInf 300 fibsBig)
```

### Negative controls: rejecting non-productive `evens` and `Infty <# Infty`

A size-consuming transformer such as `evens` cannot claim `Stream i a -> Stream i a`
(accepting it would allow `bad = SCons 0 (delay (\ @j -> evens (bad @j)))`,
which diverges). Click **Verify Failure (Wasm)** to see GHC reject `evens` with
`GHC-05617`:

```{.haskell .fail data-expect="GHC-05617"}
{-# LANGUAGE DependentTypes, SizedTypes, ScopedTypeVariables, TypeApplications #-}
module SizedEvensFailDemo where

import GHC.Size

{-# COINDUCTIVE Stream #-}
data Stream (i :: Size) a = SCons
  { shead :: a
  , stail :: Delayed i (\j -> Stream j a)
  }

tailS :: forall (i :: Size) (j :: Size) a. (j <# i) => Stream i a -> Stream j a
tailS s = force @i @j (stail s)

-- Rejected: taking two tails drops size by 2, so `c <# c` cannot be deduced.
{-# TOTAL evens #-}
evens :: forall (i :: Size) a. Stream i a -> Stream i a
evens s = SCons (shead s) (delay (\ @j -> evens @j (tailS @j @j (tailS @i @j s))))
```

Separating `Size` (finite sizes) from `ExtSize` (`Fin i` and `Infty`) makes
Agda's historical `Infty <# Infty` and `SizeUp Infty` paradoxes
([Agda #1946](https://github.com/agda/agda/issues/1946),
[#2820](https://github.com/agda/agda/issues/2820),
[#3026](https://github.com/agda/agda/issues/3026)) ill-kinded by construction:

```{.haskell .fail data-expect="GHC-83865"}
{-# LANGUAGE DependentTypes, SizedTypes, DataKinds, PolyKinds #-}
module SizedInftyKindFailDemo where

import GHC.Size

-- Ill-kinded by construction: (<#) requires its left operand to have kind Size, not ExtSize.
badInftyLtInfty :: (Infty <# Infty) => Bool
badInftyLtInfty = True
```

## 4. Composed coinductive proofs ("coinduction up-to")

Unlike syntactic guardedness, sized coinductive relations allow proof
combinators such as `bisimTrans` to preserve the size index `i` so proofs can
compose coinductive hypotheses across helper lemmas:

```haskell
{-# LANGUAGE DataKinds, DependentTypes, SizedTypes, ScopedTypeVariables, TypeApplications, GADTs, TypeOperators #-}
module SizedBisimDemo where

import Data.Type.Equality ((:~:) (..))
import GHC.Size

{-# COINDUCTIVE UStream #-}
data UStream a = USCons a (UStream a)

{-# TOTAL ushead #-}
ushead :: UStream a -> a
ushead (USCons x _) = x

{-# TOTAL ustail #-}
ustail :: UStream a -> UStream a
ustail (USCons _ xs) = xs

{-# TOTAL transEq #-}
transEq :: (a :~: b) -> (b :~: c) -> (a :~: c)
transEq Refl Refl = Refl

{-# COINDUCTIVE Bisim #-}
data Bisim (i :: Size) a (xs :: UStream a) (ys :: UStream a) = Bisim
  { headEq    :: ushead xs :~: ushead ys
  , tailBisim :: Delayed i (\j -> Bisim j a (ustail xs) (ustail ys))
  }

{-# TOTAL bisimRefl #-}
bisimRefl :: forall (i :: Size) a (xs :: UStream a). Bisim i a xs xs
bisimRefl = Bisim Refl (delay (\ @j -> bisimRefl @j))

{-# TOTAL bisimTrans #-}
bisimTrans :: forall (i :: Size) a (xs :: UStream a) (ys :: UStream a) (zs :: UStream a).
              Bisim i a xs ys -> Bisim i a ys zs -> Bisim i a xs zs
bisimTrans (Bisim eq1 tl1) (Bisim eq2 tl2) =
  Bisim (transEq eq1 eq2)
        (delay (\ @j -> bisimTrans @j (force @i @j tl1) (force @i @j tl2)))
```

## 5. Interaction with `-XLogicalTypes`

Sized types and System DE's `-XLogicalTypes` compose cleanly in the same
module, while maintaining strict soundness boundaries:

- `Size` and `ExtSize` live in Variant A universe `L1`, so they cannot
  instantiate `L0` logical datatypes (`Maybe Size` is rejected in `%L`).
- `{-# COINDUCTIVE #-}` datatypes (and `Delayed`) represent infinite
  corecursive data, not finite inductive data, so GHC rejects them inside `%L`
  with `GHC-93017`:

```{.haskell .fail data-expect="GHC-93017"}
{-# LANGUAGE DependentTypes, SizedTypes, LogicalTypes, TypeOperators #-}
module SizedLogicalRejectDemo where

import Data.Type.Equality ((:~:) (Refl))
import GHC.Size
import GHC.TerminationMode (reflectEq)

{-# COINDUCTIVE Stream #-}
data Stream (s :: ExtSize) a = MkStream
  { shead :: a
  , stail :: Delayed s (\j -> Stream (Fin j) a)
  }

-- Rejected [GHC-93017]: coinductive Stream cannot enter the finite %L fragment.
badLogicalStream :: Stream Infty Bool -> Stream Infty Bool
badLogicalStream s = reflectEq (Refl :: Stream Infty Bool :~: Stream Infty Bool) s
```

## References &amp; related pages

- [`-XSizedTypes` &amp; `COINDUCTIVE` specification (`specs/sized-types.rst`)](https://github.com/TharkunAB/dependent-ghc/blob/dependent-haskell/docs/dependent-haskell/specs/sized-types.rst)
- [Fork extension `X8` (Implementation Notes &amp; Ambiguities)](/ambiguities/#x8)
- [System DE &amp; Logical Types (`/system-de/`)](/system-de/)
- [Local stream-productivity plugin (`Dependent.Plugin.Productivity`)](/plugins/#productivity)
- [PLFH Part 2: Bisimulation (inductive lock-step simulation)](/bisimulation/)
