---
title: "Dependent Haskell Plugins"
description: "Compiler plugins for Dependent Haskell in GHC 10.1: ProofSearch, ObsEq, EqSat, Refined (Z3 + Core Horn + totality), and Productivity — all preloaded and runnable live in WebAssembly."
prev: /tour/
next: /dependent-libraries/
src: content/Plugins.md
playground: true
---

[`TharkunAB/dependent-plugins`](https://github.com/TharkunAB/dependent-plugins)
includes the five GHC compiler plugins below. They use
[`TharkunAB/dependent-ghc`](https://github.com/TharkunAB/dependent-ghc/tree/dependent-haskell)'s
plugin hooks (`HoleFitPlugin`, `TcPlugin`, `typeEvalPlugin`, Core-to-Core
passes, and `totalityCheckPlugin`). Every plugin on this page is preloaded in
the default WebAssembly bundle — click **Check in GHCi (Wasm)** or **Edit** on
any module below to run it directly in your browser.

The native checks passed all 13 suites at
[plugin revision `fb0ea65309`](https://github.com/TharkunAB/dependent-plugins/tree/fb0ea65309c0cfed5660cff4867cd76d8dcb155e)
with the released overlay dependencies. Two more checks used the companion
library sources for this snapshot. They tested the CPU path of the GPU
plugin and the optional ObsEq batch backend. The browser uses ObsEq
`0.2.1.0` with that backend disabled.

| Plugin | GHC Hook | What it checks or synthesizes | Trust &amp; erasure boundary | Demo |
| :--- | :--- | :--- | :--- | :--- |
| [`Dependent.Plugin.ProofSearch`](#proof-search) | `HoleFitPlugin` (`ExprHoleFit`) | Case splits, `cong`/`sym`/`trans` subgoal refinements, and bounded proof synthesis for `_` holes | Produces ordinary Haskell terms checked by GHC; zero extra trust | [Card 1](#proof-search) |
| [`Dependent.Plugin.ObsEq`](#obs-eq) | `TcPlugin` (`U:<name>`) | Observational equivalence for non-structural / finite-domain functions with shrunk counterexamples | Bounded testing witness (`castEq` / `obsEq`); not a kernel proof | [Card 2](#obs-eq) &middot; [Four-Color](#four-color) |
| [`Dependent.Plugin.EqSat`](#eqsat) | `TcPlugin` + `HoleFitPlugin` | E-graph equality saturation (`cfta:egraph`), zero-`UnivCo` Core proofs (`strict-fc`), and standalone proof splicing | Emits genuine Core equality proofs or splices standalone terms | [Card 3](#eqsat) |
| [`Dependent.Plugin.Refined`](#refined) | `typeEvalPlugin`, `TcPlugin`, Core pass, `totalityCheckPlugin` | Native Liquid Types (`a :\| p`), pure predicate algebra, 64-bit `BitVec` Z3 SMT, Core Horn loop invariants, and Z3 `TOTAL` ranking proofs | SMT/CHC discharges `Valid` and `PluginTotalityProv`; no `liquidhaskell-boot` | [Card 4](#refined) |
| [`Dependent.Plugin.Productivity`](#productivity) | Core pass (`installCoreToDos`) | Guarded productivity (`spine:name`, `whole:name`) of closed local lazy stream producers | Local observation check only; publishes no totality or erasure authority | [Card 5](#productivity) |

All five plugins are also available as presets in the
[Playground](/playground/) and as Cabal packages on
[`dependent.head.hackage`](/setup/#dependent-hackage). For the underlying GHC
hooks (`ExprHoleFit`, `typeEvalPlugin`, `totalityCheckPlugin`, and `U:<name>`),
see [Fork extensions beyond Proposal #378](/ambiguities/#extensions).

## 1. `Dependent.Plugin.ProofSearch` — Agda-style hole fits &amp; proof synthesis {#proof-search}

<div class="showcase-credits">
  <strong>Package:</strong>
  <a href="https://github.com/TharkunAB/dependent-plugins/tree/main/dependent-proof-search"><code>dependent-proof-search</code></a>
  (<code>-fplugin=Dependent.Plugin.ProofSearch</code>) &middot;
  <strong>Hook:</strong> <code>HoleFitPlugin</code> + <a href="/ambiguities/#x1"><code>ExprHoleFit</code> (X1)</a>
</div>

`Dependent.Plugin.ProofSearch` inspects typed holes (`_`) in dependent proofs
and proposes both single-step subgoal refinements (`cong Succ _`) and complete
recursive proof terms (`cong Succ (plusAssoc m n p)`). Every candidate is
typechecked speculatively by GHC's `tcCheckExprHoleFit` before it is offered,
so inserting a fit produces an ordinary Haskell term that compiles with zero
plugin dependency.

Click **Edit** below and click the green hole chips (`Split on m (Zero | Succ)`,
`Refl`, `cong Succ (plusAssoc m n p)`) to finish the proof interactively.

```haskell
{-# LANGUAGE DependentTypes #-}
{-# OPTIONS_GHC -frefinement-level-hole-fits=2 -fabstract-refinement-hole-fits -fplugin=Dependent.Plugin.ProofSearch #-}
module ProofSearchShowcase where

import Data.Nat.Dependent (Nat (..), plus (..))
import Data.Type.Equality.Dependent ((:~:) (Refl), cong)

-- Click Edit, Check in GHCi (Wasm), then click the green hole chips:
plusAssoc :: foreach (m n p :: Nat) -> plus (plus m n) p :~: plus m (plus n p)
plusAssoc m n p = _
```

## 2. `Dependent.Plugin.ObsEq` — Observational equality &amp; shrunk counterexamples {#obs-eq}

<div class="showcase-credits">
  <strong>Package:</strong>
  <a href="https://github.com/TharkunAB/dependent-plugins/tree/main/dependent-obs-eq"><code>dependent-obs-eq</code></a>
  (<code>-fplugin=Dependent.Plugin.ObsEq</code>) &middot;
  <strong>Hook:</strong> <code>TcPlugin</code> + <a href="/ambiguities/#x2"><code>U:&lt;name&gt;</code> (X2)</a> &middot;
  <strong>Idea:</strong> Jules (<code>@analytichegel</code>)
</div>

When two functions compute the same values via different recursion schemes —
such as tail-recursive `accPlus` vs. structural `plus`, or an unfolded helper
— GHC's structural reduction cannot equate them symbolically.
`Dependent.Plugin.ObsEq` tests observational equivalence over bounded inputs,
discharges `obsEq` / `checkObsEq` / `castEq` when all tests pass, and reports a
shrunk counterexample directly at compile time when an equation is false.

Click **Check in GHCi (Wasm)** to verify `accPlusCorrect` and `fromAccVec`,
then click **Edit**, change `go Zero acc = acc` to `go Zero acc = Succ acc`,
and press **`Ctrl/Cmd+Enter`** to watch the plugin refute the claim with
`m = Zero, n = Zero`.

```haskell
{-# LANGUAGE DependentTypes, ListTuplePuns #-}
{-# OPTIONS_GHC -fplugin=Dependent.Plugin.ObsEq #-}
module ObsEqShowcase where

import Data.Nat.Dependent (Nat (..), natToInt, plus)
import Data.Type.Equality ((:~:) (Refl))
import Data.Vec.Dependent (Vec (..), toListVec)
import Dependent.ObsEq (ObsConfig, castEq, checkObsEq, obsEq, setTests, totalObsConfig)

accPlus :: Nat -> Nat -> Nat
accPlus m n = go m n
  where
    -- Break this line to `go Zero acc = Succ acc` to see a shrunk counterexample:
    go Zero     acc = acc
    go (Succ k) acc = go k (Succ acc)

totalCfg :: ObsConfig
totalCfg = setTests 30 totalObsConfig

accPlusCorrect :: foreach (m n :: Nat) -> accPlus m n :~: plus m n
accPlusCorrect m n = checkObsEq totalCfg

fromAccVec :: foreach (m n :: Nat) -> Vec Int (accPlus m n) -> Vec Int (plus m n)
fromAccVec m n v = castEq (checkObsEq totalCfg) v

demoObsEq :: [Int]
demoObsEq =
  toListVec (fromAccVec 2 1 (VCons 10 (VCons 20 (VCons 30 VNil))))
```

### 2.1 NP-style witness checking: the Four-Color Theorem (`ObsEq`) {#four-color}

<div class="showcase-credits">
  <strong>Plugin:</strong>
  <a href="https://github.com/TharkunAB/dependent-plugins/tree/main/dependent-obs-eq"><code>dependent-obs-eq</code></a>
  (<code>-fplugin=Dependent.Plugin.ObsEq</code>) &middot;
  <strong>Pattern:</strong> Hard general theorem, fast polynomial witness check
</div>

A complementary pattern for `ObsEq` is NP-style witness certification, where a
general proof is massive (Georges Gonthier's formal proof of the Four-Color
Theorem took ~60,000 lines of Coq) yet checking a candidate coloring takes one
pass over the edges. Here `buildPlanar` builds guaranteed-planar triangulations
(stacked Apollonian networks) from a list of face subdivisions: `[]` is a
triangle (<i>K</i><sub>3</sub>), `[0]` places a vertex inside that triangle to
form a tetrahedron (<i>K</i><sub>4</sub>), and longer lists subdivide further
faces while preserving planarity. `colorGraph` searches for a coloring,
`validColoring` verifies every edge, and `ObsEq` certifies
`validColoring steps :~: True` during compilation.

Click **Edit**, delete `Yellow` from `palette` (attempting 3-coloring instead
of 4-coloring), and press **`Ctrl/Cmd+Enter`** to watch GHC refuse to compile
and shrink the planar counterexample straight to **`steps = [0]`**
(<i>K</i><sub>4</sub>, the smallest planar graph that requires four colors).
Evaluate `fourColorDemo` at the `ghci>` prompt.

```haskell
{-# LANGUAGE DependentTypes, ListTuplePuns #-}
{-# OPTIONS_GHC -fplugin=Dependent.Plugin.ObsEq -fplugin-opt=Dependent.Plugin.ObsEq:tests=25 #-}
module FourColor where

import Data.Maybe (fromMaybe)
import Data.Type.Equality ((:~:))
import Dependent.ObsEq (ObsConfig, checkObsEq, setMaxSize, totalObsConfig)

graphCfg :: ObsConfig
graphCfg = setMaxSize 5 totalObsConfig

data Color = Red | Green | Blue | Yellow deriving (Eq, Show)

-- Palette of 4 colors. Delete `Yellow` (3-coloring) to watch GHC shrink to `steps = [0]` (K4)!
palette :: [Color]
palette = [Red, Green, Blue, Yellow]

-- Build a planar triangulation by repeatedly subdividing triangular faces:
-- [] = K3 (triangle), [0] = K4 (tetrahedron), longer lists = stacked planar triangulations.
buildPlanar :: [Int] -> (Int, [(Int, Int)])
buildPlanar steps = go 3 [(0, 1, 2)] [(0, 1), (1, 2), (2, 0)] steps
  where
    go n _     edges []       = (n, edges)
    go n faces edges (k : ks) =
      let idx              = abs k `mod` length faces
          (before, rest)   = splitAt idx faces
          ((a, b, c), aft) = case rest of (f : fs) -> (f, fs); [] -> ((0, 1, 2), [])
          faces'           = before ++ [(a, b, n), (b, c, n), (c, a, n)] ++ aft
          edges'           = (a, n) : (b, n) : (c, n) : edges
      in go (n + 1) faces' edges' ks

-- Backtracking k-coloring solver for vertices 0..n-1:
colorGraph :: Int -> [(Int, Int)] -> Maybe [(Int, Color)]
colorGraph n edges = go 0 []
  where
    go v assigned
      | v == n    = Just (reverse assigned)
      | otherwise = firstJust [go (v + 1) ((v, c) : assigned) | c <- palette, ok v c assigned]
    ok v c assigned =
      all (\(u, col) -> not (adj u v) || col /= c) assigned
    adj u v = any (\(x, y) -> (x == u && y == v) || (x == v && y == u)) edges
    firstJust []             = Nothing
    firstJust (Just r  : _)  = Just r
    firstJust (Nothing : rs) = firstJust rs

-- Fast polynomial verifier: checks every vertex is colored and no edge clashes.
validColoring :: [Int] -> Bool
validColoring steps =
  let (n, edges) = buildPlanar steps
  in case colorGraph n edges of
    Nothing  -> False
    Just col ->
      length col == n &&
      all (\(u, v) -> lookup u col /= lookup v col) edges

data FourColorCert (steps :: [Int]) where
  MkFourColor :: [(Int, Color)] -> (validColoring steps :~: True) -> FourColorCert steps

fourColor :: foreach (steps :: [Int]) -> FourColorCert steps
fourColor steps =
  let (n, edges) = buildPlanar steps
      col        = fromMaybe [] (colorGraph n edges)
  in MkFourColor col (checkObsEq graphCfg)

colorPlanar :: [Int] -> [(Int, Color)]
colorPlanar steps = case fourColor steps of MkFourColor col _ -> col

-- Color K4 ([0]) and a 7-vertex stacked planar triangulation ([0, 1, 2, 0]):
fourColorDemo :: ([(Int, Color)], [(Int, Color)])
fourColorDemo = (colorPlanar [0], colorPlanar [0, 1, 2, 0])
```

## 3. `Dependent.Plugin.EqSat` — E-graph equality saturation &amp; zero-`UnivCo` proof splicing {#eqsat}

<div class="showcase-credits">
  <strong>Package:</strong>
  <a href="https://github.com/TharkunAB/dependent-plugins/tree/main/dependent-eqsat"><code>dependent-eqsat</code></a>
  (<code>-fplugin=Dependent.Plugin.EqSat</code>) &middot;
  <strong>Engine:</strong> <code>cfta:egraph</code> &middot;
  <strong>Hook:</strong> <code>TcPlugin</code> + <code>HoleFitPlugin</code>
</div>

`Dependent.Plugin.EqSat` saturates an e-graph over verified `EqSatLaw` lemmas,
in-scope `Given` equalities, and GHC `SourceTable` equations. With
`-fplugin-opt=Dependent.Plugin.EqSat:strict-fc`, every discharged `eqSat` or
`castEqSat` call synthesizes a genuine System FC Core proof with **zero
`UnivCo`**. Better yet, replacing `castEqSat` with a typed hole `_` offers a
clickable `ProofTree` hole fit that splices a standalone Haskell proof term
requiring no plugin at all.

Click **Check in GHCi (Wasm)** and evaluate `sampleReassocVec`, or click
**Edit**, change `reassocVec _ _ _ = castEqSat` to `reassocVec n m k v = _`,
and click the synthesized hole fit to splice the standalone proof.

```haskell
{-# LANGUAGE DataKinds, DependentTypes, GADTs, ListTuplePuns #-}
{-# OPTIONS_GHC -fplugin=Dependent.Plugin.EqSat -fplugin-opt=Dependent.Plugin.EqSat:strict-fc #-}
module EqSatShowcase where

import Data.Nat.Dependent (Nat (..), plus (..))
import Data.Type.Equality ((:~:) (Refl))
import Data.Vec.Dependent (Vec (..), toListVec)
import Dependent.EqSat (EqSatLaw (..), castEqSat, eqSat)

plusZeroR :: foreach (m :: Nat) -> plus m Zero :~: m
plusZeroR Zero     = Refl
plusZeroR (Succ m) = case plusZeroR m of Refl -> Refl

plusSuccR :: foreach (m n :: Nat) -> plus m (Succ n) :~: Succ (plus m n)
plusSuccR Zero     _ = Refl
plusSuccR (Succ m) n = case plusSuccR m n of Refl -> Refl

plusAssoc :: foreach (m n k :: Nat) -> plus (plus m n) k :~: plus m (plus n k)
plusAssoc Zero     _ _ = Refl
plusAssoc (Succ m) n k = case plusAssoc m n k of Refl -> Refl

plusComm :: foreach (m n :: Nat) -> plus m n :~: plus n m
plusComm Zero     n = case plusZeroR n of Refl -> Refl
plusComm (Succ m) n = case (plusComm m n, plusSuccR n m) of (Refl, Refl) -> Refl

lawPlusAssoc :: EqSatLaw (foreach (m n k :: Nat) -> plus (plus m n) k :~: plus m (plus n k))
lawPlusAssoc = EqSatLaw plusAssoc

lawPlusComm :: EqSatLaw (foreach (m n :: Nat) -> plus m n :~: plus n m)
lawPlusComm = EqSatLaw plusComm

reassocVec ::
  foreach (n m k :: Nat) ->
  Vec a (plus n (plus m k)) ->
  Vec a (plus (plus k n) m)
reassocVec _ _ _ = castEqSat

givenPlusLaw ::
  foreach (n m k :: Nat) ->
  (plus n m ~ k) =>
  plus (Succ m) n :~: Succ k
givenPlusLaw _ _ _ = eqSat

sampleReassocVec :: [Int]
sampleReassocVec =
  toListVec (reassocVec 1 1 1 (VCons 10 (VCons 20 (VCons 30 VNil))))
```

## 4. `Dependent.Plugin.Refined` — Native Liquid Types, Z3 SMT, Core Horn &amp; Totality {#refined}

<div class="showcase-credits">
  <strong>Package:</strong>
  <a href="https://github.com/TharkunAB/dependent-plugins/tree/main/dependent-refined"><code>dependent-refined</code></a>
  (<code>-fplugin=Dependent.Plugin.Refined</code>) &middot;
  <strong>Solver:</strong> <code>liquid-fixpoint</code> + Z3 5.3.0 (bundled, zero <code>liquidhaskell-boot</code>) &middot;
  <strong>Hooks:</strong> <a href="/ambiguities/#p1"><code>typeEvalPlugin</code> (P1)</a> &middot; <a href="/ambiguities/#p2"><code>totalityCheckPlugin</code> (P2)</a>
</div>

`Dependent.Plugin.Refined` brings Liquid-style refinement types directly onto
`-XDependentTypes` with zero `liquidhaskell-boot` dependency and zero
`{-@ reflect @-}` pragmas:

- **Native subset types (`a :| p`) &amp; path-sensitive `decide`:** refined values
  pair a retained `foreach (x :: a)` value with a zero-bit `p x :~: 'True` proof.
- **Pure `typeEvalPlugin` algebra:** simplifies `And`, `Or`, `Not`, `Imp`, and
  `Sub` identities with bare `Refl` without calling Z3.
- **Honest 64-bit `BitVec` Z3 SMT (`TcPlugin`):** models `Integer` in LIA and
  fixed-width `Int` in `(_ BitVec 64)`, catching real `maxBound` overflow bugs.
- **Core Horn loop-invariant inference (`refineChc`):** infers inductive
  invariants for unannotated local loops via `liquid-fixpoint`.
- **Z3 arithmetic &amp; ADT ranking termination (`totalityCheckPlugin`):**
  discharges `{-# TOTAL #-}` on non-structural `Integer` countdowns and ADT
  measure descents (`0.2.1.0`), recording `PluginTotalityProv` transparently.

Click **Check in GHCi (Wasm)** and evaluate `demoRefined`, or remove
`ltInt x 100` to see Z3 report the 64-bit overflow counterexample
`9223372036854775807`.

```haskell
{-# LANGUAGE DataKinds, DependentTypes, ListTuplePuns, TypeOperators #-}
{-# OPTIONS_GHC -fplugin=Dependent.Plugin.Refined #-}
module RefinedShowcase where

import Data.Type.Equality ((:~:) (Refl))
import Dependent.Refined
import GHC.Matchability (U)
import GHC.Num.Integer (integerLe, integerSub)

safeDiv :: Integer -> foreach (y :: Integer) -> (Valid (y ./= 0)) => Integer
safeDiv x y = x `div` y

safeDivOrZero :: Integer -> foreach (y :: Integer) -> Integer
safeDivOrZero x y = decide (y .> 0) (safeDiv x y) 0

andIdem :: forall (p :: Bool). And p p :~: p
andIdem = Refl

subRefl :: forall a (p :: a %U -> Bool). Sub a p p :~: 'True
subRefl = Refl

-- Remove `ltInt x 100` to watch Z3 catch 64-bit Int overflow (#x7fffffffffffffff):
intSafeBound ::
  foreach (x :: Int) ->
  (Valid (And (geInt x 0) (ltInt x 100))) =>
  Int :| (\r -> gtInt r 0)
intSafeBound x = refine (addInt x 1)

-- Change `acc + 1` to `acc - 1` to watch the Core Horn pass reject the loop:
countUp ::
  foreach (n :: Integer) ->
  (Valid (n .>= 0)) =>
  Integer ->
  Integer :| (.>= 0)
countUp n acc0 =
  refineChc (go (if acc0 >= 0 then acc0 else 0) n)
  where
    go acc k =
      if k <= 0
        then acc
        else go (acc + 1) (k - 1)

{-# TOTAL countdown #-}
countdown :: Integer -> Integer
countdown n
  | integerLe n 0 = 0
  | otherwise     = countdown (integerSub n 1)

demoRefined :: (Integer, Int, Integer)
demoRefined =
  ( safeDivOrZero 42 7
  , unrefine (intSafeBound 41)
  , unrefine (countUp 5 0) + countdown 5
  )
```

## 5. `Dependent.Plugin.Productivity` — Guarded lazy stream productivity {#productivity}

<div class="showcase-credits">
  <strong>Package:</strong>
  <a href="https://github.com/TharkunAB/dependent-plugins/tree/main/dependent-productivity"><code>dependent-productivity</code></a>
  (<code>-fplugin=Dependent.Plugin.Productivity</code>) &middot;
  <strong>Hook:</strong> Core pass (<code>installCoreToDos</code>)
</div>

Inductive totality checks finite data and terminating recursion, so an infinite
lazy stream cannot satisfy `{-# TOTAL #-}` or authorize proof erasure.
`Dependent.Plugin.Productivity` provides a separate, local observation check on
optimized Core for closed stream producers whose constructor exposes a lazy
`Bool` head and recursive tail:

- **`spine:<name>`:** after any finite number of tail steps, the next `Cell`
  constructor is available.
- **`whole:<name>`:** the next `Cell` is available *and* its head evaluates to
  `True` or `False` (rejecting `Cell undefined ...`).

The plugin preserves Core, publishes no cross-module totality verdict, and
grants no authority to erase proofs. For compositional, type-checked stream
productivity across combinators such as `zipWith` and `fibs` (and coinductive
proofs up-to), GHC also provides built-in `{-# COINDUCTIVE #-}`
and `-XSizedTypes` (since `bc432e45a7`) — see [Sized Types &amp; Coinduction](/sized-types/). Click
**Check in GHCi (Wasm)** to verify `whole:ones` and `whole:alternating` and run
`takeS 6 alternating`, then try changing `whole:ones` to `whole:badHead` or
`spine:aliasCycle` to see the checker reject unguarded or partial producers.

```haskell
{-# OPTIONS_GHC -fplugin=Dependent.Plugin.Productivity -fplugin-opt=Dependent.Plugin.Productivity:whole:ones -fplugin-opt=Dependent.Plugin.Productivity:whole:alternating #-}
module ProductivityShowcase where

data Stream a = Cell a (Stream a)

{-# NOINLINE ones #-}
ones :: Stream Bool
ones = Cell True ones

{-# NOINLINE alternating #-}
alternating :: Stream Bool
alternating = Cell True alternate

{-# NOINLINE alternate #-}
alternate :: Stream Bool
alternate = Cell False alternating

-- Try changing `-fplugin-opt` above to `whole:badHead` or `spine:aliasCycle`!
{-# NOINLINE badHead #-}
badHead :: Stream Bool
badHead = Cell undefined badHead

{-# NOINLINE aliasCycle #-}
aliasCycle :: Stream Bool
aliasCycle = aliasCycle

takeS :: Int -> Stream a -> [a]
takeS n _ | n <= 0  = []
takeS n (Cell x xs) = x : takeS (n - 1) xs

demoStreams :: ([Bool], [Bool])
demoStreams = (takeS 4 ones, takeS 6 alternating)
```
