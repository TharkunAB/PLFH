---
title: "Equality: Equality and equational reasoning"
prev: /relations/
next: /isomorphism/
src: content/part1/Equality.md
module: PLFH.Part1.Equality
plfaChapter: https://plfa.inf.ed.ac.uk/Equality/
---

Much of our reasoning has involved equality. Given two terms `M` and `N`,
both of type `A`, we write `M :~: N` (in Agda, `M ≡ N`) to assert that `M`
and `N` are interchangeable. So far we have imported propositional equality
`(:~:)` from `Data.Type.Equality`. In this chapter we look under the hood:
we define propositional equality from scratch, prove its fundamental
properties (`sym`, `trans`, `cong`, `cong-app`, `subst`), explain equational
reasoning chains and rewriting, and compare Martin-Löf's inductive definition
of equality (1975) with **Leibniz equality** (1686), which uses two core
Dependent Haskell features together: **matchability arrows (`%U`)**
and **type-level lambdas**.

## Imports

We import `Type` from `Data.Kind`, `Matchability` and `rewrite` from
`Data.Type.Equality.Dependent`, `U` from `GHC.Matchability`, `(:~:)` from
`Data.Type.Equality`, `Nat` and `plus` from `Data.Nat.Dependent`, `cong`,
`plusComm`, `plusIdentityR`, and `plusSuc` from [Induction](/induction/), and
`Even` / `LE` / `leTrans` from [Relations](/relations/).

```haskell
{-# LANGUAGE AllowAmbiguousTypes, DependentTypes #-}
module PLFH.Part1.Equality
  ( EqP (..)
  , toEqP
  , symP
  , transP
  , congP
  , cong2P
  , congAppP
  , substP
  , beginEq
  , stepEq
  , qedEq
  , plusZeroChain
  , plusCommRewrite
  , beginLE
  , stepLE
  , qedLE
  , Leibniz
  , leibnizRefl
  , leibnizSymAt
  , leibnizSym
  , leibnizTrans
  , eqToLeibniz
  , leibnizToEq
  , evenComm
  ) where

import Data.Kind (Type)
import Data.Nat.Dependent (Nat (..), plus (..))
import Data.Type.Equality ((:~:) (Refl))
import Data.Type.Equality.Dependent (Matchability, rewrite)
import GHC.Matchability (U)
import PLFH.Part1.Induction (cong, plusComm, plusIdentityR, plusSuc)
import PLFH.Part1.Relations (Even (..), LE (..), leTrans)
```

## Equality

We declare equality as an inductive relation with a single constructor `ReflP`
witnessing that any value `x` (of any kind `a`, thanks to `-XPolyKinds`) is
equal to itself:

```haskell
-- | Kind-polymorphic propositional equality (matching Data.Type.Equality.:~:).
data EqP (x :: a) (y :: a) where
  ReflP :: EqP x x
```

That single line is the entire definition. As Martin-Löf observed, once
equality is defined inductively with `ReflP` as its sole constructor, every
other law of equality (symmetry, transitivity, congruence, and substitution) is
not an axiom, but a **theorem** proved by pattern matching on `ReflP`.

## Equality is an equivalence relation

An **equivalence relation** is one which is reflexive, symmetric, and
transitive. Reflexivity is built in as the constructor `ReflP`; symmetry and
transitivity follow immediately by pattern matching on `ReflP` (which forces
GHC to unify `x` and `y` in the body of the clause):

```haskell
-- | Symmetry: if x = y then y = x.
symP :: EqP x y -> EqP y x
symP ReflP = ReflP

-- | Transitivity: if x = y and y = z then x = z.
transP :: EqP x y -> EqP y z -> EqP x z
transP ReflP q = q
```

Notice how `transP ReflP q = q` only needs to match the first equality: once
`ReflP` unifies `x` with `y`, `q :: EqP y z` already has type `EqP x z`.

## Congruence and substitution

Equality satisfies **congruence**: if two terms are equal, they remain equal
after applying the same function to both (`congP`), and if two functions are
equal, applying them to the same argument yields equal results (`congAppP`).
Equality also satisfies **substitution**: if `x` and `y` are equal, and a
property `p` holds of `x`, then `p` also holds of `y`.

In Dependent Haskell, type-level functions come in two flavors controlled by
**matchability** (`-XModifiers`):

- **Matchable arrows (`a -> b`)** classify generative, injective type
  constructors such as `Succ :: Nat -> Nat`, `Even :: Nat -> Type`, or
  `EqP x :: a -> Type`.
- **Unmatchable arrows (`a %U -> b`)** classify arbitrary type-level functions,
  including promoted ordinary Haskell functions (like `plus m`) and type-level
  lambdas (`\z -> ...`).

By quantifying over `{m :: Matchability}` with `RequiredTypeArguments` in
`congP`, a single Agda-style congruence combinator handles *both* constructors
(`congP Succ`) and promoted functions (`congP (plus m)`) with no `@` needed.
Because Dependent Haskell lets matchable constructors (`Even :: Nat -> Type`)
directly instantiate unmatchable predicate parameters (`a %U -> Type`), a single
`substP` combinator handles both matchable GADTs like `Even` and unmatchable
predicates such as type lambdas or promoted functions:

```haskell
-- | Agda-style matchability-polymorphic congruence: works for both constructors
-- (`congP Succ`) and promoted functions (`congP (plus m)`).
congP :: forall {a} {b} {m :: Matchability}.
         forall (f :: a %m -> b) -> forall (x :: a) (y :: a).
         EqP x y -> EqP (f x) (f y)
congP _ ReflP = ReflP

-- | Two-argument congruence (`cong₂`): equal arguments yield equal binary results.
cong2P :: forall {a} {b} {c} {m1 m2 :: Matchability}.
          forall (f :: a %m1 -> b %m2 -> c) -> forall (x :: a) (x' :: a) (y :: b) (y' :: b).
          EqP x x' -> EqP y y' -> EqP (f x y) (f x' y')
cong2P _ ReflP ReflP = ReflP

-- | Application congruence: equal functions yield equal results at any input x.
congAppP :: forall {a} {b} {m :: Matchability} (f :: a %m -> b) (g :: a %m -> b) (x :: a).
            EqP f g -> EqP (f x) (g x)
congAppP ReflP = ReflP

-- | Substitution for any predicate `p :: a %U -> Type` (matchable GADTs like `Even`
-- as well as unmatchable type lambdas or promoted functions).
substP :: forall {a} (p :: a %U -> Type) (x :: a) (y :: a).
          EqP x y -> p x -> p y
substP ReflP px = px
```

### Example: `even-comm` via substitution

In PLFA, `even-comm` proves that if `m + n` is even then `n + m` is even by
applying `subst even (+-comm m n)`. Here we write the exact same proof using
`substP @Even`:

```haskell
-- | Convert standard `Data.Type.Equality.:~:` into our local `EqP`.
toEqP :: x :~: y -> EqP x y
toEqP Refl = ReflP

-- | If m + n is even, then n + m is even (PLFA's direct `subst even (+-comm m n)`).
evenComm :: foreach (m n :: Nat)
         -> Even (plus m n) -> Even (plus n m)
evenComm m n ev = substP @Even (toEqP (plusComm m n)) ev
```

## Chains of equations

In PLFA, equational reasoning chains are written with mixfix operators:

```text
begin
  e₁
≡⟨ p₁ ⟩
  e₂
≡⟨ p₂ ⟩
  e₃
∎
```

Each intermediate expression `eᵢ` is checked by the typechecker against the
proof step justifying it. In Dependent Haskell with `-XRequiredTypeArguments`
(`forall x y z -> ...`), we can build the exact same self-documenting
combinators where every intermediate type appears directly in the proof term:

```haskell
-- | Start an equational reasoning chain from `x` to `y`.
beginEq :: forall x y -> x :~: y -> x :~: y
beginEq _ _ p = p

-- | End an equational reasoning chain at `x`.
qedEq :: forall x -> x :~: x
qedEq _ = Refl

-- | One reasoned step: from `x` to `y` by `p`, followed by `y` to `z`.
stepEq :: forall x y z -> x :~: y -> y :~: z -> x :~: z
stepEq _ _ _ Refl Refl = Refl
```

Here is our earlier right-identity proof `plus n Zero :~: n` written as an
explicit equational chain, using `cong Succ` for the inductive step:

```haskell
-- | Example equational chain proving `n + 0 = n`.
plusZeroChain :: foreach (n :: Nat) -> plus n Zero :~: n
plusZeroChain Zero     = beginEq (type (plus Zero Zero)) (type Zero) (qedEq (type Zero))
plusZeroChain (Succ n) =
  stepEq (type (plus (Succ n) Zero)) (type (Succ (plus n Zero))) (type (Succ n))
    Refl
    (stepEq (type (Succ (plus n Zero))) (type (Succ n)) (type (Succ n))
      (cong Succ (plusZeroChain n))
      (qedEq (type (Succ n))))
```

## Rewriting

Just as Agda provides `rewrite` as a compact shorthand for applying `subst`,
`Data.Type.Equality.Dependent` exports `rewrite :: (x :~: y) -> ((x ~ y) => r) -> r`. When you
write `rewrite eq body`, GHC temporarily brings the type equality `x ~ y`
into scope while checking `body`, just as we did in `plusMonoL` in
[Relations](/relations/) and `plusSwap` in [Induction](/induction/).

Whenever Agda needs **multiple rewrites** or a **`with` abstraction** to
generalize over an intermediate term before rewriting, Haskell lets you nest
`rewrite eq1 (rewrite eq2 body)` directly or bind the intermediate result in
a `case ... of` expression. The same equational-chain pattern also generalizes
to preorders such as `LE` (`≤-Reasoning`):

```haskell
-- | Multiple rewrites in one equation: `plus m (Succ n) = Succ (plus n m)` (`+-comm′`).
plusCommRewrite :: foreach (m n :: Nat) -> plus m n :~: plus n m
plusCommRewrite m Zero     = plusIdentityR m
plusCommRewrite m (Succ n) =
  rewrite (plusSuc m n) (rewrite (plusCommRewrite m n) Refl)

-- | Order-reasoning chains (`≤-Reasoning`) for `LE`.
beginLE :: forall (m n :: Nat) -> LE m n -> LE m n
beginLE _ _ p = p

qedLE :: foreach (n :: Nat) -> LE n n
qedLE Zero     = ZleN
qedLE (Succ n) = SleS (qedLE n)

stepLE :: forall (m n p :: Nat) -> LE m n -> LE n p -> LE m p
stepLE _ _ _ = leTrans
```

## Leibniz equality

The inductive definition of equality above is due to Per Martin-Löf (1975).
Almost three centuries earlier, Gottfried Wilhelm Leibniz (1686) formulated
equality via **the identity of indiscernibles**: two objects are equal if and
only if they satisfy all the same properties.

> *Eadem sunt, quorum unum potest substitui alteri salva veritate.*
> ("Things are the same if one can be substituted for the other with truth preserved.")
>, G. W. Leibniz

(As PLFA reminds us, Mr. Spock put the contrapositive even more concisely:
*"A difference that makes no difference is no difference."*)

In type theory, Leibniz equality states that `x` and `y` of kind `a` are
equal if, for every predicate `p :: a %U -> Type`, a proof of `p x` can be
transformed into a proof of `p y`.

Using an unmatchable predicate arrow (`%U ->`) makes a **single** `Leibniz`
definition handle everything cleanly:

- **Reflexivity** (`leibnizRefl`) is the identity function and **transitivity**
  (`leibnizTrans`) is function composition.
- **Symmetry** (`leibnizSym`, matching PLFA's `sym-≐`) is proved **purely
  inside Leibniz equality** without touching Martin-Löf equality at all: given
  a predicate `p :: a %U -> Type`, we instantiate `xy` with the inline
  type-level lambda `@(\z -> p z -> p x)` (capturing `p` and `x`) and feed it
  the identity `\px -> px :: p x -> p x`.
- **Equivalence with Martin-Löf equality** (`leibnizToEq`): because matchable
  constructors directly instantiate unmatchable arrows (`a %M -> Type` into
  `a %U -> Type`), we instantiate `p` directly with `@(EqP x)` (no
  eta-expansion) and pass `ReflP :: EqP x x`, producing `EqP x y`.

```haskell
-- | Leibniz equality over predicates `p :: a %U -> Type`
-- (accepts both matchable constructors like `EqP x` and type-level lambdas).
type Leibniz (x :: a) (y :: a) = forall (p :: a %U -> Type). p x -> p y

-- | Reflexivity of Leibniz equality is the identity function.
leibnizRefl :: Leibniz x x
leibnizRefl px = px

-- | Pure impredicative symmetry of Leibniz at a given predicate `p` (`sym-≐`):
-- instantiates `xy` with `@(\z -> p z -> p x)` and passes `\px -> px` (no `EqP` detour!).
leibnizSymAt :: forall {a} (x :: a) (y :: a) (p :: a %U -> Type).
                Leibniz x y -> p y -> p x
leibnizSymAt xy = xy @(\z -> p z -> p x) (\px -> px)

-- | Symmetry of Leibniz equality (`sym-≐`).
leibnizSym :: forall {a} (x :: a) (y :: a). Leibniz x y -> Leibniz y x
leibnizSym xy = leibnizSymAt @x @y xy

-- | Transitivity of Leibniz equality is function composition.
leibnizTrans :: forall {a} (x :: a) (y :: a) (z :: a).
                Leibniz x y -> Leibniz y z -> Leibniz x z
leibnizTrans xy yz px = yz (xy px)

-- | Martin-Löf equality implies Leibniz equality (indiscernibility of identicals).
eqToLeibniz :: EqP x y -> Leibniz x y
eqToLeibniz ReflP px = px

-- | Leibniz equality implies Martin-Löf equality (identity of indiscernibles):
-- instantiates `p :: a %U -> Type` directly with the matchable constructor `@(EqP x)`!
leibnizToEq :: forall {a} (x :: a) (y :: a). Leibniz x y -> EqP x y
leibnizToEq f = f @(EqP x) ReflP
```

## Universe polymorphism

In Agda, types live in a hierarchy of universes (`Set`, `Set₁`, `Set₂`, …)
to avoid Russell's paradox, so PLFA concludes this chapter by introducing
universe-polymorphic equality `_≡′_` parameterized by a universe level `ℓ`.

In GHC Haskell with `-XPolyKinds`, the kind parameter `a` in
`data EqP (x :: a) (y :: a)` is already kind-polymorphic by default, so a
single definition of `EqP` works uniformly at `Nat`, `Bin`, `Type`, or any
promoted user-defined datatype without explicit universe levels. (Note the
foundational trade-off: GHC uses `Type :: Type` rather than a stratified
universe hierarchy: so unlike Agda, GHC's type system is not logically
consistent on its own and relies on our proof discipline of structural
termination and zero `undefined`/`unsafeCoerce`)

### Exercise `≤-Reasoning-trans` (practice)

Use `beginLE`, `stepLE`, and `qedLE` to build a three-step chain proving
`LE 0 3` via intermediate steps `1` and `2`.

```{.haskell .exercise data-verify="__plfh_check :: LE 0 3 -> Bool ;; __plfh_check ZleN = True ;; __plfh_use = __plfh_check zeroLeThree" data-verify-eval="__plfh_use" data-verify-hint="Define zeroLeThree :: LE 0 3 using beginLE, stepLE, and qedLE (no holes or undefined)."}
zeroLeThree :: LE 0 3
zeroLeThree = _
```

```{.haskell .solution}
zeroLeThree :: LE 0 3
zeroLeThree =
  beginLE 0 3
    (stepLE 0 1 3 ZleN
      (stepLE 1 2 3 (SleS ZleN)
        (stepLE 2 3 3 (SleS (SleS ZleN)) (qedLE 3))))
```

### Exercise `Leibniz` reflexivity, symmetry, and transitivity (practice)

Show that `leibnizTrans` is associative and has `leibnizRefl` as both left
and right identity, and verify that `eqToLeibniz . leibnizToEq` and
`leibnizToEq . eqToLeibniz` round-trip on `ReflP`.

```{.haskell .exercise data-verify="__plfh_check :: EqP @Nat Zero Zero -> Bool ;; __plfh_check ReflP = True ;; __plfh_use = __plfh_check leibnizRoundTrip" data-verify-eval="__plfh_use" data-verify-hint="Define leibnizRoundTrip :: EqP @Nat Zero Zero using leibnizToEq (eqToLeibniz ReflP)."}
leibnizRoundTrip :: EqP @Nat Zero Zero
leibnizRoundTrip = _
```

```{.haskell .solution}
leibnizRoundTrip :: EqP @Nat Zero Zero
leibnizRoundTrip = leibnizToEq (eqToLeibniz (ReflP @Zero))
```

## Changes from PLFA

- GHC's `-XPolyKinds` makes `EqP` kind-polymorphic without separate universe-polymorphic `_≡′_` declarations.
- Uses matchability-polymorphic `congP`, `substP`, and `Leibniz` so both matchable GADTs (`Even`) and unmatchable type lambdas work with one combinator.
