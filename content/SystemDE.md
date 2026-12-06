---
title: "System DE & Logical Equality [WIP]"
description: "Work-in-progress design overview of the experimental system-de branch in TharkunAB/dependent-ghc (-XLogicalEquality, termination modes %L/%P, and checked reflectEq), currently under consideration for adoption."
prev: /core/
next: /ambiguities/
src: content/SystemDE.md
---

<div class="roadmap-credit">
  <strong>[WIP] Experimental Branch — Under Consideration for Adoption:</strong>
  This page documents the
  <a href="https://github.com/TharkunAB/dependent-ghc/tree/system-de"><code>TharkunAB/dependent-ghc</code> (<code>system-de</code> branch)</a>
  and its draft
  <a href="https://github.com/TharkunAB/dependent-ghc/blob/system-de/docs/dependent-haskell/specs/logical-equality.rst"><code>-XLogicalEquality</code> proposal text</a>
  (termination modes <code>%L</code> / <code>%P</code> and checked
  <code>reflectEq</code>). It is <strong>not yet merged</strong> into
  <code>dependent-haskell</code> and is <strong>not enabled</strong> in the
  live browser WebAssembly Playground. The design, surface syntax, and merge
  criteria remain under active evaluation.
</div>

<div class="hero-actions">
  <a class="hero-btn hero-btn--primary" href="https://electriclam.com/papers/systemde.pdf">Read System DE Paper (ICFP 2023 PDF)</a>
  <a class="hero-btn" href="https://github.com/TharkunAB/dependent-ghc/tree/system-de">Browse <code>system-de</code> Branch</a>
  <a class="hero-btn" href="https://github.com/TharkunAB/dependent-ghc/blob/system-de/docs/dependent-haskell/specs/logical-equality.rst">Read <code>-XLogicalEquality</code> Proposal Draft</a>
  <a class="hero-btn" href="https://doi.org/10.1145/3607852">ACM DOI</a>
  <a class="hero-btn" href="https://github.com/yiyunliu/LogicProgram/tree/ad37a65ffac3822040ea8a6094b86f16e62bf2c7/coq">Coq Mechanization</a>
</div>

<div class="showcase-credits">
  <strong>Foundational Paper:</strong>
  Yiyun Liu and Stephanie Weirich,
  <a href="https://doi.org/10.1145/3607852"><em>Dependently-Typed Programming with Logical Equality Reflection</em></a>
  (<em>Proc. ACM Program. Lang.</em> 7, ICFP 2023, Article 210) &middot;
  <a href="https://electriclam.com/papers/systemde.pdf"><strong>Paper PDF</strong></a> &middot;
  <a href="https://github.com/yiyunliu/LogicProgram/tree/ad37a65ffac3822040ea8a6094b86f16e62bf2c7/coq"><strong>Coq Mechanization</strong></a>
  <br>
  <strong>Origin:</strong> Stephanie Weirich pointed us toward adding a
  <strong>termination modality in GHC</strong> as a principled foundation for
  erasing equality proofs in a lazy, general-recursion language — directly
  motivating this <code>system-de</code> branch and the
  <code>-XLogicalEquality</code> design.
</div>

## 1. Motivation: equality reflection in lazy Haskell

In ordinary Haskell, casting across a propositional equality witness evaluates
that witness at runtime:

```haskell {.ignore}
use :: (a :~: b) -> a -> b
use Refl x = x
```

That evaluation is observable in a lazy language: `use undefined True :: Bool`
diverges rather than returning `True`, even when the endpoints coincide. The
problem sharpens under `-XDependentTypes` when an index is **erased**: given
`mirror :: Tree a -> Tree a` and `size :: Tree a -> Nat`, a client holding a
value indexed by `size (mirror t)` for an erased `t` needs a value indexed by
`size t`, without forcing or keeping a runtime copy of `t` just to run an
inductive proof.

Following **Stephanie Weirich's suggestion to explore a termination modality
in GHC**, the
[`system-de`](https://github.com/TharkunAB/dependent-ghc/tree/system-de)
branch implements a restricted fragment of **Yiyun Liu and Stephanie Weirich's
System DE** (*Dependently-Typed Programming with Logical Equality Reflection*,
[ICFP 2023](https://doi.org/10.1145/3607852) ·
[PDF](https://electriclam.com/papers/systemde.pdf) ·
[Coq mechanization](https://github.com/yiyunliu/LogicProgram/tree/ad37a65ffac3822040ea8a6094b86f16e62bf2c7/coq))
via an opt-in extension, **`-XLogicalEquality`**. Rather than requiring all of
Haskell to be total, a termination modality marks where a caller must supply a
*logical* (finite, checked) derivation so GHC can justify checked equality
reflection (`reflectEq`) and proof erasure statically.

## 2. Orthogonal relevance and termination modes

System DE separates two axes that ordinary dependent type theories often
conflate:

| Axis | Values in `system-de` | Role |
| :--- | :--- | :--- |
| **Relevance** | `forall` (erased / irrelevant) vs. `foreach` / `->` (retained / relevant) | Controls whether an argument exists at runtime |
| **Termination mode** | `%L` (**logical**) vs. `%P` (**programmatic**, default) | Controls whether the caller must supply a logical typing derivation establishing finiteness |

Multiplicity (`%1` / `Many`), termination mode (`%L` / `%P`), and matchability
(`%M` / `%U`) are orthogonal modifiers. Omitting a mode or writing `%P` selects
the default programmatic mode, so ordinary Haskell code stays unchanged. A
logical term can always be used programmatically; a programmatic term cannot
satisfy a `%L` binder.

## 3. Source language (`-XLogicalEquality`)

Under `{-# LANGUAGE LogicalEquality #-}` (which implies `Modifiers`, and is
independent of `DependentTypes` and `LinearTypes`), libraries can annotate
ordinary arrows, retained `foreach` binders, and erased `forall` binders with
`%L`:

```haskell {.ignore}
{-# LANGUAGE LogicalEquality #-}

truth :: Bool %L -> Bool
truth x = if x then True else False

forward :: Bool %L -> Bool
forward x = truth x
```

A caller can pass `True`, `False`, or a variable bound by another logical
binder. If an ordinary function `f :: Bool -> Bool` attempts to call `truth x`,
the type checker rejects it because programmatic `x` carries no logical
evidence.

### Checked finite expressions

Inside a logical argument position (for closed, lifted structural types such as
`Bool`, `Nat`, `Maybe Bool`, or `[Bool]`), the current `system-de` fragment
accepts:

- **Logical variables** bound by an enclosing `%L` arrow, `foreach`, or `forall`.
- **Saturated constructors** whose fields recursively satisfy the logical check
  (including lazy fields, statically checked without changing runtime demand).
- **Nonrecursive `let` bindings** sharing checked values.
- **Exhaustive `case` expressions** and standard `if` expressions on logical
  scrutinees, where each constructor pattern supplies logical premises for its
  bound fields.
- **Fully applied variable lambdas** whose operands and body check in the
  logical fragment, as well as **higher-rank logical callbacks**.

A function taking a `%L` argument still has an ordinary programmatic body by
default: checking the argument constrains the caller, not the result, until
separate logical-result checking is added.

### Future module-local defaults (`-XLogical` and `-XLogicalData`)

Once the core logical-mode syntax stabilizes, the proposal sketches a pair of
module-local default extensions mirroring `-XStrict` and `-XStrictData`:

- **`-XLogicalData`** defaults every `data` and `newtype` declaration in the
  module to the logical fragment (strict positivity, guarded recursion, logical
  constructor arrows, and universe checking once stratified), with an explicit
  programmatic opt-out (`data %P` or a pragma) for negative or coinductive
  types.
- **`-XLogical`** implies `-XLogicalData` and defaults every `->`, `foreach`,
  and `forall` binder written in the module to `%L`, with explicit `%P` as the
  escape hatch (mirroring `~` under `-XStrict`).

These defaults stay strictly module-local so imported programmatic modules keep
`%P` signatures, require explicit rules for inferred bindings, `deriving`, and
Template Haskell, and keep termination mode orthogonal to evaluation order
(`-XLogical` remains distinct from `-XStrict`).

### Checked equality reflection (`reflectEq`) across module boundaries

Combined with `-XDependentTypes` and the experimental opt-in flag
`-fchecked-native-nat-transport`, a provider can prove an inductive law at a
retained logical index and reflect it into a boxed equality at an **erased**
logical index using `reflectEq` from `GHC.TerminationMode`:

```haskell {.ignore}
{-# LANGUAGE DependentTypes, LogicalEquality, ScopedTypeVariables, TypeApplications, TypeOperators #-}
{-# OPTIONS_GHC -fchecked-native-nat-transport #-}
module NativePlusSuccessor (plusSucc) where

import qualified Data.Nat.Dependent as N (Nat(..), plus(..))
import Data.Type.Equality ((:~:)(Refl))
import GHC.TerminationMode (L, reflectEq)

plusSuccLogical :: forall (m %L :: N.Nat). foreach (n %L :: N.Nat) ->
                   N.plus n (N.Succ m) :~: N.Succ (N.plus n m)
plusSuccLogical N.Zero     = Refl
plusSuccLogical (N.Succ k) = case plusSuccLogical @m k of Refl -> Refl

plusSucc :: forall (n %L :: N.Nat) (m %L :: N.Nat).
            N.plus n (N.Succ m) :~: N.Succ (N.plus n m)
plusSucc = reflectEq (plusSuccLogical @m n) Refl
```

An importing client can then call `rewrite (plusSucc @n @m) xs` with the
provider's source hidden:

```haskell {.ignore}
forward :: forall (n %L :: N.Nat) (m %L :: N.Nat) a.
           Vec a (N.plus n (N.Succ m)) -> Vec a (N.Succ (N.plus n m))
forward xs = rewrite (plusSucc @n @m) xs
```

On the `system-de` branch, this checked native path already passes end-to-end
tests for `Nat` right identity, successor-on-right, associativity, list append
right identity, and branching datatype induction (`size (mirror t) :~: size t`
on `Tree Bool` with source-hidden clients and independent Core Lint checks).

## 4. Interaction with GHC's totality checker

`-XLogicalEquality` complements GHC's existing opt-in totality checker rather
than replacing it:

- **Consuming totality evidence:** When verifying branching induction proofs
  that rely on auxiliary lemmas, the native producer queries GHC's built-in
  totality checker and requires an **unconditional `CoreTotalityProv` verdict**.
  `{-# TERMINATING #-}` pragmas, plugin verdicts (`PluginTotalityProv`), and
  `Unknown` verdicts cannot authorize reflection.
- **Producing totality evidence (planned):** A checked logical result checker
  can certify functions like `copy :: Bool %L -> Maybe Bool` (`copy b = Just b`)
  while rejecting `partial b = if b then Just undefined else Nothing`, feeding
  checked evidence back to separate-compilation callers.

## 5. Logical soundness obligations and adoption criteria

Establishing full logical consistency (uninhabitedness of `Void`) for the
logical fragment requires four conditions together (specified in
`specs/logical-equality.rst` at `6129655bc7`):

1. **Termination modality and mode separation:** Ban general recursion, partial
   matches (`patError`), exceptions, `IO`, and `unsafeCoerce` from `%L`, admit
   only structural or well-founded recursion, and prove that programmatic (`%P`)
   terms cannot enter logical positions (including erased arguments and equality
   witnesses).
2. **Strict positivity and guarded recursive newtypes:** Require every logical
   datatype to be strictly positive (ruling out `data Bad = Bad (Bad -> Void)`)
   and reject unguarded recursive `newtype` declarations in `%L`.
3. **Universe stratification:** GHC currently inherits `Type :: Type`, which
   admits Hurkens' paradox even without general recursion and with strict
   positivity. Logical consistency therefore requires stratified logical
   universes (`Type 0 : Type 1 : ...`) rather than termination and positivity
   alone.
4. **Normalization to consistency:** Prove normalization (for example via
   Normalization by Evaluation or a logical-relations model) for the logical
   fragment so uninhabitedness of `Void` follows from progress and canonical
   forms — subject to Gödel's second incompleteness theorem (consistency up to
   level `n` requires a metatheory of at least level `n`).

Before `system-de` is considered for adoption into `dependent-haskell`, the
branch handoff identifies five open implementation milestones:

1. **Checked logical results &amp; separate compilation:** verify logical
   outputs of named functions (tracking body and `RULE` dependencies so editing
   a body invalidates clients) while preserving ordinary lazy demand at `-O0`
   and `-O2`.
2. **Generalized induction &amp; proof composition:** extend beyond closed
   index kinds to open payload kinds, genuinely dependent motives, and imported
   proof combinators such as `cong`.
3. **Complete modal typing &amp; equality rules:** finish logical universes,
   general abstraction judgments, mode-preserving substitution, outer-vs.-inner
   congruence contexts, and irrelevant application equality rules (matching
   Figures 1–6 of the System DE paper).
4. **Broaden backend &amp; driver support:** move beyond the opt-in native
   object-backend producer to support check-only interface writes, bytecode /
   GHCi, `.hie`, profiling, and arbitrary mixed declaration groups.
5. **Lazy semantics, logical consistency, and default-mode ergonomics:** bridge
   GHC's Core coercion checks to the standalone Lean 4 motive proof
   (`FixedParameters.lean`), account for Haskell's observable exceptions, `seq`,
   and sharing before expanding automatic erasure, enforce strict positivity and
   universe stratification for logical sorts, and specify `-XLogical` /
   `-XLogicalData`.

## References &amp; primary sources

- **Yiyun Liu and Stephanie Weirich**, [*Dependently-Typed Programming with Logical Equality Reflection*](https://doi.org/10.1145/3607852) (*Proc. ACM Program. Lang.* 7, ICFP 2023, Article 210) — [Paper PDF](https://electriclam.com/papers/systemde.pdf) · [Coq mechanization](https://github.com/yiyunliu/LogicProgram/tree/ad37a65ffac3822040ea8a6094b86f16e62bf2c7/coq)
- [LogicalEquality proposal draft (`specs/logical-equality.rst`)](https://github.com/TharkunAB/dependent-ghc/blob/system-de/docs/dependent-haskell/specs/logical-equality.rst)
- [Termination modes in Core &amp; paper correspondence (`SYSTEM-DE-MODALITY.md`)](https://github.com/TharkunAB/dependent-ghc/blob/system-de/docs/dependent-haskell/SYSTEM-DE-MODALITY.md)
- [System DE compiler handoff &amp; merge assessment (`HANDOFF.md`)](https://github.com/TharkunAB/dependent-ghc/blob/system-de/HANDOFF.md)
- [Runnable Lean 4 motive proof (`FixedParameters.lean`)](https://github.com/TharkunAB/dependent-ghc/blob/system-de/docs/dependent-haskell/examples/native-nat-transport/FixedParameters.lean)
