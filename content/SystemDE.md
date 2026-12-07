---
title: "System DE & Logical Types [WIP]"
description: "Experimental -XLogicalTypes (System DE termination modes %L/%P and checked reflectEq) merged into TharkunAB/dependent-ghc (dependent-haskell @ bc432e45a7, hiVersion 88) alongside -XSizedTypes."
prev: /sized-types/
next: /ambiguities/
src: content/SystemDE.md
playground: true
---

<div class="plfh-disclaimer" role="alert">
  <div class="plfh-disclaimer-title">IMPORTANT DISCLAIMER — EXPERIMENTAL IMPLEMENTATION (MAY NOT BE CORRECT)</div>
  <p><strong>Our implementation of System DE (<code>-XLogicalTypes</code>) in GHC is an experimental research prototype and may NOT be correct.</strong></p>
  <p>Soundness bugs, incomplete modal typing rules, missed bypasses in strict positivity or Variant A universe stratification, and subtle interactions with Haskell's lazy evaluation, exceptions, <code>seq</code>, Core optimizations, and bytecode/GHCi execution are still possible. No mechanized proof currently connects GHC's Core/STG implementation to Liu &amp; Weirich's System DE calculus. <strong>Do not rely on <code>-XLogicalTypes</code> for formal verification or security-critical guarantees</strong>, and please <a href="https://github.com/TharkunAB/dependent-ghc/issues">report any counterexample or soundness bug</a> you find.</p>
</div>

<div class="roadmap-credit">
  <strong>[WIP] Experimental Opt-In Extension — Merged into <code>dependent-haskell</code> (<code>bc432e45a7</code>, <code>hiVersion 88</code>):</strong>
  This page documents
  <a href="https://github.com/TharkunAB/dependent-ghc/blob/dependent-haskell/docs/dependent-haskell/specs/logical-equality.rst"><code>-XLogicalTypes</code></a>
  (termination modes <code>%L</code> / <code>%P</code> and checked
  <code>reflectEq</code>), now merged into
  <a href="https://github.com/TharkunAB/dependent-ghc/tree/dependent-haskell"><code>TharkunAB/dependent-ghc</code> (<code>dependent-haskell</code>)</a>
  alongside experimental
  <a href="/sized-types/"><code>-XSizedTypes</code></a>
  and runnable live in the WebAssembly GHCi widgets below. Full System DE
  coverage, recursive logical-result certification, and module defaults
  (<code>-XLogical</code> / <code>-XLogicalData</code>) remain work in progress.
</div>

<div class="hero-actions">
  <a class="hero-btn hero-btn--primary" href="/playground/?preset=logical-types">Try <code>-XLogicalTypes</code> in Playground</a>
  <a class="hero-btn" href="https://electriclam.com/papers/systemde.pdf">Read System DE Paper (ICFP 2023 PDF)</a>
  <a class="hero-btn" href="https://github.com/TharkunAB/dependent-ghc/blob/dependent-haskell/docs/dependent-haskell/specs/logical-equality.rst">Read <code>-XLogicalTypes</code> Spec</a>
  <a class="hero-btn" href="/sized-types/">Sized Types &amp; Coinduction</a>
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
  <code>-XLogicalTypes</code> design.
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
via an opt-in extension, **`-XLogicalTypes`** (renamed from `-XLogicalEquality`
in `24bebac794` to align with `-XLinearTypes`, `-XDependentTypes`, and
`-XSizedTypes`). Rather than requiring all of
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

## 3. Source language (`-XLogicalTypes`) — live in WebAssembly GHCi

Under `{-# LANGUAGE LogicalTypes #-}` (which implies `Modifiers`, and is
independent of `DependentTypes` and `LinearTypes`), libraries can annotate
ordinary arrows, retained `foreach` binders, and erased `forall` binders with
`%L`. Click **Check in GHCi (Wasm)** to typecheck and run `demoLogical`:

```haskell
{-# LANGUAGE DependentTypes, LogicalTypes, ScopedTypeVariables, TypeApplications, TypeOperators #-}
module LogicalTypesDemo where

import Data.Nat.Dependent (Nat (..), plus (..))
import Data.Proxy (Proxy (..))
import Data.Type.Equality ((:~:) (Refl))
import GHC.TerminationMode (reflectEq)

truth :: Bool %L -> Bool
truth x = if x then True else False

forward :: Bool %L -> Bool
forward x = truth x

-- Logical arrows require a variable parameter before matching:
optionalFlag :: Maybe Bool %L -> Bool
optionalFlag flag = case flag of
  Nothing -> False
  Just b  -> b

selectedOptional :: Bool %L -> Bool
selectedOptional flag =
  optionalFlag (case if flag then Just flag else Just False of
    Just v  -> Just v
    Nothing -> Nothing)

plusZeroLogical :: foreach (n %L :: Nat) -> plus n Zero :~: n
plusZeroLogical Zero     = Refl
plusZeroLogical (Succ k) = case plusZeroLogical k of Refl -> Refl

reflectPlusZero :: forall (n :: Nat). (plus n Zero :~: n) -> Proxy (plus n Zero) -> Proxy n
reflectPlusZero proof px = case proof of
  Refl -> reflectEq (Refl :: plus n Zero :~: n) px

erasedOptional :: forall (flag %L :: Maybe Bool). Proxy flag
erasedOptional = Proxy

demoLogical :: (Bool, Bool, Bool, Proxy ('Just 'True))
demoLogical =
  ( forward True
  , selectedOptional True
  , selectedOptional False
  , erasedOptional @('Just 'True)
  )
```

A caller can pass `True`, `False`, or a variable bound by another logical
binder. If an ordinary function `badCall :: Bool -> Bool` attempts to pass a
programmatic variable `x` (or `undefined`) into `truth`, GHC rejects it with
`GHC-89317`. Click **Verify Failure (Wasm)**:

```{.haskell .fail data-expect="GHC-89317"}
{-# LANGUAGE LogicalTypes #-}
module LogicalProgRejectDemo where

truth :: Bool %L -> Bool
truth x = if x then True else False

-- Rejected [GHC-89317]: programmatic `x` carries no logical evidence.
badCall :: Bool -> Bool
badCall x = truth x
```

Similarly, a non-strictly-positive datatype such as Curry's paradox
`data Bad = MkBad (Bad -> Void)` is rejected in `%L` with `GHC-93017`:

```{.haskell .fail data-expect="GHC-93017"}
{-# LANGUAGE LogicalTypes, TypeOperators #-}
module LogicalNonPositiveRejectDemo where

import Data.Type.Equality ((:~:) (Refl))
import Data.Void (Void)
import GHC.TerminationMode (reflectEq)

data Bad = MkBad (Bad -> Void)

-- Rejected [GHC-93017]: non-strictly-positive datatypes cannot enter %L.
badRefl :: Bad -> Bad
badRefl x = reflectEq (Refl :: Bad :~: Bad) x
```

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
default: checking the argument constrains the caller, not the result. For
nonrecursive closed structural constructor functions (such as
`copy :: Bool %L -> Maybe Bool`), `CoreTidy` now certifies logical return
values (`fb9dc35a41`) and serializes the verdict in `.hi` interfaces for
separately compiled callers.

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

### Checked equality reflection (`reflectEq`) across module boundaries (native backend)

Combined with `-XDependentTypes` and the experimental opt-in flag
`-fchecked-native-nat-transport` (**currently supported on the native object
backend only**, not bytecode/GHCi), a provider can prove an inductive law at a
retained logical index and reflect it into a boxed equality at an **erased**
logical index using `reflectEq` from `GHC.TerminationMode`:

```haskell {.ignore}
{-# LANGUAGE DependentTypes, LogicalTypes, ScopedTypeVariables, TypeApplications, TypeOperators #-}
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

### Target showcase: zero-bounds-check, zero-copy mutable arrays

The proposal spec (`f4f4a89b85`) illustrates how `-XDependentTypes`,
`-XLinearTypes` (`%1`), and `-XLogicalTypes` (`%0 %L`) compose in the target
language (erased `%0 %L` value proofs and `%1`/`%L` combinations remain target
stages beyond the current `Many`-multiplicity prototype):

```haskell {.ignore}
{-# LANGUAGE DependentTypes, LinearTypes, LogicalTypes #-}

readUnchecked
  :: forall (k :: Nat) (n :: Nat) a.
     (MutArr n a %1) -> Idx k -> (Lt k n %0 %L) -> (Ur a, MutArr n a)

writeUnchecked
  :: forall (k :: Nat) (n :: Nat) a.
     (MutArr n a %1) -> Idx k -> a -> (Lt k n %0 %L) -> MutArr n a
```

- **`-XDependentTypes`** links the runtime index `Idx k` and array length
  `MutArr n Double` to the bounds proof `Lt k n`.
- **`-XLinearTypes` (`%1`)** enforces unique ownership of `MutArr n Double` so
  in-place writes need no copies.
- **`-XLogicalTypes` (`%0 %L`)** erases the bounds proof at compile time while
  statically rejecting `undefined` or partial `%P` terms in the proof slot.

## 4. Interaction with GHC's totality checker

`-XLogicalTypes` complements GHC's existing opt-in totality checker rather
than replacing it:

- **Consuming totality evidence:** When verifying branching induction proofs
  that rely on auxiliary lemmas, the native producer queries GHC's built-in
  totality checker and requires an **unconditional `CoreTotalityProv` verdict**.
  `{-# TERMINATING #-}` and `{-# TRUSTED #-}` pragmas, plugin verdicts
  (`PluginTotalityProv`), and `Unknown` verdicts cannot enter `%L` or authorize
  reflection (`9fc1caa3be`, `086d58d32f`).
- **Producing logical-return evidence across interfaces:** `CoreTidy` now
  certifies nonrecursive closed structural constructor functions such as
  `copy :: Bool %L -> Maybe Bool` (`copy b = Just b`) while rejecting partial
  bodies like `partial b = if b then Just undefined else Nothing`, recording
  the verdict in `.hi` interfaces for separate-compilation callers
  (`fb9dc35a41`). Generalizing certification to recursive functions remains
  open.
- **Always-on pre-erasure verification:** Whenever a module enables
  `-XLogicalTypes` or carries logical-mode Core evidence, GHC runs Core Lint
  unconditionally at `CoreDesugar`, `CoreDoPluginPass`, `CoreTidy`, `CorePrep`
  (immediately before `CoreToStg` erasure), and interactive expressions even
  when `-dcore-lint` is omitted (`d524935636`). Ordinary non-logical modules
  incur zero overhead.

## 5. Logical soundness obligations and adoption criteria

Establishing full logical consistency (uninhabitedness of `Void`) for the
logical fragment requires four conditions together (specified in
`specs/logical-equality.rst`, updated through `086d58d32f`):

1. **Termination modality and mode separation:** Ban general recursion, partial
   matches (`patError`), exceptions, `IO`, `unsafeCoerce`, `{-# TERMINATING #-}`,
   and `{-# TRUSTED #-}` assumptions from `%L`, admit only structural or
   well-founded recursion, and prove that programmatic (`%P`) terms cannot
   enter logical positions (including erased arguments and equality witnesses).
2. **Strict positivity and guarded recursive newtypes (enforced in `%L`):**
   `dependent-haskell` (`bc432e45a7`) unifies `%L` datatype checking with GHC's
   shared strict-positivity core (`9fc1caa3be`, `086d58d32f`, `f8dc1507ca`),
   failing closed across non-regular GADTs, contravariant class wrappers,
   unexpanded/abstract families, and fuel exhaustion while rejecting `TRUSTED`
   datatypes, coinductive (`{-# COINDUCTIVE #-}`) datatypes, and unguarded
   recursive `newtype` declarations in `%L`.
3. **Universe stratification — Variant A under `-XLogicalTypes` (enforced in
   `%L`):** GHC keeps `Type :: Type` unchanged outside `-XLogicalTypes`
   (ordinary Haskell and `-XDependentTypes` alone need no universe-level syntax
   or changes). Inside `%L`, GHC enforces **Variant A inferred predicative
   universe stratification** (`7d5ec55b04`, `9fc1caa3be`, `086d58d32f`,
   `f8dc1507ca`): small strictly positive predicative datatypes (`Bool`, `Nat`,
   `Maybe`, `Tree`, `Vec`) receive level `L0`, Rank-1, type-classifying
   signatures, and `Size`/`ExtSize` live at `L1`, and `Type :: Type`,
   impredicative datatype constructors, and cyclic `l < l` quantification are
   rejected (closing Hurkens' paradox). Declarations imported from ordinary
   modules (`base`, `dependent-base`) are level- and positivity-checked on
   demand when crossing into `%L`, and `-XSizedTypes` stays orthogonal. Scoped
   explicit `Type 0` / `Type 1` / `forall l` remains an optional future
   extension under `-XLogicalTypes`.
4. **Normalization to consistency:** Prove normalization (for example via
   Normalization by Evaluation or a logical-relations model) for the logical
   fragment in an external Dependent Haskell formalization so uninhabitedness
   of `Void` follows from progress and canonical forms — subject to Gödel's
   second incompleteness theorem (consistency up to level `n` requires a
   metatheory of at least level `n`).

Before `system-de` is considered for adoption into `dependent-haskell`, the
branch handoff identifies five open implementation milestones:

1. **General recursive logical results &amp; separate compilation:** extend the
   certified nonrecursive logical-return interface check (`fb9dc35a41`) to
   recursive functions (tracking body and `RULE` dependencies so editing a body
   invalidates clients) while preserving ordinary lazy demand at `-O0` and
   `-O2`.
2. **Generalized induction &amp; proof composition:** extend beyond closed
   index kinds to open payload kinds, genuinely dependent motives, and imported
   proof combinators such as `cong`.
3. **Complete modal typing &amp; equality rules:** finish general abstraction
   judgments, mode-preserving substitution, outer-vs.-inner congruence contexts,
   and irrelevant application equality rules (matching Figures 1–6 of the
   System DE paper).
4. **Broaden backend &amp; driver support:** move beyond the opt-in native
   object-backend producer to support check-only interface writes, bytecode /
   GHCi, `.hie`, profiling, and arbitrary mixed declaration groups.
5. **Lazy semantics, normalization, and default-mode ergonomics:** formalize
   motive soundness, call-by-need erasure (accounting for observable
   exceptions, `seq`, and sharing), and `%L` normalization in an external
   Dependent Haskell formalization (replacing the removed standalone Lean
   sketch, `7d5ec55b04`), and specify `-XLogical` / `-XLogicalData`.

## References &amp; primary sources

- **Yiyun Liu and Stephanie Weirich**, [*Dependently-Typed Programming with Logical Equality Reflection*](https://doi.org/10.1145/3607852) (*Proc. ACM Program. Lang.* 7, ICFP 2023, Article 210) — [Paper PDF](https://electriclam.com/papers/systemde.pdf) · [Coq mechanization](https://github.com/yiyunliu/LogicProgram/tree/ad37a65ffac3822040ea8a6094b86f16e62bf2c7/coq)
- [`-XLogicalTypes` proposal spec (`specs/logical-equality.rst`)](https://github.com/TharkunAB/dependent-ghc/blob/dependent-haskell/docs/dependent-haskell/specs/logical-equality.rst)
- [`-XSizedTypes` &amp; `COINDUCTIVE` proposal spec (`specs/sized-types.rst`)](https://github.com/TharkunAB/dependent-ghc/blob/dependent-haskell/docs/dependent-haskell/specs/sized-types.rst)
- [Termination modes in Core &amp; paper correspondence (`SYSTEM-DE-MODALITY.md`)](https://github.com/TharkunAB/dependent-ghc/blob/dependent-haskell/docs/dependent-haskell/SYSTEM-DE-MODALITY.md)
- [System DE compiler handoff &amp; merge assessment (`system-de` branch `HANDOFF.md`)](https://github.com/TharkunAB/dependent-ghc/blob/system-de/HANDOFF.md)
