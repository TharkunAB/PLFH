---
title: "ContextualEquivalence: Denotational equality implies contextual equivalence"
prev: /adequacy/
next: /dependent-libraries/
src: content/part3/ContextualEquivalence.md
module: PLFH.Part3.ContextualEquivalence
plfaChapter: https://plfa.inf.ed.ac.uk/ContextualEquivalence/
---

When should a compiler optimization, such as replacing an expression `M` with an
optimized expression `N`, be considered **behaviorally valid**?

James H. Morris (1968) and Gordon Plotkin gave the gold-standard operational
definition: **contextual equivalence** (`M ≃ᶜᵗˣ N`). Two terms `M` and `N` are
contextually equivalent if, for **every** closing program context `C[_]` into
which we can plug them, `C[M]` terminates if and only if `C[N]` terminates.

## Why proving contextual equivalence directly is hard, and why Part 3 makes it easy

Proving `M ≃ᶜᵗˣ N` directly from operational semantics is notoriously difficult
because of the universal quantification over **all possible contexts `C`**.
Yet once we have our three pillars from Part 3, **Compositionality**,
**Soundness**, and **Adequacy**, the proof that **denotational equality implies
contextual equivalence** (`ℰ M ≃ ℰ N` implies `M ≃ᶜᵗˣ N`) takes only **one
line**.

Suppose `ℰ M ≃ ℰ N` and `C[M]` terminates at some lambda `λ b` (`C[M] —↠ λ b`):
1. By **Compositionality** ([Compositional](/compositional/)), `ℰ (C[M]) ≃ ℰ (C[N])`.
2. By **Soundness** ([Soundness](/soundness/)), `C[M] —↠ λ b` implies
   `ℰ (C[M]) ≃ ℰ (λ b)`.
3. By symmetry and transitivity of `≃`, `ℰ (C[N]) ≃ ℰ (λ b)`.
4. By **Adequacy** ([Adequacy](/adequacy/)), since `λ b` has a non-trivial
   function denotation (`⊥ ↦ ⊥`), `C[N]` must also terminate.

And by symmetry, if `C[N]` terminates then `C[M]` terminates too.

## Imports

```haskell
{-# LANGUAGE DependentTypes, ListTuplePuns #-}
module PLFH.Part3.ContextualEquivalence
  ( Terminates (..)
  , terminatesLam
  , terminatesStep
  , CtxEquiv
  , plugTermW
  , denotEqualCtxBigStepW
  , denotEqualCtxBigStep
  , denotEqualCtxEquivW
  , denotEqualCtxEquiv
  , betaCtxBigStepW
  , betaCtxBigStep
  , betaCtxEquiv
  ) where

import Data.Kind (Type)
import Data.Nat.Dependent (Nat (..))
import PLFH.Part2.BigStep (CbnTerminates (..), Env (..))
import PLFH.Part2.Untyped (BetaStep (..), BetaSteps (..), TermW (..), UTerm (..), mkTermW)
import PLFH.Part3.Adequacy (HaltsBig (..), adequacy, cbnToReduceW)
import qualified PLFH.Part3.Compositional as C
import PLFH.Part3.Compositional (UCtx (..), compositionality)
import PLFH.Part3.Denotational (Den (..), DenEq, denEqSym, denEqTrans)
import PLFH.Part3.Soundness (denotEquivStepsW)
```

## Termination and the contextual equivalence theorem

Combining `Compositional.compositionality` (over arbitrary one-hole contexts
`UCtx k Zero` and `C.plug`), `Soundness.denotEquivSteps`, `Adequacy.adequacy`,
and `BigStep.cbnToReduce`, both `denotEqualCtxEquiv` and `betaCtxEquiv`
establish open-term contextual equivalence `CtxEquiv m n` (`M ≅ N`):

```haskell
-- | A term terminates if full β-reduction reaches a lambda abstraction.
type Terminates :: forall (n :: Nat). UTerm n -> Type
data Terminates m where
  MkTerminates :: BetaSteps m (ULam b) -> Terminates m

-- | Every lambda abstraction terminates immediately in zero steps.
terminatesLam :: forall (n :: Nat) (b :: UTerm (Succ n)). Terminates (ULam b)
terminatesLam = MkTerminates BRefl

-- | Termination is closed under backward β-reduction.
terminatesStep :: forall (n :: Nat) (m :: UTerm n) (m' :: UTerm n).
                  BetaStep m m' -> Terminates m' -> Terminates m
terminatesStep s (MkTerminates steps) = MkTerminates (BCons s steps)

-- | Open-term contextual equivalence (`M ≅ N`): for every closing one-hole
-- context `c :: UCtx k Zero`, `plug c m` terminates iff `plug c n` terminates!
type CtxEquiv (m :: UTerm k) (n :: UTerm k) =
  foreach (c :: UCtx k Zero) ->
    ( Terminates (C.plug c m) -> Terminates (C.plug c n)
    , Terminates (C.plug c n) -> Terminates (C.plug c m)
    )

-- | Plugging a witnessed term into a retained context yields a witnessed term.
plugTermW :: forall (m n :: Nat) (t :: UTerm m).
             foreach (c :: UCtx m n) -> TermW t -> TermW (C.plug c t)
plugTermW CHole       wt = wt
plugTermW (CLam c)    wt = WLam (plugTermW c wt)
plugTermW (CAppL c r) wt = WApp (plugTermW c wt) (mkTermW r)
plugTermW (CAppR l c) wt = WApp (mkTermW l) (plugTermW c wt)

-- | Closed-term helper composing Soundness and Big-Step Adequacy directly.
denotEqualClosedBigStep
  :: forall (cm :: UTerm Zero) (cn :: UTerm Zero).
     TermW cm
  -> DenEq (Den cm) (Den cn)
  -> Terminates cm
  -> HaltsBig ENil cn
denotEqualClosedBigStep wcm eqC (MkTerminates cmToLam) =
  adequacy (denEqTrans (denEqSym eqC) (denotEquivStepsW wcm cmToLam))

-- | Big-step contextual termination across all closing contexts `UCtx k Zero`:
-- composes Compositionality + Soundness + Big-Step Adequacy in one line.
denotEqualCtxBigStepW
  :: forall (k :: Nat) (m :: UTerm k) (n :: UTerm k).
     TermW m
  -> foreach (c :: UCtx k Zero)
  -> DenEq (Den m) (Den n)
  -> Terminates (C.plug c m)
  -> HaltsBig ENil (C.plug c n)
denotEqualCtxBigStepW wm c eqM =
  denotEqualClosedBigStep (plugTermW c wm) (compositionality c eqM)

denotEqualCtxBigStep
  :: forall (k :: Nat) (n :: UTerm k).
     foreach (m :: UTerm k)
  -> foreach (c :: UCtx k Zero)
  -> DenEq (Den m) (Den n)
  -> Terminates (C.plug c m)
  -> HaltsBig ENil (C.plug c n)
denotEqualCtxBigStep m c eqM tm = denotEqualCtxBigStepW (mkTermW m) c eqM tm

-- | Open-Term Contextual Equivalence (`denot-equal-contex-equal`):
-- `ℰ M ≃ ℰ N` implies `M ≅ N` across every closing context `c :: UCtx k Zero`.
denotEqualCtxEquivW
  :: forall (k :: Nat) (m :: UTerm k) (n :: UTerm k).
     TermW m -> TermW n
  -> DenEq (Den m) (Den n)
  -> CtxEquiv m n
denotEqualCtxEquivW wm wn eqM c =
  let stepFwd :: Terminates (C.plug c m) -> Terminates (C.plug c n)
      stepFwd tm = case cbnToReduceW (plugTermW c wn)
                          (denotEqualCtxBigStepW wm c eqM tm) of
        MkCbnTerminates steps -> MkTerminates steps
      stepBwd :: Terminates (C.plug c n) -> Terminates (C.plug c m)
      stepBwd tn = case cbnToReduceW (plugTermW c wm)
                          (denotEqualCtxBigStepW @k @n @m wn c (denEqSym eqM) tn) of
        MkCbnTerminates steps -> MkTerminates steps
  in (stepFwd, stepBwd)

denotEqualCtxEquiv
  :: forall (k :: Nat).
     foreach (m n :: UTerm k)
  -> DenEq (Den m) (Den n)
  -> CtxEquiv m n
denotEqualCtxEquiv m n eqM = denotEqualCtxEquivW @k @m @n (mkTermW m) (mkTermW n) eqM

-- | Corollary (`beta-ctx-bigstep`): if `m —↠ n` (even for open terms),
-- then for any closing context `c`, `plug c m` terminating implies `plug c n` halts
-- under call-by-name big-step evaluation!
betaCtxBigStepW
  :: forall (k :: Nat) (m :: UTerm k) (n :: UTerm k).
     TermW m
  -> foreach (c :: UCtx k Zero)
  -> BetaSteps m n
  -> Terminates (C.plug c m)
  -> HaltsBig ENil (C.plug c n)
betaCtxBigStepW wm c steps = denotEqualCtxBigStepW wm c (denotEquivStepsW wm steps)

betaCtxBigStep
  :: forall (k :: Nat) (n :: UTerm k).
     foreach (m :: UTerm k)
  -> foreach (c :: UCtx k Zero)
  -> BetaSteps m n
  -> Terminates (C.plug c m)
  -> HaltsBig ENil (C.plug c n)
betaCtxBigStep m c steps tm = betaCtxBigStepW (mkTermW m) c steps tm

-- | Corollary (`beta-ctx-equiv`): multi-step β-equivalent open
-- terms are contextually equivalent across all closing contexts `UCtx k Zero`.
betaCtxEquivW
  :: forall (k :: Nat) (m :: UTerm k) (n :: UTerm k).
     TermW m -> TermW n -> BetaSteps m n -> CtxEquiv m n
betaCtxEquivW wm wn steps = denotEqualCtxEquivW wm wn (denotEquivStepsW wm steps)

betaCtxEquiv
  :: forall (k :: Nat).
     foreach (m n :: UTerm k)
  -> BetaSteps m n
  -> CtxEquiv m n
betaCtxEquiv m n steps = betaCtxEquivW (mkTermW m) (mkTermW n) steps
```

## Exercises

### Exercise `ctx-equiv-refl-sym-trans` (practice)

Prove that `CtxEquiv` is an equivalence relation on `UTerm k`:
write `ctxEquivRefl`, `ctxEquivSym`, and `ctxEquivTrans`.

```{.haskell .exercise data-verify-imports="import PLFH.Part2.Untyped (IdTerm)" data-verify="__plfh_use = case fst (ctxEquivRefl @IdTerm C.CHole) terminatesLam of MkTerminates _ -> case snd (ctxEquivSym @IdTerm @IdTerm (ctxEquivRefl @IdTerm) C.CHole) terminatesLam of MkTerminates _ -> case fst (ctxEquivTrans @IdTerm @IdTerm @IdTerm (ctxEquivRefl @IdTerm) (ctxEquivRefl @IdTerm) C.CHole) terminatesLam of MkTerminates _ -> True" data-verify-eval="__plfh_use" data-verify-hint="Define ctxEquivRefl, ctxEquivSym, and ctxEquivTrans over foreach (c :: UCtx k Zero)."}
ctxEquivRefl :: CtxEquiv m m
ctxEquivRefl = _

ctxEquivSym :: CtxEquiv m n -> CtxEquiv n m
ctxEquivSym = _

ctxEquivTrans :: CtxEquiv m k -> CtxEquiv k n -> CtxEquiv m n
ctxEquivTrans = _
```

```{.haskell .solution}
ctxEquivRefl :: CtxEquiv m m
ctxEquivRefl _ = (id, id)

ctxEquivSym :: CtxEquiv m n -> CtxEquiv n m
ctxEquivSym eq c = case eq c of (f, g) -> (g, f)

ctxEquivTrans :: CtxEquiv m k -> CtxEquiv k n -> CtxEquiv m n
ctxEquivTrans eq1 eq2 c = case (eq1 c, eq2 c) of
  ((f1, g1), (f2, g2)) -> (\t -> f2 (f1 t), \t -> g1 (g2 t))
```

### Exercise `full-abstraction` (stretch)

Our theorem proves *soundness* of denotational equality for contextual
equivalence: `ℰ M ≃ ℰ N` implies `M ≅ N`. Think about the converse
(**full abstraction**): if `M ≅ N`, must `ℰ M ≃ ℰ N`? (Hint: consider
Plotkin's *parallel-or* question: is there a finite table in `Value` that no
sequential λ-term can define, distinguishing two contextually equivalent terms?)

## Changes from PLFA

- Quantifies `CtxEquiv m n` over retained `foreach (m n :: UTerm k)` and `foreach (c :: UCtx k Zero)` (matching Agda's retained implicit arguments) and combines Compositionality, Soundness, Adequacy, and `cbnToReduce` to prove `denotEqualCtxEquiv` and `betaCtxEquiv`.
