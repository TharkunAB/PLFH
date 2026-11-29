---
title: "Compositional: The denotational semantics is compositional"
prev: /denotational/
next: /soundness/
src: content/part3/Compositional.md
module: PLFH.Part3.Compositional
plfaChapter: https://plfa.inf.ed.ac.uk/Compositional/
---

What makes a semantics truly **denotational**? **Compositionality** (Frege's
principle): *the meaning of a compound expression depends solely on the
meanings of its immediate subexpressions.*

In [Denotational](/denotational/), we defined `Denotes` (`e ⊢ M ↓ v`) via six
inductive rules. Three rules (`DVar`, `DElim`, `DIntro`) are syntax-directed,
but the other three (`DBot`, `DJoin`, `DSub`) apply to *any* term `M`. That
means knowing `e ⊢ λ b ↓ v ↦ w` does not immediately tell you `DIntro` was the
last rule applied, it could have ended with `DJoin` or `DSub`.

In this chapter we untangle those structural rules by proving two fundamental
**compositional semantic equations**:

1. **Lambda abstraction (`lamEquiv`):** `ℰ (λ b) ≃ ℱ (ℰ b)`, where `LamDen`
   (`ℱ`) builds the denotation of a lambda purely from the denotation of its
   body, yielding **Lambda Inversion** (`lamInversion`: `e ⊢ λ b ↓ v₁ ↦ v₂`
   implies `(e, v₁) ⊢ b ↓ v₂`) and **Lambda Congruence** (`lamCong`).
2. **Application (`appEquiv`):** `ℰ (l · m) ≃ ℰ l ● ℰ m`, where `AppDen` (`●`)
   combines the denotation of `l` and the denotation of `m`, yielding
   **Application Congruence** (`appCong`).

Together, `lamCong` and `appCong` prove that replacing any subterm with a
denotationally equivalent subterm preserves the meaning of the surrounding
program.

## Imports

```haskell
{-# LANGUAGE DependentTypes #-}
module PLFH.Part3.Compositional
  ( LamDen (..)
  , subLamDen
  , denLamToF
  , lamInversion
  , fToDenLam
  , lamEquiv
  , lamDenCong
  , lamCong
  , AppDen (..)
  , subAppDen
  , joinAppDen
  , denAppToAppDen
  , appDenToDenApp
  , appEquiv
  , appDenCong
  , appCong
  , congChain
  , UCtx (..)
  , plug (..)
  , compositionality
  , VarDen (..)
  , valLookupDeterm
  , varInv
  , varDenToDen
  , varEquiv
  ) where

import Data.Kind (Type)
import Data.Nat.Dependent (Nat (..))
import Data.Type.Equality ((:~:) (Refl))
import PLFH.Part2.Untyped (Fin (..), UTerm (..))
import PLFH.Part3.Denotational
  ( Den (..)
  , DenEq
  , Denotation
  , Denotes (..)
  , Sub (..)
  , ValEnv (..)
  , ValLookup (..)
  , ValW (..)
  , Value (..)
  , denEqRefl
  , denEqSym
  , denEqTrans
  , unArrW
  , unJoinW
  , upEnv
  )
```

## Semantic equation and inversion for lambda abstraction (`ℱ`)

The semantic curry operator `LamDen d e v` (`ℱ d`) allows only three forms, 
single arrows `LDIntro`, bottom `LDBot`, and joins `LDJoin`, with **no**
`DSub` rule. The key lemma is **`subLamDen`** (`sub-ℱ`): proving that
`LamDen (Den b)` is *already* downward-closed under `Sub` (using `upEnv` in the
contravariant `SubArr` case and `DJoin` in the `SubDist` case).

Once `subLamDen` is in hand, `denLamToF` pushes every `DSub` inside `LamDen`,
and **`lamInversion`** becomes a two-line match on `LDIntro`.

```haskell
-- | Semantic curry operator `ℱ`: lifts a body denotation to a lambda denotation.
type LamDen :: forall (n :: Nat). Denotation (Succ n) -> ValEnv n -> Value -> Type
data LamDen d e v where
  LDIntro :: d (VCons e v) w -> LamDen d e (Arr v w)
  LDBot   :: LamDen d e Bot
  LDJoin  :: ValW u -> ValW v -> LamDen d e u -> LamDen d e v -> LamDen d e (Join u v)

-- | Downward closure of `LamDen` under `Sub` (`sub-ℱ`).
subLamDen :: ValW u -> ValW v -> LamDen (Den b) e v -> Sub u v -> LamDen (Den b) e u
subLamDen _  _  _  SubBot            = LDBot
subLamDen _  _  d  SubRefl           = d
subLamDen wu wv d  (SubJoinL l1 l2)  = case unJoinW wu of
  (wu1, wu2) -> LDJoin wu1 wu2 (subLamDen wu1 wv d l1) (subLamDen wu2 wv d l2)
subLamDen wu _  (LDJoin wv1 _ d1 _) (SubJoinR1 lt) = subLamDen wu wv1 d1 lt
subLamDen wu _  (LDJoin _ wv2 _ d2) (SubJoinR2 lt) = subLamDen wu wv2 d2 lt
subLamDen wu wv d  (SubTrans mid l1 l2) =
  let wMid = MkValW mid
  in subLamDen wu wMid (subLamDen wMid wv d l2) l1
subLamDen wu wv (LDIntro (MkDen d)) (SubArr lt1 lt2) = case (unArrW wu, unArrW wv) of
  ((wu1, _), (_, wv2)) -> LDIntro (MkDen (DSub wv2 (upEnv wu1 d lt1) lt2))
subLamDen wu _  (LDJoin _ _ (LDIntro (MkDen d1)) (LDIntro (MkDen d2))) SubDist =
  case unArrW wu of
    (_, wJoin) -> case unJoinW wJoin of
      (ww1, ww2) -> LDIntro (MkDen (DJoin ww1 ww2 d1 d2))

-- | Forward direction (`ℰƛ→ℱℰ`).
denLamToF :: ValW v -> Den (ULam b) e v -> LamDen (Den b) e v
denLamToF _  (MkDen (DIntro d))          = LDIntro (MkDen d)
denLamToF _  (MkDen DBot)                = LDBot
denLamToF _  (MkDen (DJoin w1 w2 d1 d2)) =
  LDJoin w1 w2 (denLamToF w1 (MkDen d1)) (denLamToF w2 (MkDen d2))
denLamToF wv (MkDen (DSub wSuper d lt))  = subLamDen wv wSuper (denLamToF wSuper (MkDen d)) lt

-- | Lambda inversion lemma (`lambda-inversion`): if `e ⊢ λb ↓ v1 ↦ v2` then `(e, v1) ⊢ b ↓ v2`.
lamInversion :: ValW (Arr v1 v2) -> Denotes e (ULam b) (Arr v1 v2) -> Denotes (VCons e v1) b v2
lamInversion wArr d = case denLamToF wArr (MkDen d) of
  LDIntro (MkDen db) -> db

-- | Backward direction (`ℱℰ→ℰƛ`).
fToDenLam :: LamDen (Den b) e v -> Den (ULam b) e v
fToDenLam (LDIntro (MkDen d))   = MkDen (DIntro d)
fToDenLam LDBot                 = MkDen DBot
fToDenLam (LDJoin w1 w2 d1 d2)  =
  MkDen (DJoin w1 w2 (unDen (fToDenLam d1)) (unDen (fToDenLam d2)))

-- | Compositional semantic equation for lambda: `ℰ (λb) ≃ ℱ (ℰ b)`.
lamEquiv :: DenEq (Den (ULam b)) (LamDen (Den b))
lamEquiv wv = (denLamToF wv, fToDenLam)

-- | `LamDen` respects denotational equivalence (`ℱ-cong`).
lamDenCong :: DenEq d1 d2 -> DenEq (LamDen d1) (LamDen d2)
lamDenCong eq wv = (go eq wv, go (denEqSym eq) wv)
  where
    go :: DenEq a b -> ValW v -> LamDen a e v -> LamDen b e v
    go eq' wv' (LDIntro d)          = case unArrW wv' of
      (_, w2) -> LDIntro (fst (eq' w2) d)
    go _   _   LDBot                = LDBot
    go eq' _   (LDJoin w1 w2 d1 d2) = LDJoin w1 w2 (go eq' w1 d1) (go eq' w2 d2)

-- | Congruence for lambda abstraction (`lam-cong`): `ℰ b ≃ ℰ b'` implies `ℰ (λb) ≃ ℰ (λb')`.
lamCong :: forall (n :: Nat) (b :: UTerm (Succ n)) (b' :: UTerm (Succ n)).
           DenEq (Den b) (Den b') -> DenEq (Den (ULam b)) (Den (ULam b'))
lamCong eq = denEqTrans lamEquiv (denEqTrans (lamDenCong eq) (denEqSym lamEquiv))
```

## Full semantic equation for application (`●`), `UCtx`, and `plug`

Dually, semantic application `AppDen d1 d2 e w` (`d1 ● d2`) allows either a
trivial bottom bound `ADBot` (`w ⊑ Bot`) or a single function lookup `ADApp`.
Notice why **`SubDist`** was essential in [Denotational](/denotational/): in
`joinAppDen`, combining an application returning `w₁` (at input `v₁`) and an
application returning `w₂` (at input `v₂`) into a *single* application returning
`Join w₁ w₂` (at input `Join v₁ v₂`) uses `SubDist` to fuse the two arrows
`Arr (Join v₁ v₂) w₁` and `Arr (Join v₁ v₂) w₂` into `Arr (Join v₁ v₂) (Join w₁ w₂)`.

```haskell
-- | Semantic application operator (`D1 ● D2`).
type AppDen :: forall (n :: Nat). Denotation n -> Denotation n -> ValEnv n -> Value -> Type
data AppDen d1 d2 e w where
  ADBot :: Sub w Bot -> AppDen d1 d2 e w
  ADApp :: ValW v -> d1 e (Arr v w) -> d2 e v -> AppDen d1 d2 e w

-- | Downward closure of `AppDen` under `Sub`.
subAppDen :: ValW v -> AppDen (Den l) (Den m) e v -> Sub w v -> AppDen (Den l) (Den m) e w
subAppDen (MkValW v) (ADBot lt1) lt = ADBot (SubTrans v lt lt1)
subAppDen (MkValW v) (ADApp wArg@(MkValW a) (MkDen d1) d2) lt =
  ADApp wArg (MkDen (DSub (MkValW (Arr a v)) d1 (SubArr SubRefl lt))) d2

-- | Join closure of `AppDen` (using `SubDist` when combining two function applications!).
joinAppDen :: ValW w1 -> ValW w2
           -> AppDen (Den l) (Den m) e w1
           -> AppDen (Den l) (Den m) e w2
           -> AppDen (Den l) (Den m) e (Join w1 w2)
joinAppDen _ _ (ADBot lt1) (ADBot lt2) = ADBot (SubJoinL lt1 lt2)
joinAppDen _ (MkValW w2) (ADBot lt1) (ADApp wArg@(MkValW a) (MkDen d1) d2) =
  ADApp wArg
    (MkDen (DSub (MkValW (Arr a w2)) d1
      (SubArr SubRefl (SubJoinL (SubTrans Bot lt1 SubBot) SubRefl))))
    d2
joinAppDen (MkValW w1) _ (ADApp wArg@(MkValW a) (MkDen d1) d2) (ADBot lt2) =
  ADApp wArg
    (MkDen (DSub (MkValW (Arr a w1)) d1
      (SubArr SubRefl (SubJoinL SubRefl (SubTrans Bot lt2 SubBot)))))
    d2
joinAppDen (MkValW w1) (MkValW w2)
           (ADApp (MkValW v1) (MkDen d1) (MkDen d2))
           (ADApp (MkValW v2) (MkDen d1') (MkDen d2')) =
  let d1L = DSub (MkValW (Arr v1 w1)) d1  (SubArr (SubJoinR1 SubRefl) SubRefl)
      d1R = DSub (MkValW (Arr v2 w2)) d1' (SubArr (SubJoinR2 SubRefl) SubRefl)
      d1J = DJoin (MkValW (Arr (Join v1 v2) w1)) (MkValW (Arr (Join v1 v2) w2)) d1L d1R
      d1F = DSub (MkValW (Join (Arr (Join v1 v2) w1) (Arr (Join v1 v2) w2))) d1J SubDist
      d2F = DJoin (MkValW v1) (MkValW v2) d2 d2'
  in ADApp (MkValW (Join v1 v2)) (MkDen d1F) (MkDen d2F)

-- | Forward direction for application (`ℰ·→●ℰ`)!
denAppToAppDen :: Den (UApp l m) e w -> AppDen (Den l) (Den m) e w
denAppToAppDen (MkDen (DElim wv d1 d2))    = ADApp wv (MkDen d1) (MkDen d2)
denAppToAppDen (MkDen DBot)                = ADBot SubRefl
denAppToAppDen (MkDen (DJoin w1 w2 d1 d2)) =
  joinAppDen w1 w2 (denAppToAppDen (MkDen d1)) (denAppToAppDen (MkDen d2))
denAppToAppDen (MkDen (DSub wv d lt))      = subAppDen wv (denAppToAppDen (MkDen d)) lt

-- | Backward direction for application (`●ℰ→ℰ·`).
appDenToDenApp :: AppDen (Den l) (Den m) e w -> Den (UApp l m) e w
appDenToDenApp (ADBot lt)                        = MkDen (DSub (MkValW Bot) DBot lt)
appDenToDenApp (ADApp wv (MkDen d1) (MkDen d2))  = MkDen (DElim wv d1 d2)

-- | Compositional semantic equation for application: `ℰ (l · m) ≃ ℰ l ● ℰ m`!
appEquiv :: DenEq (Den (UApp l m)) (AppDen (Den l) (Den m))
appEquiv _ = (denAppToAppDen, appDenToDenApp)

-- | `AppDen` respects denotational equivalence (`●-cong`).
appDenCong :: DenEq d1 d1' -> DenEq d2 d2' -> DenEq (AppDen d1 d2) (AppDen d1' d2')
appDenCong e1 e2 wv = (go e1 e2 wv, go (denEqSym e1) (denEqSym e2) wv)
  where
    go :: DenEq a a' -> DenEq b b' -> ValW w -> AppDen a b e w -> AppDen a' b' e w
    go _   _   _          (ADBot lt)                      = ADBot lt
    go e1' e2' (MkValW w) (ADApp wv'@(MkValW v) d1 d2)    =
      ADApp wv' (fst (e1' (MkValW (Arr v w))) d1) (fst (e2' wv') d2)

-- | Congruence for application (`app-cong`): `ℰ l ≃ ℰ l'` & `ℰ m ≃ ℰ m'` implies `ℰ (l·m) ≃ ℰ (l'·m')`!
appCong :: forall (n :: Nat) (l :: UTerm n) (l' :: UTerm n) (m :: UTerm n) (m' :: UTerm n).
           DenEq (Den l) (Den l') -> DenEq (Den m) (Den m')
        -> DenEq (Den (UApp l m)) (Den (UApp l' m'))
appCong el em = denEqTrans appEquiv (denEqTrans (appDenCong el em) (denEqSym appEquiv))

-- | Exercise `cong-chain`: composing `lamCong`, `appCong`, and `denEqRefl`
-- yields denotational congruence under `λx. x · []`!
congChain :: DenEq (Den m) (Den m')
          -> DenEq (Den (ULam (UApp (UVar FZ) m))) (Den (ULam (UApp (UVar FZ) m')))
congChain eq = lamCong (appCong denEqRefl eq)
```

## One-hole program contexts (`UCtx`) and `plug`

A **one-hole context** `UCtx m n` represents a program of scope depth `n`
containing a single hole `[]` at scope depth `m` into which any term
`UTerm m` can be plugged (`plug c t`):

```haskell
-- | One-hole term contexts taking a hole of depth `m` to a term of depth `n`.
data UCtx (m :: Nat) (n :: Nat) where
  CHole :: UCtx n n
  CLam  :: UCtx m (Succ n) -> UCtx m n
  CAppL :: UCtx m n -> UTerm n -> UCtx m n
  CAppR :: UTerm n -> UCtx m n -> UCtx m n

-- | Plugging a term into a one-hole context.
plug :: UCtx m n -> UTerm m -> UTerm n
plug CHole       t = t
plug (CLam c)    t = ULam (plug c t)
plug (CAppL c r) t = UApp (plug c t) r
plug (CAppR l c) t = UApp l (plug c t)
```

With `-XDependentTypes`, GHC evaluates `plug` across all four constructors of
the two-index GADT `UCtx m n` directly inside this module: so **full
compositionality** proves in **four clean lines** by structural induction on
`foreach (c :: UCtx m n)`:

```haskell
-- | Full compositionality theorem (`compositionality`): plugging two
-- denotationally equal terms into any one-hole context `UCtx m n` produces
-- denotationally equal programs!
compositionality
  :: forall (m :: Nat) (n :: Nat) (t1 :: UTerm m) (t2 :: UTerm m).
     foreach (c :: UCtx m n)
  -> DenEq (Den t1) (Den t2)
  -> DenEq (Den (plug c t1)) (Den (plug c t2))
compositionality CHole       eq = eq
compositionality (CLam c)    eq = lamCong (compositionality c eq)
compositionality (CAppL c _) eq = appCong (compositionality c eq) denEqRefl
compositionality (CAppR _ c) eq = appCong denEqRefl (compositionality c eq)
```

Look how clean that 4-line induction is: `CHole` returns `eq` unchanged, `CLam`
applies `lamCong` to the induction hypothesis, and `CAppL`/`CAppR` combine
`appCong` with `denEqRefl` (matching PLFA line-for-line) and feeds directly into
open-term [ContextualEquivalence](/contextualequivalence/).

## Variable inversion and equivalence (`var-inv`, `var-equiv`)

Just as `LamDen` and `AppDen` characterize the denotation of abstractions and
applications compositionally, `VarDen x` characterizes the denotation of a
variable `UVar x` directly from environment lookup (`ValLookup`) and domain
approximation (`Sub`):

```haskell
-- | Environment lookup is deterministic: each position holds one value.
valLookupDeterm :: ValLookup e x v1 -> ValLookup e x v2 -> v1 :~: v2
valLookupDeterm VLZ      VLZ      = Refl
valLookupDeterm (VLS p1) (VLS p2) = valLookupDeterm p1 p2

-- | Compositional denotation of a variable `UVar x`.
type VarDen :: forall (n :: Nat). Fin n -> Denotation n
data VarDen x e v where
  VDBot :: Sub v Bot -> VarDen x e v
  VDVar :: ValW v' -> ValLookup e x v' -> Sub v v' -> VarDen x e v

-- | Variable inversion (`var-inv`): every denotation of `UVar x` is bounded by `e(x)` or `⊥`.
varInv :: ValW v -> Denotes e (UVar x) v -> VarDen x e v
varInv wv (DVar lk) = VDVar wv lk SubRefl
varInv _  DBot      = VDBot SubRefl
varInv _ (DJoin wv1 wv2 d1 d2) =
  case (varInv wv1 d1, varInv wv2 d2) of
    (VDBot lt1,         VDBot lt2)         -> VDBot (SubJoinL lt1 lt2)
    (VDBot lt1,         VDVar wv' lk lt2)  -> VDVar wv' lk (SubJoinL (SubTrans Bot lt1 SubBot) lt2)
    (VDVar wv' lk lt1,  VDBot lt2)         -> VDVar wv' lk (SubJoinL lt1 (SubTrans Bot lt2 SubBot))
    (VDVar wv' lk1 lt1, VDVar _   lk2 lt2) -> case valLookupDeterm lk1 lk2 of
      Refl -> VDVar wv' lk1 (SubJoinL lt1 lt2)
varInv _ (DSub wv'@(MkValW v') d lt) = case varInv wv' d of
  VDBot lt'        -> VDBot (SubTrans v' lt lt')
  VDVar wv'' lk lt' -> VDVar wv'' lk (SubTrans v' lt lt')

varDenToDen :: VarDen x e v -> Denotes e (UVar x) v
varDenToDen (VDBot lt)       = DSub (MkValW Bot) DBot lt
varDenToDen (VDVar wv' lk lt) = DSub wv' (DVar lk) lt

-- | Compositional variable equivalence (`var-equiv`): `ℰ (UVar x) ≃ VarDen x`.
varEquiv :: forall (n :: Nat) (x :: Fin n). DenEq (Den (UVar x)) (VarDen x)
varEquiv wv = (\ (MkDen d) -> varInv wv d, \vd -> MkDen (varDenToDen vd))
```

## Exercises

### Exercise `app-cong-both` (practice)

Using `appCong` and `denEqTrans`, prove that if `DenEq (Den l) (Den l')` and
`DenEq (Den m) (Den m')`, then `DenEq (Den (UApp l m)) (Den (UApp l' m'))`.

```{.haskell .exercise data-verify-imports="import PLFH.Part2.Untyped (IdTerm)" data-verify="__plfh_use = case fst (appCongBoth @IdTerm @IdTerm @IdTerm @IdTerm denEqRefl denEqRefl (MkValW Bot)) (MkDen DBot) of MkDen _ -> True" data-verify-eval="__plfh_use" data-verify-hint="Define appCongBoth :: DenEq (Den l) (Den l') -> DenEq (Den m) (Den m') -> DenEq (Den (UApp l m)) (Den (UApp l' m')) using appCong."}
appCongBoth :: DenEq (Den l) (Den l') -> DenEq (Den m) (Den m')
            -> DenEq (Den (UApp l m)) (Den (UApp l' m'))
appCongBoth = _
```

```{.haskell .solution}
appCongBoth :: DenEq (Den l) (Den l') -> DenEq (Den m) (Den m')
            -> DenEq (Den (UApp l m)) (Den (UApp l' m'))
appCongBoth = appCong
```

### Exercise `lam-inv-app` (practice)

Use `lamInversion` on `denotDelta` from [Denotational](/denotational/) to
extract a direct derivation of
`Denotes (VCons VNil (Join (Arr v w) v)) (UApp (UVar FZ) (UVar FZ)) w`.

```{.haskell .exercise data-verify="__plfh_use = deltaBodyDenotes (MkValW Bot) (MkValW Bot) `seq` True" data-verify-eval="__plfh_use" data-verify-hint="Apply lamInversion to denotDelta wv ww."}
deltaBodyDenotes :: ValW v -> ValW w
                 -> Denotes (VCons VNil (Join (Arr v w) v)) (UApp (UVar FZ) (UVar FZ)) w
deltaBodyDenotes = _
```

```{.haskell .solution}
import PLFH.Part3.Denotational (denotDelta)

deltaBodyDenotes :: ValW v -> ValW w
                 -> Denotes (VCons VNil (Join (Arr v w) v)) (UApp (UVar FZ) (UVar FZ)) w
deltaBodyDenotes wv@(MkValW v) ww@(MkValW w) =
  lamInversion (MkValW (Arr (Join (Arr v w) v) w)) (denotDelta wv ww)
```

## Changes from PLFA

- Proves lambda compositionality, application compositionality, and open-context `compositionality` directly over `Denotes` and `UCtx` / `plug`.
