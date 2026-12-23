---
title: "Dependent Core Specification"
description: "Formal specification of GHC's Dependent Core intermediate language: syntax, relevance, kinding, homogeneous coercions (~#, ~R#, ~P#), graded expression typing, GHC.Core.Lint invariants, source equations, interfaces, and STG erasure."
prev: /roadmap/
next: /ambiguities/
src: content/Core.md
---

This page describes GHC's typed **Dependent Core** intermediate language.
For the compiler's specification, see
[`docs/dependent-haskell/CORE.md` at `0efb28a1f5`](https://github.com/TharkunAB/dependent-ghc/blob/0efb28a1f55b493554bc1a4ee9aae34ecdc69487/docs/dependent-haskell/CORE.md).
This page covers Core syntax, context and relevance
rules, kinding judgments, homogeneous coercion typing (`~#`, `~R#`, `~P#`),
expression typing with graded multiplicities, `GHC.Core.Lint` enforcement,
source-equation certification, interface serialization, and erasure to STG.

<div class="roadmap-stats">
  <div class="roadmap-stat roadmap-stat--closed">
    <div class="roadmap-stat-num">4</div>
    <div class="roadmap-stat-label">Dependent Type Formers</div>
    <div class="roadmap-stat-sub"><code>DepFunTy</code>, <code>DepDictTy</code>, <code>ExistsTy</code>, and runtime indices (<code>TermVarTy</code>/<code>TermAppTy</code>/<code>ClassAppTy</code>)</div>
  </div>
  <div class="roadmap-stat roadmap-stat--decisions">
    <div class="roadmap-stat-num">3</div>
    <div class="roadmap-stat-label">Homogeneous Equalities</div>
    <div class="roadmap-stat-sub"><code>~#</code> (Nominal), <code>~R#</code> (Representational), <code>~P#</code> (Phantom) per GHC #17368</div>
  </div>
  <div class="roadmap-stat roadmap-stat--partial">
    <div class="roadmap-stat-num">11</div>
    <div class="roadmap-stat-label">Built-in CoAxiomRules</div>
    <div class="roadmap-stat-sub">Interface-serializable rules in <code>GHC.Builtin.CoercionRules</code></div>
  </div>
  <div class="roadmap-stat roadmap-stat--closed">
    <div class="roadmap-stat-num">4</div>
    <div class="roadmap-stat-label">Mechanized Theorems</div>
    <div class="roadmap-stat-sub">Consistency, preservation, progress, and erasure in <code>dependent-haskell-core</code></div>
  </div>
</div>

Jump to: [1. Overview](#overview) &middot;
[2. Core Syntax](#syntax) &middot;
[3. Contexts &amp; Telescopes](#contexts) &middot;
[4. Kinding](#kinding) &middot;
[5. Homogeneous Coercions](#coercions) &middot;
[6. Expression Typing](#typing) &middot;
[7. Core Lint](#lint) &middot;
[8. Pipeline &amp; Interfaces](#pipeline) &middot;
[9. Erasure &amp; Soundness](#erasure) &middot;
[10. References](#references)

---

## 1. Overview and Design Sources {#overview}

Dependent Core extends GHC's System FC intermediate language with retained
dependent functions (`DepFunTy`), scoped class dictionary binders
(`DepDictTy`), erased first-class existentials (`ExistsTy`), runtime
term-variable and call indices (`TermVarTy`, `TermAppTy`, `ClassAppTy`),
explicit matchability annotations (`Matchability`), and homogeneous primitive
equality types (`~#`, `~R#`, `~P#`).

The design follows these sources in priority order:

1. [GHC Proposal #378](https://github.com/ghc-proposals/ghc-proposals/blob/master/proposals/0378-dependent-type-design.rst)
   (*Design for Dependent Types*) and companion GHC proposals:
   [#242](https://github.com/ghc-proposals/ghc-proposals/blob/master/proposals/0242-unsaturated-type-families.rst)
   (Matchability),
   [#281](https://github.com/ghc-proposals/ghc-proposals/blob/master/proposals/0281-visible-forall.rst)
   (Required Type Arguments),
   [#473](https://github.com/ghc-proposals/ghc-proposals/pull/473)
   (First-Class Existentials), and
   [GHC #17368](https://gitlab.haskell.org/ghc/ghc/-/issues/17368)
   (Homogeneous Equality).
2. Richard A. Eisenberg's PhD thesis (2016, Chapter 5: Pico) and the ICFP 2017
   specification paper (*System DC*), extended with role-aware dependent
   coercions (*System DR*, ICFP 2019) and graded multiplicities (*GraD*, POPL
   2021).
3. Standard dependent type theory conventions (telescopic contexts, canonical
   index forms, and call-by-need ANF transport).
4. Direct verification against the compiler implementation
   (`compiler/GHC/Core/Lint.hs`, `GHC.Core.TyCo.Rep`, `GHC.Core.Coercion`,
   `GHC.Core.DataCon`, `GHC.Core.Dependent`, `GHC.Builtin.CoercionRules`) and
   the mechanized soundness formalization at
   [`TharkunAB/dependent-haskell-core`](https://github.com/TharkunAB/dependent-haskell-core).

See also [Roadmap Status](/roadmap/) and
[Implementation Notes, Ambiguities, and Errata](/ambiguities/).

---

## 2. Core Syntax {#syntax}

The grammar below follows `GHC.Core.TyCo.Rep`, `GHC.Core`, and
`GHC.Core.DataCon`.

### 2.1 Roles, Matchability, Visibility, and Multiplicity

```text
Role            ρ  ::= N | R | P                           -- Nominal, Representational, Phantom
Matchability    μ  ::= M | U | τ                           -- Matchable, Unmatchable, or type of kind Matchability
ForAllVis       vf ::= Inferred | Specified | Required     -- ForAllTyFlag (erased quantifier visibility)
DepFunVis       vd ::= DepFunVisible | DepFunInvisibleSpec s  -- foreach -> | foreach .  (s ::= SpecifiedSpec | InferredSpec)
ExistsFlag      ef ::= ExplicitExists | ImplicitExists     -- exists . | existential constraint form
FunTyFlag       af ::= FTF_T_T | FTF_T_C | FTF_C_T | FTF_C_C
Multiplicity    π  ::= 0 | 1 | Many | τ                    -- Type of kind Multiplicity (0 only at type/coercion level)
LeftOrRight     lr ::= CLeft | CRight
```

### 2.2 Types and Kinds

Dependent Core uses a single syntactic category for types and kinds (`Type` in
`GHC.Core.TyCo.Rep`):

```text
Type, Kind  τ, κ ::=
    | a                                                    -- TyVarTy a        (erased type variable)
    | TermVarTy b                                          -- TermVarTy b      (lexical runtime Id index)
    | TermAppTy f τ                                        -- TermAppTy f arg  (scoped runtime call index)
    | ClassAppTy sel insts (TermVarTy d) τ κ               -- ClassAppTy       (scoped class-method call index; insts :: [Type])
    | T τ_1 ... τ_n                                        -- TyConApp T tys   (datatype, promoted DataCon, TyFam, T:f, U:f)
    | τ_1 τ_2                                              -- AppTy t1 t2      (higher-order type application)
    | FunTy af μ π τ_1 τ_2                                 -- Arrow with flag, matchability μ, multiplicity π
    | ForAllTy μ (a :_{vf} κ) τ                            -- Erased type/coercion quantifier with matchability μ
    | DepFunTy vd (b :_π τ_1) τ_2                          -- Retained dependent function (foreach (b :: τ_1) ->/. τ_2)
    | DepDictTy (d : τ_1) τ_2                              -- Scoped class dictionary binder
    | ExistsTy ef (a : κ) τ                                -- Erased first-class existential (exists (a :: κ). τ)
    | lit                                                  -- LitTy (Nat, Symbol, Char, Int#, Word#, ByteArray#, Float#, Double#)
    | τ |> γ                                               -- CastTy ty co     (nominal kind cast)
    | CoercionTy γ                                         -- CoercionTy co    (coercion embedded as type argument)
```

Shorthand notation used in the inference rules below:

- `τ₁ →_{μ,π} τ₂` denotes `FunTy FTF_T_T μ π τ₁ τ₂`.
- `∀_μ (a : κ). τ` denotes `ForAllTy μ (Bndr a vf) τ`.
- `Π_{vd} (b :_π τ₁). τ₂` denotes `DepFunTy vd b τ₂` where `b` has type `τ₁` and multiplicity `π`.
- `∃ (a : κ). τ` denotes `ExistsTy ef a τ`.
- `Type` denotes `TYPE LiftedRep` (`liftedTypeKind`), and `Constraint` denotes `CONSTRAINT LiftedRep`.

### 2.3 Coercions

```text
MCoercion   mγ ::= MRefl | MCo γ

CoSel       cs ::= SelTyCon i ρ                            -- Project i-th TyCon argument at role ρ
                 | SelFun (SelMatch | SelMult | SelArg | SelRes)
                 | SelForAll (SelFAMatch | SelKind)        -- Project ForAllTy matchability or binder kind

Coercion    γ  ::=
    | Refl τ                                               -- Nominal reflexivity
    | GRefl ρ τ mγ                                         -- Generalized reflexivity with optional nominal kind coercion
    | TyConAppCo ρ T [γ_1, ..., γ_n]                       -- Type-constructor congruence
    | AppCo γ_1 γ_2                                        -- Type-application congruence
    | TermAppCo f γ                                        -- Scoped runtime-call argument congruence (Nominal)
    | DepFunCo vd_1 vd_2 b mγ_dom γ_body                   -- Dependent-function congruence and visibility conversion
    | ForAllCo vf_1 vf_2 γ_μ (a : mγ_κ) γ_body             -- Quantifier congruence (kind, matchability, visibility)
    | FunCo ρ af_1 af_2 γ_μ γ_π γ_1 γ_2                    -- Arrow congruence
    | CoVarCo c                                            -- Coercion variable occurrence
    | HoleCo h                                             -- Solver coercion hole (eliminated before Core output)
    | AxiomCo ax [γ_1, ..., γ_n]                           -- Type-family, newtype, or built-in CoAxiomRule
    | UnivCo prov ρ [γ_dep...] τ_1 τ_2                     -- Phantom, proof-irrelevance, plugin, sub-multiplicity, zapped, or canonical coercion
    | SymCo γ                                              -- Symmetry
    | TransCo γ_1 γ_2                                      -- Transitivity
    | SelCo cs γ                                           -- Projection from TyConApp, FunTy, or ForAllTy
    | LRCo lr γ                                            -- Left/right decomposition of Matchable AppTy
    | InstCo γ γ_arg                                       -- Quantifier instantiation
    | KindCo γ                                             -- Kind extraction
    | SubCo γ                                              -- Role weakening from Nominal to Representational
```

### 2.4 Expressions, Alternatives, and Contexts

```text
Expr        e  ::=
    | x                                                    -- Var x            (term variable or DataCon worker)
    | lit                                                  -- Lit l            (primitive or boxed literal)
    | e_1 e_2                                              -- App e1 e2        (value, Type τ, or Coercion γ argument)
    | λb. e                                                -- Lam b e          (TyVar, CoVar, or value/dict Id binder)
    | let b = e_1 in e_2                                   -- Let (NonRec b e1) e2
    | letrec { b_i = e_i } in e                            -- Let (Rec [(bi, ei)]) e
    | case e of b :: τ_res { alt_1; ...; alt_m }           -- Case scrut case_bndr res_ty alts
    | e |> γ                                               -- Cast e co        (Representational cast)
    | Tick t e                                             -- Tick tickish e
    | Type τ                                               -- Type argument wrapper (argument position only)
    | Coercion γ                                           -- Coercion argument wrapper (argument position only)
    | Pack τ_pkg τ_wit e                                   -- Pack (∃ a. τ) wit payload
    | Unpack (a, x :_π τ_x) = e_1 in e_2                   -- Unpack witness payload package body

Alt         alt ::=
    | DataAlt K [b_1, ..., b_k] -> e                       -- Constructor match (with optional trailing virtual CoVar)
    | LitAlt lit -> e                                      -- Unlifted literal match
    | DEFAULT [] -> e                                      -- Standard wildcard match
    | DEFAULT [c] -> e                                     -- Native index alias match (c :: TermVarTy b ~# idx)

Context     Γ  ::=
    | ·                                                    -- Empty context
    | Γ, a : κ                                             -- Erased type variable
    | Γ, c : τ_1 ~_ρ τ_2                                   -- Coercion variable (homogeneous endpoints)
    | Γ, x :_π τ                                           -- Runtime value variable (ordinary or retained index)
    | Γ, d :_dict C τ_1 ... τ_n                            -- Scoped class dictionary variable
```

---

## 3. Contexts, Relevance, Index Domains, and Constructor Telescopes {#contexts}

### 3.1 Context Well-Formedness (`Γ ⊢ ok`)

A context `Γ` is an ordered telescope. Each binder is checked in the prefix to
its left, and duplicate binder uniques are forbidden.

<div class="rule-group">
  <div class="inference-rule">
    <div class="premises"></div>
    <div class="conclusion">· ⊢ ok</div>
    <div class="rule-name">(Ctx-Empty)</div>
  </div>
  <div class="inference-rule">
    <div class="premises"><span>Γ ⊢ ok</span><span>Rel(Γ) ⊢ κ : TYPE r (or CONSTRAINT r)</span><span>a ∉ dom(Γ)</span></div>
    <div class="conclusion">Γ, a : κ ⊢ ok</div>
    <div class="rule-name">(Ctx-TyVar)</div>
  </div>
  <div class="inference-rule">
    <div class="premises"><span>Γ ⊢ ok</span><span>Rel(Γ) ⊢ τ₁ : κ</span><span>Rel(Γ) ⊢ τ₂ : κ</span><span>c ∉ dom(Γ)</span></div>
    <div class="conclusion">Γ, c : τ₁ ~<sub>ρ</sub> τ₂ ⊢ ok</div>
    <div class="rule-name">(Ctx-CoVar)</div>
  </div>
  <div class="inference-rule">
    <div class="premises"><span>Γ ⊢ ok</span><span>Rel(Γ) ⊢ τ : TYPE r</span><span>Rel(Γ) ⊢ π : Multiplicity</span><span>x ∉ dom(Γ)</span></div>
    <div class="conclusion">Γ, x :<sub>π</sub> τ ⊢ ok</div>
    <div class="rule-name">(Ctx-Id)</div>
  </div>
</div>

Every `CoVar` in `Γ` is homogeneous: `τ₁` and `τ₂` share a single kind `κ`.
Because `lintTyCoBndr` checks `isTYPEorCONSTRAINT (typeKind κ)`, an erased
`TyVar` can carry an unlifted kind such as `Int#`, `Word#`, `Float#`,
`Double#`, or `ByteArray#` (`Note [Unlifted kinds under DependentTypes]` in
`GHC.Tc.Gen.HsType`).

### 3.2 Relevance Discipline (`Rel(Γ)`)

Types and coercions are erased at runtime. Following Pico and GraD, all type
and coercion judgments use the relevance projection `Rel(Γ)`:

- Every runtime variable `x :_π τ` in `Γ` is available inside types and
  coercions at multiplicity `0` when `x` is eligible as a runtime index
  (`isNativeOpaqueValueId`, or `isNativeClassDictionaryId` under
  scoped-dictionary mode).
- Local `let`-bound variables in `Γ` are eligible as `TermVarTy` indices only
  when they have unrestricted multiplicity `Many`
  (`not (b ∈ let_vars) || idMult b == Many`). This prevents duplicating a
  linear `let`-bound thunk through type-level references.
- An erased `TyVar` `a : κ` or `CoVar` `c : τ₁ ~_ρ τ₂` is available in types
  and coercions under `Rel(Γ)`, but cannot appear as a runtime `Var` expression
  in `Γ ⊢ e : τ`.

### 3.3 Core Runtime Indices (`isNativeOpaqueValueId`) and Structural Domains (`isNativeIndexType`)

Dependent Core distinguishes two predicates in `GHC.Core.Type`:

- **Core binder and term-variable admissibility (`isNativeOpaqueValueId` /
  `isNativeOpaqueValueType`):** `GHC.Core.Lint` checks this predicate on
  `DepFunTy` binders and local `TermVarTy` indices. Any local non-`CoVar`,
  non-join `Id` with a well-kinded multiplicity whose type has kind `Type`
  (`tcIsLiftedTypeKind (typeKind τ)`) is admissible in Core, including
  algebraic datatypes, newtypes, type variables, and function types. Unlifted
  types (`TYPE r` with `r ≠ LiftedRep`) are rejected as `DepFunTy` domains.
- **Structural index domains (`isNativeIndexType`):** The typechecker and
  source-equation certifier use `isNativeIndexType` to classify domains that
  support dependent pattern refinement, promoted constructor indices, and
  `SourceTable` certification:
  - Lifted algebraic datatypes and GADT index domains (including nullary enums
    and recursive structural types such as `Nat`, `Bool`, `Ordering`, `Fin n`).
  - Closed parameterized containers (`[a]`, `Maybe a`, `Either a b`, `(a, b)`,
    `Vec a n`), where recursive occurrences of the datatype use regular type
    arguments.
  - Function domains (`a -> b` and `DepFunTy` callbacks) for higher-order
    retained parameters (`isNativeIndexFunctionId` and `isNativeDepFunctionId`).
  - Runtime `Type` witnesses (`foreach (a :: Type) ->`), backed by `Typeable`
    evidence.
  - Explicit primitive field types inside algebraic containers (`Int#`, `Word#`,
    `Char#`, `Float#`, `Double#`, `ByteArray#`, unboxed tuples `(# a, b #)`).
  - Newtypes and bare unboxed types are rejected as structural `foreach`
    pattern-refinement domains.
  - For imported declarations, `NativeDomainShape` (`GHC.Core.TyCon`) runs a
    lazy precheck during interface loading to reject alias-only type-synonym
    cycles and validate domain shapes before allocating local `Id`s.

### 3.4 Retained Constructor Telescopes (`DataCon`)

An algebraic GADT constructor can interleave universal `forall` binders,
existential `forall` binders, class and equality constraints, and visible or
invisible `foreach` fields:

```haskell
MkT :: forall a -> foreach (n :: Nat) -> Vec a n -> T
```

`GHC.Core.DataCon` uses these fields to represent a constructor telescope. A
source GADT can also give its worker leading existential `CoVar`s (see below):

- `dcUnivTyVars`: datatype parameters in datatype declaration order.
- `dcExTyCoVars`: existential type and coercion variables bound before source
  fields. Leading `dcExTyCoVars` and prefix `dcOtherTheta` constraints can
  coexist with late `dcTeleBndrs` on the same constructor.
- `dcOrigArgBinders :: [Maybe Id]` (expanded to worker slots by
  `dataConRepFieldBinders`): optional retained field binders aligned with
  `dcOrigArgTys`. Retained runtime `Id`s live here rather than in `dcExTyCoVars`.
- `dcTeleBndrs :: [ConTeleBndr]`: worker binders interleaved after source
  fields at non-decreasing `ctb_after` positions (`Note [Constructor telescope
  after the fields]` in `GHC.Core.DataCon`). Each `ConTeleBndr { ctb_after,
  ctb_var, ctb_vis }` binds a nominal equality `CoVar`, a post-field class
  dictionary `Id` (`Inferred`), or a late type variable `TyVar` (`Specified` or
  `Required`). Its type or kind can mention prefix type variables, retained
  fields before `ctb_after`, and earlier telescope type variables.
- Worker kind evidence: when an earlier `EqSpec` relates the kinds of later
  index `EqSpec`s, the worker binds the initial homogeneous proofs as
  existential `CoVar`s in `dcExTyCoVars`. A later kind that mentions a refined
  index extends this prefix through the proof for that index. The wrapper
  supplies reflexive proofs in source order (`Note [Kind evidence in GADT
  workers]` in `GHC.Core.DataCon`; `dataConGadtSourceCoercions_maybe` recovers
  the source coercions).
- `dcEqSpec :: [EqSpec]`: trailing equality constraints derived from the
  constructor's return type (for example, `Cmp m (plus m (S z))` elaborates to
  a fresh universal parameter `r` and `r ~# plus m (S z)`). By `Note [The
  dcEqSpec domain invariant]`, the left-hand variables of `dcEqSpec` belong to
  `dcUnivTyVars` and never occur in `dcExTyCoVars` or `dcOtherTheta`.

A result equality can mention a late erased type binder. For example,
`Pack :: foreach (n :: Nat) -> forall a. Vec a n -> Sized a` gives the worker a
fresh universal parameter `r`; the worker binds `a` after `n` and takes
`r ~# a` after the fields.

The boxed equality class `(a :: k) ~~ (b :: l)` is the built-in case. Its worker
is `HEq# :: forall k l (a :: k) (b :: l). forall (ck :: k ~# l). (a |> ck) ~# b => a ~~ b`.
Both coercion variables are homogeneous, and the index field depends on the
existential `ck`. A superclass selector cannot bind `ck` in its result, so
`(~~)` has no ordinary superclass selector (`Note [The HEq# evidence telescope]`
in `GHC.Builtin.WiredIn.Types`).

A late type variable (or a monotype mentioning a late type variable, such as
`AtM :: foreach (n :: Nat) -> forall (i :: Fin n) -> AtM n (Just i)`) can also
refine an index with a different kind: for
`At :: foreach (n :: Nat) -> forall (i :: Fin n) -> At n i`, the worker takes
`c :: m ~# n` followed by `d :: (j |> Fin c) ~# i`; for a non-variable
right-hand side such as `Just i`, the worker casts the right-hand side by the
inverse lifted kind coercion, `d :: m' ~# (Just i |> sym (Maybe (Fin c)))` (both
equalities are homogeneous). The `dcRetainedResultProofs` suffix places both
proofs after `n` and `i`, with a named binder on the first proof because the
second proof refers to it; the interface reader regenerates these binders from
the source `EqSpec`s, and the promoted constructor keeps its source binders and
source result.

Each retained field enters scope over subsequent field types, later
`dcTeleBndrs`, and `dcEqSpec` equations in source order. A retained field that
determines another type stays boxed in one worker slot so its `Id` preserves
`DepFunTy` scope. A strict independent retained field in a positional
constructor without result equalities or a post-field telescope can unpack; the
source telescope keeps the binder, and the boxer can rebuild its value inside a
pattern match (`dcr_field_counts` and `dataConRepTeleBndrs` remap `ctb_after`
from source fields to worker field slots; `Note [Unpacked ordinary fields in
retained constructors]`). When the user quantifier order differs from datatype
parameter order, GHC generates a wrapper that reorders arguments while the
worker quantifies in datatype order. Eligible retained constructors with
telescopes also promote into type constructors via
`promotedRetainedConTelescope` (`dataConHasPromotedRetainedTele` in
`GHC.Core.DataCon`), lifting retained fields and post-field equality constraints
into promoted `TyCon` binders and closed-family branch coercion binders
(`cab_cvs`).

---

## 4. Kinding and Type Well-Formedness (`Γ ⊢ τ : κ`) {#kinding}

All kinding rules operate in `Rel(Γ)` (written `Γ` below when unambiguous).

### 4.1 Variables and Runtime Indices

<div class="rule-group">
  <div class="inference-rule">
    <div class="premises"><span>(a : κ) ∈ Γ</span></div>
    <div class="conclusion">Γ ⊢ a : κ</div>
    <div class="rule-name">(K-TyVar)</div>
  </div>
  <div class="inference-rule">
    <div class="premises"><span>(b :<sub>π</sub> τ) ∈ Γ</span><span>eligible_index(Γ, b)</span><span>τ<sub>b</sub> = varType(b)</span><span>π<sub>b</sub> = idMult(b)</span></div>
    <div class="conclusion">Γ ⊢ TermVarTy b : τ<sub>b</sub></div>
    <div class="rule-name">(K-TermVar)</div>
  </div>
</div>

Side condition `eligible_index(Γ, b)`:

- Either `b` is a named opaque top-level function or value identifier
  (`isNativeNamedOpaqueFunctionId` or `isNativeNamedOpaqueValueId`),
- Or `b` is a local variable in scope with matching `varType` and `idMult` such
  that `isNativeOpaqueValueId b` holds and (`b ∉ let_vars(Γ)` or `π = Many`),
- Or scoped-dictionary mode is enabled and `isNativeClassDictionaryId b` holds.

<div class="rule-group">
  <div class="inference-rule">
    <div class="premises"><span>(f :<sub>π</sub> (τ<sub>dom</sub> →<sub>μ,π'</sub> τ<sub>res</sub>)) ∈ Γ</span><span>isNativeIndexFunctionId(f)</span><span>Γ ⊢ τ : τ<sub>dom</sub></span></div>
    <div class="conclusion">Γ ⊢ TermAppTy f τ : τ<sub>res</sub></div>
    <div class="rule-name">(K-TermApp-Fun)</div>
  </div>
  <div class="inference-rule">
    <div class="premises"><span>(f :<sub>π</sub> (Π<sub>DepFunVisible</sub> (b :<sub>π'</sub> τ<sub>dom</sub>). τ<sub>res</sub>)) ∈ Γ</span><span>isNativeDepFunctionId(f)</span><span>Γ ⊢ τ : τ<sub>dom</sub></span></div>
    <div class="conclusion">Γ ⊢ TermAppTy f τ : τ<sub>res</sub>[b := τ]</div>
    <div class="rule-name">(K-TermApp-Dep)</div>
  </div>
</div>

Curried runtime calls `AppTy (TermAppTy f τ₁) τ₂` are permitted only when the
spine forms a valid native call (`nativeCallSpine_maybe` succeeds).

<div class="rule-group">
  <div class="inference-rule">
    <div class="premises"><span>scoped_dict_mode</span><span>checkScopedSelectorHead(Γ, sel, insts, d) = Just (_, dict_expr, τ<sub>dom</sub>, κ<sub>res</sub>)</span><span>∀i. Γ ⊢ inst<sub>i</sub> : _</span><span>Γ ⊢ dict_expr : _</span><span>Γ ⊢ τ : τ<sub>dom</sub></span><span>Γ ⊢ κ : Type</span><span>κ = κ<sub>res</sub></span></div>
    <div class="conclusion">Γ ⊢ ClassAppTy sel insts (TermVarTy d) τ κ : κ</div>
    <div class="rule-name">(K-ClassApp)</div>
  </div>
</div>

`ClassAppTy` requires the dictionary operand to be a scoped `TermVarTy d`
variable in scope (`isNativeClassDictionaryId`), while the value operand `τ`
can be any well-kinded type of kind `τ_dom` (including variables, promoted
constructors, and nested index expressions). The standalone variable-operand
helper `checkScopedSelectorShape` remains for cases where the operand must be a
`TermVarTy`.

### 4.2 Constructors, Application, Arrows, and Quantifiers

<div class="rule-group">
  <div class="inference-rule">
    <div class="premises"><span>tyConKind(T) = κ₀</span><span>Γ ⊢<sub>app</sub> κ₀ @ [τ₁, ..., τ<sub>n</sub>] ~> κ</span><span>(T not saturated FunTy; synonyms/families satisfy arity)</span></div>
    <div class="conclusion">Γ ⊢ T τ₁ ... τ<sub>n</sub> : κ</div>
    <div class="rule-name">(K-TyConApp)</div>
  </div>
  <div class="inference-rule">
    <div class="premises"><span>Γ ⊢ τ₁ : κ₁</span><span>Γ ⊢<sub>app</sub> κ₁ @ [τ₂] ~> κ</span><span>τ₁ ≠ TyConApp _ _</span><span>τ₁ ≠ TermVarTy f</span></div>
    <div class="conclusion">Γ ⊢ τ₁ τ₂ : κ</div>
    <div class="rule-name">(K-App)</div>
  </div>
</div>

Here `Γ ⊢_app κ_fun @ [τ₁, ..., τ_n] ~> κ_res` instantiates `ForAllTy` and
`FunTy` kind binders left-to-right via `lintApp` (Section 7). `DepFunTy`
binders cannot appear inside a type-level application spine.

<div class="rule-group">
  <div class="inference-rule">
    <div class="premises"><span>Γ ⊢ τ₁ : TYPE/CONSTRAINT r₁</span><span>Γ ⊢ τ₂ : TYPE/CONSTRAINT r₂</span><span>Γ ⊢ μ : Matchability</span><span>Γ ⊢ π : Multiplicity</span><span>lintArrow(af, μ, τ₁, τ₂, π)</span></div>
    <div class="conclusion">Γ ⊢ FunTy af μ π τ₁ τ₂ : κ<sub>res</sub></div>
    <div class="rule-name">(K-Fun)</div>
  </div>
  <div class="inference-rule">
    <div class="premises"><span>Γ ⊢ μ : Matchability</span><span>Γ ⊢ κ : TYPE/CONSTRAINT r</span><span>Γ, a : κ ⊢ τ : κ<sub>body</sub></span><span>(a ∉ fv(κ<sub>body</sub>); CoVar/U guards)</span></div>
    <div class="conclusion">Γ ⊢ ForAllTy μ (a :<sub>vf</sub> κ) τ : κ<sub>body</sub></div>
    <div class="rule-name">(K-ForAll)</div>
  </div>
</div>

In `(K-Fun)`, `κ_res = Type` when `af ∈ {FTF_T_T, FTF_C_T}` and
`κ_res = Constraint` when `af ∈ {FTF_T_C, FTF_C_C}`. In `(K-ForAll)`, if `a`
is a `CoVar`, `vf` must be a Core `TyLam` flag and `μ = U` implies `a ∈ fv(τ)`.

Matchability defaults (`GHC.Matchability`, Proposal `#242`):

- Ordinary value arrows default to `U` (`Unmatchable`).
- Datatype and class constructor kind arrows default to `M` (`Matchable`).
- Type synonym and type family arity prefixes use `U` while preserving the
  declared result kind.
- Runtime type and coercion lambdas require `U`; generative datatype and class
  quantifiers use `M`.

### 4.3 Dependent Functions, Scoped Dictionaries, and Existentials

<div class="rule-group">
  <div class="inference-rule">
    <div class="premises"><span>isNativeOpaqueValueId(b)</span><span>(vd = DepFunInvisible ∨ b ∈ fv(τ₂))</span><span>Γ ⊢ τ₁ : Type</span><span>Γ ⊢ π : Multiplicity</span><span>Γ, b :<sub>π</sub> τ₁ ⊢ τ₂ : Type</span></div>
    <div class="conclusion">Γ ⊢ DepFunTy vd (b :<sub>π</sub> τ₁) τ₂ : Type</div>
    <div class="rule-name">(K-DepFun)</div>
  </div>
  <div class="inference-rule">
    <div class="premises"><span>scoped_dict_mode</span><span>isNativeClassDictionaryId(d)</span><span>Γ ⊢ τ₁ : Constraint</span><span>Γ, d :<sub>dict</sub> τ₁ ⊢ τ₂ : Type</span></div>
    <div class="conclusion">Γ ⊢ DepDictTy (d : τ₁) τ₂ : Type</div>
    <div class="rule-name">(K-DepDict)</div>
  </div>
  <div class="inference-rule">
    <div class="premises"><span>isTyVar(a)</span><span>Γ ⊢ κ : Type</span><span>Γ, a : κ ⊢ τ : Type</span></div>
    <div class="conclusion">Γ ⊢ ExistsTy ef (a : κ) τ : Type</div>
    <div class="rule-name">(K-Exists)</div>
  </div>
</div>

Canonicalization invariant for `mkDepFunTy` / `mkDepFunTyWithVis`:

- Every visible `DepFunVisible` binder with `b ∉ fv(τ₂)` canonicalizes to an
  unmatchable ordinary visible arrow `FunTy FTF_T_T U (idMult b) τ₁ τ₂`,
  regardless of multiplicity (including `%1`). `GHC.Core.Lint` rejects any
  vacuous visible `DepFunTy`.
- Only invisible `DepFunInvisible` binders preserve vacuous `DepFunTy`, so
  visibility coercions retain binder structure (an invisible `FunTy` represents
  a predicate argument and cannot represent a retained value binder).

### 4.4 Literals, Kind Casts, and Coercion Types

<div class="rule-group">
  <div class="inference-rule">
    <div class="premises"><span>lit has built-in kind κ<sub>lit</sub> (Nat, Symbol, Char, Int#, Word#, ByteArray#, Float#, Double#)</span></div>
    <div class="conclusion">Γ ⊢ lit : κ<sub>lit</sub></div>
    <div class="rule-name">(K-Lit)</div>
  </div>
  <div class="inference-rule">
    <div class="premises"><span>Γ ⊢ τ : κ₁</span><span>Γ ⊢ γ : κ₁ ~<sub>N</sub> κ₂</span><span>Γ ⊢ κ₂ : Type</span></div>
    <div class="conclusion">Γ ⊢ τ |&gt; γ : κ₂</div>
    <div class="rule-name">(K-Cast)</div>
  </div>
  <div class="inference-rule">
    <div class="premises"><span>Γ ⊢ γ : τ₁ ~<sub>ρ</sub> τ₂</span><span>Γ ⊢ τ₁ : κ</span><span>Γ ⊢ τ₂ : κ</span></div>
    <div class="conclusion">Γ ⊢ CoercionTy γ : (τ₁ ~<sub>ρ</sub># τ₂)</div>
    <div class="rule-name">(K-Coercion)</div>
  </div>
</div>

`TyLit` in `GHC.Core.TyCo.Rep` comprises `NumTyLit` (`Nat`), `StrTyLit`
(`Symbol`), `CharTyLit` (`Char`), `IntPrimTyLit` (`Int#`), `WordPrimTyLit`
(`Word#`), `BigNatPrimTyLit` (`ByteArray#` / `BigNat#`, backing promoted
`Integer` and `Natural` payloads), `FloatPrimTyLit` (`Float#`, IEEE-754
binary32 `Word32` bit pattern), and `DoublePrimTyLit` (`Double#`, IEEE-754
binary64 `Word64` bit pattern).

---

## 5. Homogeneous Coercion Typing (`Γ ⊢ γ : τ₁ ~_ρ τ₂`) {#coercions}

### 5.1 Homogeneous Primitive Equality Types (GHC `#17368`)

Dependent Core uses homogeneous primitive equality type constructors
(`GHC.Builtin.WiredIn.Prim`):

```text
(~#)  :: forall k. k -> k -> CONSTRAINT ZeroBitRep    -- Nominal          (roles: [N, N, N])
(~R#) :: forall k. k -> k -> CONSTRAINT ZeroBitRep    -- Representational (roles: [N, R, R])
(~P#) :: forall k. k -> k -> CONSTRAINT ZeroBitRep    -- Phantom          (roles: [N, P, P])
```

Key invariants:

- Every `CoVar` in Core binds a homogeneous equality `τ₁ ~_ρ# τ₂` where
  `typeKind τ₁ = typeKind τ₂ = κ`.
- Every `Coercion` expression in Core (`Expr.Coercion γ`) has equal endpoint
  kinds (`typeKind τ₁ = typeKind τ₂`).
- Internal coercion AST constructors (`GRefl`, `KindCo`, `ForAllCo`,
  `CoercionHole`) can still carry heterogeneous intermediate coercions during
  coercion construction and typechecking. Whenever a coercion is abstracted as
  a `CoVar` or placed in a Core `Coercion` expression, heterogeneous endpoints
  are split into a kind coercion `γ_κ : κ₁ ~_N κ₂` paired with a homogeneous
  cast coercion `(τ₁ |> γ_κ) ~_ρ τ₂`.
- `SelTyCon` indices on `(~#)`, `(~R#)`, and `(~P#)` are `0` (shared kind `k`),
  `1` (left endpoint), and `2` (right endpoint).

We write `Γ ⊢ γ : τ₁ ~_ρ τ₂` for the general coercion judgment (allowing
heterogeneous intermediate endpoints `τ₁ : κ₁` and `τ₂ : κ₂` related by
`KindCo γ : κ₁ ~_N κ₂`), and `Γ ⊢_hom γ : τ₁ ~_ρ τ₂` when `κ₁ = κ₂`.

### 5.2 Core Coercion Formation Rules

#### Reflexivity, Variables, Symmetry, Transitivity, Subtyping, and Kind Extraction

<div class="rule-group">
  <div class="inference-rule">
    <div class="premises"><span>Γ ⊢ τ : κ</span></div>
    <div class="conclusion">Γ ⊢ Refl τ : τ ~<sub>N</sub> τ</div>
    <div class="rule-name">(C-Refl)</div>
  </div>
  <div class="inference-rule">
    <div class="premises"><span>Γ ⊢ τ : κ₁</span><span>Γ ⊢ γ<sub>κ</sub> : κ₁ ~<sub>N</sub> κ₂</span></div>
    <div class="conclusion">Γ ⊢ GRefl ρ τ (MCo γ<sub>κ</sub>) : τ ~<sub>ρ</sub> (τ |&gt; γ<sub>κ</sub>)</div>
    <div class="rule-name">(C-GRefl)</div>
  </div>
  <div class="inference-rule">
    <div class="premises"><span>(c : τ₁ ~<sub>ρ</sub># τ₂) ∈ Γ</span></div>
    <div class="conclusion">Γ ⊢ CoVarCo c : τ₁ ~<sub>ρ</sub> τ₂</div>
    <div class="rule-name">(C-CoVar)</div>
  </div>
  <div class="inference-rule">
    <div class="premises"><span>Γ ⊢ γ : τ₁ ~<sub>ρ</sub> τ₂</span></div>
    <div class="conclusion">Γ ⊢ SymCo γ : τ₂ ~<sub>ρ</sub> τ₁</div>
    <div class="rule-name">(C-Sym)</div>
  </div>
  <div class="inference-rule">
    <div class="premises"><span>Γ ⊢ γ₁ : τ₁ ~<sub>ρ</sub> τ₂</span><span>Γ ⊢ γ₂ : τ₂ ~<sub>ρ</sub> τ₃</span></div>
    <div class="conclusion">Γ ⊢ TransCo γ₁ γ₂ : τ₁ ~<sub>ρ</sub> τ₃</div>
    <div class="rule-name">(C-Trans)</div>
  </div>
  <div class="inference-rule">
    <div class="premises"><span>Γ ⊢ γ : τ₁ ~<sub>N</sub> τ₂</span></div>
    <div class="conclusion">Γ ⊢ SubCo γ : τ₁ ~<sub>R</sub> τ₂</div>
    <div class="rule-name">(C-Sub)</div>
  </div>
  <div class="inference-rule">
    <div class="premises"><span>Γ ⊢ γ : τ₁ ~<sub>ρ</sub> τ₂</span><span>Γ ⊢ τ₁ : κ₁</span><span>Γ ⊢ τ₂ : κ₂</span></div>
    <div class="conclusion">Γ ⊢ KindCo γ : κ₁ ~<sub>N</sub> κ₂</div>
    <div class="rule-name">(C-Kind)</div>
  </div>
</div>

When `mγ = MRefl`, `GRefl ρ τ MRefl` has type `τ ~_ρ τ`.

#### Structural Congruence Rules

<div class="rule-group">
  <div class="inference-rule">
    <div class="premises"><span>∀i. Γ ⊢ γ<sub>i</sub> : τ<sub>i</sub> ~<sub>ρ<sub>i</sub></sub> σ<sub>i</sub></span><span>ρ<sub>i</sub> = tyConRole(ρ, T, i)</span><span>Γ ⊢ T τ₁...τ<sub>n</sub> : κ₁</span><span>Γ ⊢ T σ₁...σ<sub>n</sub> : κ₂</span></div>
    <div class="conclusion">Γ ⊢ TyConAppCo ρ T [γ₁, ..., γ<sub>n</sub>] : (T τ₁...τ<sub>n</sub>) ~<sub>ρ</sub> (T σ₁...σ<sub>n</sub>)</div>
    <div class="rule-name">(C-TyConApp)</div>
  </div>
  <div class="inference-rule">
    <div class="premises"><span>Γ ⊢ γ₁ : τ₁ ~<sub>ρ</sub> σ₁</span><span>Γ ⊢ γ₂ : τ₂ ~<sub>ρ₂</sub> σ₂</span><span>(ρ = P ⇒ ρ₂ ∈ {N,P}; else ρ₂ = N)</span><span>γ₁ ≠ TyConAppCo _ _ _</span></div>
    <div class="conclusion">Γ ⊢ AppCo γ₁ γ₂ : (τ₁ τ₂) ~<sub>ρ</sub> (σ₁ σ₂)</div>
    <div class="rule-name">(C-App)</div>
  </div>
  <div class="inference-rule">
    <div class="premises"><span>(f :<sub>π</sub> (τ<sub>dom</sub> → τ<sub>res</sub>)) ∈ Γ</span><span>isNativeIndexFunctionId(f)</span><span>Γ ⊢ γ : τ₁ ~<sub>N</sub> τ₂</span><span>Γ ⊢ τ₁, τ₂ : τ<sub>dom</sub></span></div>
    <div class="conclusion">Γ ⊢ TermAppCo f γ : (TermAppTy f τ₁) ~<sub>N</sub> (TermAppTy f τ₂)</div>
    <div class="rule-name">(C-TermApp)</div>
  </div>
  <div class="inference-rule">
    <div class="premises"><span>Γ ⊢ γ₁ : τ₁ ~<sub>ρ</sub> σ₁</span><span>Γ ⊢ γ₂ : τ₂ ~<sub>ρ</sub> σ₂</span><span>Γ ⊢ γ<sub>μ</sub> : μ₁ ~<sub>ρ<sub>m</sub></sub> μ₂</span><span>Γ ⊢ γ<sub>π</sub> : π₁ ~<sub>ρ<sub>m</sub></sub> π₂</span><span>(ρ<sub>m</sub> = P if ρ = P, else N)</span></div>
    <div class="conclusion">Γ ⊢ FunCo ρ af₁ af₂ γ<sub>μ</sub> γ<sub>π</sub> γ₁ γ₂ : (FunTy af₁ μ₁ π₁ τ₁ τ₂) ~<sub>ρ</sub> (FunTy af₂ μ₂ π₂ σ₁ σ₂)</div>
    <div class="rule-name">(C-Fun)</div>
  </div>
</div>

In `(C-TyConApp)`, `T` must not be a saturated `FunTy` or saturated
`TypeSynonym`. In `(C-App)` and `(C-Fun)`, both endpoint types must be
well-kinded.

#### Quantifier and Dependent-Function Congruence

<div class="rule-group">
  <div class="inference-rule">
    <div class="premises"><span>Γ ⊢ γ<sub>μ</sub> : μ₁ ~<sub>N</sub> μ₂</span><span>Γ ⊢ mγ<sub>κ</sub> : κ₁ ~<sub>N</sub> κ₂</span><span>Γ, a : κ₁ ⊢ γ<sub>body</sub> : τ₁ ~<sub>ρ</sub> τ₂</span><span>(ρ = N ⇒ eqForAllVis(vf₁, vf₂))</span></div>
    <div class="conclusion">Γ ⊢ ForAllCo vf₁ vf₂ γ<sub>μ</sub> (a : mγ<sub>κ</sub>) γ<sub>body</sub> : (ForAllTy μ₁ (a :<sub>vf₁</sub> κ₁) τ₁) ~<sub>ρ</sub> (ForAllTy μ₂ (a :<sub>vf₂</sub> κ₂) τ₂[a := a |&gt; SymCo mγ<sub>κ</sub>])</div>
    <div class="rule-name">(C-ForAll)</div>
  </div>
  <div class="inference-rule">
    <div class="premises"><span>isNativeOpaqueValueId(b)</span><span>Γ ⊢ mγ<sub>dom</sub> : τ<sub>dom1</sub> ~<sub>N</sub> τ<sub>dom2</sub></span><span>Γ, b :<sub>π</sub> τ<sub>dom1</sub> ⊢ γ<sub>body</sub> : τ₁ ~<sub>ρ</sub> τ₂</span><span>(ρ = N ⇒ eqDepFunVis(vd₁, vd₂))</span></div>
    <div class="conclusion">Γ ⊢ DepFunCo vd₁ vd₂ b mγ<sub>dom</sub> γ<sub>body</sub> : (DepFunTy vd₁ (b :<sub>π</sub> τ<sub>dom1</sub>) τ₁) ~<sub>ρ</sub> (DepFunTy vd₂ (b' :<sub>π</sub> τ<sub>dom2</sub>) τ₂[b := b' |&gt; SymCo mγ<sub>dom</sub>])</div>
    <div class="rule-name">(C-DepFun)</div>
  </div>
</div>

In `(C-ForAll)`, if `a` is a `CoVar`, `vf₁` and `vf₂` are Core `TyLam` flags
and `a` occurs only inside `Refl`/`GRefl` of `γ_body`. In `(C-DepFun)`, a
non-`MRefl` domain coercion `δ` must satisfy
`isNativeIndexDomainConversion(τ_dom1, τ_dom2)`, and both `τ₁` and `τ₂` must
have kind `Type`. The Haskell type is `DepFunTyFlag`: as a pattern,
`DepFunInvisible` matches both `DepFunInvisibleSpec` forms; as an expression,
`DepFunInvisible` builds `DepFunInvisibleSpec SpecifiedSpec`, and
`DepFunInferred` is `DepFunInvisibleSpec InferredSpec`. `eqDepFunVis` equates
the two invisible forms, so the rules treat them as one `DepFunInvisible`,
while the interface type `trRetVis` keeps all three values (`Required`,
`Specified`, and `Inferred`). A representational `DepFunCo` with `vd₁ ≠ vd₂`
converts between `DepFunVisible` (`foreach ->`) and `DepFunInvisible`
(`foreach .`) without allocating a wrapper lambda at runtime.

#### Decomposition and Instantiation Rules

<div class="rule-group">
  <div class="inference-rule">
    <div class="premises"><span>Γ ⊢ γ : (T τ₁...τ<sub>n</sub>) ~<sub>ρ</sub> (T σ₁...σ<sub>n</sub>)</span><span>isInjectiveTyCon(T, ρ)</span><span>0 ≤ i &lt; n</span><span>ρ<sub>i</sub> = tyConRole(ρ, T, i)</span></div>
    <div class="conclusion">Γ ⊢ SelCo (SelTyCon i ρ<sub>i</sub>) γ : τ<sub>i</sub> ~<sub>ρ<sub>i</sub></sub> σ<sub>i</sub></div>
    <div class="rule-name">(C-Sel-TyCon)</div>
  </div>
  <div class="inference-rule">
    <div class="premises"><span>Γ ⊢ γ : (FunTy af₁ μ₁ π₁ τ₁ τ₂) ~<sub>ρ</sub> (FunTy af₂ μ₂ π₂ σ₁ σ₂)</span></div>
    <div class="conclusion">SelMatch : μ₁ ~<sub>ρ<sub>m</sub></sub> μ₂ &nbsp;|&nbsp; SelMult : π₁ ~<sub>ρ<sub>m</sub></sub> π₂ &nbsp;|&nbsp; SelArg : τ₁ ~<sub>ρ</sub> σ₁ &nbsp;|&nbsp; SelRes : τ₂ ~<sub>ρ</sub> σ₂</div>
    <div class="rule-name">(C-Sel-Fun)</div>
  </div>
  <div class="inference-rule">
    <div class="premises"><span>Γ ⊢ γ : (ForAllTy μ₁ (a : κ₁) τ₁) ~<sub>ρ</sub> (ForAllTy μ₂ (b : κ₂) τ₂)</span><span>ρ ≠ P</span><span>(same binder sort)</span></div>
    <div class="conclusion">SelFAMatch : μ₁ ~<sub>N</sub> μ₂ &nbsp;|&nbsp; SelKind : κ₁ ~<sub>N</sub> κ₂</div>
    <div class="rule-name">(C-Sel-ForAll)</div>
  </div>
  <div class="inference-rule">
    <div class="premises"><span>Γ ⊢ γ : (f τ) ~<sub>N</sub> (g σ)</span><span>isMatchableFunTy(typeKind(f))</span><span>isMatchableFunTy(typeKind(g))</span></div>
    <div class="conclusion">Γ ⊢ LRCo CLeft γ : f ~<sub>N</sub> g &nbsp;&nbsp;|&nbsp;&nbsp; Γ ⊢ LRCo CRight γ : τ ~<sub>N</sub> σ</div>
    <div class="rule-name">(C-LR)</div>
  </div>
  <div class="inference-rule">
    <div class="premises"><span>Γ ⊢ γ : (ForAllTy μ₁ (a : κ₁) τ₁) ~<sub>ρ</sub> (ForAllTy μ₂ (b : κ₂) τ₂)</span><span>Γ ⊢ γ<sub>arg</sub> : σ₁ ~<sub>N</sub> σ₂</span><span>Γ ⊢ σ₁ : κ₁</span><span>Γ ⊢ σ₂ : κ₂</span></div>
    <div class="conclusion">Γ ⊢ InstCo γ γ<sub>arg</sub> : τ₁[a := σ₁] ~<sub>ρ</sub> τ₂[b := σ₂]</div>
    <div class="rule-name">(C-Inst)</div>
  </div>
</div>

Decomposition via `LRCo` requires matchability `M` on both function kinds
(`isMatchableFunTy`). Forward congruence (`AppCo`) applies to both `M` and `U`.

#### Axiom and Universal Coercions

<div class="rule-group">
  <div class="inference-rule">
    <div class="premises"><span>∀i. Γ ⊢ γ<sub>i</sub> : τ<sub>i</sub> ~<sub>ρ<sub>i</sub></sub> σ<sub>i</sub></span><span>[ρ₁,...,ρ<sub>n</sub>] = coAxiomRuleArgRoles(ax)</span><span>ax proves (τ<sub>L</sub>, τ<sub>R</sub>) at ρ</span></div>
    <div class="conclusion">Γ ⊢ AxiomCo ax [γ₁, ..., γ<sub>n</sub>] : τ<sub>L</sub> ~<sub>ρ</sub> τ<sub>R</sub></div>
    <div class="rule-name">(C-Axiom)</div>
  </div>
  <div class="inference-rule">
    <div class="premises"><span>Γ ⊢ τ₁ : κ₁</span><span>Γ ⊢ τ₂ : κ₂</span><span>∀j. Γ ⊢ γ<sub>dep,j</sub> : _ ~<sub>N</sub> _</span><span>prov admits ρ</span></div>
    <div class="conclusion">Γ ⊢ UnivCo prov ρ [γ<sub>dep</sub>...] τ₁ τ₂ : τ₁ ~<sub>ρ</sub> τ₂</div>
    <div class="rule-name">(C-Univ)</div>
  </div>
</div>

The premise "`ax` proves" depends on the form of `CoAxiomRule`. `lintCoercion`
checks each argument role against `coAxiomRuleArgRoles`, then checks:

- `BuiltInFamRew`: `bifrw_proves` returns `Just` for the argument types.
- `BuiltInFamInj`: one argument, and `bifinj_proves` returns `Just`.
- `BuiltInRule`: `proves` returns `Just` (for `FromNaturalNum`,
  `validFromNaturalNumStepWithPlatform` checks the target platform).
- `UnbranchedAxiom` and `BranchedAxiom`: the branch index is in range and
  `lintBranch` validates the branch against the argument types.

In `(C-Univ)`, `lintCoercion` enforces the role for `PhantomProv` (`P`) and
`CanonicalProv` (`R`). The provenances are `PhantomProv`, `ProofIrrelProv`,
`PluginProv`, `SubMultProv`, `ZappedProv`, and `CanonicalProv`. `ProofIrrelProv`
relates two `Coercion` types of equal kind at role `N` or `R` (checked by Lint
for type-evaluation plugin evidence). `SubMultProv`, `CanonicalProv`, and
`ZappedProv` are compiler-only provenances; type-evaluation plugin evidence can
contain them only when they match compiler evidence in scope
(`matchesCompilerUnivCo`).

### 5.3 Built-In Coercion Rules (`GHC.Builtin.CoercionRules`)

Interface-serializable built-in `CoAxiomRule`s extend `AxiomCo` for dependent
constructs:

| Rule name | Role | Purpose |
| :--- | :--- | :--- |
| `NominalExistsCo` / `RepresentationalExistsCo` (explicit &amp; implicit) | `N` / `R` | Lifts a `ForAllCo` between `ForAllTy U a τ₁` and `ForAllTy U a τ₂` to equality between `ExistsTy ef a τ₁` and `ExistsTy ef a τ₂`. |
| `MatchableAppProjection` (`CLeft` / `CRight`) | `N` | Projects the head or argument from a nominal equality between matchable applications when saved head/argument evidence witnesses the split. |
| `ClassAppMethod` | `N` | Reduces a ground `ClassAppTy sel insts (TermVarTy d) op κ` to the certified `SourceTable` family application of the resolved class instance method. |
| `ClassAppSuper` | `N` | Equates two `ClassAppTy` indices whose dictionary variables stand in a direct superclass-to-subclass relation for the same class instance and operand. |
| `ClassAppCong` | `N` | Proves nominal operand congruence `ClassAppTy sel insts (TermVarTy d) op₁ κ ~_N ClassAppTy sel insts (TermVarTy d) op₂ κ` from `op₁ ~_N op₂` (`GHC.Core.Coercion.classAppCongRule` / `mkClassAppCongCo`). |
| `ScopedSigmaClosure` / `ScopedLambdaClosure` | `N` | Proves nominal equality between defunctionalized higher-order closure representations capturing scoped variables. |
| `ScopedLambdaEta` | `N` | Proves nominal equality for certified eta-equivalent scoped closure representations. |
| `ScopedCaseTree` | `N` | Proves nominal equality between equivalent certified case-tree representations. |
| `FromNaturalNum` | `N` | Proves one platform-exact nominal reduction step of `FromNatural` on built-in numeric types (`Int`, `Word`, `Integer`) and certified Peano natural types (`proveFromNaturalNum` and `validFromNaturalNumStepWithPlatform`, checked by `GHC.Core.Lint`). |
| `BoxedPairReconstruction` | `N` | Reconstructs a promoted boxed pair `'((fst p), (snd p)) ~# p` for certified boxed-pair projections. |
| `typeNatCoAxiomRules` | `N` | Built-in arithmetic identities over `GHC.TypeNats`. |

### 5.4 Scoped Family Normalization Beneath `DepFunTy`

The constraint solver and `tcRewriteFamilyAxioms` reduce top-level closed and
open type-family axioms beneath `DepFunTy` binders at Nominal and
Representational roles (`mkDepFunRedn`), leaving stuck applications neutral:

- Normalization beneath a `DepFunTy` binder excludes ambient local Given
  equalities and solver plugins so rewriting never captures an out-of-scope
  coercion variable.
- Normalization never performs general function eta-expansion (preserving
  `seq (\x -> bottom) True` versus `seq bottom True`).
- After rewriting both endpoints, the canonicalizer checks alpha-equivalence of
  `DepFunTy`, `ExistsTy`, `TermVarTy`, `TermAppTy`, and `ClassAppTy` by
  reflexivity.

---

## 6. Expression Typing and Graded Usage (`Γ ⊢ e : τ | Δ`) {#typing}

Expression typing tracks a usage environment `Δ` (`UsageEnv`) mapping each
runtime variable in scope to its runtime usage multiplicity (`0`, `1`, `Many`,
or a multiplicity expression). Following GraD:

- Type and coercion occurrences (`Type τ`, `Coercion γ`, `TermVarTy b`,
  `TermAppTy f arg`, `ClassAppTy`, and cast coercions) contribute `0` usage
  (`zeroUE`).
- Term-level occurrences consume `1` unit of the variable's usage, scaled by
  the binder's declared multiplicity `π` at application and `case` sites.
- Sub-usage checking (`Δ(x) ⊆ π`) ensures that a `%1` binder is used linearly
  at runtime even when it appears zero or many times inside dependent types and
  coercions.

### 6.1 Variables, Literals, Coercions, and Casts

<div class="rule-group">
  <div class="inference-rule">
    <div class="premises"><span>(x :<sub>π</sub> τ) ∈ Γ</span><span>isNonCoVarId(x)</span><span>(not a type-data constructor)</span></div>
    <div class="conclusion">Γ ⊢ x : τ | { x ↦ 1 }</div>
    <div class="rule-name">(T-Var)</div>
  </div>
  <div class="inference-rule">
    <div class="premises"><span>lit has type τ<sub>lit</sub></span></div>
    <div class="conclusion">Γ ⊢ Lit lit : τ<sub>lit</sub> | ∅</div>
    <div class="rule-name">(T-Lit)</div>
  </div>
  <div class="inference-rule">
    <div class="premises"><span>Γ ⊢<sub>hom</sub> γ : τ₁ ~<sub>ρ</sub> τ₂</span></div>
    <div class="conclusion">Γ ⊢ Coercion γ : (τ₁ ~<sub>ρ</sub># τ₂) | ∅</div>
    <div class="rule-name">(T-Coercion)</div>
  </div>
  <div class="inference-rule">
    <div class="premises"><span>Γ ⊢ e : τ₁ | Δ</span><span>Γ ⊢ γ : τ₁ ~<sub>R</sub> τ₂</span><span>Rel(Γ) ⊢ τ₂ : TYPE r</span></div>
    <div class="conclusion">Γ ⊢ e |&gt; γ : τ₂ | Δ</div>
    <div class="rule-name">(T-Cast)</div>
  </div>
</div>

### 6.2 Abstractions (`Lam`)

<div class="rule-group">
  <div class="inference-rule">
    <div class="premises"><span>Rel(Γ) ⊢ κ : TYPE/CONSTRAINT r</span><span>Γ, a : κ ⊢ e : τ | Δ</span></div>
    <div class="conclusion">Γ ⊢ λ(a : κ). e : ForAllTy U (a :<sub>Inferred</sub> κ) τ | Δ</div>
    <div class="rule-name">(T-Lam-Ty)</div>
  </div>
  <div class="inference-rule">
    <div class="premises"><span>Rel(Γ) ⊢ τ₁, τ₂ : κ</span><span>Γ, c : τ₁ ~<sub>ρ</sub># τ₂ ⊢ e : τ | Δ</span></div>
    <div class="conclusion">Γ ⊢ λ(c : τ₁ ~<sub>ρ</sub># τ₂). e : ForAllTy U (c :<sub>Inferred</sub> (τ₁ ~<sub>ρ</sub># τ₂)) τ | Δ</div>
    <div class="rule-name">(T-Lam-Co)</div>
  </div>
  <div class="inference-rule">
    <div class="premises"><span>Rel(Γ) ⊢ τ₁ : TYPE r</span><span>Γ, x :<sub>π</sub> τ₁ ⊢ e : τ₂ | Δ</span><span>x ∉ fv(τ₂)</span><span>Δ(x) ⊆ π</span></div>
    <div class="conclusion">Γ ⊢ λ(x :<sub>π</sub> τ₁). e : FunTy FTF_T_T U π τ₁ τ₂ | Δ \ x</div>
    <div class="rule-name">(T-Lam-Val)</div>
  </div>
  <div class="inference-rule">
    <div class="premises"><span>isNativeOpaqueValueId(b)</span><span>Rel(Γ) ⊢ τ₁ : Type</span><span>Γ, b :<sub>π</sub> τ₁ ⊢ e : τ₂ | Δ</span><span>b ∈ fv(τ₂)</span><span>Rel(Γ), b :<sub>π</sub> τ₁ ⊢ τ₂ : Type</span><span>Δ(b) ⊆ π</span></div>
    <div class="conclusion">Γ ⊢ λ(b :<sub>π</sub> τ₁). e : DepFunTy DepFunVisible (b :<sub>π</sub> τ₁) τ₂ | Δ \ b</div>
    <div class="rule-name">(T-Lam-DepFun)</div>
  </div>
  <div class="inference-rule">
    <div class="premises"><span>scoped_dict_mode</span><span>isNativeClassDictionaryId(d)</span><span>Rel(Γ) ⊢ τ₁ : Constraint</span><span>Γ, d :<sub>dict</sub> τ₁ ⊢ e : τ₂ | Δ</span><span>d ∈ fv(τ₂)</span><span>Rel(Γ), d :<sub>dict</sub> τ₁ ⊢ τ₂ : Type</span></div>
    <div class="conclusion">Γ ⊢ λ(d : τ₁). e : DepDictTy (d : τ₁) τ₂ | Δ \ d</div>
    <div class="rule-name">(T-Lam-DepDict)</div>
  </div>
</div>

Value lambdas whose binder occurs free in the result type produce a visible
`DepFunTy` (or `DepDictTy` for scoped dictionaries). An invisible
`DepFunInvisible` type is introduced by casting a visible `DepFunTy` with a
representational visibility `DepFunCo`.

### 6.3 Applications (`App`)

<div class="rule-group">
  <div class="inference-rule">
    <div class="premises"><span>Γ ⊢ e : ForAllTy μ (a : κ) τ | Δ</span><span>Rel(Γ) ⊢ σ : κ</span><span>σ ≠ CoercionTy _</span></div>
    <div class="conclusion">Γ ⊢ e (Type σ) : τ[a := σ] | Δ</div>
    <div class="rule-name">(T-App-Ty)</div>
  </div>
  <div class="inference-rule">
    <div class="premises"><span>Γ ⊢ e : ForAllTy μ (c : τ₁ ~<sub>ρ</sub># τ₂) τ | Δ</span><span>Γ ⊢<sub>hom</sub> γ : τ₁ ~<sub>ρ</sub> τ₂</span></div>
    <div class="conclusion">Γ ⊢ e (Coercion γ) : τ[c := γ] | Δ</div>
    <div class="rule-name">(T-App-Co)</div>
  </div>
  <div class="inference-rule">
    <div class="premises"><span>Γ ⊢ e₁ : FunTy af μ π τ₁ τ₂ | Δ₁</span><span>Γ ⊢ e₂ : τ₁ | Δ₂</span></div>
    <div class="conclusion">Γ ⊢ e₁ e₂ : τ₂ | Δ₁ + π · Δ₂</div>
    <div class="rule-name">(T-App-Val)</div>
  </div>
  <div class="inference-rule">
    <div class="premises"><span>Γ ⊢ e₁ : DepFunTy vd (b :<sub>π</sub> τ₁) τ₂ | Δ₁</span><span>Γ ⊢ e₂ : τ₁ | Δ₂</span><span>admissible_retained_arg(Γ, b, τ₂, e₂) = idx</span></div>
    <div class="conclusion">Γ ⊢ e₁ e₂ : τ₂[b := idx] | Δ₁ + π · Δ₂</div>
    <div class="rule-name">(T-App-DepFun)</div>
  </div>
  <div class="inference-rule">
    <div class="premises"><span>scoped_dict_mode</span><span>Γ ⊢ e₁ : DepDictTy (d : τ₁) τ₂ | Δ₁</span><span>e₂ = Var d'</span><span>isNativeClassDictionaryId(d')</span><span>Γ ⊢ d' : τ₁ | Δ₂</span></div>
    <div class="conclusion">Γ ⊢ e₁ (Var d') : τ₂[d := TermVarTy d'] | Δ₁ + Many · Δ₂</div>
    <div class="rule-name">(T-App-DepDict)</div>
  </div>
</div>

Retained argument admissibility (`admissible_retained_arg`, enforced by
`lintRetainedArgument`):

- If `b ∉ fv(τ₂)` (vacuous retained binder), any well-typed `e₂` is admissible
  and substitution is a no-op.
- If `b` is a function-valued retained binder (`isNativeIndexFunctionId b`),
  `e₂` must denote an admissible function index
  (`nativeIndexFunctionArgIndex e₂ = Just idx` with `typeKind idx = τ₁`), and
  any certified source-table head must match the binding in scope.
- Otherwise (`isNativeOpaqueValueId b`), `e₂` must yield a canonical index
  (`retainedArgIndex e₂ = Just idx`), which covers lexical variables
  (`TermVarTy`), promoted data constructor trees (`TyConApp`), certified
  `SourceTable` calls, and casts/ticks around them, with every source-table
  owner matching its in-scope binding.
- Computed retained arguments that do not directly have a canonical index are
  ANF-bound before application (with a `DEFAULT [cv]` alias coercion when
  needed).

### 6.4 Let Bindings (`Let`)

<div class="rule-group">
  <div class="inference-rule">
    <div class="premises"><span>Rel(Γ) ⊢ σ : κ</span><span>Γ, a : κ ⊢ e : τ | Δ</span><span>a ∉ fv(τ)</span></div>
    <div class="conclusion">Γ ⊢ let a = Type σ in e : τ | Δ</div>
    <div class="rule-name">(T-Let-Ty)</div>
  </div>
  <div class="inference-rule">
    <div class="premises"><span>Γ ⊢ e₁ : τ₁ | Δ₁</span><span>Γ, x :<sub>π</sub> τ₁ ⊢ e₂ : τ₂ | Δ₂</span><span>x ∉ fv(τ₂)</span><span>Δ₂(x) ⊆ π</span></div>
    <div class="conclusion">Γ ⊢ let x :<sub>π</sub> τ₁ = e₁ in e₂ : τ₂ | (Δ₂ \ x) + Δ₂(x) · Δ₁</div>
    <div class="rule-name">(T-Let-NonRec)</div>
  </div>
  <div class="inference-rule">
    <div class="premises"><span>Γ' = Γ, x₁ :<sub>Many</sub> τ₁, ..., x<sub>n</sub> :<sub>Many</sub> τ<sub>n</sub></span><span>∀i. Γ' ⊢ e<sub>i</sub> : τ<sub>i</sub> | Δ<sub>i</sub></span><span>Γ' ⊢ e : τ | Δ<sub>body</sub></span><span>∀i. x<sub>i</sub> ∉ fv(τ)</span></div>
    <div class="conclusion">Γ ⊢ letrec { x<sub>i</sub> = e<sub>i</sub> } in e : τ | (Δ<sub>body</sub> + Many · Σ Δ<sub>i</sub>) \ {x<sub>i</sub>}</div>
    <div class="rule-name">(T-Let-Rec)</div>
  </div>
</div>

In `(T-Let-NonRec)`, if `x` is a join point, standard join-point invariants
also hold.

### 6.5 First-Class Existentials (`Pack` and `Unpack`)

<div class="rule-group">
  <div class="inference-rule">
    <div class="premises"><span>Rel(Γ) ⊢ τ<sub>pkg</sub> : Type</span><span>coreFullView(τ<sub>pkg</sub>) = ExistsTy ef (a : κ) τ<sub>body</sub></span><span>Rel(Γ) ⊢ σ : κ</span><span>Γ ⊢ e : τ<sub>body</sub>[a := σ] | Δ</span></div>
    <div class="conclusion">Γ ⊢ Pack τ<sub>pkg</sub> σ e : τ<sub>pkg</sub> | Δ</div>
    <div class="rule-name">(T-Pack)</div>
  </div>
  <div class="inference-rule">
    <div class="premises"><span>Γ ⊢ e₁ : τ<sub>pkg</sub> | Δ₁</span><span>coreFullView(τ<sub>pkg</sub>) = ExistsTy ef (a : κ) τ<sub>body</sub></span><span>Rel(Γ) ⊢ π : Multiplicity</span><span>Γ, b : κ, x :<sub>π</sub> τ<sub>body</sub>[a := b] ⊢ e₂ : τ<sub>res</sub> | Δ₂</span><span>b, x ∉ fv(τ<sub>res</sub>)</span></div>
    <div class="conclusion">Γ ⊢ Unpack (b, x :<sub>π</sub> τ<sub>x</sub>) = e₁ in e₂ : τ<sub>res</sub> | Δ₂[x := Δ₁]</div>
    <div class="rule-name">(T-Unpack)</div>
  </div>
</div>

In `(T-Unpack)`, `b` is a `TyVar` of kind `κ`, and `x` is a non-`CoVar`,
non-join `Id`. `ExistsTy` introduces zero runtime heap boxes: `Pack` evaluates
to its payload after erasure, and `Unpack` opens the witness `b` as a fresh
skolem in scope over `e₂` while keeping call-by-need laziness on `x`.

### 6.6 Dependent Pattern Matching and Case Evidence (`Case`)

In `case e of b :_π τ_scrut :: τ_res { alt₁; ...; alt_m }`, the result type
`τ_res` is checked outside the scope of `b` and outside all alternative
binders. The usage environment of the whole `case` expression is
`π · Δ_s + sup(Δ₁, ..., Δ_m)`, matching `lintCaseExpr`.

<div class="rule-group">
  <div class="inference-rule">
    <div class="premises"><span>Γ ⊢ e : T σ₁...σ<sub>r</sub> | Δ<sub>s</sub></span><span>Rel(Γ) ⊢ τ<sub>res</sub> : Type</span><span>K payload telescope [b₁,...,b<sub>k</sub>] (with dcTeleBndrs/dcEqSpec)</span><span>Γ, b :<sub>π</sub> T σ̄, b₁...b<sub>k</sub> ⊢ rhs : τ<sub>res</sub> | Δ<sub>alt</sub></span></div>
    <div class="conclusion">DataAlt K [b₁, ..., b<sub>k</sub>] → rhs is well-typed at τ<sub>res</sub></div>
    <div class="rule-name">(T-Case-Alt)</div>
  </div>
  <div class="inference-rule">
    <div class="premises"><span>idx = exprToNativeCaseIndex(e)</span><span>x₁...x<sub>k</sub> fresh unrestricted native index Ids</span><span>cv : idx ~# 'K σ₁...σ<sub>r</sub> (TermVarTy x₁)...(TermVarTy x<sub>k</sub>)</span><span>Γ, b :<sub>π</sub> τ<sub>scrut</sub>, x₁...x<sub>k</sub>, cv ⊢ rhs : τ<sub>res</sub> | Δ<sub>alt</sub></span><span>(exhaustive alts)</span></div>
    <div class="conclusion">DataAlt K [x₁, ..., x<sub>k</sub>, cv] → rhs is well-typed at τ<sub>res</sub></div>
    <div class="rule-name">(T-Case-Index)</div>
  </div>
  <div class="inference-rule">
    <div class="premises"><span>idx = exprToNativeCaseIndex(e)</span><span>Rel(Γ) ⊢ idx : τ<sub>scrut</sub></span><span>b fresh unrestricted native index Id</span><span>cv : (TermVarTy b) ~# idx</span><span>Γ, b :<sub>Many</sub> τ<sub>scrut</sub>, cv ⊢ rhs : τ<sub>res</sub> | Δ<sub>alt</sub></span></div>
    <div class="conclusion">DEFAULT [cv] → rhs is well-typed at τ<sub>res</sub></div>
    <div class="rule-name">(T-Case-Alias)</div>
  </div>
</div>

`lintCoreAlt` selects the alternative form from the shape of the alternative: a
`DEFAULT` alternative with one `CoVar` is the alias form
(`isNativeIndexAliasAlt`); a `DataAlt` is checked as a strict retained record
alternative (`isStrictRetainedRecordDataAlt`), an index-refining alternative
(`isNativeIndexDataAlt`), or a standard alternative. A standard alternative of
an indexed GADT constructor (`isNativeIndexedDataAlt`) binds one extra trailing
proof `CoVar`:

- **Indexed constructor proof binder (`isNativeIndexedDataAlt`):** binds the
  ordinary fields (existential variables first, then runtime fields) followed by
  one fresh local `CoVar` `cv` with `varType cv = idx ~# con`, where `idx` is a
  supported native index (`isNativeIndexedCaseScrutinee`) and
  `nativeIndexedCon_maybe` rebuilds `con` from the scrutinee type and fields.
- **Strict retained record alternative (`isStrictRetainedRecordDataAlt`):**
  binds the runtime fields (first field is the witness satisfying
  `isNativeOpaqueValueId`) followed by one fresh local `CoVar` `cv` of type
  `fam σ₁ ... σ_r idx ~# witness`, where `fam` is a closed witness-projection
  family accepted by `isValidRetainedRecordWitnessFamily` (`Note [Unpacked
  ordinary fields in retained constructors]` in `GHC.Core.DataCon`).

In `(T-Case-Index)` (`isNativeIndexDataAlt`), each field `x_i` enters scope
before `cv` is kind-checked, and `cv` scopes only over `rhs`. Exhaustiveness on
proof-bearing `Case` expressions (`alts` contains `DEFAULT` or covers every
`DataCon` of `T`) ensures that contradictory branch evidence is guarded by
strict runtime case evaluation. Pattern matching on `foreach (a :: Type) ->`
lowers unadorned type branches (`Int -> ...`, `[Char] -> ...`, `_ -> ...`)
against the runtime `TypeRep` witness and introduces a local nominal type
equality coercion in each matched branch.

---

## 7. Enforcement in `GHC.Core.Lint` {#lint}

Every formal judgment in Sections 3 through 6 maps directly to a checking
function in `compiler/GHC/Core/Lint.hs`:

| Rule Group | `GHC.Core.Lint` Function(s) | Key Invariants Checked |
| :--- | :--- | :--- |
| Context &amp; binders | `lintBinder`, `lintBinders`, `lintIdBndr`, `lintTyCoBndr` | Unique scope, kind/type well-formedness, multiplicity kind, let-var tracking (`markLetVars`). |
| Type kinding (`Γ ⊢ τ : κ`) | `lintType`, `lintArrow`, `lintForAllBody`, `checkScopedSelectorHead` | `TermVarTy` scope &amp; unrestricted let-var rule (`isNativeOpaqueValueId`), `TermAppTy` head &amp; domain kind, `ClassAppTy` scoped dictionary variable &amp; operand/result kinds, `DepFunTy` non-vacuity &amp; `Type` result, `DepDictTy` mode &amp; `Type` result, `ExistsTy` `Type` binder kind &amp; payload, `Matchability` kind, `TyLit` kinds, no `TyConApp`/`TermVarTy f` on left of `AppTy`. |
| Coercion typing (`Γ ⊢ γ : τ₁ ~_ρ τ₂`) | `lintCoercion`, `lintCoVarOcc` | Homogeneous `CoVar` and `Coercion` expression endpoints, `GRefl` nominal kind match, `TermAppCo` nominal argument &amp; domain kind, `DepFunCo` nominal domain conversion &amp; visibility/role match, `ForAllCo` matchability &amp; `CoVar` constraints, `FunCo` role propagation, `SelCo` injectivity, `LRCo` `isMatchableFunTy`, `InstCo` kind match, `AxiomCo` role &amp; rule verification, `SubCo` nominal input. |
| Expressions (`Γ ⊢ e : τ`) | `lintCoreExpr`, `lintLambda`, `lintCoreArgs`, `lintApp`, `lintValApp`, `lintRetainedArgument`, `lintCoreForAllArg` | `Pack`/`Unpack` witness kind &amp; skolem escape, `DepFunTy` retained argument admissibility &amp; source-table owner check, `DepDictTy` dictionary variable check, `Cast` representational role, `Coercion` homogeneous endpoints. |
| Dependent `Case` &amp; telescopes | `lintCaseExpr`, `checkCaseAlts`, `lintCoreAlt`, `lintAltBinders` | Proof-bearing branch exhaustiveness, fresh field and trailing `CoVar` binders, `DEFAULT [cv]` alias equality, `dcTeleBndrs` + `dcEqSpec` binder interleaving. |
| Ticks | `lintCoreExpr` (`Tick`) | A `Breakpoint` tick checks each `Id` in its id list as an occurrence; other ticks add no check. |
| Graded linearity | `lintLinearBinder`, `checkLinearity`, `checkCaseLinearity`, `lintValArg` | Zero usage for types and coercions. Usage sub-multiplicity checks on lambdas, applications, lets, and case branches run only when `lf_check_linearity` is set (after `CoreDesugar`, or under `-dlinear-core-lint`); otherwise `ensureSubMult` is a no-op and type equality ignores multiplicity. |

---

## 8. Simplifier, Source Equations, Plugins, and Interface Serialization {#pipeline}

### 8.1 Simplifier, Core-to-Core Pipeline, and Plugins

- `GHC.Core.Dependent` classifies native dependent Core forms across
  `ScanPurpose` modes (`DetectNative`, `CheckGentle`, `CheckUserRules`,
  `CheckDepFunUnfolding`, `CheckErasedTypes`).
- Modules containing native dependent Core run `occurAnalyseNativeExpr`
  (retaining local bindings referenced in `TermVarTy`, `TermAppTy`,
  `ClassAppTy`, coercions, case result types, or stable unfoldings before
  dropping dead `NonRec` bindings) and `simpleOptNativeProgram` (performing
  capture-safe dependent beta-reduction on admissible variable/constructor
  indices and known-constructor case reduction while preserving lazy `let`
  sharing and rejecting general function eta-reduction).
- Validated `INLINE` and `INLINABLE` `DepFunTy` unfolding templates
  (`supportsNativeDepFunUnfolding`) serialize across `.hi` interfaces and
  specialize at call sites.
- Standard GHC plugins (`sourcePlugin`, `renamerPlugin`, `splicePlugin`,
  `tcPlugin`, `defaultingPlugin`, `holeFitPlugin`, and `installCoreToDos`
  Core-to-Core passes) run under Dependent Core Lint prior to post-optimization
  source-equation verification. Active `latePlugin` hooks, profiling
  cost-centre insertion, and the JavaScript backend reject native dependent
  Core.

### 8.2 Source Equations, Closures, and Compile-Time Evaluation

- When `-fwrite-source-equations` is active (on by default under
  `-XDependentTypes`), GHC certifies structural functions and closure-capturing
  higher-order traversals into closed type families (`SourceTable` `T:<name>`
  and defunctionalized `CheckedClosureSourceTable` families in
  `GHC.Tc.Gen.SourceTable` and `GHC.Tc.Gen.SourceClosure`).
- Certification runs in topological SCC order during module typechecking so
  later declarations in the same module reduce earlier functions in types.
  Before writing `.hi` interfaces (including under `-fno-code
  -fwrite-interface`), GHC re-verifies post-optimization Core
  (`matchesFinalSourceTable`) and tracks rewrite-rule dependencies per function.
- Functions returning `Data.Kind.Type` (`f :: D -> Type`) elaborate as large
  eliminations whose `type` right-hand sides populate `T:f :: D -> Type`.
- The export list of a `-XDependentTypes` module controls which equations its
  interface publishes (Eisenberg's thesis §4.4.6; `Note [Exporting function
  bodies]` in `GHC.Tc.Gen.SourceTable`). A function exported only as `f` gets a
  `T:f` without equations (`IfaceClosedTyFamTyCon Nothing`). An item `f (..)`,
  `module M` for the current module, or a missing export list keeps the
  equations. The owner keeps `IfSourceTableId`, so `T:f args` stays one stuck
  type in the defining module and in importers. The `D:T:f` axiom stays in the
  interface for casts in exposed unfoldings. A withheld function without a
  table gets `IfWithheldBodyId`; importers neither run its code nor read its
  unfolding in types. Import lists and re-exports do not change the published
  equations.
- Closed ground calls (`GHC.Tc.Gen.Splice`) execute via bytecode in the target
  interpreter when no open variables appear, and open symbolic calls reduce
  through bounded lazy WHNF readback (`GHC.Core.OpenWhnf` and
  `GHC.Tc.Gen.OpenTypeEval`).
- Under `-XDependentTypes` or when at least one `TcPlugin` is active,
  uncertified functions (including `DepFunTy` functions) receive
  `UninterpTableId Name TyCon !Bool` (`GHC.Types.Id.Info`), pairing the
  function with a deterministic equationless closed type family (`U:<occ>`) and
  a `Bool` recording whether the defining module withheld the body. Open term
  calls `f args` elaborate to `U:<occ>` instead of failing immediately, so
  retained arguments can refer to `f args` without certified source equations
  and solver plugins can test, rewrite, or refute open equalities.

### 8.3 Interface Serialization (`.hi` and `.hie`)

- `IfaceType` encodes `IfaceDepFunTy` (visibility, `IfaceIdBndr`, body),
  `IfaceDepDictTy`, `IfaceExistsTy`, `IfaceTermVar` (`IfLclName`),
  `IfaceTermAppTy`, `IfaceClassAppTy`, arrow/quantifier `Matchability`
  annotations, and `IfaceTyLit` literals (`IfaceNumTyLit`, `IfaceStrTyLit`,
  `IfaceCharTyLit`, `IfaceIntPrimTyLit`, `IfaceWordPrimTyLit`,
  `IfaceBigNatPrimTyLit`, `IfaceFloatPrimTyLit`, `IfaceDoublePrimTyLit`)
  without writing raw `Unique`s to disk. `IfaceIdDetails` serializes
  `UninterpTableId` as `IfUninterpTableId IfExtName !Bool`.
- Tidying assigns distinct local `OccName`s to nested `DepFunTy` binders before
  serialization. `IfaceToCore` allocates fresh local `Id`s on import,
  reconstructs virtual case-branch coercion binders from the scrutinee and
  `DataCon`, and runs Dependent Core Lint inside each imported native
  unfolding's `forkM` thunk.
- For a saturated promoted constructor with retained arguments, the
  importer checks the arguments against the promoted constructor's own
  telescope. The parameters can occur in a different order from those
  of the parent type. The opaque path for ordinary lazy constructors
  checks arity, matchability and kinds. A successful check alone gives
  no equality evidence for a case branch.
- Interface fingerprints include `Matchability` metadata, retained constructor
  field binders, `dcTeleBndrs`, and published `SourceTable` axioms so
  downstream consumers recompile automatically when equations or signatures
  change.
- Interfaces distinguish checked logical results under a definition's
  declared premises from results certified for finite inputs. A client
  must satisfy the contract that the provider recorded.
- A source proof records the full interface fingerprints of installed
  dependencies whose tables or bodies it uses. This includes dependencies
  reached through helpers and re-exports. GHC checks those fingerprints
  during recompilation and before loading an installed proof.
  [Release notes](https://github.com/TharkunAB/dependent-ghc/releases/tag/snapshot-2026-12-15-8e0473d673)
- With `-fwrite-ide-info`, `.hie` files record retained binder visibilities and
  runtime index occurrences.

---

## 9. CorePrep, Erasure, Operational Semantics, and Soundness {#erasure}

### 9.1 ANF Conversion in `CoreToStg.Prep`

`GHC.CoreToStg.Prep` preserves Dependent Core typing through ANF conversion:

- `cpCloneBndr` updates `TermVarTy` references whenever a runtime `Id` is
  cloned.
- `mkEtaWW` substitutes fresh eta binders into dependent `DepFunTy` codomains.
- Computed retained arguments bind lazy ANF names paired with scoped nominal
  transport equalities (`DEFAULT [cv]` alias cases or local casts).
- Under `-dcore-lint`, Core Lint runs both before and after `CorePrep`.

### 9.2 Erasure to STG (`CoreToStg`)

`GHC.CoreToStg` defines the erasure translation from prepared Dependent Core to
untyped STG:

- Types (`Type τ`), representational casts (`Cast e γ`; a nominal coercion enters
  a cast through `SubCo`), `Pack` wrappers, and `Unpack` type-witness binders
  erase completely.
- Trailing virtual alternative coercion binders (`DataAlt K [x₁, ..., x_k, cv]`
  and `DEFAULT [cv]`) erase completely.
- Retained `DepFunTy` binders and arguments remain ordinary runtime lambda
  parameters and call arguments (identical in calling convention to `FunTy`).
- Scoped `DepDictTy` binders remain ordinary runtime class dictionary
  parameters.
- Real constructor fields, ordinary zero-width coercion-token arguments
  (`Note [Coercion tokens]` in `GHC.CoreToStg`), strict `case` evaluation, and
  lazy runtime thunks are preserved.
- At `-O1` and above (`-ferase-total-proofs`, `coreToStg_eraseTotalProofs` in
  `GHC.CoreToStg`), STG lowering can erase saturated `case` scrutinees calling
  total proof-returning functions whose result is an equality proof discarded
  after matching.

### 9.3 STG/Cmm Verification and Opt-In Lint Policy

- Under `-dstg-lint`, STG Lint (`lintStgAppReps`) checks runtime representation
  compatibility across erased `DepFunTy` spines before native code generation
  (Cmm/NCG/LLVM) or GHCi bytecode compilation. `-dcmm-lint` verifies the lowered
  Cmm representation.
- As for ordinary modules, whole-program Core Lint and STG Lint of a native
  dependent module run only under `-dcore-lint` and `-dstg-lint`. Lint of
  imported native unfoldings and of Core plugin output on retained Core always
  runs (`Note [Native Core Lint is opt-in]` in `GHC.Driver.Main.Passes`).

### 9.4 Operational Semantics and Soundness

Dependent Core inherits call-by-need operational semantics from System FC and
Pico:

- Evaluation reduces head-position beta-redexes, `let` bindings, `case`
  scrutiny on constructors, and cast push rules (pushing representational casts
  across lambdas, applications, and constructor applications without inspecting
  erased types).
- Because casts erase to nothing in STG, cast-push reductions correspond to
  zero runtime steps.

The core dependent fragment is formalized and machine-checked in Dependent
Haskell itself at
[`TharkunAB/dependent-haskell-core`](https://github.com/TharkunAB/dependent-haskell-core).
That formalization models telescopic contexts with `Rel(Γ)` relevance,
structural index datatypes, constructor telescopes with retained fields and
GADT equations, nominal and representational coercions with sound role tables,
and call-by-name/lazy evaluation, and proves:

1. **Coercion consistency (`completeN`, `completeR`, and head-consistency
   corollaries):** Every closed nominal or representational coercion relates
   two parallel-rewrite-joinable types. Distinct datatype constructors,
   promoted constructors, and type-former heads are provably disjoint
   (`closedCon`, `absurdClosed`, `rClosedDataEq`, `rClosedDataNotArr`,
   `rClosedArrNotPi`).
2. **Type preservation (`preserve`):** Every operational step of a closed
   well-typed expression preserves its type, including pushing nominal and
   representational casts into constructor telescopes.
3. **Progress (`progress`):** Every closed well-typed expression is either a
   value or takes an operational step; absurd branches (`EAbsurd`) are
   unreachable in closed programs by nominal consistency.
4. **Type erasure simulation (`irrelSubst`, `eraseStep`, `eraseSteps`,
   `typesDoNotBlock`):** Well-typed expressions do not depend at runtime on
   erased type or coercion variables. Erasing all types, coercions, and casts
   simulates every typed step in zero or one runtime step, and types never
   block runtime evaluation.

GHC features beyond the mechanized kernel (graded multiplicities `GraD`,
first-class existentials `ExistsTy`, matchability `Matchability`, scoped class
dictionaries `DepDictTy`/`ClassAppTy`, unboxed representations, and
`SourceTable` certification) follow the corresponding published metatheory in
Section 10 and are checked dynamically at compile time by `GHC.Core.Lint`.

---

## 10. Historical Provenance and References {#references}

The Core binder representation builds on Richard Eisenberg's 2014 `nokinds-pi`
prototype branch (`b64ef80f8002727422c05092f429c38d0527ed0b`), extended to
modern GHC with explicit `TermVarTy`/`TermAppTy`/`ClassAppTy` indices,
`DepDictTy`, `ExistsTy`, `Matchability`, homogeneous primitive equality
(`#17368`), call-by-need ANF lowering, and certified source equations:

- Richard A. Eisenberg, *Dependent Types in Haskell: Theory and Practice*, PhD
  dissertation, University of Pennsylvania, 2016.
- Stephanie Weirich, Antoine Voizard, Pedro Henrique Azevedo de Amorim, and
  Richard A. Eisenberg, *A Specification for Dependent Types in Haskell*, Proc.
  ACM Program. Lang. 1 (ICFP), Article 31, 2017.
- Stephanie Weirich, Pritam Choudhury, Antoine Voizard, and Richard A.
  Eisenberg, *A Role for Dependent Types in Haskell*, Proc. ACM Program. Lang. 3
  (ICFP), Article 101, 2019.
- Csongor Kiss, Tony Field, Susan Eisenbach, and Simon Peyton Jones,
  *Higher-Order Type-Level Programming in Haskell*, Proc. ACM Program. Lang. 3
  (ICFP), Article 102, 2019.
- Pritam Choudhury, Harley Eades III, Richard A. Eisenberg, and Stephanie
  Weirich, *A Graded Dependent Type System with a Usage-Aware Semantics*, Proc.
  ACM Program. Lang. 5 (POPL), Article 50, 2021.
- Richard A. Eisenberg, Guillaume Duboc, Stephanie Weirich, and Daniel Lee, *An
  Existential Crisis Resolved: Type Inference for First-Class Existential
  Types*, Proc. ACM Program. Lang. 5 (ICFP), Article 64, 2021.
- Paulette Koronkevich, Ramon Rakow, Amal Ahmed, and William J. Bowman, *ANF
  Preserves Dependent Types up to Extensional Equality*, JFP 32, e12, 2022.
- GHC Proposals
  [#242](https://github.com/ghc-proposals/ghc-proposals/blob/master/proposals/0242-unsaturated-type-families.rst)
  (*Matchability*),
  [#281](https://github.com/ghc-proposals/ghc-proposals/blob/master/proposals/0281-visible-forall.rst)
  (*Visible forall in types of terms*),
  [#378](https://github.com/ghc-proposals/ghc-proposals/blob/master/proposals/0378-dependent-type-design.rst)
  (*Design for Dependent Types*),
  [#473](https://github.com/ghc-proposals/ghc-proposals/pull/473)
  (*First-Class Existentials*), and
  [GHC #17368](https://gitlab.haskell.org/ghc/ghc/-/issues/17368)
  (*Homogeneous Equality*).
- Mechanized Dependent Core soundness formalization:
  [`TharkunAB/dependent-haskell-core`](https://github.com/TharkunAB/dependent-haskell-core).
