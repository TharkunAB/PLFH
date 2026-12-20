---
title: "Dependent Libraries"
description: "Reference for the TharkunAB/dependent-libraries monorepo (nine packages for the browser, Haddocks at dh-hackage.tharkun.se), the dependent-hackage Cabal overlay, and searchable typed API docs for dependent-base."
prev: /contextualequivalence/
next: /source/
src: content/DependentLibraries.md
---

[`TharkunAB/dependent-libraries`](https://github.com/TharkunAB/dependent-libraries)
is the standard library monorepo for
[`TharkunAB/dependent-ghc`](https://github.com/TharkunAB/dependent-ghc/tree/dependent-haskell)
(`-XDependentTypes`). Modeled on `linear-base` and `agda-prelude`, it works
directly on stock GHC `base` runtime datatypes (`Bool`, `Maybe`, `Either`,
`(,)`, `[a]`, `NonEmpty`, `(:~:)`, `Void`) without wrapper overhead, and plain
`Haskell2010` modules can import compiled `.hi` interfaces without enabling
`-XDependentTypes`.

Every module across all nine pure packages in `TharkunAB/dependent-libraries` is
precompiled into the browser WebAssembly bundle and ready to use in PLFH's
interactive GHCi sessions and [Playground](/playground/). The packages
build natively together with `cabal build --with-compiler=/path/to/ghc all`,
generated Haddock documentation is published at
[`dh-hackage.tharkun.se`](https://dh-hackage.tharkun.se/), and prepackaged
releases plus patched ecosystem tools are served via the
[`dependent-hackage`](#dependent-hackage) Cabal overlay.

The native library tests and the browser build use
[`dependent-libraries` at `2b94bfb7f6`](https://github.com/TharkunAB/dependent-libraries/tree/2b94bfb7f6f83e994b7b8017bc080c30ecc53f4c).
The table gives the browser versions. The browser builds `dependent-array`
`0.2.0.1` from that commit. The native overlay uses
[`0.2.0.2`](https://github.com/TharkunAB/dependent-libraries/commit/26c00a0e8bf0a3c4c0a8a78d2584cb8ce4b3e7a8)
to distinguish these sources from the earlier published archive.
The Haskell sources match. Both compute byte-slice hashes at the
target word width.

The browser includes the pure kernel representation, emitters and
interpreters from `dependent-gpu`. It omits the native CUDA, AVX-512 and
WebGPU drivers. In `dependent-math`, substitution now lifts a linear HOL
witness once when it passes under a quantifier. The scope and substitution
lemmas concern the encoded sequent calculus.

Try the [stream observations](/sized-types/#gacodts) in your browser.

Jump to: [Packages](#packages) &middot; [dependent-hackage overlay](#dependent-hackage) &middot;
[Companion packages](#companion-packages) &middot; [`dependent-base` API reference &amp; mini-Hoogle](#dependent-base)

## Packages in `TharkunAB/dependent-libraries` {#packages}

| Package | Scope | Browser Wasm | Source |
| :--- | :--- | :--- | :--- |
| [`dependent-base`](#dependent-base) (`0.1.4.1`) | Core runtime datatypes, certified total operations, indexed `Vec`/`Fin`/`List`/`NonEmpty`, `Decision`/`Found`, `NatTable`, `Sigma`, `Exists`, and proof combinators (`base`-only, standalone) | Preloaded in GHCi | [`dependent-base/`](https://github.com/TharkunAB/dependent-libraries/tree/main/dependent-base) |
| [`dependent-linear`](#dependent-linear) (`0.1.1.1`) | Dependent linear-type bridge built on `linear-base`: `Consumable`/`Dupable`/`Movable` for `dependent-base`, length-indexed linear `LVec`, indexed protocols (`LTrans`, `Budget`, `LinearChannel`), and Rank-2 regions (`Region`/`Handle`) &amp; resource pools (`Pool`/`Lease`) | Preloaded in GHCi | [`dependent-linear/`](https://github.com/TharkunAB/dependent-libraries/tree/main/dependent-linear) |
| [`dependent-math`](#dependent-math) (`0.5.2.0`) | Isomorphisms, orders (`Nat`/`NatInf`/`Bool`/`Ordering`/`Int`/`Word`), well-founded induction/recursion (`Acc`, lexicographic &amp; sum measures), algebraic structures &amp; preordered/commutative semirings and semiring matrices, lattices and Kleene fixed points, abstract rewriting (Takahashi confluence, `StarR`, Newman's lemma), thinnings/substitutions, de Bruijn, Scott, and Binary Lambda Calculus (BLC), total/substructural combinatory algebras, Turner/MicroHs combinators &amp; Iota, Geometry of Interaction token machines &amp; Lafont interaction combinators, ECTA tree automata, Hilbert/substructural/adjoint logic &amp; LNL, Edinburgh LF tree/DAG checkers, Gödel System T normalization &amp; confluence, prefix-free bit codecs, category theory (monads as monoids in endofunctors, Yoneda, adjunctions, limits, sheaves, elementary topoi), and realizability assemblies, CwFs, and realizability topoi | Preloaded in GHCi | [`dependent-math/`](https://github.com/TharkunAB/dependent-libraries/tree/main/dependent-math) |
| [`dependent-containers`](#dependent-containers) (`0.5.1.1`) | Verified sorted lists, zero-bit BST / AVL / Red-Black trees (`RB` indexed directly), Leftist heaps (`HNode` indexed directly by retained rank) with `heapSort`, radix `NatMap`/`NatSet`, Patricia `IntMap`/`IntSet`, balanced AVL-backed prefix `Trie`, size-indexed 2-3 finger trees (`Seq`), Banker's `Queue` and `Deque` (indexed directly by retained fields), lazy `Stream` with finite bisimulation laws, finite directed/weighted graphs (BFS, Dijkstra, Kahn, Kosaraju), AVL-backed `Map`/`Set`, and rose trees | Preloaded in GHCi | [`dependent-containers/`](https://github.com/TharkunAB/dependent-libraries/tree/main/dependent-containers) |
| [`dependent-array`](#dependent-array) (`0.2.0.1`) | Length-indexed immutable and linear mutable arrays (`Array#` and unboxed `ByteArray#`, plus unified `LArray`/`LIntArray` with in-place heapsort), dimension-indexed 2D matrices, bit-packed `BitSet`, positive-capacity `RingBuffer`, linear union-find (`DisjointSet`), zero-copy `ByteSlice`, linear `ByteBuffer`, and RFC 3629 `Utf8Text` (`-XDependentTypes` + `dependent-linear`) | Preloaded in GHCi | [`dependent-array/`](https://github.com/TharkunAB/dependent-libraries/tree/main/dependent-array) |
| [`dependent-transformers`](#dependent-transformers) (`0.3.0.2`) | Verified zero-cost `newtype` monad transformers (`IdentityT`, `ReaderT`, `StateT`, `ExceptT`, accumulating `WriterT`) splitting proof-free computational superclasses (`LawfulMonadCore`, `LawfulMonadTransCore`) from FunExt-free setoid monad, lifting, and algebraic effect laws, plus retained-argument chaining combinators | Preloaded in GHCi | [`dependent-transformers/`](https://github.com/TharkunAB/dependent-libraries/tree/main/dependent-transformers) |
| [`dependent-mtl`](#dependent-mtl) (`0.3.0.2`) | Lawful mtl capability classes splitting proof-free computational superclasses (`LawfulMonadReaderCore`, `LawfulMonadStateCore`, `LawfulMonadErrorCore`, `LawfulMonadWriterCore`) from law-carrying subclasses lifting automatically across arbitrary transformer stacks without FunExt | Preloaded in GHCi | [`dependent-mtl/`](https://github.com/TharkunAB/dependent-libraries/tree/main/dependent-mtl) |
| [`dependent-stm`](#dependent-stm) (`0.2.1.3`) | Zero-extra-dependency STM primitives on `GHC.Conc.Sync`: invariant-carrying `InvTVar`, synchronizing `DTMVar`, and capacity-indexed bounded FIFO `DTBQueue` (`0 <= size <= cap`, indexed directly by its retained capacity) | Preloaded in GHCi | [`dependent-stm/`](https://github.com/TharkunAB/dependent-libraries/tree/main/dependent-stm) |
| `dependent-gpu` (`0.2.1.1`) | Backend-neutral GPU compute kernel IR (`Data.GPU.Kernel.Dependent`) with Core WebGPU 1.0 WGSL and CUDA C emitters, flat-SoA Lafont Interaction Combinator reducer and combinator closure loader, and the `DeltaLoopedTP` GoI VM (`Data.GPU.DeltaVM`) | Preloaded in GHCi | [`dependent-gpu/`](https://github.com/TharkunAB/dependent-libraries/tree/main/dependent-gpu) |

```bash
git clone https://github.com/TharkunAB/dependent-libraries.git
cd dependent-libraries
cabal build --with-compiler=/path/to/ghc all
cabal test  --with-compiler=/path/to/ghc all
```

Browse the generated Haddocks for all packages at
[`https://dh-hackage.tharkun.se/`](https://dh-hackage.tharkun.se/).

---

## `dependent-hackage`: Cabal overlay repository {#dependent-hackage}

[`TharkunAB/dependent-hackage`](https://github.com/TharkunAB/dependent-hackage)
is the TUF-signed static Hackage overlay repository for Dependent Haskell
(GHC 10.1), hosted alongside generated Haddocks at
[`https://dh-hackage.tharkun.se/`](https://dh-hackage.tharkun.se/)
(with [`https://cdn.tharkun.se/dependent-hackage/`](https://cdn.tharkun.se/dependent-hackage/)
kept as a compatibility alias during transition).
It layers Dependent Haskell companion libraries, patched ecosystem tools, and
GHC 10.1 source overrides on top of central Hackage and `head.hackage`.

### Included packages

- **Companion libraries and plugins:** the nine browser packages
  from `dependent-libraries`, `dependent-obs-eq`,
  `dependent-proof-search`, `dependent-eqsat` (`cfta`, `core-eqsat-plugin`),
  `dependent-refined`, `dependent-productivity`, and `dependent-cabal`.
- **Patched ecosystem tools:** `fourmolu`, `cabal-gild`, `ghc-exactprint`,
  `liquidhaskell` (`liquid-fixpoint`, `liquidhaskell-boot`, `liquid-prelude`,
  `liquidhaskell`), and `haskell-language-server` (`hls-graph`,
  `hls-plugin-api`, `ghcide`, `haskell-language-server`).
- **Upstream GHC 10.1 compatibility overrides:** `Cabal-syntax`, `hiedb`,
  `hie-bios`, `lsp-types`, `lens-aeson`, `process-extras`, `rest-rewrite`,
  `sqlite-simple`, `th-abstraction`, `crypton`, `blaze-markup`, `serialise`,
  `text-show`, and transitive dependencies.

For the syntax of these extensions, Cabal-syntax 3.18.2.2 recognizes `LogicalData`,
`Logical`, and `GAcoDTs`. Fourmolu 0.21.0.2 formats copatterns and
declaration modes. Both versions are in the overlay.
[Overlay setup](/setup/#dependent-hackage)

### Use the overlay in a `cabal.project`

Add `head.hackage.ghc.haskell.org` and `dependent.head.hackage` to
`cabal.project` (see
[`cabal.project.snippet`](https://github.com/TharkunAB/dependent-hackage/blob/main/cabal.project.snippet)):

```cabal
repository head.hackage.ghc.haskell.org
  url: https://ghc.gitlab.haskell.org/head.hackage/
  secure: True
  key-threshold: 3
  root-keys:
    f76d08be13e9a61a377a85e2fb63f4c5435d40f8feb3e12eb05905edb8cdea89
    26021a13b401500c8eb2761ca95c61f2d625bfef951b939a8124ed12ecf07329
    7541f32a4ccca4f97aea3b22f5e593ba2c0267546016b992dfadcd2fe944e55d

repository dependent.head.hackage
  url: https://dh-hackage.tharkun.se/
  secure: True
  key-threshold: 3
  root-keys:
    1ad4d9522ed07750746d4c5fca5fe2dc72f47ba643f9eb337a7b332cb50db4c3
    650abe1aaf95bfe819c0b6d5f41f756ac71652ea3e62064ad4eb00805bcec45d
    fc14639fb76e8b8d3e6b9fcfbdc16c8a095483438642a8291a6da37c8d9643cb

active-repositories:
  hackage.haskell.org,
  head.hackage.ghc.haskell.org:merge,
  dependent.head.hackage:override
```

Then fetch the overlay index and build with your Dependent Haskell compiler:

```bash
cabal update dependent.head.hackage
cabal build -w /path/to/ghc/_build/stage1/bin/ghc
```

---

## Companion packages {#companion-packages}

### `dependent-linear` {#dependent-linear}

Dependent linear-type bridge built on [`linear-base`](https://github.com/tweag/linear-base),
pairing `-XDependentTypes` with `-XLinearTypes`. Source: [`dependent-linear/`](https://github.com/TharkunAB/dependent-libraries/tree/main/dependent-linear).

| Module | Contents |
| :--- | :--- |
| [`Data.Linear.Dependent`](https://github.com/TharkunAB/dependent-libraries/blob/main/dependent-linear/src/Data/Linear/Dependent.hs) | Re-exports `linear-base` core combinators (`Ur`, `unur`, `Consumable`, `Dupable`, `Movable`, `lseq`, `dup2`, `dup3`) and supplies `Consumable`/`Dupable`/`Movable` instances for `Nat`, `Fin`, `LE`, `(:~:)`, and `Vec` |
| [`Data.Vec.Linear.Dependent`](https://github.com/TharkunAB/dependent-libraries/blob/main/dependent-linear/src/Data/Vec/Linear/Dependent.hs) | Length-indexed linear vectors (`LVec n a`) with total single-ownership operations (`lHeadVec`, `lTailVec`, `lAppendVec`, `lSplitAtVec`, `lZipVec`, `lSwapAtVec`, `lModifyAtVec`) and `Vec` adapters |
| [`Control.Linear.Protocol.Dependent`](https://github.com/TharkunAB/dependent-libraries/blob/main/dependent-linear/src/Control/Linear/Protocol/Dependent.hs) | Indexed linear state transitions (`LTrans`), statically tracked token budgets (`Budget n`), state-indexed one-shot channels (`LinearChannel`), and indexed `linearBracket` |
| [`Control.Linear.Region.Dependent`](https://github.com/TharkunAB/dependent-libraries/blob/main/dependent-linear/src/Control/Linear/Region/Dependent.hs) | Leak-free Rank-2 handle-counted linear regions (`Region s open`, `Handle s a`, `withRegion`, `withSubRegion`) and conservation-indexed resource pools (`Pool s avail inUse a`, `Lease s a`) |

### `dependent-math` {#dependent-math}

Algebraic, order-theoretic, rewriting, and categorical structures with
certified laws. Source: [`dependent-math/`](https://github.com/TharkunAB/dependent-libraries/tree/main/dependent-math).

| Module | Contents |
| :--- | :--- |
| [`Data.Iso.Dependent`](https://github.com/TharkunAB/dependent-libraries/blob/main/dependent-math/src/Data/Iso/Dependent.hs) | `Iff`, `Embed`, `Iso` (`MkIso`), `FunExt`, combinators (`isoRefl`, `isoSym`, `isoTrans`), structural congruences (`Either`, `(,)`, `Maybe`, `[]`, `Vec`), type-semiring isomorphisms, and exponential `Iff` equivalences |
| [`Data.Relation.Dependent`](https://github.com/TharkunAB/dependent-libraries/blob/main/dependent-math/src/Data/Relation/Dependent.hs) | `Rel`, relation properties, `EquivalenceBundle`, `PreorderBundle`, `PartialOrderBundle`, `OrdW`, `NotGT`, `IsTotalOrder`, `TotalOrderBundle`, canonical `Nat`/`Bool`/`Ordering` total orders, and impredicative `Leibniz` equality |
| [`Data.Nat.Order.Dependent`](https://github.com/TharkunAB/dependent-libraries/blob/main/dependent-math/src/Data/Nat/Order/Dependent.hs) | Peano `LE`/`LTNat` order algebra, extended naturals `NatInf`, transitivity and weakening laws, constructive trichotomy (`Tri`) and dichotomy (`Dich`, `DichR`), constructive apartness (`Neq`), and additive order monotonicity |
| [`Data.Retained.Dependent`](https://github.com/TharkunAB/dependent-libraries/blob/main/dependent-math/src/Data/Retained/Dependent.hs) | Retained copies of erased values (`Is`, `Is2`) for passing type-level indices as term arguments |
| [`Data.Automata.ECTA.Dependent`](https://github.com/TharkunAB/dependent-libraries/blob/main/dependent-math/src/Data/Automata/ECTA/Dependent.hs) | Finite equality-constrained tree automata (`ECTA`, `equalClass`), certified membership (`decideAccepts`), and duplicate-free certified enumeration (`enumerate`, `enumerationSound`) |
| [`Data.Lambda.*`](https://github.com/TharkunAB/dependent-libraries/tree/main/dependent-math/src/Data/Lambda) | Untyped de Bruijn lambda terms (`LTerm`), shifting and substitution, John Tromp's Binary Lambda Calculus (BLC) prefix bit codec, 25-bit `yTromp`, and verified dead/linear/hoisting optimizers (4 modules) |
| [`Data.Combinator.*`](https://github.com/TharkunAB/dependent-libraries/tree/main/dependent-math/src/Data/Combinator) | 20-combinator syntax (`CombOp`, `CombTerm`), Turner/MicroHs bracket abstraction, basis elimination to `{S, K}`, Takahashi confluence, standardization, and Barker's Iota calculus (9 modules) |
| [`Data.Logic.Hilbert.*`](https://github.com/TharkunAB/dependent-libraries/tree/main/dependent-math/src/Data/Logic/Hilbert) | Implicational Hilbert logic, resource-indexed substructural tiers (`BCI`/`BCK`/`BCIW`/`SK`), Condensed Detachment, finite resource models, flat-step proof certificates, and one-point combinator bases (10 modules) |
| [`Data.Logic.LF.*`](https://github.com/TharkunAB/dependent-libraries/tree/main/dependent-math/src/Data/Logic/LF) | Logic-agnostic Edinburgh LF bidirectional tree checker (`Data.Logic.LF.Dependent`), linear-time flat DAG checker (`Data.Logic.LF.Dag.Dependent`), bijective-base-2 bit codec, and soundness proofs (4 modules) |
| [`Data.Logic.SystemT.*`](https://github.com/TharkunAB/dependent-libraries/tree/main/dependent-math/src/Data/Logic/SystemT) | Combinatory Gödel System T syntax, open terms with bracket abstraction, Tait reducibility and weak-head normalization, accessibility strong normalization, and Newman confluence (5 modules) |
| [`Data.List.Thinning.Dependent`](https://github.com/TharkunAB/dependent-libraries/blob/main/dependent-math/src/Data/List/Thinning/Dependent.hs) | Unified indexed list lookup (`Lookup`), `Len`, `Insert`, `Neq`/thinning bridges, de Bruijn / simplicial coface shifting and McBride thickening (`shiftVar`, `thick`, `shiftFinAt`, `thickFin`), and order-preserving injections (`Thin`) |
| [`Data.List.Env.Dependent`](https://github.com/TharkunAB/dependent-libraries/blob/main/dependent-math/src/Data/List/Env/Dependent.hs) | `Thin`-indexed vector environments (`selectVec`) and scoped simultaneous substitutions (`Sub`, `tabulateSub`, `idSub`, `weakenSub`, `liftSub`, `singleSub`, `compSub`) with full categorical renaming/substitution laws on `Fin` and `Thin` |
| [`Data.Syntax.DeBruijn.Dependent`](https://github.com/TharkunAB/dependent-libraries/blob/main/dependent-math/src/Data/Syntax/DeBruijn/Dependent.hs) | Intrinsically scoped de Bruijn syntax kits, generic renaming/substitution traversals, and verified fusion/identity laws |
| [`Data.Codec.PrefixBit.Dependent`](https://github.com/TharkunAB/dependent-libraries/blob/main/dependent-math/src/Data/Codec/PrefixBit/Dependent.hs) | Certified prefix-free binary bit-stream encoders and decoders with round-trip and prefix-injectivity proofs |
| [`Data.Relation.WellFounded.Dependent`](https://github.com/TharkunAB/dependent-libraries/blob/main/dependent-math/src/Data/Relation/WellFounded/Dependent.hs) | Accessibility predicate (`Acc`), `WellFounded`, strong induction/recursion (`accInd`, `strongInd`, `accRec`, `strongRec`), `wfNat`, inverse-image and single-measure pullbacks (`measureWf`, `measureInd`, `measureRec`), lexicographic products (`LexPair`, `lexWf`, `LexMeasure2`, `measureLex2Rec`), and sum-measure combinators (`SumMeasure`, `measureSumRec`), all verified `TOTAL` |
| [`Data.Lattice.FixedPoint.Dependent`](https://github.com/TharkunAB/dependent-libraries/blob/main/dependent-math/src/Data/Lattice/FixedPoint/Dependent.hs) | Finite-height Kleene / Knaster-Tarski least prefixed points, invariant-guarded least fixed points (`InvFiniteHeightSystem`), dual greatest postfixed points with slack-measure termination, and pointwise list lifting |
| [`Data.Lattice.Order.Dependent`](https://github.com/TharkunAB/dependent-libraries/blob/main/dependent-math/src/Data/Lattice/Order/Dependent.hs) | Algebraic join-semilattices, meet-semilattices, bounded lattices, ordered monoids, preordered semirings, induced partial orders (`JoinLE`, `MeetLE`), and canonical `Bool`/`Nat` instances |
| [`Data.Relation.Rewriting.Dependent`](https://github.com/TharkunAB/dependent-libraries/blob/main/dependent-math/src/Data/Relation/Rewriting/Dependent.hs) | Abstract Rewriting Systems: `Star`, `StarR`, `Conv`, `Join`, deterministic normal-form uniqueness, Newman's lemma, erased and retained-endpoint Takahashi complete-development confluence (`Triangle`/`Diamond`/`Strip`/`Confluent`), sandwich confluence, and weak simulation lifting |
| [`Data.Algebra.Dependent`](https://github.com/TharkunAB/dependent-libraries/blob/main/dependent-math/src/Data/Algebra/Dependent.hs) | Law records (`IsSemigroup`, `IsMonoid`, `IsCommutativeMonoid`, `IsSemiring`), first-class bundles, homomorphisms (`SemigroupHom`, `MonoidHom`), and canonical `Nat`/`Bool`/`[]`/`Ordering` instances |
| [`Data.Category.Dependent`](https://github.com/TharkunAB/dependent-libraries/blob/main/dependent-math/src/Data/Category/Dependent.hs) | `Category` class, `MorEq`/`IdMor`/`CompMor` open type families, `CatIso`, `Hask`, `Discrete`, `Preorder`, `Op`, `Prod`, erased-function `IsFunctor` and `IsNatTrans` bundles, and `Maybe`/`[]`/`Vec` instances |
| [`Data.Category.Functor.Dependent`](https://github.com/TharkunAB/dependent-libraries/blob/main/dependent-math/src/Data/Category/Functor/Dependent.hs) | General setoid-enriched categories (`GenCat`), functors (`GenFunctor`), full/faithful/essentially surjective predicates, natural transformations (`GenNatTrans`) with interchange law, equivalence of categories, and functor categories (`FunCat`) |
| [`Data.Category.Yoneda.Dependent`](https://github.com/TharkunAB/dependent-libraries/blob/main/dependent-math/src/Data/Category/Yoneda/Dependent.hs) | Setoids (`IsSetoid`, `SetoidHom`), presheaves (`PSh`), representable presheaves (`YonedaObj`), the Yoneda embedding (`YonedaEmb`), the Yoneda Lemma with round-trip and naturality proofs, and fullness/faithfulness of Yoneda |
| [`Data.Category.Adjunction.Dependent`](https://github.com/TharkunAB/dependent-libraries/blob/main/dependent-math/src/Data/Category/Adjunction/Dependent.hs) | Unit-counit adjunctions (`Adjunction`), hom-setoid bijection adjunctions (`HomAdjunction`), two-way equivalence, composition of adjunctions, uniqueness of adjoints, currying, and Peano `plus`/`monus` Galois connection |
| [`Data.Category.Monad.Dependent`](https://github.com/TharkunAB/dependent-libraries/blob/main/dependent-math/src/Data/Category/Monad/Dependent.hs) | Categorical monads/comonads (`CatMonad`, `CatComonad`), monoidal categories (`MonoidalCategory`, `MonoidObject`, `EndoCat`), the two-way proof that a monad is a monoid in the category of endofunctors (`monadToMonoidInEndofunctors`, `monoidInEndofunctorsToMonad`), Kleisli (`Kleisli`), and Eilenberg-Moore (`EMCat`) adjunctions |
| [`Data.Category.Limits.Dependent`](https://github.com/TharkunAB/dependent-libraries/blob/main/dependent-math/src/Data/Category/Limits/Dependent.hs) | Initial/terminal objects, binary products/coproducts, equalizers/coequalizers, pullbacks/pushouts with pullback pasting, general cones/limits/colimits (`IsLimit`, `IsColimit`), and right adjoints preserve limits (`rightAdjointPreservesLimit`) |
| [`Data.Category.Sheaf.Dependent`](https://github.com/TharkunAB/dependent-libraries/blob/main/dependent-math/src/Data/Category/Sheaf/Dependent.hs) | Sieves (`Sieve`), Grothendieck pretopologies/topologies, sites (`Site`), matching families, separated presheaves (`IsSeparated`), sheaves (`IsSheaf`), `Sh` category, and trivial/dense/Alexandrov sites |
| [`Data.Category.Topos.Dependent`](https://github.com/TharkunAB/dependent-libraries/blob/main/dependent-math/src/Data/Category/Topos/Dependent.hs) | Monomorphisms (`IsMono`), finite limits, exponentials and Cartesian closed categories (`CCC`, `setoidCCC`), subobject classifiers (`SubobjectClassifier`), elementary topoi (`ElementaryTopos`), internal logic, and constructive Heyting algebras (`HeytingAlgebra`) |

### `dependent-containers` {#dependent-containers}

Since 0.5.1.0, `Data.Stream.Dependent` has defined streams through the `hd` and
`tl` observations. The previous `headS` and `tailS` names remain available
as aliases. The Stream laws use the new observers to check finite
observations and show that the tail can be observed without forcing the
first head.
[`dependent-containers-0.5.1.1` Haddocks](https://dh-hackage.tharkun.se/package/dependent-containers-0.5.1.1/docs/)

Intrinsically verified persistent data structures, trees, heaps, tries,
sequences, and graphs. Source: [`dependent-containers/`](https://github.com/TharkunAB/dependent-libraries/tree/main/dependent-containers).

| Module | Contents |
| :--- | :--- |
| [`Data.List.Sorted.Dependent`](https://github.com/TharkunAB/dependent-libraries/blob/main/dependent-containers/src/Data/List/Sorted/Dependent.hs) | Comparator-polymorphic `Sorted`, `SortedList`, inductive `Perm`, `decSorted`, and certified insertion sort (`insertSortSorted`, `insertSortPerm`) |
| [`Data.Tree.BST.Dependent`](https://github.com/TharkunAB/dependent-libraries/blob/main/dependent-containers/src/Data/Tree/BST/Dependent.hs) | Extended bounds (`Ext`, `cmpExt`), intrinsically bound-indexed `BST` with zero-bit `(~)` proofs (4-word node layout), and promotable `PlainBST` lookup laws |
| [`Data.Tree.AVL.Dependent`](https://github.com/TharkunAB/dependent-libraries/blob/main/dependent-containers/src/Data/Tree/AVL/Dependent.hs) | Intrinsically bound-indexed and height-balanced `AVL` trees (all four LL/LR/RL/RR rotations, 5-word node layout with zero proof words) and height-erased `AVLMap` |
| [`Data.Tree.RedBlack.Dependent`](https://github.com/TharkunAB/dependent-libraries/blob/main/dependent-containers/src/Data/Tree/RedBlack/Dependent.hs) | Intrinsically bound-indexed, color-invariant, and black-height-balanced Red-Black trees (`RB`, Okasaki insertion, 4-word node layout) and root-blackened `RBMap` |
| [`Data.Heap.Dependent`](https://github.com/TharkunAB/dependent-libraries/blob/main/dependent-containers/src/Data/Heap/Dependent.hs) | Intrinsically min-heap-ordered and rank-balanced Leftist priority queues (`LeftistHeap`, `MinHeap`, `HNode` retaining rank directly without `SNat` witnesses, O(1) `findMin`, O(log n) `mergeHeap`/`insertHeap`/`deleteMin`, and verified O(n log n) `heapSort`) |
| [`Data.NatMap.Dependent`](https://github.com/TharkunAB/dependent-libraries/blob/main/dependent-containers/src/Data/NatMap/Dependent.hs) | Canonical binary natural keys (`Pos`, `BinNat`), sparse O(log k) binary radix tries (`PosMap`, `NatMap`) with pruning deletion and lookup/insert/delete/map laws |
| [`Data.NatSet.Dependent`](https://github.com/TharkunAB/dependent-libraries/blob/main/dependent-containers/src/Data/NatSet/Dependent.hs) | Sparse O(log k) binary radix sets (`PosSet`, `NatSet`) with union, intersection, difference, pruning deletion, and propositional set-algebra laws |
| [`Data.IntMap.Dependent`](https://github.com/TharkunAB/dependent-libraries/blob/main/dependent-containers/src/Data/IntMap/Dependent.hs) | Big-endian radix Patricia trie (`IntMap`) keyed by machine `Int` with statically non-empty internal `BinTree` nodes, O(min(n, W)) operations, and signed ascending `toAscList` |
| [`Data.IntSet.Dependent`](https://github.com/TharkunAB/dependent-libraries/blob/main/dependent-containers/src/Data/IntSet/Dependent.hs) | Big-endian radix Patricia set (`IntSet`) over machine `Int` keys backed by `Data.IntMap.Dependent` |
| [`Data.Sequence.Dependent`](https://github.com/TharkunAB/dependent-libraries/blob/main/dependent-containers/src/Data/Sequence/Dependent.hs) | Size-indexed 2-3 finger trees (`Seq`, `FingerTree`, retaining node sizes directly without `SNat` witnesses) with O(1) amortized `consSeq`/`snocSeq`/`viewLSeq`/`viewRSeq`, O(log(min(m, n))) `appendSeq`, total non-empty `headSeq`/`lastSeq`, and total bounds-checked `indexSeq` |
| [`Data.Graph.Dependent`](https://github.com/TharkunAB/dependent-libraries/blob/main/dependent-containers/src/Data/Graph/Dependent.hs) | Vertex-count-indexed finite directed and weighted graphs (`Graph n`, `WeightedGraph`), certified `Edge`/`Path` witnesses, shortest-path BFS, Kahn topological sort / cycle detection, Kosaraju SCCs, and Dijkstra shortest paths |
| [`Data.Map.Dependent`](https://github.com/TharkunAB/dependent-libraries/blob/main/dependent-containers/src/Data/Map/Dependent.hs) | Intrinsically ordered, height-balanced finite maps (`Map`) backed by `AVLMap` |
| [`Data.Set.Dependent`](https://github.com/TharkunAB/dependent-libraries/blob/main/dependent-containers/src/Data/Set/Dependent.hs) | Intrinsically ordered, height-balanced finite sets (`Set`) backed by unit-valued `Map` |
| [`Data.Tree.Dependent`](https://github.com/TharkunAB/dependent-libraries/blob/main/dependent-containers/src/Data/Tree/Dependent.hs) | Certified rose trees (`Tree`), `AllTree`/`AnyTree` predicates and decision procedures, and verified size and functor laws |
| [`Data.Trie.Dependent`](https://github.com/TharkunAB/dependent-libraries/blob/main/dependent-containers/src/Data/Trie/Dependent.hs) | Comparator-driven prefix tries (`Trie k v`) with height-balanced AVL `ChildMap` edges, `subTrie`, `keysWithPrefixTrie`, `pruneTrie`, `toAscListTrie`, and verified lookup/insert/delete/map laws |
| [`Data.Queue.Dependent`](https://github.com/TharkunAB/dependent-libraries/blob/main/dependent-containers/src/Data/Queue/Dependent.hs) | Size-indexed purely functional FIFO queues (`Queue n a`, indexed directly by retained fields) with O(1) amortized enqueue/dequeue and total non-empty operations |
| [`Data.Deque.Dependent`](https://github.com/TharkunAB/dependent-libraries/blob/main/dependent-containers/src/Data/Deque/Dependent.hs) | Length-indexed purely functional Okasaki banker's double-ended queues (`Deque n a`, indexed directly by retained front/rear sizes) with O(1) worst-case `headD`/`lastD` and O(1) amortized `unconsD`/`unsnocD` |
| [`Data.Stream.Dependent`](https://github.com/TharkunAB/dependent-libraries/blob/2b94bfb7f6f83e994b7b8017bc080c30ecc53f4c/dependent-containers/src/Data/Stream/Dependent.hs) | Lazy streams (`Stream a`) with observers `hd` and `tl`, combinators `repeatS`, `iterateS`, `mapS`, and `zipWithS`, and finite-prefix bisimulation laws |

### `dependent-array` {#dependent-array}

Length- and dimension-indexed immutable and linear mutable arrays, matrices,
bitsets, ring buffers, union-find, byte slices, linear byte buffers, and
validated UTF-8 text combining `-XDependentTypes` with `dependent-linear`. Source: [`dependent-array/`](https://github.com/TharkunAB/dependent-libraries/tree/main/dependent-array).

| Module | Contents |
| :--- | :--- |
| [`Data.Array.Mutable.Linear.Dependent`](https://github.com/TharkunAB/dependent-libraries/blob/main/dependent-array/src/Data/Array/Mutable/Linear/Dependent.hs) | Linearly owned length-indexed mutable arrays (`MArray n a`), `allocArray`, `thaw`, zero-bounds-check `read`/`write`/`modifyIx`/`swap`, and zero-copy safe `freeze` |
| [`Data.Array.Linear.Dependent`](https://github.com/TharkunAB/dependent-libraries/blob/main/dependent-array/src/Data/Array/Linear/Dependent.hs) | Unified linear length-indexed mutable arrays (`LArray` over `MutableArray#` and unboxed `LIntArray` over `MutableByteArray#`) with `Fin`/`Ix` bounds safety, `Ur`/linear `(,)`, O(1) zero-copy freezing, and in-place worst-case O(n log n) unboxed heapsort (`sortLIntArray`) |
| [`Data.Array.Dependent`](https://github.com/TharkunAB/dependent-libraries/blob/main/dependent-array/src/Data/Array/Dependent.hs) | Length-indexed immutable arrays (`Array n a`), machine-word verified indices (`Ix n`), `tabulateArray`, `indexArray`, `mapArray`, `zipWithArray`, and bulk `appendArray`/`sliceArray`/`splitAtArray` |
| [`Data.Array.Int.Dependent`](https://github.com/TharkunAB/dependent-libraries/blob/main/dependent-array/src/Data/Array/Int/Dependent.hs) | Length-indexed unboxed `Int` arrays (`IntArray n`, `ByteArray#`) and linear mutable `MIntArray n` with unboxed `Int#` reads/writes and zero-copy `freezeIntArray` |
| [`Data.Matrix.Dependent`](https://github.com/TharkunAB/dependent-libraries/blob/main/dependent-array/src/Data/Matrix/Dependent.hs) | Dimension-indexed 2D matrices (`Matrix`, unboxed row-major `IntMatrix`, linear `MIntMatrix`) with `transposeIntMatrix`, `addIntMatrix`, `traceIntMatrix`, `matVecMulInt`, and statically dimension-checked `mulIntMatrix` |
| [`Data.BitSet.Dependent`](https://github.com/TharkunAB/dependent-libraries/blob/main/dependent-array/src/Data/BitSet/Dependent.hs) | Domain-indexed bit-packed sets (`BitSet n`, linear `MBitSet n`) with O(1) zero-bounds-check queries/updates, hardware `popCnt#`, word-at-a-time set algebra, and zero-copy `freezeMBitSet` |
| [`Data.RingBuffer.Dependent`](https://github.com/TharkunAB/dependent-libraries/blob/main/dependent-array/src/Data/RingBuffer/Dependent.hs) | Positive-capacity-indexed linear circular ring buffers (`RingBuffer cap a`) enforcing `LTNat Zero cap` at allocation with O(1) double-ended operations, leak-free clearing, and zero reallocation |
| [`Data.DisjointSet.Dependent`](https://github.com/TharkunAB/dependent-libraries/blob/main/dependent-array/src/Data/DisjointSet/Dependent.hs) | Domain-indexed linear mutable union-find (`DisjointSet n`) backed by unboxed `MutableByteArray#` parent and rank arrays with path halving, union-by-rank, and O(1) `numComponents` |
| [`Data.ByteSlice.Dependent`](https://github.com/TharkunAB/dependent-libraries/blob/main/dependent-array/src/Data/ByteSlice/Dependent.hs) | Length-indexed zero-copy `ByteArray#` slices (`ByteSlice n`) and linear mutable `MByteBuffer n` with O(1) slicing, `compareByteArrays#`, unboxed FNV-1a `hashBytes`, and zero-copy `freezeMByteBuffer` |
| [`Data.Buffer.Linear.Dependent`](https://github.com/TharkunAB/dependent-libraries/blob/main/dependent-array/src/Data/Buffer/Linear/Dependent.hs) | Capacity- and cursor-indexed linear byte buffers (`ByteBuffer`) with statically tracked write bounds |
| [`Data.Text.UTF8.Dependent`](https://github.com/TharkunAB/dependent-libraries/blob/main/dependent-array/src/Data/Text/UTF8/Dependent.hs) | Length-indexed RFC 3629 validated UTF-8 text (`Utf8Text`) backed by unboxed `ByteArray#` |

### `dependent-transformers` {#dependent-transformers}

Composable verified monad transformers with FunExt-free setoid monad, lifting,
and effect laws. Source: [`dependent-transformers/`](https://github.com/TharkunAB/dependent-libraries/tree/main/dependent-transformers).

| Module | Contents |
| :--- | :--- |
| [`Control.Monad.Lawful.Dependent`](https://github.com/TharkunAB/dependent-libraries/blob/main/dependent-transformers/src/Control/Monad/Lawful/Dependent.hs) | Proof-free computational superclasses (`LawfulMonadCore`, `LawfulMonadTransCore`, `LawfulMonoidCore`) and FunExt-free setoid `LawfulMonad`/`LawfulMonadTrans` subclasses with `MonadSpec`/`MonadWitness` and verified `Identity`, `Maybe`, and `Either` instances |
| [`Control.Monad.Chain.Dependent`](https://github.com/TharkunAB/dependent-libraries/blob/main/dependent-transformers/src/Control/Monad/Chain/Dependent.hs) | Retained-argument-friendly chaining combinators for `Maybe`, `Either`, `Sigma`, `Dec`, and `ExceptT` preserving `foreach`-bound variables for downstream indices and proofs |
| [`Control.Monad.Trans.Identity.Dependent`](https://github.com/TharkunAB/dependent-libraries/blob/main/dependent-transformers/src/Control/Monad/Trans/Identity/Dependent.hs) | Verified zero-cost `newtype` `IdentityT` transformer with `LawfulMonadCore`/`LawfulMonad` and `LawfulMonadTrans` instances |
| [`Control.Monad.Trans.Reader.Dependent`](https://github.com/TharkunAB/dependent-libraries/blob/main/dependent-transformers/src/Control/Monad/Trans/Reader/Dependent.hs) | Verified `ReaderT` transformer with `ask`/`asks`/`local`, lifting laws, and Reader algebraic laws (`localId`, `localComp`, `askLocal`, `askBindDrop`) |
| [`Control.Monad.Trans.State.Dependent`](https://github.com/TharkunAB/dependent-libraries/blob/main/dependent-transformers/src/Control/Monad/Trans/State/Dependent.hs) | Verified `StateT` transformer with `get`/`put`/`gets`/`modify`, lifting laws, and all four Put-Get laws (`putPut`, `putGet`, `getPut`, `getGet`) |
| [`Control.Monad.Trans.Except.Dependent`](https://github.com/TharkunAB/dependent-libraries/blob/main/dependent-transformers/src/Control/Monad/Trans/Except/Dependent.hs) | Verified `ExceptT` transformer with `throwE`/`catchE`, lifting laws, and exception laws (`throwBind`, `catchPure`, `catchThrow`, `catchAssoc`) |
| [`Control.Monad.Trans.Writer.Dependent`](https://github.com/TharkunAB/dependent-libraries/blob/main/dependent-transformers/src/Control/Monad/Trans/Writer/Dependent.hs) | Verified accumulating `WriterT` transformer with `LawfulMonoid`, `tell`/`listen`/`pass`, lifting laws, and Writer laws (`tellMempty`, `tellAppend`, `listenPure`, `listenTell`, `passPureId`) |

### `dependent-mtl` {#dependent-mtl}

Lawful mtl-style capability classes that lift automatically across arbitrary
stacks of `IdentityT`, `ReaderT`, `StateT`, `ExceptT`, and `WriterT` without
function extensionality. Source: [`dependent-mtl/`](https://github.com/TharkunAB/dependent-libraries/tree/main/dependent-mtl).

| Module | Contents |
| :--- | :--- |
| [`Control.Monad.Reader.Class.Dependent`](https://github.com/TharkunAB/dependent-libraries/blob/main/dependent-mtl/src/Control/Monad/Reader/Class/Dependent.hs) | `LawfulMonadReaderCore` / `LawfulMonadReader` (`mAsk`, `mAsks`, `mLocal`) with verified laws lifting across `ReaderT`, `IdentityT`, `StateT`, `ExceptT`, and `WriterT` |
| [`Control.Monad.State.Class.Dependent`](https://github.com/TharkunAB/dependent-libraries/blob/main/dependent-mtl/src/Control/Monad/State/Class/Dependent.hs) | `LawfulMonadStateCore` / `LawfulMonadState` (`mGet`, `mPut`, `mGets`, `mModify`) with verified Put-Get laws lifting across `StateT`, `IdentityT`, `ReaderT`, `ExceptT`, and `WriterT` |
| [`Control.Monad.Error.Class.Dependent`](https://github.com/TharkunAB/dependent-libraries/blob/main/dependent-mtl/src/Control/Monad/Error/Class/Dependent.hs) | `LawfulMonadErrorCore` / `LawfulMonadError` (`mThrowError`, `mCatchError`) with verified exception laws lifting across `Either`, `ExceptT`, `IdentityT`, `ReaderT`, `StateT`, and `WriterT` |
| [`Control.Monad.Writer.Class.Dependent`](https://github.com/TharkunAB/dependent-libraries/blob/main/dependent-mtl/src/Control/Monad/Writer/Class/Dependent.hs) | `LawfulMonadWriterCore` / `LawfulMonadWriter` (`mWriter`, `mTell`, `mListen`, `mPass`) with verified Writer laws lifting across `WriterT`, `IdentityT`, `ReaderT`, `StateT`, and `ExceptT` |

### `dependent-stm` {#dependent-stm}

Zero-extra-dependency Software Transactional Memory primitives built directly
on `GHC.Conc.Sync` from `base`. Source: [`dependent-stm/`](https://github.com/TharkunAB/dependent-libraries/tree/main/dependent-stm).

| Module | Contents |
| :--- | :--- |
| [`Control.Concurrent.STM.Dependent`](https://github.com/TharkunAB/dependent-libraries/blob/main/dependent-stm/src/Control/Concurrent/STM/Dependent.hs) | Umbrella re-exporting `STM`, `TVar`, `atomically`, `retry`, `orElse`, `InvTVar`, `DTMVar`, and `DTBQueue` |
| [`Control.Concurrent.STM.Invariant.Dependent`](https://github.com/TharkunAB/dependent-libraries/blob/main/dependent-stm/src/Control/Concurrent/STM/Invariant/Dependent.hs) | `checkSTM`, invariant-carrying `InvTVar a p` (`newInvTVar`, `readInvTVar`, `writeInvTVar`, `modifyInvTVar`, `stateInvTVar`, `waitUntilInvTVar`, `waitUpdateInvTVar`), and synchronizing `DTMVar` |
| [`Control.Concurrent.STM.TBQueue.Dependent`](https://github.com/TharkunAB/dependent-libraries/blob/main/dependent-stm/src/Control/Concurrent/STM/TBQueue/Dependent.hs) | Capacity-indexed two-list FIFO `DTBQueue cap a` indexed directly by its retained capacity (`LTNat Zero cap` at creation) and preserving `LE sz cap` inside every STM transaction |

---

## `dependent-base` API reference (preloaded in Wasm) {#dependent-base}

### How `dependent-base` reuse relates to PLFA

In [*Programming Language Foundations in Agda*](https://plfa.inf.ed.ac.uk/)
(PLFA), `Naturals` defines `ℕ` and `_+_` from scratch, binds Agda's
`{-# BUILTIN NATURAL ℕ #-}` pragma for decimal numerals, and later chapters
switch to Agda's standard library (`Data.Nat`, `Data.List`,
`Relation.Binary.PropositionalEquality`).

In PLFH, Haskell datatypes are nominal and `Num Nat` / `FromNatural Nat`
instances are global. Reusing `Data.Nat.Dependent.Nat` and stock `Prelude`
`List a` keeps one shared `Nat` and one shared list type across all 25
chapters, while chapters such as [Induction](/induction/) and [Lists](/lists/)
still prove the inductive theorems (`plusIdentityR`, `plusSuc`, `plusAssoc`,
`plusComm`, `appendAssoc`, `lengthAppendLaw`, `lengthMapLaw`) inline.

### Interactive GHCi tips

Inspect any `dependent-base` module in the browser GHCi prompt with
`:browse Prelude.Dependent`, `:browse Data.Nat.Dependent`,
`:browse Data.Function.Dependent`, `:browse Data.Vec.Dependent`, or
`:browse PLFH.Part1.Naturals`.

`Data.Nat.Dependent.Nat` derives `Show` (printing `Succ (Succ Zero)`) and
provides `Num Nat` / `FromNatural Nat` for decimal literals (`2 :: Nat`). Use
`natToInt` or `natToInteger` to print a Peano natural in decimal:

```text
ghci> natToInt (plus 2 3)
5
```

### Search `dependent-base` (mini-Hoogle)

<div id="plfh-depbase-hoogle" class="plfh-hoogle"></div>
<script type="module" src="/wasm/plfh-hoogle.mjs"></script>

### `dependent-base` module index

- [`Prelude.Dependent`](#preludedependent)
- [`Data.Function.Dependent`](#datafunctiondependent)
- [`Data.Type.Equality.Dependent`](#datatypeequalitydependent) &middot; [`Data.Type.Ord.Dependent.Axioms`](https://github.com/TharkunAB/dependent-libraries/blob/main/dependent-base/src/Data/Type/Ord/Dependent/Axioms.hs)
- [`Data.Nat.Dependent`](#datanatdependent) &middot; [`Data.Nat.Dependent.Properties`](#datanatdependentproperties) &middot; [`Data.Ord.Dependent`](https://github.com/TharkunAB/dependent-libraries/blob/main/dependent-base/src/Data/Ord/Dependent.hs)
- [`Data.List.Dependent`](#datalistdependent) &middot; [`Data.List.Dependent.Properties`](#datalistdependentproperties) &middot; [`Data.List.Dependent.All`](#datalistdependentall) &middot; [`Data.List.NonEmpty.Dependent`](https://github.com/TharkunAB/dependent-libraries/blob/main/dependent-base/src/Data/List/NonEmpty/Dependent.hs)
- [`Data.Vec.Dependent`](#datavecdependent) &middot; [`Data.Vec.Dependent.Properties`](#datavecdependentproperties)
- [`Data.Fin.Dependent`](#datafindependent)
- [`Data.Sigma.Dependent`](#datasigmadependent) &middot; [`Data.Exists.Dependent`](#dataexistsdependent)
- [`Data.Decision`](#datadecision)
- [`Data.Bool.Dependent`](#databooldependent) &middot; [`Data.Maybe.Dependent`](#datamaybedependent) &middot; [`Data.Either.Dependent`](#dataeitherdependent) &middot; [`Data.Tuple.Dependent`](#datatupledependent)

---

### `Prelude.Dependent` {#preludedependent}

Source: [on-site `Prelude/Dependent.hs`](/source/dependent-base/prelude/dependent/) ·
[GitHub](https://github.com/TharkunAB/dependent-libraries/blob/main/dependent-base/src/Prelude/Dependent.hs)

Umbrella prelude re-exporting core `base` types and classes (`Type`,
`Matchability (..)`, `M`, `U`, `Eq (..)`, `Ord (..)`, `Show (..)`, `Num (..)`,
`Int`, `Integer`, `Char`, `String`, `Ordering (..)`) together with the primary
operations and types from all `Data.*.Dependent` modules and `Data.Decision`.
Every re-exported symbol's exact type appears in its defining module below.

---

### `Data.Function.Dependent` {#datafunctiondependent}

Source: [on-site `Data/Function/Dependent.hs`](/source/dependent-base/data/function/dependent/) ·
[GitHub](https://github.com/TharkunAB/dependent-libraries/blob/main/dependent-base/src/Data/Function/Dependent.hs)

Dependent and matchability-polymorphic function combinators that generalize
ordinary `Prelude` operations without breaking non-dependent call sites.

```haskell
infixr 9 .
(.) :: forall {a} {b} {m :: Matchability} (c :: b %m -> Type).
       (foreach (y :: b) -> c y)
    -> foreach (f :: a -> b)
    -> foreach (x :: a)
    -> c (f x)

composeDep :: forall {a} {mb :: Matchability} {b :: a %mb -> Type}
                     {mc :: Matchability} (c :: a %mc -> Type).
              (foreach (x :: a) -> b x -> c x)
           -> (foreach (x :: a) -> b x)
           -> foreach (x :: a)
           -> c x

composeSigma :: forall {a} (b :: a %U -> Type) {d}.
                (Sigma a b -> d)
             -> (foreach (x :: a) -> b x)
             -> foreach (x :: a)
             -> d

infixr 0 $
($) :: forall {a} {m :: Matchability} (b :: a %m -> Type).
       (foreach (x :: a) -> b x)
    -> foreach (x :: a)
    -> b x

applyDep :: forall {a} {m :: Matchability} (b :: a %m -> Type).
            (foreach (x :: a) -> b x)
         -> foreach (x :: a)
         -> b x

id       :: a -> a
idDep    :: forall {a}. foreach (x :: a) -> a
const    :: a -> b -> a
constDep :: forall {a} {b}. a -> foreach (y :: b) -> a
flip     :: (a -> b -> c) -> b -> a -> c

flipDep :: forall {a} {b} {m :: Matchability} (c :: a %U -> b %m -> Type).
           (foreach (x :: a) -> foreach (y :: b) -> c x y)
        -> foreach (y :: b)
        -> foreach (x :: a)
        -> c x y

infixl 0 `on`
on :: forall a b c. (b -> b -> c) -> (a -> b) -> a -> a -> c
```

---

### `Data.Type.Equality.Dependent` {#datatypeequalitydependent}

Source: [on-site `Data/Type/Equality/Dependent.hs`](/source/dependent-base/data/type/equality/dependent/) ·
[GitHub](https://github.com/TharkunAB/dependent-libraries/blob/main/dependent-base/src/Data/Type/Equality/Dependent.hs)

Propositional equality, visible matchability-polymorphic congruence,
substitution, ASCII equational reasoning, and the `Inspect` view idiom.

```haskell
-- Re-exported equality and matchability types
data (a :: k) :~: (b :: k) where
  Refl :: a :~: a

data (a :: k1) :~~: (b :: k2) where
  HRefl :: a :~~: a

type (~) :: forall {k}. k -> k -> Constraint
data Matchability = Matchable | Unmatchable
type M = Matchable
type U = Unmatchable

-- Symmetry, transitivity, and transport
sym       :: (a :~: b) -> (b :~: a)
trans     :: (a :~: b) -> (b :~: c) -> (a :~: c)
castWith  :: (a :~: b) -> a -> b
gcastWith :: (a :~: b) -> ((a ~ b) => r) -> r

-- Visible matchability-polymorphic congruence
cong :: forall {a} {b} {m :: Matchability}.
        forall (f :: a %m -> b)
     -> forall (x :: a) (y :: a).
        x :~: y -> f x :~: f y

cong2 :: forall {a} {b} {c} {m1 :: Matchability} {m2 :: Matchability}.
         forall (f :: a %m1 -> b %m2 -> c)
      -> forall (x1 :: a) (y1 :: a) (x2 :: b) (y2 :: b).
         x1 :~: y1 -> x2 :~: y2 -> f x1 x2 :~: f y1 y2

congApp :: forall {a} {b} {m :: Matchability} {f :: a %m -> b} {g :: a %m -> b} (x :: a).
           f :~: g -> f x :~: g x

-- Substitution and local rewriting
subst :: forall {k} {m :: Matchability}.
         forall (p :: k %m -> Type)
      -> forall {x :: k} {y :: k}.
         x :~: y -> p x -> p y

substImplicit :: forall {k} {m :: Matchability} (p :: k %m -> Type) {x :: k} {y :: k}.
                 x :~: y -> p x -> p y

rewrite      :: forall {k} (a :: k) (b :: k) r. (a :~: b) -> ((a ~ b) => r) -> r
withEquality :: forall {k} (a :: k) (b :: k) r. (a :~: b) -> ((a ~ b) => r) -> r

-- ASCII equational reasoning
begin    :: forall {k} (x :: k) (y :: k). (x :~: y) -> (x :~: y)
stepEq   :: forall {k} (y :: k) {x :: k} {z :: k}. (x :~: y) -> (y :~: z) -> (x :~: z)  -- infixr 2
stepRefl :: forall {k} (x :: k) (y :: k). (x :~: y) -> (x :~: y)
(===)    :: forall {k} (x :: k) (y :: k) (z :: k). (x :~: y) -> (y :~: z) -> (x :~: z)  -- infixr 2
qed      :: forall {k} (x :: k). x :~: x

-- Inspect view idiom
data Inspect (lhs :: b) where
  Reveal :: foreach (y :: b) -> (lhs :~: y) -> Inspect lhs

inspect :: forall {a} {b}. foreach (f :: a -> b) -> foreach (x :: a) -> Inspect (f x)
```

---

### `Data.Nat.Dependent` {#datanatdependent}

Source: [on-site `Data/Nat/Dependent.hs`](/source/dependent-base/data/nat/dependent/) ·
[GitHub](https://github.com/TharkunAB/dependent-libraries/blob/main/dependent-base/src/Data/Nat/Dependent.hs)

Peano natural numbers (`Nat`) with `Eq`, `Ord`, `Show`, `Num`, and
`FromNatural` numeral literals (`0`, `1`, `2`, ...), total structural
arithmetic with checked open source equations, and inductive ordering
relations.

```haskell
data Nat = Zero | Succ Nat  -- deriving (Eq, Ord, Show); instances Num Nat, FromNatural Nat
type Size = Nat

infixl 6 type +
type (m :: Nat) + (n :: Nat) = plus m n

plus       :: Nat -> Nat -> Nat
mul        :: Nat -> Nat -> Nat
minus      :: Nat -> Nat -> Nat
minNat     :: Nat -> Nat -> Nat
maxNat     :: Nat -> Nat -> Nat
eqNat      :: Nat -> Nat -> Bool
compareNat :: Nat -> Nat -> Ordering

natToInt     :: Nat -> Int
natToInteger :: Nat -> Integer

data LE (m :: Nat) (n :: Nat) where
  LEZero :: forall {n :: Nat}. LE Zero n
  LESucc :: forall {m :: Nat} {n :: Nat}. LE m n -> LE (Succ m) (Succ n)

type LTNat (m :: Nat) (n :: Nat) = LE (Succ m) n
```

### `Data.Nat.Dependent.Properties` {#datanatdependentproperties}

Source: [on-site `Data/Nat/Dependent/Properties.hs`](/source/dependent-base/data/nat/dependent/properties/) ·
[GitHub](https://github.com/TharkunAB/dependent-libraries/blob/main/dependent-base/src/Data/Nat/Dependent/Properties.hs)

Arithmetic and order lemmas for Peano naturals.

```haskell
congSucc      :: forall (m :: Nat) (n :: Nat). m :~: n -> Succ m :~: Succ n
congFirst     :: forall (f :: Nat %U -> Nat %U -> Nat) r m n. m :~: n -> f m r :~: f n r
succInjective :: forall {m :: Nat} {n :: Nat}. Succ m :~: Succ n -> m :~: n
eqNatRefl     :: foreach (n :: Nat) -> eqNat n n :~: True

-- Addition
plusZero  :: foreach (m :: Nat) -> plus m Zero :~: m
plusSucc  :: foreach (m :: Nat) -> foreach (n :: Nat) -> plus m (Succ n) :~: Succ (plus m n)
plusAssoc :: foreach (m :: Nat) -> foreach (n :: Nat) -> foreach (p :: Nat)
          -> plus (plus m n) p :~: plus m (plus n p)
plusComm  :: foreach (m :: Nat) -> foreach (n :: Nat) -> plus m n :~: plus n m

-- Multiplication
mulZero     :: foreach (m :: Nat) -> mul m Zero :~: Zero
mulSucc     :: foreach (m :: Nat) -> foreach (n :: Nat) -> mul m (Succ n) :~: plus m (mul m n)
mulOneL     :: foreach (n :: Nat) -> mul (Succ Zero) n :~: n
mulOneR     :: foreach (m :: Nat) -> mul m (Succ Zero) :~: m
mulDistribR :: foreach (m :: Nat) -> foreach (n :: Nat) -> foreach (p :: Nat)
            -> mul (plus m n) p :~: plus (mul m p) (mul n p)
mulDistribL :: foreach (m :: Nat) -> foreach (n :: Nat) -> foreach (p :: Nat)
            -> mul m (plus n p) :~: plus (mul m n) (mul m p)
mulAssoc    :: foreach (m :: Nat) -> foreach (n :: Nat) -> foreach (p :: Nat)
            -> mul (mul m n) p :~: mul m (mul n p)
mulComm     :: foreach (m :: Nat) -> foreach (n :: Nat) -> mul m n :~: mul n m

-- Truncated subtraction (monus)
minusZeroR :: foreach (m :: Nat) -> minus m Zero :~: m
minusDiag  :: foreach (n :: Nat) -> minus n n :~: Zero

-- Order (LE)
leRefl    :: foreach (n :: Nat) -> LE n n
leTrans   :: forall {m :: Nat} {n :: Nat} {p :: Nat}. LE m n -> LE n p -> LE m p
leAntisym :: forall {m :: Nat} {n :: Nat}. LE m n -> LE n m -> m :~: n
leSuccR   :: forall {m :: Nat} {n :: Nat}. LE m n -> LE m (Succ n)
invLESucc :: forall {m :: Nat} {n :: Nat}. LE (Succ m) (Succ n) -> LE m n
decLE     :: foreach (m :: Nat) -> foreach (n :: Nat) -> Dec (LE m n)
```

---

### `Data.List.Dependent` {#datalistdependent}

Source: [on-site `Data/List/Dependent.hs`](/source/dependent-base/data/list/dependent/) ·
[GitHub](https://github.com/TharkunAB/dependent-libraries/blob/main/dependent-base/src/Data/List/Dependent.hs)

Certified total operations directly over stock `Prelude` lists `[a]`.

```haskell
size         :: forall a. [a] -> Nat
(++)         :: [a] -> [a] -> [a]
map          :: (a -> b) -> [a] -> [b]
foldr        :: (a -> b -> b) -> b -> [a] -> b
zip          :: [a] -> [b] -> [(a, b)]
zipWith      :: (a -> b -> c) -> [a] -> [b] -> [c]
reverse      :: [a] -> [a]
shunt        :: forall a. [a] -> [a] -> [a]
reverseShunt :: forall a. [a] -> [a]
takeSize     :: forall a. Nat -> [a] -> [a]
```

### `Data.List.Dependent.Properties` {#datalistdependentproperties}

Source: [on-site `Data/List/Dependent/Properties.hs`](/source/dependent-base/data/list/dependent/properties/) ·
[GitHub](https://github.com/TharkunAB/dependent-libraries/blob/main/dependent-base/src/Data/List/Dependent/Properties.hs)

Length, concatenation, functor, zip, and reversal laws for stock lists.

```haskell
consCong :: forall {a}. foreach (x :: a)
         -> forall {xs :: [a]} {ys :: [a]}. xs :~: ys -> (x : xs) :~: (x : ys)

appendNilR  :: forall a. foreach (xs :: [a]) -> (xs ++ '[]) :~: xs
appendAssoc :: forall a. foreach (xs :: [a]) -> foreach (ys :: [a]) -> foreach (zs :: [a])
            -> ((xs ++ ys) ++ zs) :~: (xs ++ (ys ++ zs))

mapId      :: forall a. foreach (xs :: [a]) -> map id xs :~: xs
mapCompose :: forall a b c. foreach (g :: b -> c) -> foreach (f :: a -> b) -> foreach (xs :: [a])
           -> map (g . f) xs :~: map g (map f xs)
mapAppend  :: forall a b. foreach (f :: a -> b) -> foreach (xs :: [a]) -> foreach (ys :: [a])
           -> map f (xs ++ ys) :~: (map f xs ++ map f ys)

lengthAppend     :: forall a. foreach (xs :: [a]) -> foreach (ys :: [a])
                 -> size (xs ++ ys) :~: plus (size xs) (size ys)
lengthMap        :: forall a b. foreach (f :: a -> b) -> foreach (xs :: [a])
                 -> size (map f xs) :~: size xs
lengthZip        :: forall a b. foreach (xs :: [a]) -> foreach (ys :: [b])
                 -> size (zip xs ys) :~: minNat (size xs) (size ys)
lengthZipWith    :: forall a b c. foreach (f :: a -> b -> c) -> foreach (xs :: [a]) -> foreach (ys :: [b])
                 -> size (zipWith f xs ys) :~: minNat (size xs) (size ys)
lengthZipMap     :: forall a b c d. foreach (pre :: a -> b) -> foreach (combine :: b -> c -> d)
                 -> foreach (xs :: [a]) -> foreach (ys :: [c])
                 -> size (zipWith combine (map pre xs) ys) :~: minNat (size xs) (size ys)
lengthMapZip     :: forall a b c. foreach (f :: (a, b) -> c) -> foreach (xs :: [a]) -> foreach (ys :: [b])
                 -> size (map f (zip xs ys)) :~: minNat (size xs) (size ys)

lengthReverse          :: forall a. foreach (xs :: [a]) -> size (reverse xs) :~: size xs
lengthShunt            :: forall a. foreach (xs :: [a]) -> foreach (acc :: [a])
                       -> size (shunt xs acc) :~: plus (size xs) (size acc)
lengthReverseShunt     :: forall a. foreach (xs :: [a]) -> size (reverseShunt xs) :~: size xs
shuntAppend            :: forall a. foreach (xs :: [a]) -> foreach (ys :: [a])
                       -> shunt xs ys :~: (reverseShunt xs ++ ys)
reverseShuntInvolutive :: forall a. foreach (xs :: [a]) -> reverseShunt (reverseShunt xs) :~: xs
lengthTakeSize         :: forall a. foreach (n :: Nat) -> foreach (xs :: [a])
                       -> size (takeSize n xs) :~: minNat n (size xs)
```

### `Data.List.Dependent.All` {#datalistdependentall}

Source: [on-site `Data/List/Dependent/All.hs`](/source/dependent-base/data/list/dependent/all/) ·
[GitHub](https://github.com/TharkunAB/dependent-libraries/blob/main/dependent-base/src/Data/List/Dependent/All.hs)

Matchability-polymorphic universal (`All`) and existential (`Any`) list
predicates, typed list membership (`Elem`), and decision procedures.

```haskell
type All :: forall {a} {m :: Matchability}. (a %m -> Type) -> [a] -> Type
data All p xs where
  AllNil  :: forall {a} {m :: Matchability} {p :: a %m -> Type}. All p '[]
  AllCons :: forall {a} {m :: Matchability} {p :: a %m -> Type} {x :: a} {xs :: [a]}.
             p x -> All p xs -> All p (x : xs)

type Any :: forall {a} {m :: Matchability}. (a %m -> Type) -> [a] -> Type
data Any p xs where
  Here  :: forall {a} {m :: Matchability} {p :: a %m -> Type} {x :: a} {xs :: [a]}.
           p x -> Any p (x : xs)
  There :: forall {a} {m :: Matchability} {p :: a %m -> Type} {x :: a} {xs :: [a]}.
           Any p xs -> Any p (x : xs)

type Elem :: forall {a}. a -> [a] -> Type
type Elem x xs = Any ((:~:) x) xs

lookupAll :: forall {a} {m :: Matchability} {p :: a %m -> Type} {x :: a} {xs :: [a]}.
             All p xs -> Elem x xs -> p x

tabulateAll :: forall {a} {m :: Matchability} {p :: a %m -> Type}.
               foreach (xs :: [a]) -> (forall (x :: a). Elem x xs -> p x) -> All p xs

mapAll :: forall {a} {m1 :: Matchability} {m2 :: Matchability}
                 {p :: a %m1 -> Type} {q :: a %m2 -> Type} {xs :: [a]}.
          (forall {x :: a}. p x -> q x) -> All p xs -> All q xs

mapAny :: forall {a} {m1 :: Matchability} {m2 :: Matchability}
                 {p :: a %m1 -> Type} {q :: a %m2 -> Type} {xs :: [a]}.
          (forall {x :: a}. p x -> q x) -> Any p xs -> Any q xs

allAppend :: forall {a} {m :: Matchability} {p :: a %m -> Type} {xs :: [a]} {ys :: [a]}.
             All p xs -> All p ys -> All p (xs ++ ys)

splitAllAppend :: forall {a} {m :: Matchability} {p :: a %m -> Type} (ys :: [a]).
                  foreach (xs :: [a]) -> All p (xs ++ ys) -> (All p xs, All p ys)

decAll  :: forall {a} {m :: Matchability} {p :: a %m -> Type}.
           (foreach (x :: a) -> Dec (p x)) -> foreach (xs :: [a]) -> Dec (All p xs)
decAny  :: forall {a} {m :: Matchability} {p :: a %m -> Type}.
           (foreach (x :: a) -> Dec (p x)) -> foreach (xs :: [a]) -> Dec (Any p xs)
decElem :: forall {a}. DecEq a
        => foreach (x :: a) -> foreach (xs :: [a]) -> Dec (Elem x xs)
```

---

### `Data.Vec.Dependent` {#datavecdependent}

Source: [on-site `Data/Vec/Dependent.hs`](/source/dependent-base/data/vec/dependent/) ·
[GitHub](https://github.com/TharkunAB/dependent-libraries/blob/main/dependent-base/src/Data/Vec/Dependent.hs)

Length-indexed vectors (`Vec`), total `Fin`-indexed lookup and update, and
verified adapters to and from stock `[a]`.

```haskell
data Vec a (n :: Nat) where
  VNil  :: Vec a Zero
  VCons :: a -> Vec a n -> Vec a (Succ n)

type SomeVec a = some (n :: Nat) | Vec a n

headVec       :: Vec a (Succ n) -> a
tailVec       :: Vec a (Succ n) -> Vec a n
snocVec       :: Vec a n -> a -> Vec a (Succ n)
initVec       :: Vec a (Succ n) -> Vec a n
lastVec       :: Vec a (Succ n) -> a
appendVec     :: Vec a n -> Vec a m -> Vec a (plus n m)
mapVec        :: (a -> b) -> Vec a n -> Vec b n
zipVec        :: Vec a n -> Vec b n -> Vec (a, b) n
zipWithVec    :: (a -> b -> c) -> Vec a n -> Vec b n -> Vec c n
replicateVec  :: forall a. foreach (n :: Nat) -> a -> Vec a n
lookupVec     :: Fin n -> Vec a n -> a
mkFinVec      :: Vec a n -> Int -> Maybe (Fin n)
tabulateVec   :: foreach (n :: Nat) -> (Fin n -> a) -> Vec a n
updateAtVec   :: Fin n -> (a -> a) -> Vec a n -> Vec a n
reverseVec    :: Vec a n -> Vec a n
foldrVec      :: (a -> b -> b) -> b -> Vec a n -> b
toListVec     :: Vec a n -> [a]
fromListVec   :: forall a. foreach (xs :: [a]) -> Vec a (size xs)
fromListExact :: foreach (n :: Nat) -> [a] -> Maybe (Vec a n)
packListVec   :: [a] -> SomeVec a
```

### `Data.Vec.Dependent.Properties` {#datavecdependentproperties}

Source: [on-site `Data/Vec/Dependent/Properties.hs`](/source/dependent-base/data/vec/dependent/properties/) ·
[GitHub](https://github.com/TharkunAB/dependent-libraries/blob/main/dependent-base/src/Data/Vec/Dependent/Properties.hs)

Congruence, concatenation, and splitting laws for `Vec`.

```haskell
type SplitVec a (n :: Nat) (m :: Nat) (xs :: Vec a (n + m)) =
  some (left :: Vec a n) | (some (right :: Vec a m) | appendVec left right :~: xs)

vconsCong :: forall {a} {n :: Nat}. foreach (x :: a)
          -> forall {xs :: Vec a n} {ys :: Vec a n}.
             xs :~: ys -> VCons x xs :~: VCons x ys

appendVecNilL :: forall {a} {n :: Nat}. foreach (xs :: Vec a n)
              -> appendVec VNil xs :~: xs

appendVecCons :: forall {a} {m :: Nat} {n :: Nat}.
                 foreach (x :: a) -> foreach (xs :: Vec a m) -> foreach (ys :: Vec a n)
              -> appendVec (VCons x xs) ys :~: VCons x (appendVec xs ys)

appendVecNilR :: forall a {n :: Nat}. foreach (xs :: Vec a n)
              -> appendVec xs (VNil :: Vec a Zero) :~~: xs

appendVecAssoc :: forall a {m :: Nat} {n :: Nat} {p :: Nat}.
                  foreach (xs :: Vec a m) -> foreach (ys :: Vec a n) -> foreach (zs :: Vec a p)
               -> appendVec (appendVec xs ys) zs :~~: appendVec xs (appendVec ys zs)

splitAtAppendVec :: forall a m.
                    foreach (n :: Nat) -> foreach (xs :: Vec a (plus n m))
                 -> SplitVec a n m xs
```

---

### `Data.Fin.Dependent` {#datafindependent}

Source: [on-site `Data/Fin/Dependent.hs`](/source/dependent-base/data/fin/dependent/) ·
[GitHub](https://github.com/TharkunAB/dependent-libraries/blob/main/dependent-base/src/Data/Fin/Dependent.hs)

Bounded natural positions strictly below `n :: Nat` (distinct constructors `FZ`
and `FS`, no partial `Num` instance) with compile-time bounds-checked numerals
via `fin 1`, `#2` (`IsLabel` under `-XOverloadedLabels`), and `FromNatural (Fin n)`.

```haskell
data Fin (n :: Nat) where
  FZ :: Fin (Succ n)
  FS :: Fin n -> Fin (Succ n)

-- Compile-time bounds-checked Fin numerals (also instances IsLabel sym (Fin n), FromNatural (Fin n))
class KnownFin (k :: GHC.TypeNats.Nat) (n :: Nat) where
  finVal :: Fin n

fin :: forall (k :: GHC.TypeNats.Nat) -> forall {n :: Nat}. KnownFin k n => Fin n

-- Conversions and position combinators
finToNat      :: forall (n :: Nat). Fin n -> Nat
finToInt      :: forall (n :: Nat). Fin n -> Int
mkFin         :: foreach (n :: Nat) -> Int -> Maybe (Fin n)
weakenFin     :: forall (n :: Nat). Fin n -> Fin (Succ n)
shiftFin      :: forall (n :: Nat). foreach (m :: Nat) -> Fin n -> Fin (plus m n)
absurdFinZero :: forall a. Fin Zero -> a
lastFin       :: foreach (n :: Nat) -> Fin (Succ n)
oppositeFin   :: foreach (n :: Nat) -> Fin n -> Fin n
```

---

### `Data.Sigma.Dependent` {#datasigmadependent}

Source: [on-site `Data/Sigma/Dependent.hs`](/source/dependent-base/data/sigma/dependent/) ·
[GitHub](https://github.com/TharkunAB/dependent-libraries/blob/main/dependent-base/src/Data/Sigma/Dependent.hs)

Retained dependent pairs (`some (x :: a) | p x`, backed by `GHC.Sigma.Sigma`)
and projection, mapping, and currying combinators.

```haskell
data Sigma (a :: Type) (p :: a %U -> Type) where
  Pair :: forall (a :: Type) (p :: a %U -> Type).
          foreach (x :: a) -> p x -> Sigma a p

first     :: Sigma a p -> a
second    :: foreach (p :: Sigma a b) -> b (first p)
withSigma :: Sigma a p -> (foreach (x :: a) -> p x -> r) -> r

mapSigma :: forall {a} {b} (p :: a %U -> Type) (q :: b %U -> Type).
            foreach (f :: a -> b) -> (foreach (x :: a) -> p x -> q (f x))
         -> Sigma a p -> Sigma b q

mapSigmaSecond :: forall {a} (p :: a %U -> Type) (q :: a %U -> Type).
                  (foreach (x :: a) -> p x -> q x)
               -> Sigma a p -> Sigma a q

currySigma   :: forall {a} (p :: a %U -> Type) {r}.
                (Sigma a p -> r) -> foreach (x :: a) -> p x -> r
uncurrySigma :: forall {a} (p :: a %U -> Type) {r}.
                (foreach (x :: a) -> p x -> r) -> Sigma a p -> r
```

### `Data.Exists.Dependent` {#dataexistsdependent}

Source: [on-site `Data/Exists/Dependent.hs`](/source/dependent-base/data/exists/dependent/) ·
[GitHub](https://github.com/TharkunAB/dependent-libraries/blob/main/dependent-base/src/Data/Exists/Dependent.hs)

Proposal `#473` erased existential packages (`exists (x :: k) | p x`),
constraint pairing (`/\`), witness tokens (`Witness`), and elimination
combinators re-exported from `GHC.Exists`.

```haskell
-- Special existential pack syntax (`Pack (type x) payload`)
pattern Pack

infixr 2 /\
type (/\) :: Constraint -> Type -> Type
data c /\ a where
  MkCPair :: c => a -> c /\ a

discardEvidence :: (c /\ a) -> a
withEvidence    :: (c /\ a) -> (c => a -> r) -> r

type Witness :: forall {k}. k -> Type
data Witness a where
  Witness :: forall {k} (a :: k). Witness a

withExists :: forall {k} {m :: Matchability} (p :: k %m -> Type) r.
              (exists (x :: k) | p x) -> (forall (x :: k) -> p x -> r) -> r

mapExists :: forall {k} {mp :: Matchability} {mq :: Matchability}
                    (p :: k %mp -> Type) (q :: k %mq -> Type).
             (forall (x :: k) -> p x -> q x)
          -> (exists (x :: k) | p x) -> (exists (x :: k) | q x)

uncurryExists :: forall {k1} {k2} {m1 :: Matchability} {m2 :: Matchability}
                        (p :: k1 %m1 -> k2 %m2 -> Type) r.
                 (exists (x :: k1) (y :: k2) | p x y)
              -> (forall (x :: k1) (y :: k2) -> p x y -> r) -> r
```

---

### `Data.Decision` {#datadecision}

Source: [on-site `Data/Decision.hs`](/source/dependent-base/data/decision/) ·
[GitHub](https://github.com/TharkunAB/dependent-libraries/blob/main/dependent-base/src/Data/Decision.hs)

Constructive decidability (`Dec`), Boolean reflection (`Reflects`),
propositional negation (`Not`), and certified decidable equality (`DecEq`, with
instances for `()`, `Bool`, `Ordering`, `Nat`, `Fin n`, `Maybe a`, `Either a b`,
`(a, b)`, `[a]`, and `Vec a n`).

```haskell
data Void                    -- uninhabited type from Data.Void
absurd :: Void -> a
type Not (p :: Type) = p -> Void

data Dec (p :: Type) = Yes p | No (Not p)
decToBool :: forall p. Dec p -> Bool

data Reflects (p :: Type) (b :: Bool) where
  OfTrue  :: forall {p}. p -> Reflects p True
  OfFalse :: forall {p}. Not p -> Reflects p False

data ReflectsBool (p :: Type) where
  ReflectTrue  :: forall {p}. p -> ReflectsBool p
  ReflectFalse :: forall {p}. Not p -> ReflectsBool p

decToReflectsBool :: forall p. Dec p -> ReflectsBool p
reflectsBoolToDec :: forall p. ReflectsBool p -> Dec p

decNot :: forall p. Dec p -> Dec (Not p)
decAnd :: forall p q. Dec p -> Dec q -> Dec (p, q)
decOr  :: forall p q. Dec p -> Dec q -> Dec (Either p q)
decImp :: forall p q. Dec p -> Dec q -> Dec (p -> q)

class DecEq a where
  decEq :: foreach (x :: a) -> foreach (y :: a) -> Dec (x :~: y)
```

---

### `Data.Bool.Dependent` {#databooldependent}

Source: [on-site `Data/Bool/Dependent.hs`](/source/dependent-base/data/bool/dependent/) ·
[GitHub](https://github.com/TharkunAB/dependent-libraries/blob/main/dependent-base/src/Data/Bool/Dependent.hs)

Certified total Boolean operations and fundamental algebraic laws.

```haskell
data Bool = False | True
not       :: Bool -> Bool
(&&)      :: Bool -> Bool -> Bool
(||)      :: Bool -> Bool -> Bool
otherwise :: Bool
bool      :: forall a. a -> a -> Bool -> a

notInvolutive :: foreach (b :: Bool) -> not (not b) :~: b
andTrueL      :: foreach (b :: Bool) -> (True && b) :~: b
andTrueR      :: foreach (b :: Bool) -> (b && True) :~: b
andFalseR     :: foreach (b :: Bool) -> (b && False) :~: False
orFalseL      :: foreach (b :: Bool) -> (False || b) :~: b
orFalseR      :: foreach (b :: Bool) -> (b || False) :~: b
orTrueR       :: foreach (b :: Bool) -> (b || True) :~: True
andAssoc      :: foreach (x :: Bool) -> foreach (y :: Bool) -> foreach (z :: Bool)
              -> ((x && y) && z) :~: (x && (y && z))
orAssoc       :: foreach (x :: Bool) -> foreach (y :: Bool) -> foreach (z :: Bool)
              -> ((x || y) || z) :~: (x || (y || z))
andComm       :: foreach (x :: Bool) -> foreach (y :: Bool) -> (x && y) :~: (y && x)
orComm        :: foreach (x :: Bool) -> foreach (y :: Bool) -> (x || y) :~: (y || x)
deMorganAnd   :: foreach (x :: Bool) -> foreach (y :: Bool) -> not (x && y) :~: (not x || not y)
deMorganOr    :: foreach (x :: Bool) -> foreach (y :: Bool) -> not (x || y) :~: (not x && not y)
```

### `Data.Maybe.Dependent` {#datamaybedependent}

Source: [on-site `Data/Maybe/Dependent.hs`](/source/dependent-base/data/maybe/dependent/) ·
[GitHub](https://github.com/TharkunAB/dependent-libraries/blob/main/dependent-base/src/Data/Maybe/Dependent.hs)

Certified `Maybe` operations with functor and list round-trip laws.

```haskell
data Maybe a = Nothing | Just a
maybe       :: forall a b. b -> (a -> b) -> Maybe a -> b
fromMaybe   :: forall a. a -> Maybe a -> a
isJust      :: forall a. Maybe a -> Bool
isNothing   :: forall a. Maybe a -> Bool
fmapMaybe   :: forall a b. (a -> b) -> Maybe a -> Maybe b
maybeToList :: forall a. Maybe a -> [a]
listToMaybe :: forall a. [a] -> Maybe a
mapMaybe    :: forall a b. (a -> Maybe b) -> [a] -> [b]
catMaybes   :: forall a. [Maybe a] -> [a]

fmapMaybeId            :: forall a. foreach (mx :: Maybe a) -> fmapMaybe id mx :~: mx
fmapMaybeCompose       :: forall a b c. foreach (g :: b -> c) -> foreach (f :: a -> b) -> foreach (mx :: Maybe a)
                       -> fmapMaybe (g . f) mx :~: fmapMaybe g (fmapMaybe f mx)
isJustJust             :: forall a. foreach (x :: a) -> isJust (Just x) :~: True
listToMaybeSingleton   :: forall a. foreach (x :: a) -> listToMaybe '[x] :~: Just x
listToMaybeMaybeToList :: forall a. foreach (mx :: Maybe a) -> listToMaybe (maybeToList mx) :~: mx
```

### `Data.Either.Dependent` {#dataeitherdependent}

Source: [on-site `Data/Either/Dependent.hs`](/source/dependent-base/data/either/dependent/) ·
[GitHub](https://github.com/TharkunAB/dependent-libraries/blob/main/dependent-base/src/Data/Either/Dependent.hs)

Certified `Either` operations, involution proofs, and sum isomorphisms.

```haskell
data Either a b = Left a | Right b
either          :: forall a b c. (a -> c) -> (b -> c) -> Either a b -> c
isLeft          :: forall a b. Either a b -> Bool
isRight         :: forall a b. Either a b -> Bool
bimapEither     :: forall a b c d. (a -> c) -> (b -> d) -> Either a b -> Either c d
mapLeft         :: forall a b c. (a -> c) -> Either a b -> Either c b
mapRight        :: forall a b d. (b -> d) -> Either a b -> Either a d
swapEither      :: forall a b. Either a b -> Either b a
assocEitherTo   :: forall a b c. Either (Either a b) c -> Either a (Either b c)
assocEitherFrom :: forall a b c. Either a (Either b c) -> Either (Either a b) c

swapEitherInvolutive :: forall a b. foreach (e :: Either a b) -> swapEither (swapEither e) :~: e
isLeftLeft           :: forall a b. foreach (x :: a) -> isLeft (Left @a @b x) :~: True
isRightRight         :: forall a b. foreach (y :: b) -> isRight (Right @a @b y) :~: True
mapLeftId            :: forall a b. foreach (e :: Either a b) -> mapLeft id e :~: e
mapRightId           :: forall a b. foreach (e :: Either a b) -> mapRight id e :~: e
sumCommIso           :: forall a b. Iso (Either a b) (Either b a)
sumAssocIso          :: forall a b c. Iso (Either (Either a b) c) (Either a (Either b c))
```

### `Data.Tuple.Dependent` {#datatupledependent}

Source: [on-site `Data/Tuple/Dependent.hs`](/source/dependent-base/data/tuple/dependent/) ·
[GitHub](https://github.com/TharkunAB/dependent-libraries/blob/main/dependent-base/src/Data/Tuple/Dependent.hs)

Certified pair projections, type isomorphism (`Iso`) combinators, and semiring
product bijections.

```haskell
fst        :: (a, b) -> a
snd        :: (a, b) -> b
swap       :: (a, b) -> (b, a)
curry      :: ((a, b) -> c) -> a -> b -> c
uncurry    :: (a -> b -> c) -> (a, b) -> c
bimapPair  :: forall a b c d. (a -> c) -> (b -> d) -> (a, b) -> (c, d)
firstPair  :: forall a b c. (a -> c) -> (a, b) -> (c, b)
secondPair :: forall a b d. (b -> d) -> (a, b) -> (a, d)

swapInvolutive :: forall a b. foreach (p :: (a, b)) -> swap (swap p) :~: p
pairEta        :: forall a b. foreach (p :: (a, b)) -> '(fst p, snd p) :~: p

data Iso a b where
  MkIso :: foreach (to :: a -> b)
        -> foreach (from :: b -> a)
        -> (foreach (x :: a) -> from (to x) :~: x)
        -> (foreach (y :: b) -> to (from y) :~: y)
        -> Iso a b

isoRefl     :: forall a. Iso a a
isoSym      :: forall a b. Iso a b -> Iso b a
isoTrans    :: forall a b c. Iso a b -> Iso b c -> Iso a c
composeLeft :: forall {a} {b} {c}.
               foreach (f :: a -> b) -> foreach (g :: b -> a)
            -> foreach (h :: b -> c) -> foreach (k :: c -> b)
            -> (foreach (x :: a) -> g (f x) :~: x)
            -> (foreach (y :: b) -> k (h y) :~: y)
            -> foreach (x :: a) -> g (k (h (f x))) :~: x

prodCommIso           :: forall a b. Iso (a, b) (b, a)
prodAssocIso          :: forall a b c. Iso ((a, b), c) (a, (b, c))
prodUnitLIso          :: forall a. Iso ((), a) a
prodUnitRIso          :: forall a. Iso (a, ()) a
elimProdZeroL         :: forall a b. (Void, a) -> b
elimProdZeroR         :: forall a b. (a, Void) -> b
prodDistribEitherIso  :: forall a b c. Iso (a, Either b c) (Either (a, b) (a, c))
prodDistribEitherLIso :: forall a b c. Iso (Either a b, c) (Either (a, c) (b, c))
```
