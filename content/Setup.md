---
title: "Setup: Installing and Building Dependent Haskell GHC"
description: "Install the prebuilt Dependent Haskell GHC 10.1 bindist with ghcup or build TharkunAB/dependent-ghc from source, configure dependent.head.hackage at dh-hackage.tharkun.se, and use -XDependentTypes in GHCi."
prev: /preface/
next: /naturals/
src: content/Setup.md
---

PLFH compiles against the Dependent Haskell fork of GHC
([`TharkunAB/dependent-ghc`](https://github.com/TharkunAB/dependent-ghc/tree/dependent-haskell),
branch `dependent-haskell`, GHC `10.1.20261213`, interface suffix 98). You can
run every chapter and example directly in your browser on this site, install a
prebuilt Linux `x86_64` bindist with `ghcup`, or build the compiler from source
to work from the command line and GHCi. If you discover a compiler bug or
unexpected behavior, please
[file an issue on `TharkunAB/dependent-ghc`](https://github.com/TharkunAB/dependent-ghc/issues).

## Installing with `ghcup` (Linux `x86_64`) {#ghcup}

The Linux `x86_64` binary distribution for Ubuntu 24.04 includes `ghc` and
`haddock`. Use the
[`8e0473d673` release](https://github.com/TharkunAB/dependent-ghc/releases/tag/snapshot-2026-12-15-8e0473d673).

```bash
ghcup install ghc -u https://github.com/TharkunAB/dependent-ghc/releases/download/snapshot-2026-12-15-8e0473d673/ghc-10.1.20261213-x86_64-ubuntu24.04-linux-dependent-8e0473d673.tar.xz 10.1.20261213-dependent-8e0473d673
ghcup set ghc 10.1.20261213-dependent-8e0473d673
```

Check the compiler revision. It should print `8e0473d673b34b6f7a16ec71edfdd106389c6c8d`.

```bash
ghc --print-project-git-commit-id
```

The archive SHA-256 is `19d357c6be1e45cc02d071be5585e51d16739a350712b112a3e7cb7aef113495`.
Rebuild packages and GHC API clients with this compiler. It rejects
interfaces written before the installed-proof checks, including files
with the same numeric stamp `10012026121398`. On macOS and other platforms,
build from source below.

## Prerequisites (building from source)

To build GHC from source you need:

- A bootstrap GHC (`>= 9.12`, for example `9.14.1` via `ghcup`),
  `cabal-install` (`>= 3.14`), `alex`, and `happy`.
- Standard GHC build tools: `autoconf`, `automake`, `make`, `gcc`, `gmp`,
  `libffi`, `ncurses`, `python3`, and `git`.

If you use Nix, the repository provides a
[`shell.nix`](https://github.com/TharkunAB/PLFH/blob/main/shell.nix) with these
bootstrap tools preinstalled (`nix-shell`).

## Compiling the Dependent Haskell GHC fork

Clone the `dependent-haskell` branch with its Git submodules, then configure
and build with Hadrian:

```bash
git clone --recursive -b dependent-haskell https://github.com/TharkunAB/dependent-ghc.git
cd dependent-ghc
./boot
./configure
hadrian/build -j --flavour=quick --docs=none
```

When Hadrian finishes:

- The stage-1 compiler is at `_build/stage0/bin/ghc`.
- The self-hosted stage-2 compiler is at `_build/stage1/bin/ghc`, with its
  libraries in `_build/stage1/lib`.

Check the build:

```bash
_build/stage1/bin/ghc --version
```

## Companion libraries and plugins

Two companion monorepos work with this compiler. The published hi98
revisions are [libraries `09a0628527`](https://github.com/TharkunAB/dependent-libraries/tree/09a0628527b379132c3e630168129353cff00afc)
and [plugins `74a4a0c071`](https://github.com/TharkunAB/dependent-plugins/tree/74a4a0c071b53930a30f0d9d1e5a4fe13a03cdfe).

- [`TharkunAB/dependent-libraries`](https://github.com/TharkunAB/dependent-libraries):
  standard library monorepo (`dependent-base`, `dependent-linear`,
  `dependent-math`, `dependent-containers`, `dependent-array`,
  `dependent-transformers`, `dependent-mtl`, `dependent-stm`, and
  `dependent-gpu`); see
  [Dependent Libraries](/dependent-libraries/).
- [`TharkunAB/dependent-plugins`](https://github.com/TharkunAB/dependent-plugins):
  consolidated plugin monorepo housing `dependent-proof-search`
  (`-fplugin=Dependent.Plugin.ProofSearch`, congruence/transitivity subgoal
  refinements and bounded proof search), `dependent-obs-eq`
  (`-fplugin=Dependent.Plugin.ObsEq`, QuickCheck observational-equality testing
  and counterexample shrinking, idea by Jules `@analytichegel`),
  `dependent-eqsat` (`-fplugin=Dependent.Plugin.EqSat`, equality saturation,
  zero-`UnivCo` Core proof synthesis, and hole-fit proof-term insertion via
  `cfta:egraph`), `dependent-refined`
  (`-fplugin=Dependent.Plugin.Refined`, native Liquid Types with `a :| p`,
  `decide`, `typeEvalPlugin` predicate algebra, 64-bit `BitVec` Z3 SMT,
  zero-`reflect` PLE, and Core Horn `liquid-fixpoint` loop verification with
  zero `liquidhaskell-boot` dependency), and `dependent-productivity`
  (`-fplugin=Dependent.Plugin.Productivity`, guarded lazy stream productivity
  checking); see [Plugins](/plugins/).

## Installing packages with `dependent.head.hackage` {#dependent-hackage}

The [`TharkunAB/dependent-hackage`](https://github.com/TharkunAB/dependent-hackage)
repository publishes a TUF-signed static Hackage overlay and generated Haddock
documentation at
[`https://dh-hackage.tharkun.se/`](https://dh-hackage.tharkun.se/). It layers
all eight `dependent-libraries` packages, all companion plugins
(`dependent-proof-search`, `dependent-obs-eq`, `dependent-eqsat`,
`dependent-refined`, `dependent-productivity`, and
`dependent-liquid-haskell-plugin`), `liquidhaskell` / `liquid-fixpoint`, Day-0
`haskell-language-server`, GHC `10.1` compatibility patches, and patched
ecosystem tools (`Cabal-syntax 3.18.2.2`, `fourmolu 0.21.0.1`, `cabal-gild`,
`ghc-exactprint`) on top of Hackage and `head.hackage`.

Add both overlays to your `cabal.project`:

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

Fetch the overlay index and build with your `ghcup`-installed compiler (or pass
`-w /path/to/ghc/_build/stage1/bin/ghc` for a source build):

```bash
cabal update dependent.head.hackage
cabal build
```

## Language extension and flags

Every Dependent Haskell module in PLFH starts with one umbrella pragma
(following GHC Proposals `#378` and `#102`):

```haskell
{-# LANGUAGE DependentTypes #-}
```

No extra interface or optimization flags are required: modules compile with
plain `ghc`, `ghc -O2`, or `ghc --interactive`.

`-XDependentTypes` enables retained dependent binders (`foreach (m n p :: T) ->
...`, or `∏` with `-XUnicodeSyntax`), open and closed evaluation of ordinary
Haskell functions in types, automatic source-equation publication in `.hi`
interfaces, type-level `let`/`case`/lambdas, and `exists`/`some` syntax. It
implies `GADTs`, `DataKinds`, `PolyKinds`, `TypeOperators`, `RankNTypes`,
`ScopedTypeVariables`, `TypeApplications`, `TypeAbstractions`,
`StandaloneKindSignatures`, `EmptyCase`, `Modifiers`, `RequiredTypeArguments`,
and `ExplicitNamespaces`. It does **not** imply `NoListTuplePuns` (so existing
Haskell syntax such as `main :: IO ()`, `[a]`, and `(a, b)` keeps working; add
`NoListTuplePuns` explicitly when you want un-ticked `[]` and `:` in types, as
in [Lists](/lists/)). When a `-XDependentTypes` module has an explicit export list, an item `f`
exports only the name and type of `f`, while `f (..)` also exports its
certified equations for type-level reduction in importers (Eisenberg's thesis,
§4.4.6; modules without an export list export all certified bodies). Importers
write `import M (f (..))` when using `f`'s body in types; importing `f` without
`(..)` warns with `-Wmissing-body-imports` (`GHC-52962`, on by default), and
exporting `f (..)` when `f` calls a withheld function warns with
`-Wexported-body-uses-withheld` (`GHC-52961`, on by default). `GHC.Sigma` and
`GHC.Exists` live in `ghc-experimental` (exposed by default in `ghc`; Cabal
packages using dependent-sum or existential syntax list `ghc-experimental` in
`build-depends`). See [Implementation Notes, Ambiguities, and Errata](/ambiguities/)
for details and live examples.

Useful optional flags:

- `-Wnon-total`: opt-in structural totality warnings, split into
  `-Wnon-positive-datatypes` and `-Wnon-total-bindings` (upgrade to errors with
  `-Werror=non-total`; use `-ddump-totality` for a full per-binding dump and
  `{-# TOTAL f #-}` / `{-# PARTIAL f #-}` for per-binding annotations).
- `-frefinement-level-hole-fits=2 -fabstract-refinement-hole-fits`: refinement
  hole fits for interactive typed-hole proofs.
- `-fplugin=Dependent.Plugin.ProofSearch`: bounded proof search and subgoal
  refinements on typed holes.
- `-fplugin=Dependent.Plugin.ObsEq`: observational-equality testing on open
  uninterpreted function calls.
- `-fplugin=Dependent.Plugin.EqSat`: equality saturation (`cfta:egraph`),
  zero-`UnivCo` Core proofs (`strict-fc`), and clickable hole-fit proof-term
  synthesis.
- `-fplugin=Dependent.Plugin.Refined`: native Liquid Types (`a :| p`, `Valid`,
  `decide`, `typeEvalPlugin` predicate algebra, 64-bit `BitVec` Z3 SMT, and
  Core Horn `refineChc` loop verification via `liquid-fixpoint`, with zero
  `liquidhaskell-boot`).
- `-fplugin=Dependent.Plugin.Productivity`: guarded lazy stream productivity
  checking (`spine:<name>`, `whole:<name>`) on closed local producers.

## Running Dependent Haskell in GHCi

Start the stage-2 compiler with `dependent-base` and PLFH on the search path:

```bash
_build/stage1/bin/ghc --interactive \
  -package base -package ghc-experimental -package ghc-internal \
  -i -i/path/to/dependent-libraries/dependent-base/src \
  -i/path/to/PLFH/hs
```

At the prompt:

```text
ghci> :seti -XDependentTypes
ghci> :load PLFH.Part1.Induction
ghci> :t plusComm
```

## Using the in-browser GHCi (WebAssembly)

Every chapter page, the [Overview](/overview/), the [Feature Tour](/tour/),
[Plugins](/plugins/), and the [Playground](/playground/) include an in-browser
`wasm32-wasi` GHCi session. It
loads lazily on your first click, caches the compiler bundle in your browser,
and ships with all eight `dependent-libraries` packages, all five bundled
plugins (`Dependent.Plugin.ProofSearch`, `Dependent.Plugin.ObsEq`,
`Dependent.Plugin.EqSat`, `Dependent.Plugin.Refined` with bundled
`liquid-fixpoint` and Z3 5.3.0, and `Dependent.Plugin.Productivity`),
`transformers`, `mtl`, and all 25 PLFH chapters precompiled.

In any editable code block, write a typed hole (`_` or `_qed`) and press
`Ctrl/Cmd+Enter`. GHC highlights verified code using `RenamedSource` semantic
tokens, marks typed holes in green goal boxes, and displays clickable case-split
and hole-fit chips.
