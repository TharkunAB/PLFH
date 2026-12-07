# PLFH Deployment & Restart Handoff

Updated 2026-12-08 00:56 CET (`Europe/Stockholm`). Clean resting state after shipping **`-XSizedTypes` + `-XLogicalTypes` (`bc432e45a7`, `hiVersion 88`) + `dependent-libraries@068536b`** to [plfh.tharkun.se](https://plfh.tharkun.se).

## 1. Current live state

- **Site repo (`TharkunAB/PLFH`):** `main` deployed via `.github/workflows/pages.yml` using the `.plfh-bin/plfh-site` binary cache.
- **Live GHC commit:** `bc432e45a7200e7fe54d8cc897836b69313733bf` (**`-XSizedTypes` + `-XLogicalTypes` merge**, `hiVersion 88`, GitHub Release `snapshot-2026-12-07-bc432e45a7`).
- **Live GitHub repository variables (`TharkunAB/PLFH`):**

  | GitHub variable | Live value |
  | --- | --- |
  | `PLFH_WASM_GHC_REV` | `bc432e45a7200e7fe54d8cc897836b69313733bf` |
  | `PLFH_WASM_ROOTFS_URL` | [rootfs-23871b020390.tar.gz](https://cdn.tharkun.se/wasm-ghc/rootfs-23871b020390.tar.gz) (74 MB unified, `sha256: 23871b020390`) |

- **What is inside the unified 74 MB Wasm bundle (zero lazy overlay, zero `liquidhaskell-boot`, zero `OTT`/`XTT`):**
  - `libHSghc` at `bc432e45a7` (`hiVersion 88`), `ghc-internal`, `base` (with `GHC.TerminationMode`), and `ghc-experimental` (with `GHC.Size`) compiled with `-fwrite-totality`
  - All 8/8 `dependent-libraries` at `068536b` (`dependent-base` `0.1.4.0`, `dependent-linear` `0.1.1.1`, `dependent-math` `0.4.0.0`, `dependent-containers` `0.5.0.1`, `dependent-array` `0.2.0.1`, `dependent-transformers` `0.3.0.1`, `dependent-mtl` `0.3.0.1`, `dependent-stm` `0.2.1.2`) + `linear-base-0.8.1` closure (15 packages), all exposed in `defaultFlags` in [wasm/plfh-ghci-worker.mjs](wasm/plfh-ghci-worker.mjs) (with `-fno-break-points`) and compiled with `-fwrite-totality`
  - All 5 bundled plugins statically linked into `libplfh_ghci.so`:
    1. `Dependent.Plugin.ProofSearch`
    2. `Dependent.Plugin.ObsEq`
    3. `Dependent.Plugin.EqSat` (+ `cfta-egraph`)
    4. `Dependent.Plugin.Refined` (`0.2.1.0`, + `liquid-fixpoint` + Z3 5.3.0 `z3-smt2.wasm`)
    5. `Dependent.Plugin.Productivity` (guarded lazy stream productivity)
  - All 31 `plfh-book` modules compiled with `-fwrite-totality`
- **Live site pages & features:**
  - `/overview/`: **27 runnable modules** + 1 Agda-mode hole (including Cards 3.4 `PromotedSugar`, 3.5 `PromotedClasses`, 3.6 `UnboxedAndFamilies`, 5.5 `RefinedDemo` with `{-# TOTAL countdown #-}`), clickable `#` heading permalinks and numeric aliases (`/overview/#5.5`, `/overview/#3.5`), deep-link tab activation.
  - `/plugins/`: dedicated interactive showcase for all 5 bundled plugins (`OTT` and `XTT` excluded per Matti's explicit requirement), with cross-link from `Productivity` to built-in `-XSizedTypes`.
  - `/sized-types/`: dedicated live Wasm guide to `-XSizedTypes` and `{-# COINDUCTIVE T #-}` (`mergeSort`, `Rose`, `ExtSize`/`Infty`/`closeCo` `fibs`, `Bisim` coinduction up-to, plus 3 negative controls `GHC-05617`/`GHC-83865`/`GHC-93017`).
  - `/system-de/`: `[WIP]` live Wasm page for experimental `-XLogicalTypes` (`%L`/`%P`, `reflectEq`, Variant A `L0`/`L1`, pre-erasure Core Lint) with a prominent top disclaimer that our implementation may not be correct, plus live positive & negative (`GHC-89317`/`GHC-93017`) widgets.
  - `/playground/`: preloaded with all 8/8 `dependent-libraries`, `ghc-experimental` (`GHC.Size`), and all 5 plugins, including new `sized-mergesort`, `sized-streams`, and `logical-types` presets.
  - `/roadmap/`: **51 / 56 closed** (25 upstream + 26 fork), **5 / 56 partial** (2 leaf + 3 aggregates), **0 / 56 open**.
  - `/dependent-libraries/`, `/core/`, `/ambiguities/` (including `E5`, `T3`, `X7`, `X8` live demos), `/changelog/`, `/setup/`, `/source/`, plus all 25 book chapters (with coinductive bisimulation pointer on `/bisimulation/`) and legacy `/dependent-base/` redirect.

- **Local checkout commits at release (`hiVersion 88`):**
  - `/home/tritlo/Code/ghc`: `origin/dependent-haskell` = `bc432e45a7` (`_build/current` locally at `.hi`-free `7610bef4fe`, pending push)
  - `/home/tritlo/Code/dependent-libraries`: `068536b` (`main`, compat symlink at `/home/tritlo/Code/dependent-base`)
  - `/home/tritlo/Code/dependent-plugins`: `21e2116` (`main`)
  - `/home/tritlo/Code/dependent-hackage`: `c63edb435` (`main`)
  - `/home/tritlo/Code/cfta`: `101784172` (`main`)

- **Last full verification (all passed on `bc432e45a7` + `dependent-libraries@068536b` via `pueued`):**
  - Native `./scripts/check_plfh.sh` (Pueue `15002`): **43/43 passed** (25 s)
  - Node `test-ghci.mjs` (Pueue `15001`): PASS (all 8 `dependent-libraries`, all 5 plugins, `plfh-book`)
  - Headless Chromium (`run-all-browser-tests.sh`, Pueue `15102`, concurrency 4): `showcase` **27/27 Overview modules** + `/plugins/` + `/system-de/`, `refined` Card 5.5 + Playground preset, `exercises` **37/37 across 24 chapters** (0 failures, 0 browser errors, 286 s)
  - Headless Chromium (`test_sized_and_logical.mjs`, Pueue `15112`): `/sized-types/` **7/7 widgets**, `/system-de/` disclaimer + **3/3 widgets**, and **3/3 new Playground presets** + REPL evaluation (0 failures, 0 browser errors, 66 s)

## 2. Infrastructure & constraints

- **Pueue (`pueued`) is MANDATORY for all build, staging, and verification jobs** on this WSL2 host:
  - Always unset `XDG_RUNTIME_DIR` when calling `pueue` or `heavy` from agent shells (`env -u XDG_RUNTIME_DIR pueue ...`).
  - Under shared host load, use `/home/tritlo/Code/heavy-management/bin/ghc-build-job` (group `ghc`, `ghcbuild.slice` has `CPUQuotaPerSecUSec=6s` = 6 cores shared across all jobs in slice; `build-wasm-ghci.sh`, `run-pueue-deps-hi85.sh`, and `stage-plfh-bundle.sh` automatically default to `-j6` when `CAPPED_LABEL` is set).
  - When the host is quiet and more cores are appropriate, use `/home/tritlo/Code/heavy-management/bin/heavy --mem 16G --time 120m` (Pueue group `build`, memory-capped without `ghcbuild.slice`'s 6-core quota; pass `WASM_JOBS=12` for Hadrian/Cabal and `WASM_JOBS=8` for staging).
  - Run `./scripts/check_plfh.sh` directly **without** `PLFH_NO_PUEUE=1` so it submits via `ghc-build-job`.
  - Queue Headless Chromium (`run-all-browser-tests.sh`) via `heavy --mem 12G --time 20m` with `PLFH_TEST_CONCURRENCY=4`.
- **Never bundle or document `OTT` or `XTT`:** excluded because they do not deliver their claimed guarantees.
- **Keep `AGENTS.md`, `GEMINI.md`, and `CLAUDE.md` untracked** (`.git/info/exclude`; `GEMINI.md` and `CLAUDE.md` symlink to `AGENTS.md`).
- **Never include AI/model/session trailers** in commits or PRs, and never push unless Matti asks.
- **R2 buckets (`tharkun.se`):**
  - `tharkun-cdn` (`https://cdn.tharkun.se/wasm-ghc/`): unified Wasm bundles managed by `./release.sh` (CORS for `https://plfh.tharkun.se`, auto-pruning to latest 2 versions).
  - `dh-hackage` (`https://dh-hackage.tharkun.se/`): TUF-signed `dependent-hackage` overlay + Haddock docs for `dependent-libraries`.
- **Node binary:** `/nix/store/33911477n31np6m43lgp8ckpbn7nc85g-nodejs-26.7.0/bin/node`.

## 3. Restart checklist (when resuming after usage reset)

### Step 1: Check for new GHC flips, library/plugin updates, and Pueue load

```bash
set -euo pipefail
cd /home/tritlo/Code/PLFH
GHC_REPO=/home/tritlo/Code/ghc
PREV_REV=bc432e45a7200e7fe54d8cc897836b69313733bf
REV=$(cat "$GHC_REPO/_build/current/compiler.source")
echo "Live PLFH: $PREV_REV | Current GHC: $REV"

if [[ "$REV" != "$PREV_REV" ]]; then
  git -C "$GHC_REPO" log --oneline "$PREV_REV..$REV"
  git -C "$GHC_REPO" diff --name-only "$PREV_REV..$REV" \
    | grep -E '^(hadrian/|libraries/|compiler/GHC/Iface/|compiler/GHC/Settings/Constants\.hs|compiler/ghc\.cabal\.in|docs/dependent-haskell/)' || true
fi
tail -n 60 "$GHC_REPO/PLFH-NOTES.md"
for r in dependent-libraries dependent-plugins dependent-hackage cfta; do
  printf '%-22s %s\n' "$r" "$(git -C "/home/tritlo/Code/$r" log -n 1 --oneline)"
done
env -u XDG_RUNTIME_DIR pueue status 'columns=id,status,label,start status!=success status!=failed status!=stashed' || true
```

*(Optionally re-arm the zero-polling `inotify` watcher on `/home/tritlo/Code/ghc/_build/current/compiler.source` and `PLFH-NOTES.md` if waiting for an upcoming wave.)*

### Step 2: Build & stage the Wasm bundle (via Pueue)

Reuse `/home/tritlo/Code/ghc/_build/on-demand/wasm-spike-20261124/source` in place (`/` disk space is tight; also consider pruning old `plfh-browser-bundle-*` directories older than the latest 2).

Choose the matching build path from Step 1's diff:

- **Fast path (same `hiVersion`, compiler-only changes, ~4 min via `heavy`):**
  - Fetch & detach `$REV`, run `build-wasm-ghci.sh --fast`, then run `stage-fast-relink.sh` (or full `stage-plfh-bundle.sh` if `dependent-libraries` / `dependent-plugins` / `hs/PLFH/` changed).
- **Cross path (same `hiVersion`, `libraries/` changed, ~20–30 min via `heavy`):**
  - Run `build-wasm-ghci.sh --cross` followed by `stage-plfh-bundle.sh`.
- **Full path (`hiVersion` bump, Stage 0, `ghc.cabal.in`, or boot-library ABI change, ~70–90 min via `heavy`):**
  - If `hadrian/` changed, rebuild `$AREA/hadrian` first.
  - Run `build-wasm-ghci.sh --full`, then `$WORK/run-pueue-deps-hi85.sh` (rebuilds **only** `lib:liquid-fixpoint` and `linear-base` — never `liquidhaskell-boot`), then `stage-plfh-bundle.sh`.

Example via `heavy` (when host is quiet; swap for `ghc-build-job` with `CAPPED_MEM=24G` under shared load):

```bash
AREA=/home/tritlo/Code/ghc/_build/on-demand/wasm-spike-20261124
REV=$(cat /home/tritlo/Code/ghc/_build/current/compiler.source)
# Write a short wrapper script for --fast or --full, then:
env -u XDG_RUNTIME_DIR /home/tritlo/Code/heavy-management/bin/heavy \
  --mem 16G --time 120m "$AREA/run-heavy-next.sh"
```

### Step 3: Update site docs, rebuild `_site`, and verify (via Pueue)

1. Sync pins & docs: `WAVE18_REV` in [scripts/check_plfh.sh](scripts/check_plfh.sh), [content/Changelog.md](content/Changelog.md), [content/Ambiguities.md](content/Ambiguities.md), [content/Roadmap.md](content/Roadmap.md), [content/Core.md](content/Core.md), and this `HANDOFF.md`.
2. Fast local site rebuild (~3 s; `-hide-all-packages` matches CI):
   ```bash
   TEXT_ID=$(ghc-pkg-9.14.1 --package-db=/home/tritlo/.cabal/store/ghc-9.14.1-c6c3/package.db field pandoc-types depends --simple-output | tr ' ' '\n' | grep '^text-' | head -n 1)
   ghc-9.14.1 -O1 -package-env=- -hide-all-packages \
     -package-db /home/tritlo/.cabal/store/ghc-9.14.1-c6c3/package.db \
     -package base -package filepath -package hakyll -package pandoc -package-id "$TEXT_ID" \
     -Wall -Werror -outputdir /tmp/plfh-site-build site.hs \
     -o /tmp/plfh-site-build/plfh-site \
     && /tmp/plfh-site-build/plfh-site build
   ```
3. Run native verification and Headless Chromium verification through Pueue:
   ```bash
   ./scripts/check_plfh.sh

   BUNDLE="/home/tritlo/Code/ghc/_build/on-demand/wasm-spike-20261124/plfh-browser-bundle-$(git -C /home/tritlo/Code/ghc rev-parse --short=10 "$REV")"
   env -u XDG_RUNTIME_DIR /home/tritlo/Code/heavy-management/bin/heavy \
     --mem 12G --time 20m \
     env PLFH_TEST_CONCURRENCY=4 \
     /home/tritlo/Code/ghc/_build/on-demand/wasm-spike-20261124/browser-tests/run-all-browser-tests.sh \
     "$BUNDLE" /home/tritlo/Code/PLFH/_site
   ```

### Step 4: Release (after Matti approves)

```bash
./release.sh "$BUNDLE"
grep -q './browser_wasi_shim.mjs' wasm/dyld.mjs && ! grep -q 'esm\.sh' wasm/dyld.mjs
# Commit tracked files cleanly (no AI/model trailers; never stage AGENTS.md/GEMINI.md/CLAUDE.md)
# git push origin main
# gh run watch -R TharkunAB/PLFH <RUN_ID> --exit-status
```

Verify live HTTP 200 + `data-plfh-ghc-rev` / `data-plfh-rootfs` across `/overview/`, `/plugins/`, `/system-de/`, `/dependent-libraries/`, `/roadmap/`, `/core/`, `/ambiguities/`, `/changelog/`, `/playground/`, and `/wasm/dyld.mjs`.

## 4. Open follow-ups & housekeeping

- **Disk cleanup (optional):** `/home/tritlo/Code/ghc/_build/on-demand/wasm-spike-20261124/` currently retains 6 old `plfh-browser-bundle-*` directories (~430 MB total); keeping only `d70a2b528a` and `e396308254` frees ~285 MB.
- **32-bit Wasm literal warning in `dependent-array`:** `Data.ByteSlice.Dependent.Internal` emits two `-Woverflowed-literals` warnings for 64-bit FNV-1a constants on `wasm32`; worth gating on `WORD_SIZE_IN_BITS` in `TharkunAB/dependent-libraries`.
- **`system-de` tracking:** Update [content/SystemDE.md](content/SystemDE.md) as the experimental `system-de` branch evolves toward adoption.
