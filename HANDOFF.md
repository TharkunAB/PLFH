# PLFH deployment handoff

Updated 2026-12-03, Europe/Stockholm. Wave 18 (`72a72fbbf7`, `hiVersion 84`)
is live on [plfh.tharkun.se](https://plfh.tharkun.se) (with **51/56** Roadmap
cards closed, **5/56 partial**, and **0/56 open** after closing `Dependent
products`, `Dependent retained quantifiers`, `Promote literals`, `Promote
unboxed types`, `Promote classes`, `Data family promotion`, and `Universal
promotion`; `totalityCheckPlugin` (`P2`/`X3`); dedicated Overview cards 3.4
`PromotedSugar`, 3.5 `PromotedClasses`, and 3.6 `UnboxedAndFamilies`; live
Z3-verified `{-# TOTAL countdown #-}` on Card 5.5 and in Playground; all 8/8
`dependent-libraries` packages preloaded in the unified 72 MB WebAssembly
bundle alongside `dependent-refined`, `liquid-fixpoint`, and Z3 5.3.0; direct
`#` section permalinks and numeric aliases; and binary-cached GitHub Pages CI).

## Current live release state (Wave 18)

- **GHC commit:** `72a72fbbf71c853882cd05a430bd65e0b24fcff0` (`hiVersion 84`,
  Waves 17–18):
  closed 7 more Serokell roadmap cards (**51/56 closed / 5 partial / 0 open**),
  added fallback `totalityCheckPlugin` dispatch and `TotalityProvenance`
  (`P2`/`X3`), promoted unlifted and retained `data family` constructors across
  interfaces (`C5`), unpacked independent strict retained witnesses (`C1`/`C4`),
  inferred unlifted kinds in closed families, added promoted unboxed sum arms
  (`(# x | #)`, `E4`), primitive literal readback across `Int#`/`Word#`/`Char#`/
  `Float#`/`Double#` and boxed floating-point results (`L8`), generalized
  polymorphic/negative numerals and standalone `IsString` (`Text`) literals
  (`L6`), and curried/polymorphic/GADT-refined promoted class calls (`L5`).
- **Live GitHub variables** (verified against live `/overview/`, `/playground/`,
  and `/ambiguities/` HTML attributes):

  | GitHub variable | Verified live value |
  | --- | --- |
  | `PLFH_WASM_GHC_REV` | `72a72fbbf71c853882cd05a430bd65e0b24fcff0` |
  | `PLFH_WASM_ROOTFS_URL` | [rootfs-0d59714b0f2c.tar.gz](https://cdn.tharkun.se/wasm-ghc/rootfs-0d59714b0f2c.tar.gz) (72 MB unified: base + all 8 `dependent-libraries` + `dependent-refined` + `liquid-fixpoint` + Z3 5.3.0) |

- **Verification passed:**
  - Native `scripts/check_plfh.sh`: **43/43 passed** on `72a72fbbf7`.
  - Node Wasm smoke (`test-ghci.mjs`): Wave 18b, `ProofSearch`, `ObsEq`, all 8
    `dependent-libraries` imports, and `Dependent.Plugin.Refined` Layers 1–4 +
    Wave 17 `totalityCheckPlugin` (`RefinedSmoke` OK in 4.1 s,
    `demoRefined -> (6,5,0)`, 64-bit `Int` overflow counterexample
    `#x7fffffffffffffff`, and `liquid-fixpoint` Core Horn unsafe-loop
    rejection).
  - Headless Chromium `showcase`: **27/27 Overview modules** (including Cards
    3.4 `PromotedSugar`, 3.5 `PromotedClasses`, 3.6 `UnboxedAndFamilies`, 4.4
    `MonadIsMonoid -> (5,Just 42)`, and 5.5 `RefinedDemo`), REPL, ProofSearch,
    ObsEq, FourColor, EqSat standalone spliced proof, Playground Agda highlight,
    Curry's Paradox `-Wnon-total`, watchdog: passed (0 browser errors).
  - Headless Chromium `refined`: Card 5.5 `RefinedDemo` (including
    `{-# TOTAL countdown #-}` via `totalityCheckPlugin`, zero extra download,
    `demoRefined -> (6,42,18)`, 64-bit `BitVec` overflow counterexample, Core
    Horn unsafe-loop rejection, reset recovery) + Playground
    `Native Liquid Types + Z3 (dependent-refined)` preset: passed (0 errors).
  - Headless Chromium `exercises`: **37/37 across all 24 chapters** passed (0 failures).
  - Headless Chromium Playground `dependent-libraries` check: all 8/8 packages
    (`dependent-base`, `dependent-linear`, `dependent-math`,
    `dependent-containers`, `dependent-array`, `dependent-transformers`,
    `dependent-mtl`, `dependent-stm`) imported and verified cleanly in browser.
- **Infrastructure & R2 topology:**
  - `tharkun-cdn` (`https://cdn.tharkun.se/wasm-ghc/`): Wasm GHCi base + Liquid
    bundles with CORS for `https://plfh.tharkun.se` and automatic 2-version
    retention pruning in `release.sh` (`PLFH_R2_KEEP=2`). Kept on R2 rather than
    GitHub Releases because GitHub Releases `302` redirects omit CORS headers
    and GitHub Pages has a 100 GB/month soft bandwidth cap. Old `plfh/` prefix
    was pruned from 31 -> 4 archives (~1.03 GB freed).
  - `dh-hackage` (`https://dh-hackage.tharkun.se/`): Dedicated R2 bucket
    (`WEUR`, `Standard`, live with 57 MB across TUF index + all 11 Haddock doc
    sites) with Cloudflare URL Rewrite Transform Rule
    `c77204cc05164a5d86034e07230ce70f` appending `index.html` to trailing `/`
    paths, unifying `dependent-hackage` and Haddock docs for
    `TharkunAB/dependent-libraries` (bucket-scoped CI secrets configured in
    `TharkunAB/dependent-libraries`).
  - Native Linux `x86_64` `dependent-ghc` bindists are hosted on GitHub
    Releases (`TharkunAB/dependent-ghc`, first release
    `snapshot-2026-12-02-a8b0343c50`, 92 MB, documented in `/setup/#ghcup` via
    `ghcup install ghc -u ...`).
- **Dependency checkouts at release:** `TharkunAB/dependent-libraries`
  `origin/main` (8 packages: `dependent-base`, `dependent-linear`,
  `dependent-math`, `dependent-containers`, `dependent-array`,
  `dependent-transformers`, `dependent-mtl`, `dependent-stm`; local checkout at
  `/home/tritlo/Code/dependent-libraries` with compat symlink at
  `/home/tritlo/Code/dependent-base`), `dependent-obs-eq` `eabd40e`,
  `dependent-proof-search` `aa482e7`, `dependent-liquid-haskell-plugin` `546af6f`,
  and `liquidhaskell` `7049526d8`.

## Release runbook (next flip, e.g. Wave 9b)

Run these blocks in order in Bash on the build host once `_build/current`
promotes and `/home/tritlo/Code/ghc/PLFH-NOTES.md` records the flip.

### 1. Inspect the flip, notes, and dependencies

```bash
set -euo pipefail
cd /home/tritlo/Code/PLFH
GHC_REPO=/home/tritlo/Code/ghc
AREA="$GHC_REPO/_build/on-demand/wasm-spike-20261124"
WORK="$GHC_REPO/_build/on-demand/z3-wasm"
PREV_REV=a8b0343c503fa5e8590414af4a9ac0d4e0c5c3c3
REV=$(cat "$GHC_REPO/_build/current/compiler.source")
BUNDLE="$AREA/plfh-browser-bundle-$(git -C "$GHC_REPO" rev-parse --short=10 "$REV")"

test -f "$GHC_REPO/_build/current/verified.pass"
tail -n 60 "$GHC_REPO/PLFH-NOTES.md"
git -C "$GHC_REPO" log --oneline "$PREV_REV..$REV"
git -C "$GHC_REPO" diff --name-only "$PREV_REV..$REV" | grep -E '^(hadrian/|libraries/|compiler/GHC/Iface/|docs/dependent-haskell/(IMPLEMENTATION-NOTES|ROADMAP)\.md)' || true
git -C "$GHC_REPO" diff "$PREV_REV..$REV" -- docs/dependent-haskell/IMPLEMENTATION-NOTES.md docs/dependent-haskell/ROADMAP.md
for r in dependent-libraries dependent-obs-eq dependent-proof-search dependent-liquid-haskell-plugin liquidhaskell; do
  printf '%-35s %s\n' "$r" "$(git -C "/home/tritlo/Code/$r" log -n 1 --oneline)"
done
git -C "$AREA/source" status --short --branch
```

### 2. Build and stage both Wasm bundles

Reuse `$AREA/source` in place (verify no concurrent build). Choose the build
mode from the diff above:

- `--fast` (~2-3 min): compiler-only changes with no `.hi` wire format or
  cross-compile library change.
- `--cross` (~12 min): `libraries/` or cross-compile behavior changes.
- `--full` (~65-85 min): Stage 0, `.hi` Binary format, boot library updates
  (`libraries/ghc-internal`, `libraries/base`, `libraries/ghc-experimental`),
  or Hadrian library flag changes.

If `hadrian/` changed in `$PREV_REV..$REV`, rebuild `$AREA/hadrian` first:

```bash
git -C "$AREA/source" fetch "$GHC_REPO" "$REV"
git -C "$AREA/source" checkout --detach "$REV"

# Only when hadrian/ changed:
cabal --project-file="$AREA/source/hadrian/cabal.project" --builddir="$AREA/hadrian-build" build -j16 exe:hadrian
cp -f "$(cabal --project-file="$AREA/source/hadrian/cabal.project" --builddir="$AREA/hadrian-build" list-bin exe:hadrian)" "$AREA/hadrian"
chmod +x "$AREA/hadrian"

# Only before --full when .hi Binary format or Hadrian library flags changed:
find "$AREA/source/_build/stage1/libraries" "$AREA/source/_build/stage2/libraries" \
  \( -name '*.hi' -o -name '*.dyn_hi' -o -name '*.hi-boot' -o -name '*.dyn_hi-boot' -o -name '*.p_hi' \) \
  -delete 2>/dev/null || true
```

Build Wasm `libHSghc` and stage `rootfs.tar.gz` (staging runs the Node smoke
test and writes `ghc-rev.txt` inside both `$BUNDLE/` and `rootfs.tar.gz`):

```bash
git -C "$AREA/source" fetch "$GHC_REPO" "$REV"
git -C "$AREA/source" checkout --detach "$REV"
"$AREA/build-wasm-ghci.sh" --fast   # or --cross / --full
env -u BUNDLE_TAG "$AREA/stage-plfh-bundle.sh"
test "$(cat "$BUNDLE/ghc-rev.txt")" = "$REV"
test -s "$BUNDLE/rootfs.tar.gz"
```

Verify and pack the Liquid Haskell + Z3 overlay (rebuild `liquidhaskell-boot`
only when `test-dependent-liquid-wasm.sh` fails due to a `libHSghc` ABI change):

```bash
if ! "$WORK/test-dependent-liquid-wasm.sh"; then
  FPDIR="$WORK/fixpoint-wasm"
  rm -rf "$FPDIR"/dist-newstyle/build/wasm32-wasi/ghc-*/liquidhaskell-boot-*
  "$WORK/build-lh-boot-wasm.sh"
  "$WORK/test-dependent-liquid-wasm.sh"
fi
"$WORK/build-liquid-rootfs.sh"
cp -f "$WORK/dist/liquid-rootfs.tar.gz" "$BUNDLE/liquid-rootfs.tar.gz"
test -s "$BUNDLE/liquid-rootfs.tar.gz"
sha256sum "$BUNDLE/"{rootfs,liquid-rootfs}.tar.gz
```

### 3. Sync PLFH content and qualify the release

1. If `content/part*/*.md` or `dependent-base` `main` changed, re-extract and
   sync (pass `/src`, not the repo root; edit non-chapter modules under
   `clients/`, never `hs/` directly, because `extract_and_sync.hs` wipes `hs/`):
   ```bash
   runhaskell --ghc-arg=-package-env=- scripts/extract_and_sync.hs \
     --sync-dependent-base /home/tritlo/Code/dependent-libraries/dependent-base/src
   ```
2. Update all compiler pins and synced trackers:
   - `WAVE18_REV` (and comment) in [scripts/check_plfh.sh](scripts/check_plfh.sh)
   - Current commit pin + release notes at the top of [content/Changelog.md](content/Changelog.md)
   - Live compiler pin on line 21 of [content/Ambiguities.md](content/Ambiguities.md) (plus sync any new/changed entries from `docs/dependent-haskell/IMPLEMENTATION-NOTES.md`)
   - Synced commit + 55-card status in [content/Roadmap.md](content/Roadmap.md) (from `docs/dependent-haskell/ROADMAP.md`)
   - [content/DependentLibraries.md](content/DependentLibraries.md) if `TharkunAB/dependent-libraries` added packages or modules
3. Run native checks, rebuild `_site`, and run all Headless Chromium suites:
   ```bash
   test "$(cat "$GHC_REPO/_build/current/compiler.source")" = "$REV"
   PLFH_NO_PUEUE=1 PLFH_JOBS=8 ./scripts/check_plfh.sh

   mkdir -p /tmp/plfh-site-build
   ghc-9.14.1 -O1 -package-env=- \
     -package-db /home/tritlo/.cabal/store/ghc-9.14.1-c6c3/package.db \
     -package base -package filepath -package hakyll -package pandoc \
     -Wall -Werror -outputdir /tmp/plfh-site-build site.hs \
     -o /tmp/plfh-site-build/plfh-site
   PLFH_WASM_ROOTFS_URL= PLFH_WASM_LIQUID_ROOTFS_URL= PLFH_WASM_GHC_REV="$REV" \
     /tmp/plfh-site-build/plfh-site rebuild

   "$AREA/browser-tests/run-all-browser-tests.sh" "$BUNDLE" "$PWD/_site"
   ```
4. In addition to `run-all-browser-tests.sh` (which runs Overview 21/21,
   Liquid Card 5.4 + Playground preset, and all 37 exercises across 24 chapters),
   verify:
   - All 24 live Wasm widgets on `/ambiguities/`.
   - Playground `typed-sql` preset and **Report issue** button resolving `$REV`
     from `tmp/ghc-rev.txt` inside `rootfs.tar.gz` (with `data-plfh-ghc-rev`
     stripped from the HTML).

### 4. Publish after approval

Wait for Matti's approval before uploading or pushing.

```bash
./release.sh "$BUNDLE"
./release.sh "$BUNDLE" --liquid
gh variable list -R TharkunAB/PLFH
grep -n 'browser_wasi_shim' wasm/dyld.mjs
```

Confirm:
- `PLFH_WASM_ROOTFS_URL`, `PLFH_WASM_LIQUID_ROOTFS_URL`, and `PLFH_WASM_GHC_REV`
  match `$BUNDLE`.
- `wasm/dyld.mjs` imports `./browser_wasi_shim.mjs` (never `esm.sh`).
- `AGENTS.md`, `GEMINI.md`, and `CLAUDE.md` stay untracked (`.git/info/exclude`).
- Commit messages contain no assistant, model, or session references.

Commit tracked changes, update this `HANDOFF.md`, push `main`, watch the
[Pages workflow](.github/workflows/pages.yml), and verify the live site:

```bash
gh run list -R TharkunAB/PLFH --workflow pages.yml --commit "$(git rev-parse HEAD)"
# gh run watch -R TharkunAB/PLFH <RUN_ID> --exit-status

for p in overview playground roadmap dependent-libraries ambiguities changelog; do
  html=$(curl -fsSL "https://plfh.tharkun.se/${p}/")
  printf '/%s/: %s %s %s\n' "$p" \
    "$(grep -o 'data-plfh-rootfs="[^"]*"' <<<"$html" | head -n1 || true)" \
    "$(grep -o 'data-plfh-liquid-rootfs="[^"]*"' <<<"$html" | head -n1 || true)" \
    "$(grep -o 'data-plfh-ghc-rev="[^"]*"' <<<"$html" | head -n1 || true)"
done
```
