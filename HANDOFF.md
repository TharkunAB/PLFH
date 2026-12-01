# PLFH deployment handoff

Updated 2026-12-01, Europe/Stockholm. Flip 7.3 is live at site commit
`914974f`. The native compiler and staged Wasm bundle are at
`79e8d2325e478cef7e63d8b3676f66238eae0588`. Both archives are on
Cloudflare R2. The Pages run succeeded, and `/overview/`, `/playground/`,
`/ambiguities/`, and `/changelog/` serve the release. The compiler watcher
remains paused.

## Release state

- Site `main` is at `914974f`. Its [Pages run](https://github.com/TharkunAB/PLFH/actions/runs/46589629302)
  passed. The preceding site commit `6de0e38` added
  **Notes & Errata** and **Changelog** to the header. The earlier compiler
  release commit `fea9f0a` brought `/ambiguities/` to 22 live widgets.
- The GitHub release variables were checked after both R2 uploads. The live
  `/overview/`, `/playground/`, and `/ambiguities/` attributes match them.

  | GitHub variable | Verified value |
  | --- | --- |
  | `PLFH_WASM_GHC_REV` | `79e8d2325e478cef7e63d8b3676f66238eae0588` |
  | `PLFH_WASM_ROOTFS_URL` | [rootfs-194e61d55b6c.tar.gz](https://cdn.tharkun.se/plfh/rootfs-194e61d55b6c.tar.gz) |
  | `PLFH_WASM_LIQUID_ROOTFS_URL` | [liquid-rootfs-b4ae60a1c8d5.tar.gz](https://cdn.tharkun.se/plfh/liquid-rootfs-b4ae60a1c8d5.tar.gz) |

- Flip 7.3 passed 43/43 native checks, the 21-module Overview suite, both
  Liquid Haskell + Z3 browser entry points, 37/37 exercises across 24
  chapters, all 22 Notes & Errata widgets, and the Playground `typed-sql` and
  **Report issue** checks. The four targeted hole-fit browser cases now report
  typed holes with and without ProofSearch. The same cases reproduced the
  `substTy` panic with the staged 7.2 bundle.
- Dependency checkouts at handoff were `dependent-base` `d0d9551`,
  `dependent-obs-eq` `eabd40e`, `dependent-proof-search` `aa482e7`,
  `dependent-liquid-haskell-plugin` `546af6f`, and `liquidhaskell` `7049526d8`.
  The compiler notes specify the same `dependent-base` revision for 7.3.

## Flip 7.3 compiler fix

`/home/tritlo/Code/ghc/_build/current/compiler.source` records
`79e8d2325e478cef7e63d8b3676f66238eae0588` (flip 7.3). The fix is in
`compiler/GHC/Tc/Errors/Hole.hs`. With the Playground's default abstract
refinement flags, dependent composition could trigger
`panic! substTy: invalid native function head` in a hole of type
`from (to x) :~: x`. The compiler now skips the offending abstract refinement
candidate and still checks the other fits. The upstream regression is
`testsuite/tests/dependent/should_fail/DepComposeAbstractHoleFit.hs`. The
compiler notes report ordinary hole messages for the Playground example with
and without the ProofSearch plugin. Abstract refinement still gives no fit for
composition, and the `iso` example still needs a type signature. Both are
open compiler work. See `/home/tritlo/Code/ghc/PLFH-NOTES.md`.

### Build and stage both Wasm bundles

Run the command blocks in order in the same Bash shell on the build host.
First re-read the compiler notes, compare with the live pin, and check for
dependency changes. The commands below assume flip 7.3 is still the target.

```bash
set -euo pipefail
cd /home/tritlo/Code/PLFH
GHC_REPO=/home/tritlo/Code/ghc
AREA="$GHC_REPO/_build/on-demand/wasm-spike-20261124"
WORK="$GHC_REPO/_build/on-demand/z3-wasm"
REV=79e8d2325e478cef7e63d8b3676f66238eae0588
BUNDLE="$AREA/plfh-browser-bundle-$(git -C "$GHC_REPO" rev-parse --short=10 "$REV")"
tail -n 40 "$GHC_REPO/PLFH-NOTES.md"
git -C "$GHC_REPO" diff --stat "f5bca44629..$REV"
test "$(cat "$GHC_REPO/_build/current/compiler.source")" = "$REV"
git -C "$AREA/source" status --short --branch
```

Check that the shared Wasm worktree has no edits or concurrent build. Reuse
that worktree. Use `--fast` for this compiler-only fix, `--cross` for changes
to libraries or cross-compilation, and `--full` for Stage 0, interface format,
or major ABI changes. If `hadrian/` changed, refresh `$AREA/hadrian` first.
The fast build logs to `$AREA/build-stage2-libghc.log`. Staging runs the Node
smoke test and writes the base archive and revision file.

```bash
git -C "$AREA/source" fetch "$GHC_REPO" "$REV"
git -C "$AREA/source" checkout --detach "$REV"
"$AREA/build-wasm-ghci.sh" --fast
env -u BUNDLE_TAG "$AREA/stage-plfh-bundle.sh"
test "$(cat "$BUNDLE/ghc-rev.txt")" = "$REV"
test -s "$BUNDLE/rootfs.tar.gz"
```

Test the Liquid Haskell + Z3 overlay before packing it. If the test fails
because `libHSghc` changed its ABI, remove the generated
`liquidhaskell-boot` build outputs, rebuild them, and rerun the test. Check
the failure cause before removing those outputs.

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

### Qualify the release

Update `WAVE18_REV` in [check_plfh.sh](scripts/check_plfh.sh) and the top of
the [Changelog](content/Changelog.md). Check the GHC checkout's
`docs/dependent-haskell/IMPLEMENTATION-NOTES.md` for any changes to sync into
[Notes & Errata](content/Ambiguities.md).

```bash
test "$(cat "$GHC_REPO/_build/current/compiler.source")" = "$REV"
./scripts/check_plfh.sh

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

The browser runner covers Overview, exercises, and Liquid. Also check the
Notes & Errata widgets, the Playground **Report issue** SHA (including its
rootfs `tmp/ghc-rev.txt` fallback), and the 7.3 typed-hole reproducer in
browser GHCi with and without `-fplugin=Dependent.Plugin.ProofSearch`. Expect
a typed-hole diagnostic and no panic.

The prior release stopped flip 7.1 (`e2901780fa`) on a separate GHCi panic,
`cleanTopEnv: hsc_type_env_vars`. Flip 7.2 fixed it. Keep the four typed-hole
exercise starters (`/connectives/#0` and `/lists/#0` through `#2`) in the
browser check even when the 7.3 reproducer passes.

### Publish after approval

[release.sh](release.sh) uses the authenticated `cf` CLI to put both gzip
archives in Cloudflare R2 bucket `tharkun-cdn` under `plfh/`. It uses the
first 12 SHA-256 digits in each object name, checks reachability and CORS on
`cdn.tharkun.se`, then uses authenticated `gh` to set the release variables in
`TharkunAB/PLFH`. Preview both calls by appending `--dry-run`.

```bash
./release.sh "$BUNDLE"
./release.sh "$BUNDLE" --liquid
gh variable list -R TharkunAB/PLFH
```

The base call updates `PLFH_WASM_ROOTFS_URL` and `PLFH_WASM_GHC_REV`. The
Liquid call updates `PLFH_WASM_LIQUID_ROOTFS_URL`. Check all three against
the staged bundle before pushing. Review any vendored shim changes from the
base call and confirm `wasm/dyld.mjs` imports `./browser_wasi_shim.mjs`.
Commit the release changes, push `main` as authorized, and watch the
[Pages workflow](.github/workflows/pages.yml) run for that commit.

```bash
gh run list -R TharkunAB/PLFH --workflow pages.yml --commit "$(git rev-parse HEAD)"
```

Run `gh run watch -R TharkunAB/PLFH RUN_ID --exit-status` with the ID from
that list. Check `data-plfh-rootfs`, `data-plfh-liquid-rootfs`, and
`data-plfh-ghc-rev` in live `/overview/`, `/playground/`, and `/ambiguities/`.
Confirm `/changelog/` lists the new compiler. Leave the watcher paused.
