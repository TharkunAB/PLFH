# PLFH deployment and restart

## Release of 14 December 2026

[The book](https://plfh.tharkun.se/) and [the Linux distribution](https://github.com/TharkunAB/dependent-ghc/releases/tag/snapshot-2026-12-13-a0281a0b89) use GHC 10.1.20261213, revision `a0281a0b895f7d5a75e0e6bc17ccee693c6a3dca`. The interface stamp is `10012026121398`. Check the full revision with `ghc --print-project-git-commit-id`. Two native releases share the version and stamp. Rebuild packages when you change compilers.

The [Pages workflow](.github/workflows/pages.yml) reads these repository variables at build time.

| Variable | Value |
| --- | --- |
| `PLFH_WASM_GHC_REV` | `a0281a0b895f7d5a75e0e6bc17ccee693c6a3dca` |
| `PLFH_WASM_ROOTFS_URL` | [rootfs-91f6d6725b96.tar.gz](https://cdn.tharkun.se/wasm-ghc/rootfs-91f6d6725b96.tar.gz) |

The main archive has 77,814,679 bytes. Its SHA-256 is `91f6d6725b964637af9ad51529a8e6eb78e6cae3e696a8614bc7c7ec8198130b`. The archive contains the full revision in `tmp/ghc-rev.txt`.

The Wasm build includes all eight packages from [dependent-libraries](https://github.com/TharkunAB/dependent-libraries/tree/2c67560a056df025a44e66ed94394a954a9111fc), `plfh-book`, and ProofSearch, ObsEq, EqSat, Refined and Productivity from [dependent-plugins](https://github.com/TharkunAB/dependent-plugins/tree/bc4725b2c6d1a7e3dfe6f451adadb5e68918184b). The EqSat build uses `cfta` at `101784172a52c48040fa55645ef9354a6ab5a5c7`. Refined uses the bundled `liquid-fixpoint` and Z3. The 32-bit array implementation now narrows explicitly typed 64-bit FNV constants.

**Legacy Liquid overlay retired.** The browser runtime no longer fetches or loads the separate November `liquidhaskell-boot` archive (`PLFH_WASM_LIQUID_ROOTFS_URL`). Requesting `-fplugin=Dependent.Plugin.Liquid` in the browser returns a clear diagnostic pointing to `-fplugin=Dependent.Plugin.Refined` (which bundles `liquid-fixpoint` and Z3 5.3.0 in the main archive) or local desktop installation via `dependent.head.hackage`. After pushing this change, remove the unused `PLFH_WASM_LIQUID_ROOTFS_URL` repository variable; keep old CDN objects (including `wasm-ghc/liquid-rootfs-22dc5b8e0c84.tar.gz`) until a separate cleanup decision.

**Overview and Feature Tour layout split.** `/overview/` now renders through `templates/overview.html` (`body.layout-overview`, `1160px` wide grid) as an editorial front door: a split hero with the 8-tab Domain Showcase live above the fold, a 4-pillar architecture strip (placing `-XGAcoDTs` alongside `-Wnon-total`, `-XSizedTypes`, and `-XLogicalTypes`), one live Agda-mode `ProofSearch` hole showcase (`#card-agda-mode`), design choices, and deduplicated repository/proposal/literature tables. The 15-module deep feature tour (`Quantifiers & Data`, `Types as Code`, `Exists & Libraries`, with `MonadIsMonoid` inside `<details>`) lives at `/tour/` (`content/Tour.md`, `templates/tour.html`, `body.layout-tour`) with a sticky `224px` left outline sidebar and `860px` code column. `FourColor` now lives under `ObsEq` on `/plugins/#four-color`, eliminating verbatim plugin duplication. All 25 PLFA book chapters remain untouched (`860px` column, `templates/page.html`, `.chapter-nav`). The header nav is consolidated to 7 primary items plus a pure-HTML `<details>` `Reference` dropdown, and `wasm/plfh-boot.mjs` redirects legacy `/overview/#card-*` and numeric `#2.1`–`#5.5` hashes to `/tour/` or `/plugins/`.

## Check the book

* In [Sized Types](content/SizedTypes.md#gacodts), evaluate `hd (tl (alternate 'a' 'b'))` and expect `'b'`. The ordinary definition runs without a productivity certificate. The sized definition decreases the size in its delayed tail. Verify that making the recursive call at the original size fails.
* In [Ambiguities](content/Ambiguities.md#local-equations), check `LocalEquations`. It tests two logical captures and an open callback with a free argument. A wrong capture must fail.
* In [System DE](content/SystemDE.md), keep the deliberate negative examples. Check that the selected compiler rejects each example for the intended reason. Keep proof search disabled on these widgets.
* In [the playground](https://plfh.tharkun.se/playground/), choose Native Liquid Types + Z3. Evaluate `demoRefined` and expect `(6,42,18)`.

All 43 native checks passed. The Node smoke tests, all nine Sized Types widgets, all 28 Ambiguities widgets, the logical examples, playground presets, Agda mode, overview and Refined checks passed. Chromium verified all 37 exercises across 24 chapters serially, with two parallel exercise pages, and with six concurrent cold exercise tabs (`37/37` exercises across 24 chapters, `5/5` deliberate wrong answers rejected, `0` failures, `1` HTTP GET for `rootfs.tar.gz`, `88.5 s`, `8,753 MiB` peak).

**Concurrent startup root cause and fix.** Starting six cold exercise tabs in one Playwright `BrowserContext` previously breached Chromium's 2 GiB per-context in-memory `BlobStorageContext` limit: `wasm/dyld.mjs` wrapped every in-memory `.so` (`~360 MB` per tab, `libHSghc` alone `245 MB`) in `new Response(entry.data)` and `resp.clone()` without cancelling `resp2`'s reader, so `BlobBytesConsumer` rejected reads with `TypeError: network error` and aborted `WebAssembly.compileStreaming`. `wasm/dyld.mjs` now parses `dylink.0` directly from the VFS `Uint8Array` and compiles via `WebAssembly.compile(bytes)` (cancelling `resp2`'s reader on the streaming fallback path), and `wasm/plfh-ghci-worker.mjs` coordinates cold Cache API population across concurrent tabs with `navigator.locks`. The full six-tab replay verified all 37 exercises across 24 chapters (`5/5` wrong answers rejected, `0` failures, `1` HTTP GET). Port the `dyld.mjs` change to GHC's `utils/jsffi/dyld.mjs` before overwriting shims from a new bundle.

## Reproduce the checks

On the shared WSL host, submit every build, stage and browser check to Pueue. Check all populated scopes against the 54 GiB aggregate. The native script queues itself on that host. Use `PLFH_NO_PUEUE=1` only inside a capped job. For a release, use the ordinary compiler with a fresh output directory.

```bash
PLFH_GHC="$compiler" PLFH_NO_WORKER=1 bash scripts/check_plfh.sh
gh variable list --repo TharkunAB/PLFH
gh run list --repo TharkunAB/PLFH --workflow pages.yml --limit 3
```

The cross build and Chromium checks live in the local compiler workspace. The release directory for this build is `$HOME/Code/ghc/_build/on-demand/plfh-release-a0281a0b89`. Its `pins`, `jobs.tsv`, `peaks`, `bundle.manifest` and `rootfs.sha256` record the exact inputs and results. Its build scripts contain revision-specific paths. Start a fresh directory for a new compiler. Do not run its old promotion or upload steps.

For a replay on that host, use this order in a copy of the verification area with its paths adjusted to keep the original logs with `ghc-build-job`. Wait for each command to pass before starting the next one.

```bash
area="$HOME/Code/ghc/_build/on-demand/plfh-release-a0281a0b89"
queue="$HOME/Code/heavy-management/bin/ghc-build-job"
CAPPED_MEM=5G "$queue" plfh-native env PLFH_NO_PUEUE=1 PLFH_NO_WORKER=1 \
  PLFH_GHC="$HOME/Code/ghc/_build/current/source/_build/stage1/bin/ghc" \
  PLFH_DEPENDENT_BASE="$area/sources/libraries/dependent-base/src" \
  bash "$HOME/Code/PLFH/scripts/check_plfh.sh"
CAPPED_MEM=4G "$queue" plfh-site bash "$area/site.sh"
CAPPED_MEM=22G "$queue" plfh-browser bash "$area/browser.sh"
```

The separate formatter checks in the historical `native.sh` used an earlier build directory. Rebuild the patched Fourmolu with the current compiler before you repeat those checks. For a clean bundle, build Hadrian against the selected compiler tree, cross-compile both the compiler and its libraries, then rebuild the package store from pinned sources. Keep the WASI SDK, Node, Binaryen and JSFFI tools consistent. Use the previous archive only for explicitly selected runtime assets. Refresh that input and its digest from the published archive if the old directory has been retired.

Keep the local import of `./browser_wasi_shim.mjs` and the `fetchWasmBytes` / `WebAssembly.compile` fix in `wasm/dyld.mjs` (pass `--no-sync-shims` to `release.sh` until GHC's `utils/jsffi/dyld.mjs` includes the same change). Run `node --check` on each module. Rebuild the static book with the same Hakyll inputs as the workflow. Preserve the `/dependent-base/` redirect to `/dependent-libraries/`.

## Next release

1. Confirm the full native and Wasm revisions, release URLs and archive checksums. Update the native script and the chapter pins, including Setup, Changelog, Roadmap, Core, Ambiguities, Status, Plugins and Dependent Libraries.
2. Run the native book, Node, Chromium and deliberate rejection checks. Verify that the loaded browser reports the expected revision. A rendered page alone cannot establish this.
3. After explicit publication approval, run `./release.sh "$bundle" --no-prune` from the book root. The bundle directory must contain `rootfs.tar.gz`, `ghc-rev.txt` and the matching shims. Verify the CDN digest, the CORS header for the book origin and the GitHub variables.
4. Push the verified book changes to `main` by fast-forward. Check the Pages run for that commit and test the public pages in a fresh browser. Record the deployment URL and revision. Keep old CDN objects until a separate cleanup decision.
5. For rollback, restore the previous matching revision, archive URL, shims and book content together. Rebuild Pages and verify the loaded revision. Changing repository variables alone does not update a deployed page.
