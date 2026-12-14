# PLFH deployment and restart

## Release of 14 December 2026

[The book](https://plfh.tharkun.se/) and [the Linux distribution](https://github.com/TharkunAB/dependent-ghc/releases/tag/snapshot-2026-12-13-d894bd0c83) use GHC 10.1.20261213, revision `d894bd0c838a4df232ecc5d1d653efa8dc479fa2`. The interface stamp is `10012026121398`. Check the full revision with `ghc --print-project-git-commit-id`. Multiple native releases share the version and stamp. Rebuild packages when you change compilers.

The [Pages workflow](.github/workflows/pages.yml) reads these repository variables at build time.

| Variable | Value |
| --- | --- |
| `PLFH_WASM_GHC_REV` | `d894bd0c838a4df232ecc5d1d653efa8dc479fa2` |
| `PLFH_WASM_ROOTFS_URL` | [rootfs-2f5deb8e70ba.tar.gz](https://cdn.tharkun.se/wasm-ghc/rootfs-2f5deb8e70ba.tar.gz) |

The main archive has 79,264,299 bytes. Its SHA-256 is `2f5deb8e70ba266d14c05cd6f0359ec16e29b94c319f5b0492ccebfdf8735699`. The archive contains the full revision in `tmp/ghc-rev.txt`.

The Wasm build includes all eight packages from [dependent-libraries](https://github.com/TharkunAB/dependent-libraries/tree/bcfae3b85b6b01d9c2deb127905bba6e5c9d88e4) (including `dependent-math` `0.4.1.0`), `plfh-book`, and ProofSearch, ObsEq, EqSat, Refined and Productivity from [dependent-plugins](https://github.com/TharkunAB/dependent-plugins/tree/12d07c025ceefc1e438897dda96e793c7299fd71). The EqSat build uses `cfta` at `101784172a52c48040fa55645ef9354a6ab5a5c7`. Refined uses the bundled `liquid-fixpoint` and Z3 5.3.0. `wasm/dyld.mjs` matches upstream `utils/jsffi/dyld.mjs` (`b6ad684a47`) with the local `./browser_wasi_shim.mjs` import.

**Legacy Liquid overlay retired.** The browser runtime no longer fetches or loads the separate November `liquidhaskell-boot` archive (`PLFH_WASM_LIQUID_ROOTFS_URL` removed from repository variables). Requesting `-fplugin=Dependent.Plugin.Liquid` in the browser returns a clear diagnostic pointing to `-fplugin=Dependent.Plugin.Refined` (which bundles `liquid-fixpoint` and Z3 5.3.0 in the main archive) or local desktop installation via `dependent.head.hackage`.

**Overview and Feature Tour layout split.** `/overview/` now renders through `templates/overview.html` (`body.layout-overview`, `1160px` wide grid) as an editorial front door: a split hero with the 8-tab Domain Showcase live above the fold, a 4-pillar architecture strip (placing `-XGAcoDTs` alongside `-Wnon-total`, `-XSizedTypes`, and `-XLogicalTypes`), one live Agda-mode `ProofSearch` hole showcase (`#card-agda-mode`), design choices, and deduplicated repository/proposal/literature tables. The 15-module deep feature tour (`Quantifiers & Data`, `Types as Code`, `Exists & Libraries`, with `MonadIsMonoid` inside `<details>`) lives at `/tour/` (`content/Tour.md`, `templates/tour.html`, `body.layout-tour`) with a sticky `224px` left outline sidebar and `860px` code column. `FourColor` now lives under `ObsEq` on `/plugins/#four-color`, eliminating verbatim plugin duplication. All 25 PLFA book chapters remain untouched (`860px` column, `templates/page.html`, `.chapter-nav`). The header nav is consolidated to 7 primary items plus a pure-HTML `<details>` `Reference` dropdown, and `wasm/plfh-boot.mjs` redirects legacy `/overview/#card-*` and numeric `#2.1`–`#5.5` hashes to `/tour/` or `/plugins/`.

## Check the book

* In [Sized Types](content/SizedTypes.md#gacodts), evaluate `hd (tl (alternate 'a' 'b'))` and expect `'b'`. The ordinary definition runs without a productivity certificate. The sized definition decreases the size in its delayed tail. Verify that making the recursive call at the original size fails.
* In [Ambiguities](content/Ambiguities.md#local-equations), check `LocalEquations`. It tests two logical captures and an open callback with a free argument. A wrong capture must fail.
* In [System DE](content/SystemDE.md), keep the deliberate negative examples. Check that the selected compiler rejects each example for the intended reason. Keep proof search disabled on these widgets.
* In [the playground](https://plfh.tharkun.se/playground/), choose Native Liquid Types + Z3. Evaluate `demoRefined` and expect `(6,42,18)`.

All 43 native checks passed (`0` broken internal links). The Node smoke tests, `/overview/` (8 domain tabs, Agda-mode hole, legacy hash redirects), `/tour/` (15 modules, sticky outline, collapsed `MonadIsMonoid`), `/plugins/` (all 6 widgets including Refined + Z3 + Core Horn and `FourColor`), all 9 Sized Types widgets, all 28 Ambiguities widgets, all 3 System DE widgets and demand/mobile checks, retired-Liquid control (`0` overlay fetches), and all Playground presets passed. Chromium verified all 37 exercises across 24 chapters with six concurrent cold exercise tabs (`37/37` exercises, `5/5` deliberate wrong answers rejected, `0` failures, `123.9 s`, `8,826 MiB` peak across the full 5-suite run in `635 s`).

**Concurrent startup fix upstreamed in GHC `b6ad684a47`.** Starting six cold exercise tabs in one Playwright `BrowserContext` previously breached Chromium's 2 GiB per-context in-memory `BlobStorageContext` limit when `dyld.mjs` wrapped every in-memory `.so` in `new Response(entry.data)` and `resp.clone()` without cancelling `resp2`'s reader. `utils/jsffi/dyld.mjs` in GHC (`b6ad684a47`) and `wasm/dyld.mjs` now parse `dylink.0` directly from the VFS `Uint8Array` and compile via `WebAssembly.compile(bytes)` (cancelling `resp2`'s reader on the streaming fallback path), and `wasm/plfh-ghci-worker.mjs` coordinates cold Cache API population across concurrent tabs with `navigator.locks`.

## Reproduce the checks

On the shared WSL host, submit every build, stage and browser check to Pueue. Check all populated scopes against the 54 GiB aggregate. The native script queues itself on that host. Use `PLFH_NO_PUEUE=1` only inside a capped job. For a release, use the ordinary compiler with a fresh output directory.

```bash
PLFH_GHC="$compiler" PLFH_NO_WORKER=1 bash scripts/check_plfh.sh
gh variable list --repo TharkunAB/PLFH
gh run list --repo TharkunAB/PLFH --workflow pages.yml --limit 3
```

The cross build and Chromium checks live in the local compiler workspace. The release directory for this build is `$HOME/Code/ghc/_build/on-demand/plfh-release-d894bd0c83`. Its `pins`, `bundle.manifest`, `rootfs.sha256`, `wasm-build.pass`, `bundle.pass`, `native.pass`, `browser.pass`, and logs record the exact inputs and results. Its build scripts contain revision-specific paths. Start a fresh directory for a new compiler. Do not run its old promotion or upload steps.

For a replay on that host, use this order in a copy of the verification area with its paths adjusted to keep the original logs with `ghc-build-job`. Wait for each command to pass before starting the next one.

```bash
area="$HOME/Code/ghc/_build/on-demand/plfh-release-d894bd0c83"
queue="$HOME/Code/heavy-management/bin/ghc-build-job"
CAPPED_MEM=5G "$queue" plfh-site-native bash "$area/site-and-native.sh"
CAPPED_MEM=16G "$queue" plfh-browser bash "$area/browser-all.sh"
```

The separate formatter checks in the historical `native.sh` used an earlier build directory. Rebuild the patched Fourmolu with the current compiler before you repeat those checks. For a clean bundle, build Hadrian against the selected compiler tree, cross-compile both the compiler and its libraries, then rebuild the package store from pinned sources. Keep the WASI SDK, Node, Binaryen and JSFFI tools consistent. Use the previous archive only for explicitly selected runtime assets. Refresh that input and its digest from the published archive if the old directory has been retired.

Keep the local import of `./browser_wasi_shim.mjs` in `wasm/dyld.mjs` (`release.sh` enforces this automatically). Run `node --check` on each module. Rebuild the static book with the same Hakyll inputs as the workflow. Preserve the `/dependent-base/` redirect to `/dependent-libraries/`.

## Next release

1. Confirm the full native and Wasm revisions, release URLs and archive checksums. Update the native script and the chapter pins, including Setup, Changelog, Roadmap, Core, Ambiguities, Status, Plugins and Dependent Libraries.
2. Run the native book, Node, Chromium and deliberate rejection checks. Verify that the loaded browser reports the expected revision. A rendered page alone cannot establish this.
3. After explicit publication approval, run `./release.sh "$bundle" --no-prune` from the book root. The bundle directory must contain `rootfs.tar.gz`, `ghc-rev.txt` and the matching shims. Verify the CDN digest, the CORS header for the book origin and the GitHub variables.
4. Push the verified book changes to `main` by fast-forward. Check the Pages run for that commit and test the public pages in a fresh browser. Record the deployment URL and revision. Keep old CDN objects until a separate cleanup decision.
5. For rollback, restore the previous matching revision, archive URL, shims and book content together. Rebuild Pages and verify the loaded revision. Changing repository variables alone does not update a deployed page.
