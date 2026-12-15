# PLFH deployment and restart

## Release of 15 December 2026 (`8e0473d673`)

[The book](https://plfh.tharkun.se/) and [the Linux distribution](https://github.com/TharkunAB/dependent-ghc/releases/tag/snapshot-2026-12-15-8e0473d673) use GHC 10.1.20261213, revision `8e0473d673b34b6f7a16ec71edfdd106389c6c8d`. The interface stamp is `10012026121398`. Check the full revision with `ghc --print-project-git-commit-id`. Multiple native releases share the version and stamp. Rebuild packages when you change compilers.

The [Pages workflow](.github/workflows/pages.yml) reads these repository variables at build time.

| Variable | Value |
| --- | --- |
| `PLFH_WASM_GHC_REV` | `8e0473d673b34b6f7a16ec71edfdd106389c6c8d` |
| `PLFH_WASM_ROOTFS_URL` | [rootfs-3a763b263a07.tar.gz](https://cdn.tharkun.se/wasm-ghc/rootfs-3a763b263a07.tar.gz) |

The main archive has 84,949,722 bytes. Its SHA-256 is `3a763b263a0793e03671be71e78112327b597e7dd05c7ad256fbda6258da983b`. The archive contains the full revision in `tmp/ghc-rev.txt`.

The Wasm build includes all nine pure packages from [dependent-libraries](https://github.com/TharkunAB/dependent-libraries/tree/09a0628527b379132c3e630168129353cff00afc) (including `dependent-math` `0.5.0.0` and `dependent-gpu` `0.1.0.0`), `plfh-book` (including precompiled `Data.Transformer.Number.Dependent`, `Data.Transformer.RASP.Dependent`, `Data.Transformer.RASP.Tracr.Dependent`, `Data.Transformer.RASP.Looped.Dependent`, and `Data.Transformer.RASP.VM.Dependent` built with `-fwrite-totality` from `wasm/rasp/`), and ProofSearch, ObsEq, EqSat, Refined and Productivity from [dependent-plugins](https://github.com/TharkunAB/dependent-plugins/tree/74a4a0c071b53930a30f0d9d1e5a4fe13a03cdfe). The EqSat build uses `cfta` at `101784172a52c48040fa55645ef9354a6ab5a5c7`. Refined uses the bundled `liquid-fixpoint` and Z3 5.3.0. `wasm/dyld.mjs` matches upstream `utils/jsffi/dyld.mjs` (`b6ad684a47`) with the local `./browser_wasi_shim.mjs` import, and `PlfhBrowserHost` in `wasm/plfh-ghci-worker.mjs` preserves non-boot package `.so` entries (`libHSdependent-*`, `libHSplfh-book-*`, `libHSlinear-base-*`) in the WASI VFS so `ghc.installed-proof-units.v1` fingerprint checks hash the real library bytes while still pruning large boot/compiler `.so` files.

**Legacy Liquid overlay retired.** The browser runtime no longer fetches or loads the separate November `liquidhaskell-boot` archive (`PLFH_WASM_LIQUID_ROOTFS_URL` removed from repository variables). Requesting `-fplugin=Dependent.Plugin.Liquid` in the browser returns a clear diagnostic pointing to `-fplugin=Dependent.Plugin.Refined` (which bundles `liquid-fixpoint` and Z3 5.3.0 in the main archive) or local desktop installation via `dependent.head.hackage`.

**Overview and Feature Tour layout split.** `/overview/` now renders through `templates/overview.html` (`body.layout-overview`, `1160px` wide grid) as an editorial front door: a split hero with the 8-tab Domain Showcase live above the fold, a 4-pillar architecture strip (placing `-XGAcoDTs` alongside `-Wnon-total`, `-XSizedTypes`, and `-XLogicalTypes`), one live Agda-mode `ProofSearch` hole showcase (`#card-agda-mode`), design choices, and deduplicated repository/proposal/literature tables. The 15-module deep feature tour (`Quantifiers & Data`, `Types as Code`, `Exists & Libraries`, with `MonadIsMonoid` inside `<details>`) lives at `/tour/` (`content/Tour.md`, `templates/tour.html`, `body.layout-tour`) with a sticky `224px` left outline sidebar and `860px` code column. `FourColor` now lives under `ObsEq` on `/plugins/#four-color`, eliminating verbatim plugin duplication. All 25 PLFA book chapters remain untouched (`860px` column, `templates/page.html`, `.chapter-nav`). The header nav is consolidated to 7 primary items plus a pure-HTML `<details>` `Reference` dropdown, and `wasm/plfh-boot.mjs` redirects legacy `/overview/#card-*` and numeric `#2.1`–`#5.5` hashes to `/tour/` or `/plugins/`.

## Check the book

* In [Sized Types](content/SizedTypes.md#gacodts), evaluate `hd (tl (alternate 'a' 'b'))` and expect `'b'`. The ordinary definition runs without a productivity certificate. The sized definition decreases the size in its delayed tail. Verify that making the recursive call at the original size fails.
* In [Ambiguities](content/Ambiguities.md#local-equations), check `LocalEquations`. It tests two logical captures and an open callback with a free argument. A wrong capture must fail.
* In [System DE](content/SystemDE.md), keep the deliberate negative examples. Check that the selected compiler rejects each example for the intended reason. Keep proof search disabled on these widgets.
* In [the playground](https://plfh.tharkun.se/playground/), choose Native Liquid Types + Z3. Evaluate `demoRefined` and expect `(6,42,18)`.

All 43 native checks passed (`0` broken internal links across 136 HTML files, `0` unlisted links). All 6 Headless Chromium suites passed (`0` failures, `6,321 MiB` peak across 4 concurrent exercise tabs in `1093 s`): the unlisted `/transformers/` demo (both Section 1 trained `PosPrev`/`PosLt`, `9/9` held-out generalization, and Section 2 `DeltaLoopedTP` GoI VM across `netII`, `netBIII`, `netDupEra`, `netCycle`, and `DepLinkTop.twoViaId` Scott `Nat = 2`, with `LearnedWeights.hs`, `LearnedCircuits.hs`, and `DeltaVMCert.hs` verified in Wasm GHCi with `-Wall -Werror -fwrite-totality -Wnon-total -Werror=non-total`), `/overview/` (8 domain tabs, Agda-mode hole, legacy hash redirects), `/tour/` (15 modules, sticky outline, collapsed `MonadIsMonoid`), `/plugins/` (all 6 widgets including Refined + Z3 + Core Horn and `FourColor`), all 9 Sized Types widgets, all 28 Ambiguities widgets, all 3 System DE widgets and demand/mobile checks, retired-Liquid control (`0` overlay fetches), all Playground presets, and all 37 exercises across 24 chapters (`37/37` exercises in `144.6 s`, `5/5` deliberate wrong answers rejected).

**Concurrent startup fix upstreamed in GHC `b6ad684a47`.** Starting six cold exercise tabs in one Playwright `BrowserContext` previously breached Chromium's 2 GiB per-context in-memory `BlobStorageContext` limit when `dyld.mjs` wrapped every in-memory `.so` in `new Response(entry.data)` and `resp.clone()` without cancelling `resp2`'s reader. `utils/jsffi/dyld.mjs` in GHC (`b6ad684a47`) and `wasm/dyld.mjs` now parse `dylink.0` directly from the VFS `Uint8Array` and compile via `WebAssembly.compile(bytes)` (cancelling `resp2`'s reader on the streaming fallback path), and `wasm/plfh-ghci-worker.mjs` coordinates cold Cache API population across concurrent tabs with `navigator.locks`.

## Reproduce the checks

Run the native verification suite with the target compiler and check the deployed GitHub Pages configuration:

```bash
PLFH_GHC="$compiler" PLFH_NO_WORKER=1 bash scripts/check_plfh.sh
gh variable list --repo TharkunAB/PLFH
gh run list --repo TharkunAB/PLFH --workflow pages.yml --limit 3
```

For a clean browser bundle, build Hadrian against the target compiler revision, cross-compile the compiler and boot libraries for `wasm32-wasi`, and rebuild the bundled package store (`dependent-libraries`, `dependent-plugins`, `cfta`, and `plfh-book`) from pinned sources. Keep the WASI SDK, Node, Binaryen, and JSFFI tools consistent across builds.

Keep the local import of `./browser_wasi_shim.mjs` in `wasm/dyld.mjs` (`release.sh` enforces this automatically). Run `node --check` on each JavaScript module under `wasm/`. Rebuild the static book with the same Hakyll inputs as `.github/workflows/pages.yml`, and preserve the `/dependent-base/` redirect to `/dependent-libraries/`.

## Next release

1. Confirm the full native and Wasm revisions, release URLs and archive checksums. Update the native script and the chapter pins, including Setup, Changelog, Roadmap, Core, Ambiguities, Status, Plugins and Dependent Libraries.
2. Run the native book, Node, Chromium and deliberate rejection checks. Verify that the loaded browser reports the expected revision. A rendered page alone cannot establish this.
3. After explicit publication approval, run `./release.sh "$bundle" --no-prune` from the book root. The bundle directory must contain `rootfs.tar.gz`, `ghc-rev.txt` and the matching shims. Verify the CDN digest, the CORS header for the book origin and the GitHub variables.
4. Push the verified book changes to `main` by fast-forward. Check the Pages run for that commit and test the public pages in a fresh browser. Record the deployment URL and revision. Keep old CDN objects until a separate cleanup decision.
5. For rollback, restore the previous matching revision, archive URL, shims and book content together. Rebuild Pages and verify the loaded revision. Changing repository variables alone does not update a deployed page.
