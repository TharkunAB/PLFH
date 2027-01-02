# PLFH deployment and restart

## Candidate `73cf7a52ae` (GHC 10.1.20270102)

Use compiler revision `73cf7a52aefd5f3b7023b7c5c8ab419600fcdc2e`.
Its interface stamp is `100120270102106`. Use a fresh package store.

The [Linux x86-64 release](https://github.com/TharkunAB/dependent-ghc/releases/tag/snapshot-2027-01-02-73cf7a52ae)
uses `ghc-10.1.20270102-x86_64-ubuntu24.04-linux-dependent-73cf7a52ae.tar.xz`.
It has 102,505,232 bytes. Its SHA-256 digest is
`cd0f38d4e40177ab15c7f6399e31ddfded789749d6938ca4b2f8bc3993aec75b`.

The Wasm build uses the same compiler revision. Its browser archive has
87,068,616 bytes. Its SHA-256 digest is
`2b4732f472c64f27f02f9ca65d0e459bbcbf62cbb003170d9223aff4a4452372`.
Set `PLFH_WASM_GHC_REV` to the compiler revision above.
Set `PLFH_WASM_ROOTFS_URL` to
`https://cdn.tharkun.se/wasm-ghc/rootfs-2b4732f472c6.tar.gz`.

All 43 native checks passed, including the audit of 31 interfaces.
The site check found no broken links or links to the unlisted chapter
in 136 HTML files. All six local browser suites passed. Chromium
checked 37 exercises and their solutions across 24 chapters. The focused
tests checked all 28 Ambiguities examples and the System DE diagnostics.

After deployment, check the Pages build, the CDN digest and the revision
that the live Wasm worker reports. Keep the 27 December archive for rollback.
The [previous Pages build](https://github.com/TharkunAB/PLFH/actions/runs/52905301445)
used `https://cdn.tharkun.se/wasm-ghc/rootfs-0827eedaa4d8.tar.gz`.
The historical entries below describe earlier candidates.

## Candidate `e3f6746170` (GHC 10.1.20261227)

Use compiler revision `e3f6746170cca0138a17638c0cdb8090f2616a6b`.
Its interface stamp is `100120261227106`. Use a fresh package store.

The [Linux x86-64 release](https://github.com/TharkunAB/dependent-ghc/releases/tag/snapshot-2026-12-27-e3f6746170)
uses `ghc-10.1.20261227-x86_64-ubuntu24.04-linux-dependent-e3f6746170.tar.xz`.
It has 102,139,876 bytes. Its SHA-256 digest is
`767da1c3432b516130e5e549b130306f0f3254b552bc965ff9b51b26ea221186`.

The Wasm build uses the same compiler revision. Its browser archive has
86,990,354 bytes. Its SHA-256 digest is
`0827eedaa4d85882314e6c736d297d21bfabdd625e1c9d7374b5a390c43cc63a`.
Set `PLFH_WASM_GHC_REV` to the compiler revision above.
Set `PLFH_WASM_ROOTFS_URL` to
`https://cdn.tharkun.se/wasm-ghc/rootfs-0827eedaa4d8.tar.gz`.

All 43 native checks passed, including the audit of 31 interfaces.
The site check found no broken links or links to the unlisted chapter
in 136 HTML files. All six local browser suites passed. Chromium
checked 37 exercises and their solutions across 24 chapters. The focused
tests checked all 28 Ambiguities examples and the System DE diagnostics.

After deployment, check the Pages build, the CDN digest and the revision
that the live Wasm worker reports. Keep the 23 December archive for rollback.
The [previous Pages build](https://github.com/TharkunAB/PLFH/actions/runs/51242972304)
used `https://cdn.tharkun.se/wasm-ghc/rootfs-e51213973216.tar.gz`.
The historical entries below describe earlier candidates.

## Candidate `0efb28a1f5` (GHC 10.1.20261222)

The compiler revision is `0efb28a1f55b493554bc1a4ee9aae34ecdc69487`.
The interface stamp is `100120261222106`.

The native archive was built on 23 December 2026:
`ghc-10.1.20261222-x86_64-ubuntu24.04-linux-dependent-0efb28a1f5.tar.xz`.
It has 102,140,496 bytes. Its SHA-256 digest is
`6ff874c1346c21d7593b61b202afd1ecd52d0e03537f1d34a88c595c38ed51ef`.
Installation checks passed. The archive is published in
[snapshot-2026-12-22-0efb28a1f5](https://github.com/TharkunAB/dependent-ghc/releases/tag/snapshot-2026-12-22-0efb28a1f5).

The Wasm compiler and bundled dependencies passed their build checks.
The validated browser archive has 86,967,613 bytes. Its SHA-256 digest is
`e51213973216456de3ec5abd91eed1327eb03426394590f695e4e4b3bbfdebd3`.
The target value for `PLFH_WASM_ROOTFS_URL` is
`https://cdn.tharkun.se/wasm-ghc/rootfs-e51213973216.tar.gz`.
Set `PLFH_WASM_GHC_REV` to the full compiler revision above.

All 43 native checks passed. The interface audit checked 31 files. The
site audit checked 136 HTML files with no broken links or unlisted links.
All six browser suites passed locally in 1,066 seconds. Chromium checked
37 starter routes and 37 solutions across 24 chapters with no failures.
The focused checks included all 28 Ambiguities widgets, the deliberate
System DE failures, and the retired Liquid diagnostic with Refined/Z3.

Browser publication is pending. Upload the validated archive, set both
repository variables to the target values above, and publish this book
revision. After the Pages build succeeds, verify the CDN digest, the live
pages and the revision reported by the Wasm worker. Keep the previous
published archive, `rootfs-ea0fc0f2ed54.tar.gz`, for rollback.
The entries below retain the results of earlier releases.

## Candidate for 17 December 2026 (`1c05063e19`)

Build the native compiler and browser bundle from GHC 10.1.20261217
at [`1c05063e19c8c226d3cdc0df62a80ebe7e111feb`](https://github.com/TharkunAB/dependent-ghc/commit/1c05063e19c8c226d3cdc0df62a80ebe7e111feb).
The interface stamp is `10012026121798`.
The Linux x86-64 archive has 101,068,404 bytes.
Its SHA-256 digest is `79c1ec7b4e1d4624b291627b71234133c2e0741f3c1c7b5258ec109ac172f579`.
Use a fresh package store.

The nine pure packages come from [dependent-libraries `54b8ca333a`](https://github.com/TharkunAB/dependent-libraries/tree/54b8ca333a22b44e678c85e55bec9c6faf0c2be5).
The browser uses `dependent-array` `0.2.0.1` from this revision.
The native overlay uses `0.2.0.2` at `26c00a0e8b`. Only the version
field differs between these two copies of the package.
Use [dependent-plugins `fb0ea65309`](https://github.com/TharkunAB/dependent-plugins/tree/fb0ea65309c0cfed5660cff4867cd76d8dcb155e)
and `cfta` at `101784172a52c48040fa55645ef9354a6ab5a5c7`.
The browser omits the optional native GPU drivers and the ObsEq batch
backend. The four type proposals listed in [Roadmap](content/Roadmap.md)
remain drafts.

The tested Wasm archive has 85,849,166 bytes.
Its SHA-256 digest is `61797c3cdc45f72f7b99cfdaf9e654545969a89eee8b488a6dab7e1869ccc064`.
The target value for `PLFH_WASM_ROOTFS_URL` is
`https://cdn.tharkun.se/wasm-ghc/rootfs-61797c3cdc45.tar.gz`.
Set `PLFH_WASM_GHC_REV` to the full compiler revision above.

All 43 native checks and all six browser suites passed locally.
The link audit found no broken links in 136 HTML files. Chromium
checked 37 exercises across 24 chapters. The transformer examples
used the CPU fallback for both training seeds. Wasm GHCi verified
the generated certificates.

Keep the 15 December archive for rollback. After publication, check
the Pages build, the CDN digest, and the revision that the live
Wasm worker reports.

## Release of 15 December 2026 (`12b7340f52`)

[The book](https://plfh.tharkun.se/) and [the Linux distribution](https://github.com/TharkunAB/dependent-ghc/releases/tag/snapshot-2026-12-15-12b7340f52) use GHC 10.1.20261213, revision `12b7340f528174f66cf765fd3b338bd536f31418`. The interface stamp is `10012026121398`. Check the full revision with `ghc --print-project-git-commit-id`. Multiple native releases share the version and stamp. Rebuild packages when you change compilers.

The [Pages workflow](.github/workflows/pages.yml) reads these repository variables at build time.

| Variable | Value |
| --- | --- |
| `PLFH_WASM_GHC_REV` | `12b7340f528174f66cf765fd3b338bd536f31418` |
| `PLFH_WASM_ROOTFS_URL` | [rootfs-9bd84f9c40a4.tar.gz](https://cdn.tharkun.se/wasm-ghc/rootfs-9bd84f9c40a4.tar.gz) |

The main archive has 85,285,520 bytes. Its SHA-256 is `9bd84f9c40a4af8a19388c9589576beca816bf23dbbb7cd7717ca8bd98359133`. The archive contains the full revision in `tmp/ghc-rev.txt`.

The Wasm build includes all nine pure packages from [dependent-libraries](https://github.com/TharkunAB/dependent-libraries/tree/ed93c1e8dac470be6425cdecc7c63975ed0f18c3) (including `dependent-math` `0.5.0.0` and `dependent-gpu` `0.2.1.0`), `plfh-book` (including precompiled `Data.Transformer.Number.Dependent`, `Data.Transformer.RASP.Dependent`, `Data.Transformer.RASP.Tracr.Dependent`, `Data.Transformer.RASP.Looped.Dependent`, and `Data.Transformer.RASP.VM.Dependent` built with `-fwrite-totality` from `wasm/rasp/`), and ProofSearch, ObsEq, EqSat, Refined and Productivity from [dependent-plugins](https://github.com/TharkunAB/dependent-plugins/tree/74a4a0c071b53930a30f0d9d1e5a4fe13a03cdfe). The EqSat build uses `cfta` at `101784172a52c48040fa55645ef9354a6ab5a5c7`. Refined uses the bundled `liquid-fixpoint` and Z3 5.3.0. `wasm/dyld.mjs` matches upstream `utils/jsffi/dyld.mjs` (`b6ad684a47`) with the local `./browser_wasi_shim.mjs` import, and `PlfhBrowserHost` in `wasm/plfh-ghci-worker.mjs` preserves non-boot package `.so` entries (`libHSdependent-*`, `libHSplfh-book-*`, `libHSlinear-base-*`) in the WASI VFS so `ghc.installed-proof-units.v1` fingerprint checks hash the real library bytes while still pruning large boot/compiler `.so` files.

**Legacy Liquid overlay retired.** The browser runtime no longer fetches or loads the separate November `liquidhaskell-boot` archive (`PLFH_WASM_LIQUID_ROOTFS_URL` removed from repository variables). Requesting `-fplugin=Dependent.Plugin.Liquid` in the browser returns a clear diagnostic pointing to `-fplugin=Dependent.Plugin.Refined` (which bundles `liquid-fixpoint` and Z3 5.3.0 in the main archive) or local desktop installation via `dependent.head.hackage`.

**Overview and Feature Tour layout split.** `/overview/` now renders through `templates/overview.html` (`body.layout-overview`, `1160px` wide grid) as an editorial front door: a split hero with the 8-tab Domain Showcase live above the fold, a 4-pillar architecture strip (placing `-XGAcoDTs` alongside `-Wnon-total`, `-XSizedTypes`, and `-XLogicalTypes`), one live Agda-mode `ProofSearch` hole showcase (`#card-agda-mode`), design choices, and deduplicated repository/proposal/literature tables. The 15-module deep feature tour (`Quantifiers & Data`, `Types as Code`, `Exists & Libraries`, with `MonadIsMonoid` inside `<details>`) lives at `/tour/` (`content/Tour.md`, `templates/tour.html`, `body.layout-tour`) with a sticky `224px` left outline sidebar and `860px` code column. `FourColor` now lives under `ObsEq` on `/plugins/#four-color`, eliminating verbatim plugin duplication. All 25 PLFA book chapters remain untouched (`860px` column, `templates/page.html`, `.chapter-nav`). The header nav is consolidated to 7 primary items plus a pure-HTML `<details>` `Reference` dropdown, and `wasm/plfh-boot.mjs` redirects legacy `/overview/#card-*` and numeric `#2.1`–`#5.5` hashes to `/tour/` or `/plugins/`.

## Check the book

* In [Sized Types](content/SizedTypes.md#gacodts), evaluate `hd (tl (alternate 'a' 'b'))` and expect `'b'`. The ordinary definition runs without a productivity certificate. The sized definition decreases the size in its delayed tail. Verify that making the recursive call at the original size fails.
* In [Ambiguities](content/Ambiguities.md#local-equations), check `LocalEquations`. It tests two logical captures and an open callback with a free argument. A wrong capture must fail.
* In [System DE](content/SystemDE.md), keep the deliberate negative examples. Check that the selected compiler rejects each example for the intended reason. Keep proof search disabled on these widgets.
* In [the playground](https://plfh.tharkun.se/playground/), choose Native Liquid Types + Z3. Evaluate `demoRefined` and expect `(6,42,18)`.

All 43 native checks passed (`0` broken internal links across 136 HTML files, `0` unlisted links). All 6 Headless Chromium suites passed (`0` failures, `6,535 MiB` peak across 4 concurrent exercise tabs in `1003 s`): the unlisted `/transformers/` demo (both Section 1 trained `PosPrev`/`PosLt`, `9/9` held-out generalization, and Section 2 `DeltaLoopedTP` GoI VM across `netII`, `netBIII`, `netDupEra`, `netCycle`, and `DepLinkTop.twoViaId` Scott `Nat = 2`, with `LearnedWeights.hs`, `LearnedCircuits.hs`, and `DeltaVMCert.hs` verified in Wasm GHCi with `-Wall -Werror -fwrite-totality -Wnon-total -Werror=non-total`), `/overview/` (8 domain tabs, Agda-mode hole, legacy hash redirects), `/tour/` (15 modules, sticky outline, collapsed `MonadIsMonoid`), `/plugins/` (all 6 widgets including Refined + Z3 + Core Horn and `FourColor`), all 9 Sized Types widgets, all 28 Ambiguities widgets, all 3 System DE widgets and demand/mobile checks, retired-Liquid control (`0` overlay fetches), all Playground presets, and all 37 exercises across 24 chapters (`37/37` exercises in `134.7 s`, `5/5` deliberate wrong answers rejected).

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
