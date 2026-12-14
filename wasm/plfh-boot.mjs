// Bootstrap script for PLFH interactive Dependent Haskell pages.
// Reads module and bundle URLs from <body data-plfh-*> (with optional ?rootfs= override)
// and forwards legacy /overview/ hash anchors to /tour/ or /plugins/.

import { enhancePlfhPage } from "./plfh-ghci-client.mjs";

const OVERVIEW_PATH_RE = /\/overview(?:\/index\.html)?\/?$/i;

// Legacy /overview/#... anchors that moved to /tour/ or /plugins/.
const OVERVIEW_EXTERNAL_REDIRECTS = {
  "act-2": "/tour/#act-1",
  "2": "/tour/#act-1",
  "card-nat": "/tour/#card-nat",
  "2.1": "/tour/#card-nat",
  "card-sigma": "/tour/#card-sigma",
  "2.2": "/tour/#card-sigma",
  "card-records": "/tour/#card-records",
  "2.3": "/tour/#card-records",
  "card-typecase": "/tour/#card-typecase",
  "2.4": "/tour/#card-typecase",
  "card-refute": "/tour/#card-refute",
  "2.5": "/tour/#card-refute",
  "act-3": "/tour/#act-2",
  "3": "/tour/#act-2",
  "card-lists": "/tour/#card-lists",
  "3.1": "/tour/#card-lists",
  "card-type-case-let": "/tour/#card-type-case-let",
  "3.2": "/tour/#card-type-case-let",
  "card-type-lambda": "/tour/#card-type-lambda",
  "3.3": "/tour/#card-type-lambda",
  "card-promoted-sugar": "/tour/#card-promoted-sugar",
  "3.4": "/tour/#card-promoted-sugar",
  "card-promoted-classes": "/tour/#card-promoted-classes",
  "3.5": "/tour/#card-promoted-classes",
  "card-unboxed-families": "/tour/#card-unboxed-families",
  "3.6": "/tour/#card-unboxed-families",
  "act-4": "/tour/#act-3",
  "4": "/tour/#act-3",
  "card-exists": "/tour/#card-exists",
  "4.1": "/tour/#card-exists",
  "card-dep-compose": "/tour/#card-dep-compose",
  "4.2": "/tour/#card-dep-compose",
  "card-vec-fin": "/tour/#card-vec-fin",
  "4.3": "/tour/#card-vec-fin",
  "card-monad-endofunctors": "/tour/#card-monad-endofunctors",
  "4.4": "/tour/#card-monad-endofunctors",
  "act-5": "/plugins/",
  "5": "/plugins/",
  "card-obs-eq": "/plugins/#obs-eq",
  "5.2": "/plugins/#obs-eq",
  "card-four-color": "/plugins/#four-color",
  "5.3": "/plugins/#four-color",
  "card-eqsat": "/plugins/#eqsat",
  "5.4": "/plugins/#eqsat",
  "card-refined": "/plugins/#refined",
  "5.5": "/plugins/#refined",
  "card-liquid": "/plugins/#refined",
};

// Legacy numeric/act aliases that stay on /overview/.
const OVERVIEW_LOCAL_ALIASES = {
  "1": "domain-showcase",
  "act-1": "domain-showcase",
  "1.1": "card-servant-stack",
  "1.2": "card-typed-sql",
  "1.3": "card-effects",
  "1.4": "card-linear",
  "1.5": "card-nets",
  "1.6": "card-codecs",
  "1.7": "card-units",
  "1.8": "card-printf",
  "5.1": "card-agda-mode",
};

function decodeHashFragment() {
  const raw = window.location.hash ? window.location.hash.slice(1) : "";
  if (!raw) return "";
  try {
    return decodeURIComponent(raw);
  } catch {
    return raw;
  }
}

function handleLegacyOverviewHash() {
  const pathname = window.location.pathname || "";
  if (!OVERVIEW_PATH_RE.test(pathname)) return false;

  const frag = decodeHashFragment();
  if (!frag) return false;

  const externalTarget = OVERVIEW_EXTERNAL_REDIRECTS[frag];
  if (externalTarget) {
    const basePrefix = pathname.replace(OVERVIEW_PATH_RE, "");
    const hashIdx = externalTarget.indexOf("#");
    const targetPath = hashIdx >= 0 ? externalTarget.slice(0, hashIdx) : externalTarget;
    const targetHash = hashIdx >= 0 ? externalTarget.slice(hashIdx) : "";
    const dest = `${basePrefix}${targetPath}${window.location.search}${targetHash}`;
    window.location.replace(dest);
    return true;
  }

  const localTarget = OVERVIEW_LOCAL_ALIASES[frag];
  if (localTarget) {
    try {
      history.replaceState(null, "", `#${localTarget}`);
    } catch {}
    const el = document.getElementById(localTarget);
    if (el && !el.closest(".plfh-domain-tab")) {
      requestAnimationFrame(() => {
        el.scrollIntoView({ behavior: "auto", block: "start" });
      });
    }
  }
  return false;
}

const redirected = handleLegacyOverviewHash();

if (!redirected) {
  window.addEventListener("hashchange", handleLegacyOverviewHash);

  const ds = document.body?.dataset || {};
  const params = new URLSearchParams(window.location.search);
  const rootfsOverride = params.get("rootfs");

  const workerUrl = new URL("./plfh-ghci-worker.mjs", import.meta.url).href;
  const rootfsUrl =
    rootfsOverride ||
    ds.plfhRootfs ||
    new URL("./rootfs.tar.gz", import.meta.url).href;

  window.plfhClient = enhancePlfhPage({
    workerUrl,
    rootfsUrl,
    ghcRev: ds.plfhGhcRev || null,
    chapterModule: ds.plfhModule || null,
  });
}
