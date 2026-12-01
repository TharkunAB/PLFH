#!/usr/bin/env bash
# Upload the wasm32-wasi Dependent GHCi rootfs to Cloudflare R2 and update
# the GitHub Pages PLFH_WASM_ROOTFS_URL repository variable.
#
# Each upload uses a content-addressed key (wasm-ghc/rootfs-<sha256-12>.tar.gz)
# so Cloudflare edge caching and the browser Cache API stay immutable and
# automatically refresh whenever a new compiler bundle ships.
#
# Usage:
#   ./release.sh [BUNDLE_DIR_OR_TARBALL] [--liquid] [--force] [--deploy]
#                [--dry-run] [--no-sync-shims] [--no-gh-var] [--no-prune]
set -euo pipefail

SCRIPT_DIR=$(cd -- "$(dirname -- "${BASH_SOURCE[0]}")" && pwd)

DEFAULT_SOURCE="${PLFH_WASM_BUNDLE:-/home/tritlo/Code/ghc/_build/on-demand/wasm-spike-20261124/plfh-browser-bundle}"
BUCKET="${PLFH_R2_BUCKET:-tharkun-cdn}"
CDN_BASE="${PLFH_CDN_BASE:-https://cdn.tharkun.se}"
KEY_PREFIX="${PLFH_R2_PREFIX:-wasm-ghc}"
KEEP_VERSIONS="${PLFH_R2_KEEP:-2}"
GH_REPO="${PLFH_GH_REPO:-TharkunAB/PLFH}"
SITE_ORIGIN="${PLFH_SITE_ORIGIN:-https://plfh.tharkun.se}"

SOURCE="$DEFAULT_SOURCE"
LIQUID=0
FORCE=0
DEPLOY=0
DRY_RUN=0
SYNC_SHIMS=1
SET_GH_VAR=1
PRUNE_OLD=1

for arg in "$@"; do
  case "$arg" in
    --liquid)         LIQUID=1; SYNC_SHIMS=0 ;;
    --force)          FORCE=1 ;;
    --deploy)         DEPLOY=1 ;;
    --dry-run)        DRY_RUN=1 ;;
    --no-sync-shims)  SYNC_SHIMS=0 ;;
    --no-gh-var)      SET_GH_VAR=0 ;;
    --no-prune)       PRUNE_OLD=0 ;;
    -h|--help)
      sed -n '2,12p' "$0" | sed 's/^# \{0,1\}//'
      exit 0
      ;;
    -*)
      echo "ERROR: unknown option: $arg" >&2
      exit 2
      ;;
    *)
      SOURCE="$arg"
      ;;
  esac
done

TAR_BASENAME="rootfs.tar.gz"
KEY_STEM="rootfs"
GH_VAR_NAME="PLFH_WASM_ROOTFS_URL"
if [[ "$LIQUID" -eq 1 ]]; then
  TAR_BASENAME="liquid-rootfs.tar.gz"
  KEY_STEM="liquid-rootfs"
  GH_VAR_NAME="PLFH_WASM_LIQUID_ROOTFS_URL"
fi

BUNDLE_DIR=""
if [[ -d "$SOURCE" ]]; then
  BUNDLE_DIR="$SOURCE"
  ROOTFS="$SOURCE/$TAR_BASENAME"
elif [[ -f "$SOURCE" ]]; then
  ROOTFS="$SOURCE"
else
  echo "ERROR: source not found: $SOURCE" >&2
  exit 1
fi

if [[ ! -f "$ROOTFS" ]]; then
  echo "ERROR: tarball not found: $ROOTFS" >&2
  exit 1
fi

HASH=$(sha256sum "$ROOTFS" | cut -c1-12)
SIZE_HUMAN=$(du -h "$ROOTFS" | cut -f1)
OBJECT_KEY="${KEY_PREFIX}/${KEY_STEM}-${HASH}.tar.gz"
PUBLIC_URL="${CDN_BASE%/}/${OBJECT_KEY}"

echo "Bundle:  $ROOTFS ($SIZE_HUMAN, sha256=${HASH})"
echo "Target:  r2://${BUCKET}/${OBJECT_KEY}"
echo "CDN URL: $PUBLIC_URL"

# 1. Refresh vendored GHC Wasm runtime shims when releasing from a bundle directory.
if [[ -n "$BUNDLE_DIR" && "$SYNC_SHIMS" -eq 1 ]]; then
  updated_shims=()
  tmp_shim=$(mktemp)
  trap 'rm -f "$tmp_shim"' EXIT
  for shim in browser_wasi_shim.mjs dyld.mjs post-link.mjs prelude.mjs; do
    src="$BUNDLE_DIR/$shim"
    dst="$SCRIPT_DIR/wasm/$shim"
    if [[ -f "$src" ]]; then
      cmp_src="$src"
      # Keep browser_wasi_shim vendored locally rather than fetching from esm.sh.
      if [[ "$shim" == "dyld.mjs" ]]; then
        sed 's|https://esm\.sh/gh/haskell-wasm/browser_wasi_shim|./browser_wasi_shim.mjs|g' "$src" > "$tmp_shim"
        cmp_src="$tmp_shim"
      fi
      if ! cmp -s "$cmp_src" "$dst" 2>/dev/null; then
        if [[ "$DRY_RUN" -eq 1 ]]; then
          echo "[dry-run] install patched $src -> $dst"
        else
          cp -f "$cmp_src" "$dst"
        fi
        updated_shims+=("$shim")
      fi
    fi
  done
  rm -f "$tmp_shim"
  trap - EXIT
  if [[ ${#updated_shims[@]} -gt 0 ]]; then
    echo "Updated shims in wasm/: ${updated_shims[*]} (remember to commit them)."
  fi
fi

# 2. Upload to Cloudflare R2 (skip if identical content-hashed object already exists).
already_live=0
if [[ "$FORCE" -eq 0 ]] && curl -fsSI "$PUBLIC_URL" >/dev/null 2>&1; then
  already_live=1
  echo "CDN already serves $PUBLIC_URL (pass --force to overwrite)."
fi

if [[ "$already_live" -eq 0 ]]; then
  if [[ "$DRY_RUN" -eq 1 ]]; then
    echo "[dry-run] cf r2 objects put \"$OBJECT_KEY\" --bucket-name \"$BUCKET\" --file \"$ROOTFS\" --content-type application/gzip"
  else
    echo "Uploading to R2..."
    cf r2 objects put "$OBJECT_KEY" \
      --bucket-name "$BUCKET" \
      --file "$ROOTFS" \
      --content-type application/gzip
  fi
fi

# 3. Verify public HTTPS reachability and CORS header for the book origin.
if [[ "$DRY_RUN" -eq 0 ]]; then
  echo "Verifying CDN reachability and CORS for $SITE_ORIGIN..."
  headers=$(curl -fsSI -H "Origin: $SITE_ORIGIN" "$PUBLIC_URL")
  if ! grep -qi "^access-control-allow-origin:" <<<"$headers"; then
    echo "ERROR: $PUBLIC_URL did not return an Access-Control-Allow-Origin header for $SITE_ORIGIN." >&2
    printf '%s\n' "$headers" >&2
    exit 1
  fi
  echo "CDN check passed:"
  grep -iE '^(HTTP/|content-type:|content-length:|access-control-allow-origin:|etag:)' <<<"$headers" | sed 's/^/  /'
fi

# 4. Update GitHub Actions repository variable(s).
if [[ "$SET_GH_VAR" -eq 1 ]]; then
  if [[ "$DRY_RUN" -eq 1 ]]; then
    echo "[dry-run] gh variable set \"$GH_VAR_NAME\" --body \"$PUBLIC_URL\" -R \"$GH_REPO\""
  else
    gh variable set "$GH_VAR_NAME" --body "$PUBLIC_URL" -R "$GH_REPO"
    echo "Updated $GH_REPO variable ${GH_VAR_NAME}=$PUBLIC_URL"
  fi
  if [[ "$LIQUID" -eq 0 && -n "$BUNDLE_DIR" ]]; then
    GHC_REV=""
    if [[ -f "$BUNDLE_DIR/ghc-rev.txt" ]]; then
      GHC_REV=$(tr -d '[:space:]' < "$BUNDLE_DIR/ghc-rev.txt")
    else
      bundle_base=$(basename "$BUNDLE_DIR")
      if [[ "$bundle_base" =~ ^plfh-browser-bundle-([0-9a-f]{7,40})$ ]]; then
        rev_cand="${BASH_REMATCH[1]}"
        GHC_REV=$(git -C /home/tritlo/Code/ghc rev-parse "$rev_cand" 2>/dev/null || printf '%s' "$rev_cand")
      fi
    fi
    if [[ -n "$GHC_REV" ]]; then
      if [[ "$DRY_RUN" -eq 1 ]]; then
        echo "[dry-run] gh variable set \"PLFH_WASM_GHC_REV\" --body \"$GHC_REV\" -R \"$GH_REPO\""
      else
        gh variable set "PLFH_WASM_GHC_REV" --body "$GHC_REV" -R "$GH_REPO"
        echo "Updated $GH_REPO variable PLFH_WASM_GHC_REV=$GHC_REV"
      fi
    fi
  fi
fi

# 5. Prune older archives under ${KEY_PREFIX}/${KEY_STEM}-*, keeping newest KEEP_VERSIONS.
if [[ "$PRUNE_OLD" -eq 1 && "$KEEP_VERSIONS" -gt 0 ]]; then
  prune_prefix="${KEY_PREFIX}/${KEY_STEM}-"
  tmp_list=$(mktemp)
  if cf r2 objects list --bucket-name "$BUCKET" --prefix "$prune_prefix" --per-page 100 -q > "$tmp_list" 2>/dev/null; then
    mapfile -t stale_keys < <(python3 - "$tmp_list" "$OBJECT_KEY" "$KEEP_VERSIONS" <<'PY'
import json, sys
path, keep_current, keep_n = sys.argv[1], sys.argv[2], int(sys.argv[3])
raw = open(path).read().strip()
if not raw.startswith("["):
    raise SystemExit(0)
objs = sorted(json.loads(raw), key=lambda o: o.get("last_modified", ""), reverse=True)
kept = set()
if keep_current:
    kept.add(keep_current)
for o in objs:
    if len(kept) >= keep_n:
        break
    kept.add(o["key"])
for o in objs:
    if o["key"] not in kept:
        print(o["key"])
PY
)
    for old_key in "${stale_keys[@]}"; do
      if [[ "$DRY_RUN" -eq 1 ]]; then
        echo "[dry-run] cf r2 objects delete \"$old_key\" --bucket-name \"$BUCKET\" -f"
      else
        echo "Pruning old archive r2://${BUCKET}/${old_key}..."
        cf r2 objects delete "$old_key" --bucket-name "$BUCKET" -f >/dev/null
      fi
    done
  fi
  rm -f "$tmp_list"
fi

# 6. Optionally trigger a GitHub Pages rebuild immediately.
if [[ "$DEPLOY" -eq 1 ]]; then
  if [[ "$DRY_RUN" -eq 1 ]]; then
    echo "[dry-run] gh workflow run pages.yml -R \"$GH_REPO\""
  else
    gh workflow run pages.yml -R "$GH_REPO"
    echo "Triggered pages.yml workflow on $GH_REPO."
  fi
fi
