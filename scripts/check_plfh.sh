#!/usr/bin/env bash
# Verify extracted PLFH chapters, interface soundness, negative controls,
# and runtime smoke tests using the Dependent Haskell GHC fork.
#
# On this host (when ghc-build-job is present and PLFH_NO_PUEUE != 1), submits the entire
# verification suite as ONE job to the shared pueue queue so it completes in a single slot.
#
# Environment variables:
#   PLFH_GHC            Path to stage1/bin/ghc or worker/ghc from TharkunAB/dependent-ghc
#   PLFH_GHC_LIBDIR     Optional -B<libdir>
#   PLFH_GHC_REPO       Path to TharkunAB/dependent-ghc checkout (for _build/current & ghc-build-job)
#   PLFH_DEPENDENT_BASE Path to TharkunAB/dependent-libraries src/ (defaults to sibling checkout or reference/dependent-base)
#   PLFH_NO_PUEUE       Set to 1 to run ghc directly instead of via ghc-build-job / pueue
#   PLFH_NO_WORKER      Set to 1 to bypass _build/current/worker/ghc and use stage1/bin/ghc directly
set -euo pipefail
export LC_ALL=C

SCRIPT_DIR=$(cd -- "$(dirname -- "${BASH_SOURCE[0]}")" && pwd)
PLFH_ROOT=$(cd -- "$SCRIPT_DIR/.." && pwd)
GHC_REPO=${PLFH_GHC_REPO:-/home/tritlo/Code/ghc}

# Prefer the consolidated verified Stage 1 build under _build/current/
# requiring at least the promoted compiler revision (`0f45ea860f`).
CURRENT_PASS="$GHC_REPO/_build/current/verified.pass"
CURRENT_GHC="$GHC_REPO/_build/current/source/_build/stage1/bin/ghc"
CURRENT_WORKER="$GHC_REPO/_build/current/worker/ghc"
CURRENT_LIB="$GHC_REPO/_build/current/source/_build/stage1/lib"
CURRENT_SRC="$GHC_REPO/_build/current/compiler.source"
WAVE18_REV="0f45ea860f312591f7c4ec25d5d0c91e007ccc84"

DEFAULT_COMPILER=""
DEFAULT_LIBDIR=""
if [[ -f "$CURRENT_PASS" && -x "$CURRENT_GHC" && -f "$CURRENT_SRC" ]] \
   && git -C "$GHC_REPO" merge-base --is-ancestor "$WAVE18_REV" "$(cat "$CURRENT_SRC" 2>/dev/null)" 2>/dev/null; then
  if [[ "${PLFH_NO_WORKER:-0}" != "1" && -x "$CURRENT_WORKER" ]]; then
    DEFAULT_COMPILER="$CURRENT_WORKER"
    DEFAULT_LIBDIR=""
  else
    DEFAULT_COMPILER="$CURRENT_GHC"
    DEFAULT_LIBDIR="$CURRENT_LIB"
  fi
elif [[ -x "$CURRENT_GHC" ]]; then
  if [[ "${PLFH_NO_WORKER:-0}" != "1" && -x "$CURRENT_WORKER" ]]; then
    DEFAULT_COMPILER="$CURRENT_WORKER"
    DEFAULT_LIBDIR=""
  else
    DEFAULT_COMPILER="$CURRENT_GHC"
    DEFAULT_LIBDIR="$CURRENT_LIB"
  fi
else
  DEFAULT_COMPILER="$GHC_REPO/_build/stage1/bin/ghc"
fi

COMPILER=${PLFH_GHC:-$DEFAULT_COMPILER}
GHC_LIBDIR=${PLFH_GHC_LIBDIR:-}
if [[ -z "$GHC_LIBDIR" ]] && [[ "$COMPILER" == "$DEFAULT_COMPILER" ]]; then
  GHC_LIBDIR="$DEFAULT_LIBDIR"
fi
if [[ "$COMPILER" == "$CURRENT_WORKER" || -f "${COMPILER}.daemon" ]]; then
  export GHC_WORKER_MAKE="${GHC_WORKER_MAKE:-${PLFH_JOBS:-8}}"
fi

GHC_BUILD_JOB=""
if [[ -x "/home/tritlo/Code/heavy-management/bin/ghc-build-job" ]]; then
  GHC_BUILD_JOB="/home/tritlo/Code/heavy-management/bin/ghc-build-job"
elif [[ -x "$GHC_REPO/docs/dependent-haskell/tools/ghc-build-job" ]]; then
  GHC_BUILD_JOB="$GHC_REPO/docs/dependent-haskell/tools/ghc-build-job"
fi

if [[ "${PLFH_NO_PUEUE:-0}" != "1" ]] && [[ -n "$GHC_BUILD_JOB" ]]; then
  jid=$(cd "$GHC_REPO" && CAPPED_MEM=8G "$GHC_BUILD_JOB" plfh-suite \
    /usr/bin/env "PLFH_NO_PUEUE=1" "PLFH_NO_WORKER=${PLFH_NO_WORKER:-0}" "GHC_WORKER_MAKE=${GHC_WORKER_MAKE:-}" "PLFH_JOBS=${PLFH_JOBS:-8}" "PLFH_GHC=$COMPILER" "PLFH_GHC_LIBDIR=$GHC_LIBDIR" "PLFH_GHC_REPO=$GHC_REPO" "PLFH_DEPENDENT_BASE=${PLFH_DEPENDENT_BASE:-}" \
    bash "$SCRIPT_DIR/check_plfh.sh" "$@")
  echo "Submitted PLFH verification suite as pueue job $jid"
  env -u XDG_RUNTIME_DIR pueue wait -q "$jid"
  env -u XDG_RUNTIME_DIR pueue log --full --json "$jid" | jq -r --arg id "$jid" '.[$id].output'
  status=$(env -u XDG_RUNTIME_DIR pueue log --json "$jid" | jq -r --arg id "$jid" '.[$id].task.status.Done.result')
  [[ "$status" == "Success" ]]
  exit $?
fi

if ! [[ -x "$COMPILER" ]]; then
  echo "ERROR: Dependent Haskell GHC binary not found at: $COMPILER" >&2
  echo "Set PLFH_GHC=/path/to/ghc/_build/stage1/bin/ghc" >&2
  exit 2
fi

GHC_CMD=("$COMPILER")
if [[ -n "$GHC_LIBDIR" ]]; then
  GHC_CMD+=("-B$GHC_LIBDIR")
fi

COMMIT=$("${GHC_CMD[@]}" --info | awk -F'"' '/Project Git commit id/{print $4}')
VERSION=$("${GHC_CMD[@]}" --info | awk -F'"' '/Project version/{print $4}')
echo "=== PLFH Verification ==="
echo "Compiler: $COMPILER"
if [[ -n "$GHC_LIBDIR" ]]; then
  echo "Libdir:   $GHC_LIBDIR"
fi
echo "Version:  $VERSION"
if [[ "$COMPILER" == "$CURRENT_GHC" || "$COMPILER" == "$CURRENT_WORKER" ]]; then
  CURRENT_REV=$(cat "$GHC_REPO/_build/current/compiler.source" 2>/dev/null || echo "$COMMIT")
  echo "Commit:   $CURRENT_REV (consolidated _build/current stage1; ghc --info: $COMMIT)"
else
  echo "Commit:   $COMMIT"
fi
echo ""

# Audit: reject forbidden proof shortcuts in checked modules under hs/PLFH/
if [[ -d "$PLFH_ROOT/hs/PLFH" ]]; then
  if rg -n '\b(undefined|unsafeCoerce)\b|-fdefer-type-errors' "$PLFH_ROOT/hs/PLFH" >/dev/null 2>&1; then
    echo "ERROR: Forbidden proof shortcut found in hs/PLFH:" >&2
    rg -n '\b(undefined|unsafeCoerce)\b|-fdefer-type-errors' "$PLFH_ROOT/hs/PLFH" >&2
    exit 1
  fi
fi

WORK=$(mktemp -d)
trap 'rm -rf -- "$WORK"' EXIT

DEPENDENT_BASE_SRC=${PLFH_DEPENDENT_BASE:-}
if [[ -z "$DEPENDENT_BASE_SRC" ]]; then
  for cand in \
    "/home/tritlo/Code/dependent-libraries/dependent-base/src" \
    "/home/tritlo/Code/dependent-base/dependent-base/src" \
    "/home/tritlo/Code/dependent-base/src" \
    "$PLFH_ROOT/reference/dependent-base"; do
    if [[ -d "$cand" ]]; then
      DEPENDENT_BASE_SRC="$cand"
      break
    fi
  done
fi

if [[ ! -d "$DEPENDENT_BASE_SRC" ]]; then
  echo "ERROR: dependent-base source directory not found at: $DEPENDENT_BASE_SRC" >&2
  exit 2
fi

INCLUDES=(
  "-package" "base"
  "-package" "ghc-experimental"
  "-package" "ghc-internal"
  "-i"
  "-i$DEPENDENT_BASE_SRC"
  "-i$PLFH_ROOT/hs"
)

BUILD_DIR="$WORK/build"
mkdir -p "$BUILD_DIR"

JOBS=${PLFH_JOBS:-8}
PASS=0
FAIL=0

echo "--- Checked Modules (native + Core/STG Lint, -j${JOBS}) ---"
mapfile -t MODULES < <(find "$PLFH_ROOT/hs/PLFH" -name '*.hs' 2>/dev/null | sort)
if [[ ${#MODULES[@]} -gt 0 ]]; then
  if "${GHC_CMD[@]}" --make -j"$JOBS" -v0 \
    -dcore-lint -dstg-lint -package-env - "${INCLUDES[@]}" \
    -outputdir "$BUILD_DIR" "${MODULES[@]}" >"$WORK/modules.log" 2>&1; then
    for mod in "${MODULES[@]}"; do
      rel=${mod#"$PLFH_ROOT/"}
      echo "  [PASS] $rel"
      PASS=$((PASS + 1))
    done
  else
    echo "  [FAIL] Parallel --make -j${JOBS} failed:"
    cat "$WORK/modules.log"
    FAIL=$((FAIL + 1))
  fi
fi

# Run interface audit, negative controls, and runtime smoke test in parallel.
PLFH_JOBS="$JOBS" runhaskell --ghc-arg=-package-env=- "$SCRIPT_DIR/audit_ifaces.hs" "$COMPILER" "$BUILD_DIR" >"$WORK/audit.log" 2>&1 &
AUDIT_PID=$!

mapfile -t NEGS < <(find "$PLFH_ROOT/hs/negative" -name '*.hs' 2>/dev/null | sort)
neg_pids=()
neg_slugs=()
neg_rels=()
neg_expects=()
active_negs=0
for neg in "${NEGS[@]}"; do
  rel=${neg#"$PLFH_ROOT/"}
  slug=$(echo "$rel" | tr '/.' '__')
  expect=$(awk '/^-- EXPECT-ERROR:/{print $3; exit}' "$neg")
  neg_rels+=("$rel")
  neg_slugs+=("$slug")
  neg_expects+=("$expect")
  (
    mkdir -p "$WORK/neg-$slug"
    if "${GHC_CMD[@]}" --make -v0 -fno-code \
      -package-env - "${INCLUDES[@]}" \
      -hidir "$BUILD_DIR" -odir "$WORK/neg-$slug" \
      "$neg" >"$WORK/$slug.log" 2>&1; then
      echo "UNEXPECTED_PASS" >"$WORK/$slug.res"
    elif [[ -n "$expect" ]] && ! grep -q "$expect" "$WORK/$slug.log"; then
      echo "WRONG_DIAG" >"$WORK/$slug.res"
    else
      echo "PASS_NEG" >"$WORK/$slug.res"
    fi
  ) &
  neg_pids+=($!)
  active_negs=$((active_negs + 1))
  if [[ "$active_negs" -ge "$JOBS" ]]; then
    wait "${neg_pids[$((${#neg_pids[@]} - active_negs))]}" || true
    active_negs=$((active_negs - 1))
  fi
done

SMOKE_PID=""
if [[ -f "$PLFH_ROOT/hs/PLFH/RuntimeSmokeTest.hs" ]]; then
  SMOKE_BIN="$WORK/plfh-smoke"
  (
    "${GHC_CMD[@]}" --make -v0 \
      -dcore-lint -dstg-lint -package-env - "${INCLUDES[@]}" \
      -outputdir "$BUILD_DIR" -main-is PLFH.RuntimeSmokeTest.main \
      -o "$SMOKE_BIN" "$PLFH_ROOT/hs/PLFH/RuntimeSmokeTest.hs" >"$WORK/smoke_build.log" 2>&1 \
      && "$SMOKE_BIN" >"$WORK/smoke_run.log" 2>&1
  ) &
  SMOKE_PID=$!
fi

echo ""
echo "--- Interface Soundness Audit (.hi files: no silent function tyvars) ---"
if wait "$AUDIT_PID"; then
  cat "$WORK/audit.log"
  PASS=$((PASS + 1))
else
  cat "$WORK/audit.log"
  FAIL=$((FAIL + 1))
fi

echo ""
echo "--- Negative Controls (must fail with expected diagnostic, -j${JOBS}) ---"
for i in "${!neg_pids[@]}"; do
  wait "${neg_pids[$i]}" || true
  rel="${neg_rels[$i]}"
  slug="${neg_slugs[$i]}"
  expect="${neg_expects[$i]}"
  res=$(cat "$WORK/$slug.res" 2>/dev/null || echo "ERROR")
  case "$res" in
    PASS_NEG)
      echo "  [PASS-NEG] $rel rejected with ${expect:-error}"
      PASS=$((PASS + 1))
      ;;
    UNEXPECTED_PASS)
      echo "  [UNEXPECTED PASS] $rel -- expected $expect"
      FAIL=$((FAIL + 1))
      ;;
    *)
      echo "  [WRONG DIAGNOSTIC] $rel -- expected $expect, got:"
      cat "$WORK/$slug.log"
      FAIL=$((FAIL + 1))
      ;;
  esac
done

if [[ -n "$SMOKE_PID" ]]; then
  echo ""
  echo "--- Runtime Smoke Test Execution ---"
  if wait "$SMOKE_PID"; then
    cat "$WORK/smoke_run.log"
    PASS=$((PASS + 1))
  else
    echo "  [FAIL] RuntimeSmokeTest build or execution failed"
    cat "$WORK/smoke_build.log" "$WORK/smoke_run.log" 2>/dev/null || true
    FAIL=$((FAIL + 1))
  fi
fi

echo ""
echo "Summary: $PASS passed, $FAIL failed."
exit $FAIL
