#!/bin/bash
# CRust frozen release qualification (macOS), reading every external production source from a fresh
# clone at its declared pin. Nothing is taken from scratch state:
#   * the pins (repository and revision) are read from the snapshot's ci/qualification.py PINS;
#   * each source is cloned afresh into $ROOT/pins; the local checkout named in MIRRORS is used only
#     as an object store when it already contains the pinned commit (no working tree is read), else
#     the declared repository URL is cloned;
#   * revision identity, a clean tracked tree, and the tree hash of the pinned commit are checked
#     before and after the run;
#   * the CRust snapshot is the working tree's tracked and untracked-not-ignored files, with a
#     SHA-256 manifest checked again at the end; this script is copied into the results.
# No location is fixed. The historical (version 1) Keel alignment receipts, bound to
# /private/tmp/crust-keel-alignment, are reported as location-bound elsewhere; their version-2
# successors (location-independent) are compared wherever the clone is (docs/receipt-reproducibility.md).
# Immutability: the executables and libraries qualification runs, and the source working tree, are
# fingerprinted after the build and again after qualification (artifacts-final, source-final); a run whose
# fingerprints change is invalid. The tracked source of this script is ci/release-pinned.sh.
# Inputs (environment, with these defaults): CRUST_SRC (this repository), LEAN (4.19.0), LLVM (22.1.8), ROOT,
# MIRRORS (local object stores for the pinned clones).
set -u
SRC=${CRUST_SRC:-$(cd "$(dirname "$0")/.." && pwd)}
ROOT=${ROOT:-/private/tmp/crust-release-pinned}
LEAN=${LEAN:-/private/tmp/crust-lean-419/bin/lean}
LLVM=${LLVM:-/opt/homebrew/Cellar/llvm/22.1.8}
MIRRORS=${MIRRORS:-"keel=/Users/mark/artalis.io/src/keel keel-alignment=/Users/mark/artalis.io/src/keel bitnet=/Users/mark/artalis.io/src/bitnet.c otto=/Users/mark/artalis.io/src/otto"}
SNAP=$ROOT/snapshot; BUILD=$ROOT/build; OUT=$ROOT/results; PINS=$ROOT/pins
pindir() { echo "$PINS/$1"; }
export PYTHONDONTWRITEBYTECODE=1 SDKROOT=$(xcrun --show-sdk-path)
unset CRUST_LEAN_MODEL_MODE CRUST_LEAN_MODEL_PIN CRUST_LEAN_MODEL_CACHE
rm -rf "$ROOT"; mkdir -p "$SNAP" "$OUT" "$PINS" "$ROOT/release"; chmod 700 "$ROOT/release"
cp "$0" "$OUT/release-pinned.sh"; shasum -a 256 "$0" > "$OUT/release-pinned.sha256"
"$LEAN" --version > "$OUT/toolchain.txt" 2>&1; "$LLVM/bin/clang" --version | head -1 >> "$OUT/toolchain.txt"

cd "$SRC" && git ls-files -co --exclude-standard -z | grep -zv '^build' | xargs -0 -I{} rsync -R "{}" "$SNAP/" 2>/dev/null
manifest() { (cd "$SNAP" && find . -type f ! -name '*.pyc' | LC_ALL=C sort | xargs shasum -a 256); }
manifest > "$OUT/manifest.sha256"
(cd "$SRC" && git rev-parse HEAD; git status --porcelain) > "$OUT/source-state.txt"

# name repository revision, from the snapshot's declared pins.
python3 - "$SNAP/ci/qualification.py" > "$OUT/pins.txt" <<'EOF'
import ast, sys
tree = ast.parse(open(sys.argv[1]).read())
pins = next(ast.literal_eval(n.value) for n in tree.body
            if isinstance(n, ast.Assign) and getattr(n.targets[0], "id", None) == "PINS")
for name in ("keel", "keel-alignment", "bitnet", "otto"):
    print(name, pins[name]["repository"], pins[name]["revision"])
EOF
while read -r name repository revision; do
  mirror=$(for m in $MIRRORS; do [ "${m%%=*}" = "$name" ] && echo "${m#*=}"; done)
  dest=$(pindir "$name"); rm -rf "$dest"
  if [ -n "$mirror" ] && git -C "$mirror" cat-file -e "$revision^{commit}" 2>/dev/null; then
    origin=$mirror; git clone -q --no-checkout "$mirror" "$dest"
  else
    origin=$repository; git clone -q --no-checkout "$repository" "$dest"
  fi
  git -C "$dest" checkout -q --detach "$revision"
  echo "$name cloned from $origin" >> "$OUT/pins.txt"
done < <(head -4 "$OUT/pins.txt")

integrity() {  # $1: before|after
  while read -r name repository revision; do
    dest=$(pindir "$name")
    head=$(git -C "$dest" rev-parse HEAD)
    dirty=$(git -C "$dest" status --porcelain --untracked-files=no | wc -l | tr -d ' ')
    tree=$(git -C "$dest" rev-parse HEAD^{tree}); want=$(git -C "$dest" rev-parse "$revision^{tree}")
    ok=$([ "$head" = "$revision" ] && [ "$dirty" = 0 ] && [ "$tree" = "$want" ] && echo yes || echo NO)
    echo "$1 $name head=$head pin_ok=$ok dirty=$dirty tree=$tree" | tee -a "$OUT/external-integrity.txt"
    [ "$ok" = yes ] || echo "integrity-$1 FAILED $name" | tee -a "$OUT/steps.txt"
  done < <(head -4 "$OUT/pins.txt")
}
integrity before

T0=$(date +%s)
cmake -S "$SNAP" -B "$BUILD" -DCMAKE_C_COMPILER="$LLVM/bin/clang" -DCMAKE_CXX_COMPILER="$LLVM/bin/clang++" \
  -DLLVM_DIR="$LLVM/lib/cmake/llvm" -DCRUST_SANITIZE=ON -DCRUST_PRODUCTION_QUALIFICATION=ON \
  -DCRUST_EXTERNAL_CONTRACT_TESTS=ON -DCRUST_KEEL_SOURCE="$PINS/keel" > "$OUT/configure.log" 2>&1 &&
  cmake --build "$BUILD" --parallel 8 > "$OUT/build.log" 2>&1
echo "build rc=$?" | tee -a "$OUT/steps.txt"
# Immutability (L3 final soundness closure): the executables and libraries qualification runs, and the source
# working tree, fingerprinted after the build and again after qualification; any change invalidates the run.
artifacts() { (cd "$BUILD" && find src -maxdepth 2 -type f \( -perm -u+x -o -name '*.a' -o -name '*.so' -o -name '*.dylib' \) \
  ! -path '*/CMakeFiles/*' | LC_ALL=C sort | xargs shasum -a 256); }
srcfp() { (cd "$SRC" && { git diff; git ls-files -o --exclude-standard -z | xargs -0 shasum -a 256; } | shasum -a 256); }
artifacts > "$OUT/artifacts.before.sha256"; srcfp > "$OUT/source-fingerprint.before"
export CRUST_LEAN_RELEASE_PARENT=$ROOT/release
cd "$SNAP" && python3 src/contracts/lean_model.py --lean "$LEAN" --module ResourceCFG --module Temporal --module L0Accept release \
  --record "$OUT/release.json" -- \
  python3 ci/qualification.py --tier release --lean "$LEAN" --llvm "$LLVM" --build "$BUILD" --cc "$LLVM/bin/clang" \
  --cxx "$LLVM/bin/clang++" --keel "$PINS/keel" --bitnet "$PINS/bitnet" --otto "$PINS/otto" \
  --keel-alignment "$PINS/keel-alignment" --work "$ROOT/work" --results "$OUT/results" --report "$OUT/report.json" \
  > "$OUT/qualification.log" 2>&1
echo "release rc=$?" | tee -a "$OUT/steps.txt"
artifacts | cmp -s - "$OUT/artifacts.before.sha256" && echo "artifacts-final rc=0" | tee -a "$OUT/steps.txt" ||
  echo "artifacts-final rc=1 (INVALID)" | tee -a "$OUT/steps.txt"
srcfp | cmp -s - "$OUT/source-fingerprint.before" && echo "source-final rc=0" | tee -a "$OUT/steps.txt" ||
  echo "source-final rc=1 (INVALID)" | tee -a "$OUT/steps.txt"
echo "total $(( $(date +%s)-T0 ))s" | tee -a "$OUT/steps.txt"
integrity after
manifest | cmp -s - "$OUT/manifest.sha256" && echo "manifest-final rc=0" | tee -a "$OUT/steps.txt" ||
  echo "manifest-final rc=1" | tee -a "$OUT/steps.txt"
echo DONE | tee -a "$OUT/steps.txt"
