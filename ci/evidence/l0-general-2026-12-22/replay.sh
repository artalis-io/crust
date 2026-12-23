#!/bin/bash
set -eu
cd "$(dirname "$0")/../../.."
audit=$(dirname "$0")
audit=ci/evidence/$(basename "$audit")
old=ci/evidence/l0-link-2026-12-22
first=ci/evidence/l0-review-2026-12-21
lean=${LEAN:-lean}
"$lean" --version | cmp - "$old/toolchain.txt"
shasum -c "$audit/manifest.sha256"
scratch=$(mktemp -d "${TMPDIR:-/tmp}/crust-review.XXXXXXXX")
echo "$scratch"
cp formal/lean/{Ownership,ResourceCFG}.lean "$audit"/*.lean "$audit/statements.txt" "$scratch/"
mods="Ownership ResourceCFG"
if test -f "$scratch/Cut.lean"; then
  shasum -c "$old/manifest.sha256"
  shasum -c "$first/manifest.sha256"
  cp formal/lean/L0Loop.lean "$old"/*.lean "$first/Audit.lean" "$scratch/"
  cp "$first/statements.txt" "$scratch/first.txt"
  cp "$old/statements.txt" "$scratch/old.txt"
  mods="$mods L0Loop RangeProof L0Link Production LinkProof Simulation Generic Coverage Endpoints Boundary Concrete Linked FullRows Cut Sound Grow Bridge Frame"
else
  cp formal/lean/DirectRecord.lean "$scratch/"
  mods="$mods DirectRecord Fields Predicate Project"
fi
cd "$scratch"
export LEAN_PATH=.
for m in $mods; do
  echo "$m"
  "$lean" -s65536 -o "$m.olean" "$m.lean"
done
if test -f Cut.lean; then
  "$lean" Audit.lean > first.check
  cmp first.check first.txt
  "$lean" LinkAudit.lean > old.check
  cmp old.check old.txt
fi
"$lean" Review.lean > actual.txt
cmp statements.txt actual.txt
! grep -E 'Classical.choice|sorryAx|ofReduceBool' actual.txt || exit 1
grep -c axioms actual.txt
