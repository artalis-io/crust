#!/bin/bash
# BUILD is an existing production-qualification build. KEEL is the registered
# alignment checkout. Use the same absolute Clang and Lean paths as that build.
set -eu
cd "$(dirname "$0")/../../.."
audit=ci/evidence/scalar-fields-2026-12-22
shasum -c "$audit/implementation.sha256"
shasum -c "$audit/receipts.sha256"
test "$(git -C "$KEEL" rev-parse HEAD)" = ee63966dcffc2f9392d22fb4d2d8f1f1cf8a3278
work=$(mktemp -d "${TMPDIR:-/tmp}/crust-readers.XXXXXXXX")
echo "$work"
unset LEAN_PATH
export PYTHONDONTWRITEBYTECODE=1
bin=$BUILD/src
common=(--crust "$bin/frontend/crust" --driver "$bin/contracts/crust-contracts" --lean "$LEAN" --system "$SYSTEM")
python3 tests/ownership_adoption/generality/rerun.py "${common[@]}" --root "$KEEL" --label scalar-fields-review --out "$work/benchmark"
python3 tests/contracts/scalar_fields/qualification.py "${common[@]}" --keel "$KEEL" --baseline "$work/benchmark" \
  --clang "$CLANG" --audit "$bin/admission/libcrust-admission-audit.so" --results "$work/conditional"
python3 - "$work" "$audit" <<'PY'
import json, sys
from pathlib import Path
w, a = map(Path, sys.argv[1:])
def load(p):
    return json.loads(p.read_text())
baseline = load(a / "rerun.json")
rerun = load(w / "benchmark/rerun.json")
assert rerun["totals"] == baseline["totals"] and len(rerun["rows"]) == 52
for x, y in zip(rerun["rows"], baseline["rows"]):
    for k in ("function", "attempt", "category", "levels", "first_reason"):
        assert x[k] == y[k], (x["function"], k)
    for route in ("native", "reference"):
        assert x[route]["status"] == y[route]["status"] == "unsupported"
for tag in ("begun", "open", "can_begin"):
    name = tag + ".contract.json"
    contract = load(w / "conditional" / name)
    assert contract == load(a / name)
    contract[-1]["entry"].pop("predicate")
    assert contract == load(next((w / "benchmark").glob("*stream_" + name)))
PY
