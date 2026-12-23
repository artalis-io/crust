#!/bin/bash
# Compile in a new private directory. Keep all proof modules out of product builds.
set -eu
cd "$(dirname "$0")/../../.."
audit=ci/evidence/l0-link-2026-12-22
previous=ci/evidence/l0-review-2026-12-21
shasum -c "$audit/manifest.sha256"
shasum -c "$previous/manifest.sha256"
scratch=$(mktemp -d "${TMPDIR:-/tmp}/crust-link.XXXXXXXX")
echo "Replay directory $scratch"
cp formal/lean/{Ownership,ResourceCFG,L0Loop}.lean "$audit"/*.lean "$previous/Audit.lean" "$scratch/"
cp "$previous/statements.txt" "$scratch/historical.txt"
cp "$audit/statements.txt" "$scratch/expected.txt"
cp "$audit/toolchain.txt" "$scratch/"
cd "$scratch"
export LEAN_PATH=.
lean=${LEAN:-lean}
"$lean" --version | cmp - toolchain.txt
for mod in Ownership ResourceCFG L0Loop RangeProof L0Link Production LinkProof Simulation Generic Coverage Endpoints Boundary Concrete Linked FullRows; do
    echo "$mod"
    "$lean" -s65536 -o "$mod.olean" "$mod.lean"
done
"$lean" Audit.lean > old.txt
cmp historical.txt old.txt
"$lean" LinkAudit.lean > actual.txt
cmp expected.txt actual.txt
python3 - <<'PY'
import re
from pathlib import Path
src = [p for p in Path('.').glob('*.lean') if p.stem not in {'ResourceCFG','Ownership','L0Loop','Audit','LinkAudit'}]
text = '\n'.join(p.read_text() for p in src)
assert not re.search(r'\b(sorry|admit|native_decide|axiom)\b', text)
assert not re.search(r'\b(witness|witness_sound|certificate|early_cert)\b', text)
names = sorted(re.findall(r'^theorem (\w+)', text, re.M))
checks = sorted(re.findall(r'^#print axioms CRust.ResourceCFG.L0Link\.(\w+)', Path('LinkAudit.lean').read_text(), re.M))
assert names == checks and len(names) == 53
lines = [line for line in Path('actual.txt').read_text().splitlines() if 'axioms' in line]
assert len(lines) == len(names)
assert all(re.search(r"(does not depend on any axioms|depends on axioms: \[(propext|Quot.sound|propext, Quot.sound)\])$", line) for line in lines)
print('42 historical statements and dependencies unchanged. 53 linkage theorems checked.')
PY
