#!/usr/bin/env python3
"""DC1/DC2 formal gate (`formal/lean/DirectRecord.lean`): compiled against the compiled model and axiom-audited.

Checks: the file compiles against the unchanged `ResourceCFG` (LEAN_PATH = the compiled model directory); every
theorem is audited and depends on `propext` and `Quot.sound` only (no `Classical.choice`, no `sorryAx`, no other
axiom); the principal theorems and the kernel-checked non-vacuity witnesses (shared `wS`, exclusive `wX`) are
present; the operation subset of the gate (`DC1Op`, `DC1Term`) is the recorded one.
"""
import argparse
import os
import re
import subprocess
import sys
import tempfile
from pathlib import Path

cli = argparse.ArgumentParser(description=__doc__)
cli.add_argument("--lean", required=True)
cli.add_argument("--modules", type=Path, required=True, help="compiled model directory (LEAN_PATH)")
opts = cli.parse_args()
root = Path(__file__).resolve().parents[2]
source = (root / "formal/lean/DirectRecord.lean").read_text()
ALLOWED = {"propext", "Quot.sound"}
PRINCIPAL = ["executeInstruction_rebase", "executeInstruction_inv", "frameTargets_rebase", "frameSuccessors_inv",
             "checkOutcomes_rebase", "checkOutcomes_rebase_scalar", "entryStarts_canon_inv",
             "borrowedProviderInvocation_root_unobservable", "borrowedScalarProviderInvocation_root_unobservable",
             "dc1_root_allocation_unobservable"]
WITNESSES = ["wS_admitted", "wX_admitted", "wS_accepted", "wX_accepted", "wS_rebase_moves", "wX_rebase_moves",
             "wS_rebased_accepted", "wX_rebased_accepted", "wS_rebased_raw_rejected", "wX_rebased_raw_rejected",
             "wS_instance", "wX_instance", "wS_dc1", "wX_dc1"]
# The operation and terminator subset the theorem covers; any change is a change of the gate's scope.
OPS = {"borrow", "finish", "loadMember", "testPointer", "loadDescriptor", "defineScalar", "storeMember", "storeValue",
       "loadValue", "valueArith", "valueScale", "valueSet", "copyBytes", "move", "setNull"}
TERMS = {"branchValue", "edges", "ret", "impossible", "present", "compare", "resizeChild"}
failures = []

names = re.findall(r"^theorem (\S+)", source, re.M)
block = source[source.index("def DC1Op"):source.index("theorem clearFields_rebase")]
ops = set(re.findall(r"\| \.(\w+)", block)) - {"_"}
tblock = source[source.index("def DC1Term"):source.index("def rebaseFact")]
terms = set(re.findall(r"\.(\w+)", tblock)) - {"factsSlot"}
if ops != OPS:
    failures.append("DC1Op subset differs: %s" % sorted(ops ^ OPS))
if terms != TERMS:
    failures.append("DC1Term subset differs: %s" % sorted(terms ^ TERMS))
code = re.sub(r"--[^\n]*", "", re.sub(r"/-.*?-/", "", source, flags=re.S))
if re.search(r"\bsorry\b|native_decide", code) or re.search(r"^\s*axiom\s", code, re.M):
    failures.append("sorry, native_decide or an axiom declaration in DirectRecord.lean")
missing = [n for n in PRINCIPAL + WITNESSES if n not in names]
if missing:
    failures.append("missing theorems: %s" % missing)

with tempfile.TemporaryDirectory() as w:
    w = Path(w)
    env = dict(os.environ, LEAN_PATH=f"{opts.modules}:{w}")
    (w / "DirectRecord.lean").write_text(source)
    built = subprocess.run([opts.lean, "DirectRecord.lean", "-o", "DirectRecord.olean"], env=env, cwd=w,
                           capture_output=True, text=True, timeout=3600)
    if built.returncode != 0 or "error" in built.stdout:
        failures.append("DirectRecord.lean does not compile: " + (built.stdout + built.stderr)[-1500:])
    else:
        (w / "Ax.lean").write_text("import DirectRecord\n" + "".join(
            f"#print axioms CRust.ResourceCFG.DirectRecord.{n}\n" for n in names))
        ax = subprocess.run([opts.lean, "Ax.lean"], env=env, cwd=w, capture_output=True, text=True, timeout=3600)
        text = re.sub(r"\s+", " ", ax.stdout)
        audited = re.findall(r"'CRust\.ResourceCFG\.DirectRecord\.(\S+?)' (depends on axioms: \[([^\]]*)\]|does not depend on any axioms)", text)
        seen = {n for n, _, _ in audited}
        if seen != set(names):
            failures.append("audit incomplete: %d of %d theorems" % (len(seen), len(names)))
        for n, _, axioms in audited:
            used = {a.strip() for a in axioms.split(",") if a.strip()}
            if not used <= ALLOWED:
                failures.append(f"{n} depends on {sorted(used - ALLOWED)}")
        print(f"DirectRecord.lean: {len(names)} theorems audited; axioms within {{propext, Quot.sound}}")

for f in failures:
    print("FAIL", f)
print("direct-record formal gate:", "passed" if not failures else "failed")
sys.exit(1 if failures else 0)
