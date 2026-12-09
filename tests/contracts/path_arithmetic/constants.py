"""Graph constant operands (`c:N`): the full-width parser correction, at its boundaries.

A comparison or checked-arithmetic constant is a decimal run of digits whose value is at
most 2^64 - 1. The native reader has always read it this way (`std::from_chars` into
uint64). Lean read it with the slot parser `natural` (at most ten digits, at most
2^32 - 1), so a graph with a larger constant was decoded natively but unsupported in
Lean. The correction (`wideConstant`) gives Lean the native reader's rule. Slot operands
(`v:N`) keep the slot parser in both.

Each graph is judged by both engines, which must agree on the verdict; the expected
class (decoded or unsupported) is fixed by hand:

  * factory comparisons (the exported-record base graph of
    tests/contracts/exported_records/graphs.py, with its `max_size > 0` constant varied);
  * record-provider comparisons and checked arithmetic (M2c);
  * the width rule: on a 32-bit target, a constant above 2^32 - 1 is decoded but refused
    as outside `size_t`;
  * malformed constants: a sign, hexadecimal, an exponent, an empty operand, a value
    of 2^64 or more, and a slot operand of 2^32 or more.
"""
import argparse
import ast
import subprocess
import sys
import tempfile
from pathlib import Path

cli = argparse.ArgumentParser(description=__doc__)
cli.add_argument("--kernel", required=True)
cli.add_argument("--lean", required=True)
cli.add_argument("--modules", type=Path, required=True, help="compiled model directory (LEAN_PATH)")
opts = cli.parse_args()
here = Path(__file__).resolve().parent
sys.path.insert(0, str(here))
from graph_text import MAX64, N, add, guarded, straight  # noqa: E402

# The exported-record base graph, read (not imported: that script runs on import).
source = (here.parent / "exported_records/graphs.py").read_text()
FACTORY = next(node.value.value for node in ast.parse(source).body
               if isinstance(node, ast.Assign) and getattr(node.targets[0], "id", None) == "BASE")
GUARD = "compare_branch gt v:6 c:0 @7 6 8"
assert GUARD in FACTORY


def factory(constant):
    return FACTORY.replace(GUARD, f"compare_branch gt v:6 c:{constant} @7 6 8")


DECODED = ["0", "1", str(2 ** 32 - 1), str(2 ** 32), str(2 ** 63), str(MAX64 - 1), str(MAX64),
           "0" * 30 + "7"]
MALFORMED = [str(2 ** 64), "99999999999999999999999", "-1", "+1", "0x10", "1e3", "", "1_000", " 1"]

cases = {}
for k in DECODED:
    cases[f"factory: c:{k}"] = (factory(k), "decoded")
    cases[f"provider compare: c:{k}"] = (guarded(("le", N, f"c:{k}"), ["define_int 0 @12"]), "decoded")
for k in MALFORMED:
    cases[f"factory: c:{k!r}"] = (factory(k), "unsupported")
    cases[f"provider compare: c:{k!r}"] = (guarded(("le", N, f"c:{k}"), ["define_int 0 @12"]), "unsupported")
    cases[f"provider arithmetic: c:{k!r}"] = (straight([add(N, f"c:{k}")]), "unsupported")
cases.update({
    "provider arithmetic: c:0": (straight([add(N, "c:0")]), "decoded"),
    f"provider arithmetic: c:{MAX64} (decoded, then CR008)": (straight([add(N, f"c:{MAX64}")]), "decoded"),
    "32-bit: comparison c:4294967295": (guarded(("lt", N, "c:4294967295"), [], bits=32), "decoded"),
    "32-bit: comparison c:4294967296 (outside size_t)": (guarded(("lt", N, "c:4294967296"), [], bits=32),
                                                         "unsupported"),
    f"32-bit: arithmetic c:{MAX64} (outside size_t)": (straight([add(N, f"c:{MAX64}")], bits=32), "unsupported"),
    "slot operand v:4294967296": (straight([add("v:4294967296", "c:0")]), "unsupported"),
    "factory slot operand v:4294967296": (FACTORY.replace(GUARD, "compare_branch gt v:4294967296 c:0 @7 6 8"),
                                          "unsupported"),
})


def kernel(text):
    run = subprocess.run([opts.kernel], input=text, capture_output=True, text=True, timeout=60)
    if run.returncode == 0:
        return "accepted"
    code = (run.stderr.split() or ["error"])[0]
    return "unsupported" if code in ("CR900", "CR902") else code


with tempfile.TemporaryDirectory() as work:
    (Path(work) / "Run.lean").write_text("import ResourceCFG\n")
    env = {"PATH": "/usr/bin:/bin", "LC_ALL": "C", "LEAN_PATH": str(opts.modules)}
    failed = []
    for name, (text, expected) in cases.items():
        path = Path(work) / "graph.ir"
        path.write_text(text)
        native = kernel(text)
        lean = subprocess.run([opts.lean, "--run", Path(work) / "Run.lean", "invocation", path], cwd=work, env=env,
                              capture_output=True, text=True, timeout=300).stdout.strip()
        agree = (native == "accepted") == (lean == "accepted") and (native == "unsupported") == (lean == "unsupported")
        decoded = native != "unsupported" and lean != "unsupported"
        ok = agree and decoded == (expected == "decoded")
        print(f"{'ok  ' if ok else 'FAIL'} {name}: kernel {native}, Lean {lean}")
        if not ok:
            failed.append(name)
    if failed:
        raise SystemExit(f"{len(failed)} constant-operand checks failed")
    print(f"All {len(cases)} constant-operand graphs decoded or refused identically by the kernel and Lean.")
