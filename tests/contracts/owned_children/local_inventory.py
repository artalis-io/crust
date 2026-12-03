"""Differential entry/exit checks over the same canonical local-inventory graph."""
import argparse
from pathlib import Path
import subprocess
import tempfile

parser = argparse.ArgumentParser()
parser.add_argument("--kernel", required=True)
parser.add_argument("--lean")
args = parser.parse_args()
graph = Path(__file__).with_name("local_storage.ir").read_text()
cases = [
    ("complete", graph, True),
    ("receiver leak on one branch", graph.replace("  destroy_with 0 3 @6\n", ""), False),
    ("child survives retirement", graph.replace("  destroy_with 2 3 @7\n", ""), False),
    ("release before acquisition", graph.replace("block 0\n", "block 0\n  destroy_with 0 3 @1\n"), False),
    ("duplicate child", graph.replace("aggregate_storage 0 3 1 2", "aggregate_storage 0 3 1 1"), False),
    ("wrong slot kind", graph.replace("slot 1 owner", "slot 1 loan"), False),
    ("unexecuted return operand", graph.replace("return_int 11", "return_value 3 3"), False),
    ("unauthorized export", graph.replace("  destroy_with 1 3 @4", "  export_aggregate 0 @4"), False),
]
root = Path(__file__).with_name("root_scalar.ir").read_text()
store = "  store_root 1 0 4 2 int 32 4 3 0 @4"
load = "  load_root 1 0 4 2 int 32 4 @4"

cases.extend([
    ("root scalar snapshot", root, True),
    ("comparison after destruction", root.replace("  return_value 3 2",
        "  define_int 11 @5\n  not_equal_int 3 2 3 6 @5\n  return_value 3 7"), True),
    ("insufficient extent", root.replace("extent_literal 4 16", "extent_literal 4 2"), False),
    ("insufficient alignment", root.replace("allocator_alignment 3 4", "allocator_alignment 3 2"), False),
    ("unknown alignment", root.replace("allocator_alignment 3 4\n", ""), False),
    ("uninitialized root", root.replace(store + "\n", "").replace("return_value 3 2", "return_value 3 1"), False),
    ("same-typed sibling identity", root.replace(load, load.replace("0 4 2", "0 4 7")), False),
    ("substituted root type", root.replace(load, load.replace(" int ", " uint ")), False),
    ("load after retirement", root.replace(load + "\n  destroy_with 1 3 @4", "  destroy_with 1 3 @4\n" + load)
                                 .replace("return_value 3 2", "return_value 3 3"), False),
])
with tempfile.TemporaryDirectory() as tmp:
    path = Path(tmp)/"candidate.ir"
    runner = Path(tmp)/"Run.lean"
    runner.write_text("import ResourceCFG\n")
    for label, src, accepted in cases:
        path.write_text(src)
        native = subprocess.run([args.kernel], input=src, text=True, capture_output=True)
        assert (native.returncode == 0) == accepted, (label, native)
        if args.lean:
            lean = subprocess.run([args.lean, "--run", runner, "invocation", path], capture_output=True)
            assert (lean.returncode == 0) == accepted, (label, lean)

# A local inventory cannot certify a returned package initialization claim.
# Exercise the legacy witness route, which does not require scalar_function.
legacy = """crust-ir 1
aggregate_storage 0 3 1 2
size_bits 64
prefix_result 1 4 16
slot 0 owner
slot 1 owner
slot 2 owner
slot 3 allocator
slot 4 symbol
block 0
  return
"""
with tempfile.TemporaryDirectory() as tmp:
    path = Path(tmp) / "legacy.ir"
    witness = Path(tmp) / "legacy.witness"
    runner = Path(tmp) / "Run.lean"
    runner.write_text("import ResourceCFG\n")
    clean = legacy.replace("prefix_result 1 4 16\n", "")
    baseline = subprocess.run([args.kernel, "--witness"], input=clean, text=True, capture_output=True)
    assert baseline.returncode == 0, baseline
    path.write_text(legacy)
    witness.write_text(baseline.stdout)
    for flags in [[], ["--witness"]]:
        invalid = subprocess.run([args.kernel, *flags], input=legacy, text=True, capture_output=True)
        assert invalid.returncode != 0, invalid
    if args.lean:
        rejected = subprocess.run([args.lean, "--run", runner, "admit-complete", path, witness],
                                  text=True, capture_output=True)
        assert rejected.returncode == 2 and "unsupported" in rejected.stdout, rejected
