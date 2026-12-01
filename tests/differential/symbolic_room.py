"""Independently replay an actual variable-size constructor and changed CFG obligations."""
import argparse
import os
from pathlib import Path
import subprocess
import tempfile

root = Path(__file__).resolve().parents[2]
parser = argparse.ArgumentParser(description=__doc__)
parser.add_argument("--lean", required=True, type=Path)
parser.add_argument("--kernel", required=True, type=Path)
args = parser.parse_args()
lean, kernel = args.lean.resolve(), args.kernel.resolve()
graph = (root / "tests/contracts/symbolic_room/construct.ir").read_text()
cases = [
    ("actual", graph, True),
    ("last-byte", graph.replace("scalar_room 2 1 4", "scalar_room 2 1 8"), True),
    ("overclaim", graph.replace("scalar_room 2 1 4", "scalar_room 2 1 9"), False),
    ("wrong-field-value", graph.replace("scalar_store 1 11", "scalar_store 1 10"), False),
    ("omitted-field-update", graph.replace("scalar_store 1 11 @26\n", ""), False),
    ("stale-request", graph.replace("2 0 10 positive", "2 0 11 positive"), False),
    ("wrong-child", graph.replace("scalar_room 2 1 4", "scalar_room 1 1 4"), False),
    ("missing-upper-guard", graph.replace("gt 2 4 3 4 both","gt 4 2 3 4 both"), False),
]
slice_graph = (root / "tests/contracts/symbolic_slice/constructor.ir").read_text()
cases += [
    ("slice-guarded-runtime-length", slice_graph, True),
    ("slice-crosses-prefix", slice_graph.replace("scalar_slice 2 3 3 0", "scalar_slice 2 3 1 0"), False),
    ("slice-missing-initialization", slice_graph.replace("scalar_byte_write 2 1 2 @6\n", ""), False),
    ("slice-zero-length", slice_graph.replace("scalar_slice 2 3 3 0", "scalar_slice 2 3 3 3"), False),
    ("slice-incorrect-length-type", slice_graph.replace("slot 0 allocator", "scalar_term 6 s32r3 lit 1\nslot 0 allocator")
        .replace("scalar_slice 2 3 3 0", "scalar_slice 2 3 3 6"), False),
    ("slice-missing-upper-guard", slice_graph.replace("gt 0 2", "gt 2 0"), False),
    ("slice-past-end", slice_graph.replace("scalar_slice 2 3 3 0", "scalar_slice 2 3 5 0"), False),
    ("slice-wrong-allocation", slice_graph.replace("scalar_slice 2 3", "scalar_slice 1 3"), False),
    ("slice-mutation", slice_graph.replace("end 3 @8", "scalar_byte_write 2 1 2 @8\nend 3 @8"), False),
    ("slice-live-at-export", slice_graph.replace("end 3 @8\n", ""), False),
    ("slice-untyped-read", slice_graph.replace("end 3 @8", "read 3 @8\nend 3 @8"), False),
]
native_rejections = {"wrong-child", "slice-wrong-allocation", "slice-mutation",
                     "slice-live-at-export", "slice-untyped-read", "slice-incorrect-length-type"}
indexed = (root / "tests/contracts/symbolic_slice/indexed.ir").read_text()
site = "scalar_slice_read 2 3 3 0 6 @8"
cases += [
    ("indexed-runtime-last", indexed, True),
    ("indexed-one-past", indexed.replace(site, "scalar_slice_read 2 3 3 0 0 @8"), False),
    ("indexed-use-after-end", indexed.replace(site+"\nend 3 @8", "end 3 @8\n"+site), False),
    ("indexed-substituted-length", indexed.replace(site, "scalar_slice_read 2 3 3 5 6 @8"), False),
    ("indexed-substituted-offset", indexed.replace(site, "scalar_slice_read 2 3 1 0 6 @8"), False),
    ("indexed-ordinary-borrow", indexed.replace("scalar_slice 2 3 3 0 @7", "shared 2 3 @7"), False),
    ("indexed-wrong-child", indexed.replace(site,"scalar_slice_read 1 3 3 0 6 @8"), False),
]
# Nonzero origin and a non-singleton view-relative last index.
shifted = (indexed.replace("slot 0 allocator", "scalar_term 7 u64r4 lit 3\nslot 0 allocator")
           .replace("try_alloc_with 2 0 5", "try_alloc_with 2 0 7")
           .replace("scalar_store 0 5", "scalar_store 0 7")
           .replace("scalar_slice 2 3 3 0 @7", "scalar_byte_write 2 2 7 @7\nscalar_slice 2 3 1 0 @7")
           .replace(site, "scalar_slice_read 2 3 1 0 6 @8"))
cases += [
    ("indexed-shifted-last", shifted, True),
    ("indexed-shifted-uninitialized", shifted.replace("scalar_byte_write 2 2 7 @7\n",""), False),
]
native_rejections.update({"indexed-use-after-end","indexed-substituted-length","indexed-substituted-offset",
                          "indexed-ordinary-borrow","indexed-wrong-child"})
with tempfile.TemporaryDirectory() as work:
    folder = Path(work)
    env = dict(os.environ, LEAN_PATH=str(folder))
    for module in ("Ownership", "ResourceCFG"):
        subprocess.run([lean,"-o",folder/(module+".olean"),root/"formal/lean"/(module+".lean")],
                       check=True,env=env,cwd=root/"formal/lean")
    runner = folder/"Run.lean"
    runner.write_text("import ResourceCFG\n")
    for name, ir, allowed in cases:
        assert name == "actual" or ir != graph
        evidence = subprocess.run([kernel,"--witness"],input=ir,capture_output=True,text=True)
        if evidence.returncode:
            assert not allowed and name in native_rejections, (name,evidence.stderr)
            continue
        source, witness = folder/"input.ir", folder/"proof"
        source.write_text(ir)
        witness.write_text(evidence.stdout)
        verdict = subprocess.run([lean,"--run",runner,"admit-complete",source,witness],
                                 env=env,capture_output=True,text=True)
        assert verdict.returncode in (0,1,2) and (verdict.returncode == 0) == allowed, (name,verdict)
        if allowed:
            assert verdict.stdout.strip() == "accepted"
        else:
            assert verdict.stdout.strip() in {"unsupported","rejected"}, verdict
print(f"{len(cases)} captured-extent constructor graph judgments matched")
