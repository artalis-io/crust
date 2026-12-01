"""Rebuild and qualify a separate resource-only caller and definition."""
import argparse
import json
from pathlib import Path
import sys
import subprocess
import os
import tempfile

here = Path(__file__).resolve().parent
src = here.parents[2] / "src"
sys.path[:0] = [str(src / "admission"), str(src / "contracts")]
from linked_provider import check
from translation import Translation

parser = argparse.ArgumentParser(description=__doc__)
for key in ("clang", "plugin", "lean", "kernel"):
    parser.add_argument("--"+key, type=Path, required=True)
parser.add_argument("--modules", type=Path, help="directory containing this candidate's compiled Lean modules")
args = parser.parse_args()
caller, provider = here/"linked_lifecycle.c", here/"inspection.c"
contract = dict(function="inspect", linkage="external", effect="inspect_shared", evidence="definition",
                parameter=dict(source=0,member="accepted",on_null=0))
tx = Translation(args.clang, [caller, provider], [], [], [], scoped_admission=True)
try:
    receipt = check(tx, args.plugin, args.lean, caller, provider, "main", contract, kernel=args.kernel)
    assert receipt["caller_record"] != receipt["provider_record"]
    assert receipt["cross_unit_import"] == "checked" and receipt["caller_replay"] == "accepted"
    if args.modules:
        image = receipt["caller_graph"]
        provider_graph = receipt["provider_graph"]
        record, member, entry = (receipt[k] for k in ("caller_record","caller_member","provider_entry"))
        with tempfile.TemporaryDirectory() as work:
            folder = Path(work)
            (folder/"Run.lean").write_text("import ResourceCFG\n")
            def replay(body, provider_ir, rec=record, field=member):
                (folder/"image.ir").write_text(body)
                (folder/"provider.ir").write_text(provider_ir)
                run = subprocess.run([args.lean,"--run","Run.lean","linked-invocation","provider.ir","image.ir",
                                      str(entry),str(rec),str(field)], cwd=folder, text=True, capture_output=True,
                                     env=dict(os.environ,LEAN_PATH=str(args.modules)))
                assert (run.returncode,run.stdout.strip()) in ((0,"accepted"),(1,"rejected"),(2,"unsupported")), run.stderr
                return run.returncode == 0
            assert replay(image,provider_graph)
            assert not replay(image,provider_graph,rec=receipt["provider_record"])
            assert not replay(image,provider_graph,field=1)
            def change(before,after):
                assert image.count(before) == 1
                return image.replace(before,after)
            load = next(line for line in image.splitlines() if line.strip().startswith("load_member"))
            assert not replay(change(load,load.replace(f"{record} 0 int 32 0",f"{record} 1 int 32 32")),provider_graph)
            equal = image.replace("define_int 11", "define_int 23")
            assert replay(equal,provider_graph)
            assert not replay(equal.replace(load,load.replace(f"{record} 0 int 32 0",
                                                              f"{record} 1 int 32 32")),provider_graph)
            # Even a correct number from a different definition is a different return.
            assert not replay(change(load, "  define_int 23 @1"),provider_graph)
            assert not replay(change("args place 3","args place 4"),provider_graph)
            assert not replay(change("params nullable_shared","params place"),provider_graph)
            store = next(line for line in image.splitlines() if "store_member" in line)
            assert not replay(change(store,"  define_int 23 @1"),provider_graph)
            assert not replay(change("  destroy_with 1 0","  define_int 0"),provider_graph)
            assert not replay(change("  return_int 0","  return_int 23"),provider_graph)
            # Coordinated source/graph faults belong at the configured-source boundary.
            from typed_memory_correspondence import check as compare
            contract_bytes = json.dumps([dict(function="main",linkage="external",effect="scalar_function",
                                               parameter=[],evidence="definition")]).encode()
            ast,_ = tx.parse(caller,args.plugin,["main"],resource_operands=True,layout_operands=True,
                             link_interface="inspect",function_contracts=contract_bytes)
            header = tx.link_interfaces["inspect"]
            original = tx.lowered["main"]["ir"]
            compare(tx,ast,caller,"main",original,external=header)
            for before,after in [("args place 3","args place 4"),("define_int 23","define_int 11"),
                                 ("return_value 5 5","return_value 5 0")]:
                assert before in original
                try:
                    compare(tx,ast,caller,"main",original.replace(before,after),external=header)
                except (ValueError, KeyError):
                    continue
                raise AssertionError("incorrect caller accepted: " + after)
    print(json.dumps(receipt, indent=2))
finally:
    tx.close()
