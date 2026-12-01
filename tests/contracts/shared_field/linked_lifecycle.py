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
parser.add_argument("--full-caller", action="store_true", help="qualify caller.c and its zero return postcondition")
args = parser.parse_args()
caller, provider = here/("caller.c" if args.full_caller else "linked_lifecycle.c"), here/"inspection.c"
contract = dict(function="inspect", linkage="external", effect="inspect_shared", evidence="definition",
                parameter=dict(source=0,member="accepted",on_null=0))
sdk = Path(subprocess.check_output(["xcrun","--show-sdk-path"],text=True).strip())
tx = Translation(args.clang, [caller, provider], [here.parents[2]/"include"] if args.full_caller else [],
                 [], [sdk/"usr/include"] if args.full_caller else [], scoped_admission=True)
try:
    receipt = check(tx, args.plugin, args.lean, caller, provider, "main", contract, kernel=args.kernel,
                    expected_return=0 if args.full_caller else None)
    assert receipt["caller_record"] != receipt["provider_record"]
    assert receipt["cross_unit_import"] == "checked" and receipt["caller_replay"] == "accepted"
    if args.modules and not args.full_caller:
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
    if args.full_caller:
        assert receipt["all_feasible_returns_equal"] == 0 and len(set(receipt["call_offsets"])) == 5
        from typed_memory_correspondence import check as compare
        overlay = [dict(function="main",linkage="external",effect="scalar_function",parameter=[],evidence="definition")]
        ast,_ = tx.parse(caller,args.plugin,["main"],resource_operands=True,layout_operands=True,
                         link_interface="inspect",function_contracts=json.dumps(overlay).encode())
        header = tx.link_interfaces["inspect"]
        graph = tx.lowered["main"]["ir"]
        def replace_once(text,before,after):
            assert text.count(before) == 1, before
            return text.replace(before,after)
        source_faults = [
            ("not_equal_int 9 7 11 0","not_equal_int 9 6 11 0"),
            ("not_equal_int 0 1 0 2","not_equal_int 0 2 0 2"),
            ("branch_value 0 3 1 2","branch_value 0 3 2 1"),
            ("branch_value 9 18 10 11","branch_value 9 18 11 10"),
            ("args place 0 @14","args place 4 @14"),
            ("args place 5 @28","args place 4 @28"),
            ("define_int 19 @36\n  not_equal_int 9 7","define_int 23 @36\n  not_equal_int 9 7"),
            ("block 10\n  return_int 1","block 10\n  call_local 19 args place 5 @28\n  return_int 1"),
        ]
        # Alter the declaration independently of the already emitted graph.
        # A volatile automatic object requires an actual qualified load.
        import copy
        volatile_ast = copy.deepcopy(ast)
        def change_local(node):
            if node.get("kind") == "VarDecl" and node.get("name") == "a":
                node["type"]["qualType"] = "volatile int"
                return True
            return any(change_local(c) for c in node.get("inner", []))
        assert change_local(volatile_ast)
        try:
            compare(tx,volatile_ast,caller,"main",graph,external=header)
        except ValueError as exc:
            assert "qualifier" in str(exc)
        else:
            raise AssertionError("volatile local was admitted as a copied scalar")
        for before,after in source_faults:
            try:
                compare(tx,ast,caller,"main",replace_once(graph,before,after),external=header)
            except (ValueError,KeyError,StopIteration):
                continue
            raise AssertionError("incorrect source correspondence: "+after)
        if args.modules:
            with tempfile.TemporaryDirectory() as work:
                folder = Path(work)
                (folder/"Run.lean").write_text("import ResourceCFG\n")
                (folder/"provider.ir").write_text(receipt["provider_graph"])
                image = receipt["caller_graph"]
                for before,after in [
                    ("args place 5 @28","args place 4 @28"),
                    ("branch_value 0 3 1 2","branch_value 0 3 2 1"),
                    ("not_equal_int 9 14 15 0","not_equal_int 9 6 15 0"),
                    ("define_int 23 @31","define_int 11 @31"),
                    ("args place 0 @14","args place 4 @14"),
                ]:
                    variant = replace_once(image,before,after)
                    (folder/"image.ir").write_text(variant)
                    native = subprocess.run([args.kernel,"--expect-return","0"],input=variant,text=True,capture_output=True)
                    lean = subprocess.run([args.lean,"--run","Run.lean","linked-invocation","provider.ir","image.ir",
                        str(receipt["provider_entry"]),str(receipt["caller_record"]),str(receipt["caller_member"]),"0"],
                        cwd=folder,env=dict(os.environ,LEAN_PATH=str(args.modules)),text=True,capture_output=True)
                    assert native.returncode in (1,2) and lean.stdout.strip() in ("rejected","unsupported") and lean.returncode in (1,2), (before,native.stderr,lean.stdout,lean.stderr)
    print(json.dumps(receipt, indent=2))
finally:
    tx.close()
