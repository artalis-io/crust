"""Exported-record construction graphs (factory route).

A construction acquires one typed record from a declared instance, checks the
descriptor with a pure query, derives a bounded capacity from a converted input
token through comparisons, stores function designators, acquires the owned child
with that capacity, and returns NULL with nothing live or exports the record
with every exit premise. Each hand-written graph is judged by the native kernel
and by independent Lean replay, which must agree with each other and with the
expected verdict. Two comparison controls are refused as unsupported by the
kernel at execution and rejected by Lean. Not production evidence.
"""
import argparse
import subprocess
import sys
import tempfile
from pathlib import Path

cli = argparse.ArgumentParser(description=__doc__)
cli.add_argument("--kernel", required=True)
cli.add_argument("--lean", required=True)
cli.add_argument("--modules", type=Path, help="compiled model directory (LEAN_PATH); built if omitted")
cli.add_argument("--only", help="run the cases whose name contains this text")
opts = cli.parse_args()
root = Path(__file__).resolve().parents[3]
sys.path.insert(0, str(root / "src/contracts"))

# struct vbase { 2 callbacks }; typedef struct { struct vbase base; Pool *alloc; char *data;
# size_t len, cap, max_size; } on LP64: fn 0, fn 1, desc 2, own 3, len 4, cap 5, max_size 6.
BASE = """crust-ir 1
scalar_function pointer 64
typed_record 0 56 8 64 fn:64:0:8 fn:64:8:8 desc:64:16:8 own:64:24:8 ulong:64:32:8 ulong:64:40:8 ulong:64:48:8
aggregate_result 1 0 3
owned_field 3 0 3
exit_record 1 0 2 8
exit_descriptor 2 0
exit_child 3 5
owned_extent 3 0 5
token 5 64
designator 1 on_data_fn
designator 2 drop_fn
allocator_alignment 0 16
allocator_instance 0
size_bits 64
extent_literal 2 56
extent_literal 4 1024
slot 0 allocator
slot 1 owner
slot 2 symbol
slot 3 owner
slot 4 symbol
slot 5 symbol
slot 6 extent
slot 7 extent
block 0
  query 0 @1 2 1
block 1
  export_null @1
  return
block 2
  allocator_require 0 0 @3
  try_alloc_sized 1 0 2 @3 3 3
block 3
  present 1 @4 5 4
block 4
  export_null @4
  return
block 5
  value_input 6 5 @5
  value_set 7 4 @6
  compare_branch gt v:6 c:0 @7 6 8
block 6
  compare_branch gt v:7 v:6 @7 7 8
block 7
  value_set 7 6 @8
  edges 8
block 8
  store_function 1 0 0 0 1 @9
  store_function 1 0 1 64 2 @10
  store_descriptor 1 0 2 128 0 @11
  allocator_require 0 0 @12
  try_alloc_sized 3 0 7 field 1 0 3 @12 9 9
block 9
  present 3 @13 11 10
block 10
  define_int 56 @14
  define_int 0 @14
  release_sized 1 0 10 0 10 1 @14
  export_null @15
  return
block 11
  define_int 0 @16
  store_member 1 0 4 ulong 64 256 11 0 @16
  store_value 1 0 5 320 7 @17
  store_value 1 0 6 384 6 @18
  export_record 1 @19
  return
"""


def variant(*replacements):
    text = BASE
    for before, after in replacements:
        assert before in text, before
        text = text.replace(before, after, 1)
    return text


TWO_TOKENS = [("slot 7 extent", "slot 7 extent\nslot 8 symbol\nslot 9 extent"), ("token 5 64", "token 5 64\ntoken 8 64"),
              ("value_set 7 4 @6", "value_set 7 4 @6\n  value_input 9 8 @6")]
cases = {
    "construction with every outcome": (BASE, "accepted"),
    "capacity test reversed (still positive)": (variant(("compare_branch gt v:7 v:6", "compare_branch lt v:7 v:6")), "accepted"),
    "fixed capacity without input": (variant(("  value_input 6 5 @5\n", ""), ("token 5 64\n", ""),
                                             ("compare_branch gt v:6 c:0 @7 6 8", "edges 8"),
                                             ("store_value 1 0 6 384 6", "store_value 1 0 6 384 7")), "accepted"),
    "len stored after the relation": (variant(("  export_record 1 @19", "  store_member 1 0 4 ulong 64 256 11 0 @19\n  export_record 1 @19")), "accepted"),
    # Body violations: rejected by both engines.
    "capacity never stored": (variant(("  store_value 1 0 5 320 7 @17\n", "")), "CR008"),
    "capacity stored from the limit": (variant(("store_value 1 0 5 320 7", "store_value 1 0 5 320 6")), "CR008"),
    "no positivity test": (variant(("compare_branch gt v:6 c:0 @7 6 8", "edges 6")), "CR008"),
    "positivity by disequality": (variant(("compare_branch gt v:6 c:0", "compare_branch ne v:6 c:0")), "accepted"),
    "disequality with an interior constant": (variant(("compare_branch gt v:6 c:0", "compare_branch ne v:6 c:5")), "CR008"),
    "positivity test with >=": (variant(("compare_branch gt v:6 c:0", "compare_branch ge v:6 c:0")), "CR008"),
    "positivity test negated": (variant(("compare_branch gt v:6 c:0 @7 6 8", "compare_branch gt v:6 c:0 @7 8 6")), "CR008"),
    "zero literal capacity": (variant(("extent_literal 4 1024", "extent_literal 4 0")), "CR008"),
    "record leaked on child failure": (variant(("  release_sized 1 0 10 0 10 1 @14\n", "")), "CR004"),
    "record released with a wrong size": (variant(("define_int 56 @14", "define_int 48 @14")), "CR008"),
    "record released through other storage": (variant(("release_sized 1 0 10 0 10 1", "release_sized 1 8 10 0 10 1"),
                                                      ("slot 7 extent", "slot 7 extent\nslot 8 allocator")), "CR006"),
    "no alignment premise": (variant(("allocator_alignment 0 16\n", "")), "CR008"),
    "exit alignment above the guarantee": (variant(("exit_record 1 0 2 8", "exit_record 1 0 2 32")), "CR008"),
    "descriptor never stored": (variant(("  store_descriptor 1 0 2 128 0 @11\n", "")), "CR006"),
    "capacity local reassigned after acquisition": (variant(("  define_int 0 @16\n", "  define_int 0 @16\n  value_set 7 4 @16\n"),
                                                            ("  store_value 1 0 6 384 6 @18\n", "")), "CR008"),
    "capacity overwritten after the relation": (variant(("  export_record 1 @19", "  store_member 1 0 5 ulong 64 320 11 0 @19\n  export_record 1 @19")), "CR008"),
    "capacity stored before the child": (variant(("  allocator_require 0 0 @12\n", "  store_value 1 0 5 320 7 @12\n  allocator_require 0 0 @12\n"),
                                                 ("  store_value 1 0 5 320 7 @17\n", "")), "CR008"),
    "child extracted before export": (variant(("  export_record 1 @19", "  move 3 8 @19\n  export_record 1 @19"),
                                              ("slot 7 extent", "slot 7 extent\nslot 8 owner")), "CR007"),
    "export without the child null test": (variant(("present 3 @13 11 10", "edges 11")), "CR007"),
    "null result after construction": (variant(("  export_record 1 @19", "  export_null @19")), "CR004"),
    "record lent at export": (variant(("  export_record 1 @19", "  shared 1 8 @19\n  export_record 1 @19"), ("slot 7 extent", "slot 7 extent\nslot 8 loan")), "CR003"),
    "child exported while not installed": (variant(("try_alloc_sized 3 0 7 field 1 0 3 @12 9 9", "try_alloc_sized 3 0 7 @12 9 9")), "unsupported"),
    # Forms outside the route: unsupported in both engines.
    "token produced twice": (variant(("  value_set 7 4 @6\n", "  value_set 7 4 @6\n  value_input 7 5 @6\n")), "unsupported"),
    "local assigned from a token directly": (variant(("value_set 7 4 @6", "value_set 7 5 @6")), "unsupported"),
    "query of the record": (variant(("query 0 @1", "query 1 @1")), "unsupported"),
    "undeclared designator stored": (variant(("store_function 1 0 1 64 2", "store_function 1 0 1 64 3")), "unsupported"),
    "function store into a size member": (variant(("store_function 1 0 1 64 2", "store_function 1 0 4 256 2")), "unsupported"),
    "value store into a function member": (variant(("store_value 1 0 6 384 6", "store_value 1 0 1 64 6")), "unsupported"),
    "exit child extent member is a pointer": (variant(("exit_child 3 5", "exit_child 3 2"), ("owned_extent 3 0 5", "owned_extent 3 0 2")), "unsupported"),
    "backward edge": (variant(("  edges 8\n", "  edges 5\n")), "unsupported"),
    "pointer result without an exit record": (variant(("exit_record 1 0 2 8\nexit_descriptor 2 0\nexit_child 3 5\n", "")), "unsupported"),
}
# Comparison of two independent tokens: kernel refuses at execution (CR900), Lean rejects.
RUNTIME_UNSUPPORTED = {
    "two independent tokens compared": variant(*TWO_TOKENS, ("compare_branch gt v:7 v:6", "compare_branch gt v:9 v:6")),
}


def kernel(text):
    run = subprocess.run([opts.kernel], input=text, capture_output=True, text=True, timeout=30)
    if run.returncode == 0:
        return "accepted"
    code = (run.stderr.split() or ["error"])[0]
    return "unsupported" if code in ("CR900", "CR902") else code


with tempfile.TemporaryDirectory() as work:
    if opts.modules:
        modules = opts.modules
    else:
        from lean_model import model_directory
        modules = model_directory(opts.lean, ("ResourceCFG",), scratch=work, formal=root / "formal/lean").path
    env = {"PATH": "/usr/bin:/bin", "LC_ALL": "C", "LEAN_PATH": str(modules)}
    (Path(work) / "Run.lean").write_text("import ResourceCFG\n")

    def lean(text):
        path = Path(work) / "graph.ir"
        path.write_text(text)
        run = subprocess.run([opts.lean, "--run", Path(work) / "Run.lean", "invocation", path], cwd=work, env=env,
                             capture_output=True, text=True, timeout=120)
        return run.stdout.strip() or "error: " + run.stderr.strip()[:300]

    failed = []
    checked = 0
    for name, (text, expected) in cases.items():
        if opts.only and opts.only not in name:
            continue
        checked += 1
        native, replay = kernel(text), lean(text)
        lean_expected = {"accepted": "accepted", "unsupported": "unsupported"}.get(expected, "rejected")
        ok = native == expected and replay == lean_expected
        print(f"{'ok  ' if ok else 'FAIL'} {name}: kernel {native}, Lean {replay}")
        if not ok:
            failed.append(name)
    for name, text in RUNTIME_UNSUPPORTED.items():
        if opts.only and opts.only not in name:
            continue
        checked += 1
        native, replay = kernel(text), lean(text)
        ok = native == "unsupported" and replay == "rejected"
        print(f"{'ok  ' if ok else 'FAIL'} {name}: kernel {native}, Lean {replay}")
        if not ok:
            failed.append(name)
    if failed:
        raise SystemExit(f"{len(failed)} exported-record graph checks failed: " + ", ".join(failed))
    print(f"{checked} exported-record graphs judged identically by the kernel and Lean")
