"""Consumed-record provider graphs (entry premises E1-E7).

A provider receives one live typed record from a premised allocator instance,
with its descriptor member and a nullable owned child related to an extent
member, and must discharge both. Each hand-written graph is judged by the
native kernel and by independent Lean replay (over every premised entry state),
which must agree with each other and with the expected verdict. Malformed entry
declarations, mismatched designations, outstanding loans and literal-sized
releases of the entry child have no counterpart in the admitted source subset
and are graph-level capability only. Not production evidence.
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

# typedef struct { struct vbase base; PoolAllocator *alloc; char *data; size_t len; size_t cap; } PoolBuf;
# on LP64: base (16 bytes) is unmodeled; members alloc 0, data 1, len 2, cap 3.
RECORD = "typed_record 0 48 8 64 desc:64:16:8 own:64:24:8 ulong:64:32:8 ulong:64:40:8"
CAP, LEN = "member 0 3 ulong 64 320", "member 0 2 ulong 64 256"


def header(layout=RECORD, entry_child="3 3 nullable", entry="1 0 2 8", descriptor="0 0", owned="3 0 1",
           drop="1 0 3", extra=(), instances=("0",), slots=()):
    rows = ["crust-ir 1", "scalar_function void 32", layout, f"aggregate_drop {drop}"]
    rows += [f"owned_field {owned}"] if owned else []
    rows += [f"entry_record {entry}"]
    rows += [f"entry_descriptor {descriptor}"] if descriptor else []
    rows += [f"entry_child {entry_child}"] if entry_child else []
    rows += [f"allocator_instance {i}" for i in instances] + list(extra)
    rows += ["size_bits 64", "extent_literal 2 48", "slot 0 allocator", "slot 1 owner", "slot 2 symbol",
             "slot 3 owner", "slot 4 loan", "slot 5 loan", "slot 6 allocator", *slots]
    return "\n".join(rows) + "\n"


def load(loan, claim=0, at=20):
    return [f"shared 1 {loan} @{at}", f"load_descriptor {loan} 0 0 128 {claim} @{at}", f"end {loan} @{at}"]


def child_release(via=0, size=CAP, at=21, loan=4):
    return load(loan, via, at) + [f"define_int 0 @{at}", f"release_sized 3 {via} {size} BLOCK K @{at}"]


def record_release(via=0, size=48, at=22, loan=5):
    return load(loan, via, at) + [f"define_int {size} @{at}", f"define_int 0 @{at}",
                                  f"release_sized 1 {via} BLOCK K BLOCK K1 @{at}"]


def block(n, lines, term):
    """Fill the BLOCK/K placeholders with this block and the defining instruction indices."""
    out = []
    for line in lines:
        if "BLOCK K BLOCK K1" in line:
            k = len(out) - 2
            line = line.replace("BLOCK K BLOCK K1", f"{n} {k} {n} {k+1}")
        elif "BLOCK K" in line:
            line = line.replace("BLOCK K", f"{n} {len(out) - 1}")
        out.append(line)
    return f"block {n}\n" + "".join(f"  {line}\n" for line in out + [term])


def destroy(child=None, record=None, guarded=True, before=(), after_child=(), after=(), **kw):
    """if (b->data) release child; release record; return."""
    child = child_release() if child is None else child
    record = record_release() if record is None else record
    if not guarded:
        return header(**kw) + block(0, list(before) + child + list(after_child) + record + list(after), "return")
    return (header(**kw) + block(0, list(before), "present 3 @19 1 2") +
            block(1, child + list(after_child), "edges 2") + block(2, record + list(after), "return"))


cases = {
    # The production shape and its variants.
    "nullable child released then record": (destroy(), "accepted"),
    "live child premise without a null test": (destroy(guarded=False, entry_child="3 3 live"), "accepted"),
    # Body violations: rejected by both engines.
    "child released with the length member": (destroy(child=child_release(size=LEN)), "CR008"),
    "extent member overwritten before release": (destroy(before=["define_int 16 @18", "store_member 1 0 3 ulong 64 320 0 0 @18"]),
                                                "CR008"),
    "record released before its child": (header() + block(0, record_release(), "present 3 @19 1 2") +
                                         block(1, child_release(), "edges 2") + block(2, [], "return"), "CR003"),
    "child released twice": (destroy(child=child_release() + child_release(at=23, loan=4)), "CR001"),
    "child never released": (destroy(child=[]), "CR003"),
    "record never released": (destroy(record=[]), "CR004"),
    "null child released without a test": (destroy(guarded=False), "CR001"),
    "record released with a wrong size": (destroy(record=record_release(size=40)), "CR008"),
    "child released with a literal size": (destroy(child=load(4) + ["define_int 32 @21", "define_int 0 @21",
                                                                    "release_sized 3 0 1 3 1 4 @21"]), "CR008"),
    "child released through other storage": (destroy(child=child_release(via=6)), "CR006"),
    "descriptor load claiming other storage": (destroy(child=load(4, claim=6) + child_release()[3:]), "CR006"),
    "child released while the record is lent": (destroy(before=["shared 1 5 @18"], after=["end 5 @23"]), "CR003"),
    "member read after record release": (destroy(after=["shared 1 4 @24", "load_member 4 0 2 ulong 64 256 @24",
                                                        "end 4 @24"]), "CR001"),
    # Entry declarations that break the contract's shape: unsupported in both engines.
    "record extent symbol differs from the record size": (destroy(record=record_release(),
                                                                  extra=["extent_literal 7 40"], entry="1 0 7 8",
                                                                  slots=["slot 7 symbol"]), "unsupported"),
    "alignment below the record alignment": (destroy(entry="1 0 2 4"), "unsupported"),
    "alignment not a power of two": (destroy(entry="1 0 2 24"), "unsupported"),
    "descriptor member references other storage": (destroy(descriptor="0 6", instances=("0", "6")), "unsupported"),
    "descriptor premise on an integer member": (destroy(descriptor="2 0"), "unsupported"),
    "extent member is not unsigned size width": (destroy(layout="typed_record 0 48 8 64 desc:64:16:8 own:64:24:8 "
                                                                "ulong:64:32:8 long:64:40:8"), "unsupported"),
    "entry child is not an owned field": (destroy(owned="3 0 2"), "unsupported"),
    "entry record outside a consumed shape": (destroy().replace("aggregate_drop", "aggregate_storage"), "unsupported"),
    "entry instance differs from the shape's family": (destroy(drop="1 6 3", instances=("0", "6")), "unsupported"),
    "provider returns a scalar": (destroy().replace("  return\n", "  return_int 0\n"), "unsupported"),
    "provider acquires": (header() + block(0, ["allocator_require 0 0 @9"], "try_alloc_sized 3 0 2 field 1 0 1 @9 1 1") +
                          block(1, [], "return"), "unsupported"),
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
    for name, (text, expected) in cases.items():
        if opts.only and opts.only not in name:
            continue
        native, replay = kernel(text), lean(text)
        lean_expected = {"accepted": "accepted", "unsupported": "unsupported"}.get(expected, "rejected")
        ok = native == expected and replay == lean_expected
        print(f"{'ok  ' if ok else 'FAIL'} {name}: kernel {native}, Lean {replay}")
        if not ok:
            failed.append(name)
    if failed:
        raise SystemExit(f"{len(failed)} consumed-record graph checks failed: " + ", ".join(failed))
    print(f"{len(cases)} consumed-record graphs judged identically by the kernel and Lean")
