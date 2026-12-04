"""D3b graphs: allocator-descriptor members of typed records.

A descriptor member's cell holds a reference to descriptor storage (an allocator
slot). A load names the storage it claims the member references, and both
engines check the claim; the designation used afterwards is that storage's,
under the existing allocator-instance semantics. Each hand-written graph is
judged by the native kernel and by independent Lean replay, which must agree
with each other and with the expected verdict. Several cases (wrong claims,
loan conflicts, kind misuse) have no counterpart in the admitted source subset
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
opts = cli.parse_args()
root = Path(__file__).resolve().parents[3]
sys.path.insert(0, str(root / "src/contracts"))

# struct holder { PoolAllocator *alloc; int value; PoolAllocator *backup; void *opaque; } on LP64.
RECORD = "typed_record 0 32 8 64 desc:64:0:8 int:32:8:4 desc:64:16:8 ptr:64:24:8"
ALLOC, BACKUP = ("0", "0"), ("2", "128")  # member ordinal, bit offset


def header(instances=True):
    rows = ["crust-ir 1", "scalar_function int 32", RECORD, "allocator_alignment 0 16"]
    if instances:
        rows += ["allocator_instance 0", "allocator_instance 1"]
    rows += ["size_bits 64", "extent_literal 3 32", "extent_literal 7 8",
             "slot 0 allocator", "slot 1 allocator", "slot 2 owner", "slot 3 symbol",
             "slot 4 loan", "slot 5 loan", "slot 6 owner", "slot 7 symbol"]
    return "\n".join(rows) + "\n"


class Body:
    def __init__(self, block):
        self.block, self.lines = block, []

    def raw(self, line):
        self.lines.append(line)

    def store(self, storage, member=ALLOC, owner=2):
        self.raw(f"store_descriptor {owner} 0 {member[0]} {member[1]} {storage} @20")

    def load(self, claim, member=ALLOC, loan=4):
        self.raw(f"shared 2 {loan} @21")
        self.raw(f"load_descriptor {loan} 0 {member[0]} {member[1]} {claim} @21")
        self.raw(f"end {loan} @21")

    def release(self, via, owner=2, size=32, at=30):
        k = len(self.lines)
        self.raw(f"define_int {size} @{at}")
        self.raw(f"define_int 0 @{at}")
        self.raw(f"release_sized {owner} {via} {self.block} {k} {self.block} {k+1} @{at}")

    def text(self):
        return f"block {self.block}\n" + "".join(f"  {l}\n" for l in self.lines)


ENTRY = ("block 0\n  allocator_require 0 0 @5\n  try_alloc_sized 2 0 3 @5 1 1\n"
         "block 1\n  present 2 @6 3 2\nblock 2\n  return_int 0\n")


def single(fill, instances=True):
    b = Body(3)
    fill(b)
    b.raw("return_int 1")
    text = header(instances) + ENTRY + b.text()
    return text if instances else text.replace("  allocator_require 0 0 @5\n", "")


def second(before, inside, after, null_arm=lambda b: None, via=1):
    """r is live; acquire s (owner 6, 8 bytes) through `via`; one arm per outcome."""
    b3 = Body(3)
    before(b3)
    b3.raw(f"allocator_require {via} {via} @40")
    b3.raw(f"try_alloc_sized 6 {via} 7 @40 4 4")
    b4 = Body(4)
    b4.raw("present 6 @41 5 6")
    b5 = Body(5)
    inside(b5)
    b5.release(via, owner=6, size=8, at=42)
    b5.raw("edges 7")
    b6 = Body(6)
    null_arm(b6)
    b6.raw("edges 7")
    b7 = Body(7)
    after(b7)
    b7.raw("return_int 1")
    return header() + ENTRY + "".join(b.text() for b in (b3, b4, b5, b6, b7))


def reacquire(before, after):
    b3 = Body(3)
    before(b3)
    b3.release(0)
    b3.raw("allocator_require 0 0 @50")
    b3.raw("try_alloc_sized 2 0 3 @50 4 4")
    b4 = Body(4)
    b4.raw("present 2 @51 5 6")
    b5 = Body(5)
    after(b5)
    b5.raw("return_int 1")
    b6 = Body(6)
    b6.raw("return_int 2")
    return header() + ENTRY + "".join(b.text() for b in (b3, b4, b5, b6))


cases = {
    # Store and load of one designation; release through the loaded storage.
    "store, load and release through the member": (single(lambda b: (b.store(0), b.load(0), b.release(0))), "accepted"),
    "member designates the other instance": (second(lambda b: (b.store(1), b.load(1)), lambda b: None,
                                                    lambda b: b.release(0)), "accepted"),
    "reference copied out before overwrite": (single(lambda b: (b.store(0), b.load(0), b.store(1), b.release(0))),
                                              "accepted"),
    "reference copied out before record release": (second(lambda b: (b.store(1), b.load(1), b.release(0)),
                                                          lambda b: None, lambda b: None), "accepted"),
    "overwrite restored before use": (single(lambda b: (b.store(1), b.store(0), b.load(0), b.release(0))), "accepted"),
    "reacquisition stores again": (reacquire(lambda b: b.store(0), lambda b: (b.store(0), b.load(0), b.release(0))),
                                   "accepted"),
    # Field evidence: initialization, lifetime and exact reference.
    "uninitialized descriptor member": (single(lambda b: (b.load(0), b.release(0))), "CR008"),
    "claim names other storage": (single(lambda b: (b.store(0), b.load(1), b.release(0))), "CR006"),
    "sibling member read with the other's claim": (single(lambda b: (b.store(0), b.store(1, BACKUP), b.load(0, BACKUP),
                                                                     b.release(0))), "CR006"),
    "overwrite before release": (single(lambda b: (b.store(0), b.store(1), b.load(1), b.release(1))), "CR006"),
    "member initialized on one outcome only": (second(lambda b: None, lambda b: b.store(0),
                                                      lambda b: (b.load(0), b.release(0)), via=0), "CR008"),
    "stale member after reacquisition": (reacquire(lambda b: b.store(0), lambda b: (b.load(0), b.release(0))),
                                         "CR008"),
    # Authority is unchanged: a member confers no access to its record.
    "read after record release": (single(lambda b: (b.store(0), b.release(0), b.load(0))), "CR001"),
    "store after record release": (single(lambda b: (b.release(0), b.store(0))), "CR008"),
    "store through a shared loan": (single(lambda b: (b.raw("shared 2 4 @19"), b.store(0, owner=4),
                                                      b.raw("end 4 @19"), b.release(0))), "CR003"),
    "store while a reader is live": (single(lambda b: (b.store(0), b.raw("shared 2 5 @19"), b.store(1),
                                                       b.raw("end 5 @19"), b.release(0))), "CR003"),
    # No identity from other kinds or other slots; nothing outside the profile.
    "pointer store into a descriptor member": (single(lambda b: (b.raw("store_pointer 2 0 0 0 null @20"),
                                                                 b.release(0))), "unsupported"),
    "pointer test of a descriptor member": (single(lambda b: (b.store(0), b.raw("shared 2 4 @21"),
                                                              b.raw("test_pointer 4 0 0 0 @21"), b.raw("end 4 @21"),
                                                              b.release(0))), "unsupported"),
    "descriptor load of an opaque pointer member": (single(lambda b: (b.raw("store_pointer 2 0 3 192 null @20"),
                                                                      b.load(0, ("3", "192")), b.release(0))),
                                                    "unsupported"),
    "integer store into a descriptor member": (single(lambda b: (b.raw("define_int 0 @20"),
                                                                 b.raw("store_member 2 0 0 int 32 0 3 0 @20"),
                                                                 b.release(0))), "unsupported"),
    "descriptor store of a non-allocator slot": (single(lambda b: (b.store(6), b.release(0))), "unsupported"),
    "load claiming a non-allocator slot": (single(lambda b: (b.store(0), b.load(6), b.release(0))), "unsupported"),
    "descriptor members outside the instance profile": (single(lambda b: (b.store(0), b.raw("destroy_with 2 0 @30")),
                                                               instances=False), "unsupported"),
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
        native, replay = kernel(text), lean(text)
        lean_expected = {"accepted": "accepted", "unsupported": "unsupported"}.get(expected, "rejected")
        ok = native == expected and replay == lean_expected
        print(f"{'ok  ' if ok else 'FAIL'} {name}: kernel {native}, Lean {replay}")
        if not ok:
            failed.append(name)
    if failed:
        raise SystemExit(f"{len(failed)} D3b graph checks failed: " + ", ".join(failed))
    print(f"{len(cases)} D3b graphs judged identically by the kernel and Lean")
