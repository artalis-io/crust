"""D3a graphs: typed records inside allocator-instance allocations.

Each hand-written graph is judged by the native kernel and by independent Lean
invocation replay, which must agree with each other and with the expected
verdict (accepted / CRnnn-and-rejected / unsupported). For accepted single-path
graphs Lean also derives the returned value. These are hand-written
qualification graphs: some cases (loan conflicts, premises on other instances)
have no counterpart in the admitted source subset, and are reported as
graph-level capability only. They are not production evidence.
"""
import argparse
import json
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

# struct node { int id; long weight; const char *label; struct node *next; } on LP64.
RECORD = "typed_record 0 32 8 64 int:32:0:4 long:64:8:8 ptr:64:16:8 ptr:64:24:8"
INT, LONG = "0 int 32 0", "1 long 64 64"


def header(record=RECORD, alignment="allocator_alignment 0 16", extent=32, second=False):
    rows = ["crust-ir 1", "scalar_function int 32", record]
    if alignment:
        rows.append(alignment)
    rows.append("allocator_instance 0")
    if second:
        rows.append("allocator_instance 4")
    rows += ["size_bits 64", f"extent_literal 2 {extent}", "extent_literal 5 24",
             "slot 0 allocator", "slot 1 owner", "slot 2 symbol", "slot 3 loan", "slot 4 allocator", "slot 5 symbol"]
    return "\n".join(rows) + "\n"


class Body:
    def __init__(self, block):
        self.block, self.lines = block, []

    def define(self, value, at=20):
        self.lines.append(f"define_int {value} @{at}")
        return (self.block, len(self.lines) - 1)

    def put(self, value, member):
        site = self.define(value)
        self.lines.append(f"store_member 1 0 {member} {site[0]} {site[1]} @21")

    def pointer(self, ordinal, bits, value):
        self.lines.append(f"store_pointer 1 0 {ordinal} {bits} {value} @22")

    def load(self, member, loan=3):
        self.lines += [f"shared 1 {loan} @23", f"load_member {loan} 0 {member} @23"]
        site = (self.block, len(self.lines) - 1)
        self.lines.append(f"end {loan} @23")
        return site

    def test(self, ordinal, bits, loan=3):
        self.lines += [f"shared 1 {loan} @24", f"test_pointer {loan} 0 {ordinal} {bits} @24"]
        site = (self.block, len(self.lines) - 1)
        self.lines.append(f"end {loan} @24")
        return site

    def release(self, via=0, size=32, at=30):
        size_site = self.define(size, at)
        base_site = self.define(0, at)
        self.lines.append(f"release_sized 1 {via} {size_site[0]} {size_site[1]} {base_site[0]} {base_site[1]} @{at}")

    def raw(self, line):
        self.lines.append(line)

    def text(self):
        return f"block {self.block}\n" + "".join(f"  {l}\n" for l in self.lines)


def entry(instance=0):
    return (f"block 0\n  allocator_require 0 {instance} @5\n  try_alloc_sized 1 {instance} 2 @5 1 1\n"
            "block 1\n  present 1 @6 3 2\nblock 2\n  define_int 0 @7\n  return_value 2 0\n")


def single(fill, release=True, **head):
    b = Body(3)
    result = fill(b)
    if release:
        b.release(**({} if release is True else release))
    b.raw(f"return_value {result[0]} {result[1]}" if result else "return_int 1")
    return header(**{k: v for k, v in head.items() if k != "instance"}) + entry(head.get("instance", 0)) + b.text()


def reacquire(before, after):
    b3 = Body(3)
    before(b3)
    b3.release()
    b3.raw("allocator_require 0 0 @40")
    b3.raw("try_alloc_sized 1 0 2 @40 4 4")
    b4 = Body(4)
    b4.raw("present 1 @41 5 6")
    b5 = Body(5)
    result = after(b5)
    b5.release()
    b5.raw(f"return_value {result[0]} {result[1]}")
    b6 = Body(6)
    b6.raw("return_int 2")
    return header() + entry() + "".join(b.text() for b in (b3, b4, b5, b6))


def mixed(b):
    b.pointer(3, 192, "null")
    b.pointer(2, 128, "nonnull")
    b.put(5, LONG)
    b.put(3, INT)
    return b.load(INT)


cases = {
    "mixed members, out of order, custom allocator": (single(mixed), "accepted", 3),
    "pointer member test": (single(lambda b: (b.pointer(2, 128, "nonnull"), b.test(2, 128))[1]), "accepted", 1),
    "reacquisition initialized again": (reacquire(lambda b: b.put(1, INT), lambda b: (b.put(4, INT), b.load(INT))[1]),
                                        "accepted", None),
    "premise on the acquiring instance of two": (single(mixed, second=True), "accepted", 3),
    # Alignment and extent evidence are required for typed access.
    "no alignment premise": (single(mixed, alignment=None), "CR008", None),
    "alignment premise below the record's": (single(mixed, alignment="allocator_alignment 0 4"), "CR008", None),
    "premise only on another instance": (single(mixed, alignment="allocator_alignment 4 16", second=True)
                                         .replace("allocator_require 0 0 @5", "allocator_require 0 0 @5"),
                                         "unsupported", None),
    "allocation shorter than the record": (single(mixed, extent=16, release={"size": 16}), "CR008", None),
    # Release obligations of the instance profile are unchanged.
    "release through another instance": (single(mixed, second=True, release={"via": 4}), "CR006", None),
    "release with another size": (single(mixed, release={"size": 24}), "CR008", None),
    # Initialization, lifetime and authority.
    "uninitialized member read": (single(lambda b: (b.put(5, LONG), b.load(INT))[1]), "CR008", None),
    "uninitialized pointer test": (single(lambda b: (b.put(5, LONG), b.test(2, 128))[1]), "CR008", None),
    "stale member after reacquisition": (reacquire(lambda b: b.put(1, INT), lambda b: b.load(INT)), "CR008", None),
    "store while a reader is live": (single(lambda b: (b.put(1, INT), b.raw("shared 1 3 @25"), b.put(2, INT),
                                                       b.raw("end 3 @25"))[2]), "CR003", None),
    "read after release": (single(lambda b: (b.put(1, INT), b.release(), b.load(INT))[2], release=False),
                           "CR001", None),
    "store after release": (single(lambda b: (b.release(), b.put(1, INT))[1], release=False), "CR008", None),
    # Compatibility conditions: premises bind only declared, acquiring instances.
    "premise on a non-instance allocator": (single(mixed, alignment="allocator_alignment 4 16"), "unsupported", None),
    "premise on an instance that never acquires": (single(mixed, alignment="allocator_alignment 0 16\n"
                                                          "allocator_alignment 4 16", second=True),
                                                   "unsupported", None),
    "member kind differs from the declaration": (single(lambda b: (b.put(5, "1 int 32 64"), b.load(INT))[1]),
                                                 "unsupported", None),
}


def kernel(text):
    run = subprocess.run([opts.kernel], input=text, capture_output=True, text=True, timeout=30)
    if run.returncode == 0:
        return "accepted"
    code = (run.stderr.split() or ["error"])[0]
    return "unsupported" if code in ("CR900", "CR902") else code


VALUE = """import ResourceCFG
open CRust.ResourceCFG
private def returned (source : String) : Option Int := do
  let p ← decodeFunctionGraph source
  let s := initialStore p
  let start : ExecutionPoint := ⟨0,0,s,AllocationHistory.entry s (fun _ => none),[],0⟩
  let first ← nextPoint p start 0
  let rec finish : Nat → ExecutionPoint → Option Int
    | 0, _ => none
    | fuel+1, q => do
      if let some (_,r) := evaluateReturnAt p q [] then return r.value.z
      let [next] ← allNextPoints p q | none
      finish fuel next
  finish (p.blocks.length+1) first
"""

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

    failed, values = [], []
    for name, (text, expected, value) in cases.items():
        native, replay = kernel(text), lean(text)
        lean_expected = {"accepted": "accepted", "unsupported": "unsupported"}.get(expected, "rejected")
        ok = native == expected and replay == lean_expected
        print(f"{'ok  ' if ok else 'FAIL'} {name}: kernel {native}, Lean {replay}")
        if not ok:
            failed.append(name)
        if value is not None:
            values.append((name, text, value))
    checks = Path(work) / "Values.lean"
    checks.write_text(VALUE + "".join(f"#guard returned {json.dumps(t)} = some {v}\n" for _, t, v in values))
    run = subprocess.run([opts.lean, checks], cwd=work, env=env, capture_output=True, text=True, timeout=600)
    print(f"{'ok  ' if run.returncode == 0 else 'FAIL'} Lean-derived return values of {len(values)} accepted graphs")
    if run.returncode:
        print(run.stdout[-2000:], run.stderr[-2000:])
        failed.append("return values")
    if failed:
        raise SystemExit(f"{len(failed)} D3a graph checks failed: " + ", ".join(failed))
    print(f"{len(cases)} D3a graphs judged identically by the kernel and Lean; {len(values)} returned values derived in Lean")
