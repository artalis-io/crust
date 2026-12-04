"""D1 typed-record graphs: mixed integer and data-pointer members.

Each hand-written graph is judged by the native kernel and by independent Lean
invocation replay. The two must agree with each other and with the expected
verdict:

  accepted        kernel exit 0           Lean "accepted"
  CRnnn (n<900)   kernel rejects with it  Lean "rejected"
  unsupported     kernel CR900            Lean "unsupported"

For accepted single-path graphs, Lean also derives the returned value on the
successful allocation path from the executed cells, and it must equal the
expected value. These are hand-written qualification graphs, not production
evidence.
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

# struct { int a; /* 4 bytes padding */ long b; void *p; } on LP64.
MIXED = "typed_record 0 24 8 64 int:32:0:4 long:64:8:8 ptr:64:16:8"
# struct { int a; int b; char *p; } on LP64: two same-typed members.
TWIN = "typed_record 0 16 8 64 int:32:0:4 int:32:4:4 ptr:64:8:8"
# struct { unsigned u; int a; } on LP64.
UNSIGNED = "typed_record 0 8 4 64 uint:32:0:4 int:32:4:4"
INT, LONG, PTR = ("0 int 32 0", "1 long 64 64", "2")


class Body:
    """Instructions of one block, with definition sites resolved by index."""

    def __init__(self, block):
        self.block, self.lines = block, []

    def define(self, value, at=20):
        self.lines.append(f"define_int {value} @{at}")
        return (self.block, len(self.lines) - 1)

    def store(self, member, site, slot=1, at=21):
        self.lines.append(f"store_member {slot} 0 {member} {site[0]} {site[1]} @{at}")

    def put(self, value, member, slot=1):
        self.store(member, self.define(value), slot)

    def pointer(self, ordinal, offset_bits, value, slot=1, at=22):
        self.lines.append(f"store_pointer {slot} 0 {ordinal} {offset_bits} {value} @{at}")

    def load(self, member, loan=3, owner=1, at=23):
        self.lines.append(f"shared {owner} {loan} @{at}")
        self.lines.append(f"load_member {loan} 0 {member} @{at}")
        site = (self.block, len(self.lines) - 1)
        self.lines.append(f"end {loan} @{at}")
        return site

    def test(self, ordinal, offset_bits, loan=4, owner=1, at=24):
        self.lines.append(f"shared {owner} {loan} @{at}")
        self.lines.append(f"test_pointer {loan} 0 {ordinal} {offset_bits} @{at}")
        site = (self.block, len(self.lines) - 1)
        self.lines.append(f"end {loan} @{at}")
        return site

    def raw(self, line):
        self.lines.append(line)

    def text(self):
        return f"block {self.block}\n" + "".join(f"  {l}\n" for l in self.lines)


def header(layout, extent=24, alignment=16, extra_slots=""):
    return ("crust-ir 1\nscalar_function int 32\n" + layout + "\n" +
            (f"allocator_alignment 0 {alignment}\n" if alignment else "") +
            f"size_bits 64\nextent_literal 2 {extent}\n"
            "slot 0 allocator\nslot 1 owner\nslot 2 symbol\nslot 3 loan\nslot 4 loan\nslot 5 owner\n" + extra_slots)


ENTRY = ("block 0\n  try_alloc_sized 1 0 2 @10 1 1\nblock 1\n  present 1 @11 3 2\n"
         "block 2\n  define_int 0 @12\n  return_value 2 0\n")


def single(fill, layout=MIXED, **head):
    """Allocate r, run `fill` on the non-null path, release r, return its result."""
    b = Body(3)
    result = fill(b)
    b.raw("destroy_with 1 0 @30")
    b.raw(f"return_value {result[0]} {result[1]}" if result else "return_int 1")
    return header(layout, **head) + ENTRY + b.text()


def rel(fill, layout=MIXED, **head):
    """As `single`, but `fill` releases r itself (it may access r afterwards)."""
    b = Body(3)
    result = fill(b)
    b.raw(f"return_value {result[0]} {result[1]}" if result else "return_int 1")
    return header(layout, **head) + ENTRY + b.text()


def conditional(on_success, on_failure, after, layout=MIXED):
    """r is live; allocate s; run one arm per outcome of s; join; run `after`."""
    b3 = Body(3)
    b3.raw("try_alloc_sized 5 0 2 @13 4 4")
    b4 = Body(4)
    b4.raw("present 5 @14 5 6")
    b5 = Body(5)
    on_success(b5)
    b5.raw("destroy_with 5 0 @15")
    b5.raw("edges 7")
    b6 = Body(6)
    on_failure(b6)
    b6.raw("edges 7")
    b7 = Body(7)
    result = after(b7)
    b7.raw("destroy_with 1 0 @30")
    b7.raw(f"return_value {result[0]} {result[1]}" if result else "return_int 1")
    return header(layout) + ENTRY + "".join(x.text() for x in (b3, b4, b5, b6, b7))


def reacquire(before, after):
    """r is filled, released and reallocated into the same owner slot."""
    b3 = Body(3)
    before(b3)
    b3.raw("destroy_with 1 0 @16")
    b3.raw("try_alloc_sized 1 0 2 @17 4 4")
    b4 = Body(4)
    b4.raw("present 1 @18 5 6")
    b5 = Body(5)
    result = after(b5)
    b5.raw("destroy_with 1 0 @30")
    b5.raw(f"return_value {result[0]} {result[1]}" if result else "return_int 1")
    b6 = Body(6)
    b6.raw("return_int 2")
    return header(MIXED) + ENTRY + "".join(x.text() for x in (b3, b4, b5, b6))


def out_of_order(b):
    b.pointer(2, 128, "null")
    b.put(5, LONG)
    b.put(7, INT)
    return b.load(INT)


def same_type_siblings(b):
    b.put(9, "1 int 32 32")
    b.put(7, "0 int 32 0")
    return b.load("1 int 32 32")


def overwrite(b):
    b.put(7, INT)
    b.pointer(2, 128, "null")
    b.put(5, LONG)
    b.put(9, INT)
    b.pointer(2, 128, "nonnull")
    first = b.load(INT)
    b.store("1 long 64 64", first)
    return b.test(2, 128)


cases = {
    # name: (graph, expected verdict, expected return on the successful path or None)
    "out-of-order members across padding": (single(out_of_order), "accepted", 7),
    "partially initialized record released": (single(lambda b: (b.put(7, INT), b.load(INT))[1]), "accepted", 7),
    "nullable member stored null": (single(lambda b: (b.pointer(2, 128, "null"), b.test(2, 128))[1]), "accepted", 0),
    "nullable member stored non-null": (single(lambda b: (b.pointer(2, 128, "nonnull"), b.test(2, 128))[1]),
                                        "accepted", 1),
    "overwrite keeps the last value of each member": (single(overwrite), "accepted", 1),
    "same-typed siblings stay distinct": (single(same_type_siblings, layout=TWIN, extent=16), "accepted", 9),
    "value-preserving unsigned store": (single(lambda b: (b.put(41, "0 uint 32 0"), b.put(3, "1 int 32 32"),
                                                          b.load("1 int 32 32"))[2],
                                               layout=UNSIGNED, extent=8, alignment=8), "accepted", 3),
    "both arms initialize before the join": (conditional(lambda b: b.put(1, INT), lambda b: b.put(2, INT),
                                                         lambda b: b.load(INT)), "accepted", None),
    "fresh lifetime initialized again after reuse": (reacquire(lambda b: b.put(7, INT),
                                                               lambda b: (b.put(8, INT), b.load(INT))[1]),
                                                     "accepted", None),
    # Initialization evidence is required, per member and per lifetime.
    "uninitialized member read": (single(lambda b: (b.put(5, LONG), b.load(INT))[1]), "CR008", None),
    "uninitialized pointer member test": (single(lambda b: (b.put(7, INT), b.test(2, 128))[1]), "CR008", None),
    "pointer initialized, integer sibling not": (single(lambda b: (b.pointer(2, 128, "null"), b.load(INT))[1]),
                                                 "CR008", None),
    "one arm leaves the member uninitialized": (conditional(lambda b: b.put(1, INT), lambda b: None,
                                                            lambda b: b.load(INT)), "CR008", None),
    "stale member after reuse of the same owner slot": (reacquire(lambda b: b.put(7, INT), lambda b: b.load(INT)),
                                                        "CR008", None),
    "stale pointer member after reuse": (reacquire(lambda b: b.pointer(2, 128, "nonnull"),
                                                   lambda b: b.test(2, 128)), "CR008", None),
    "member of a second record is not the first's": (conditional(lambda b: b.put(1, INT, slot=5), lambda b: None,
                                                                 lambda b: b.load(INT)), "CR008", None),
    # Access authority is unchanged: initialization grants none.
    "read after release": (rel(lambda b: (b.put(7, INT), b.raw("destroy_with 1 0 @25"), b.load(INT))[2]),
                           "CR001", None),
    "store after release": (rel(lambda b: (b.raw("destroy_with 1 0 @25"), b.put(7, INT))[1]), "CR008", None),
    "pointer store after release": (rel(lambda b: (b.raw("destroy_with 1 0 @25"),
                                                   b.pointer(2, 128, "null"))[1]), "CR008", None),
    "store through a shared loan": (single(lambda b: (b.raw("shared 1 3 @20"), b.put(7, INT, slot=3),
                                                      b.raw("end 3 @21"))[1]), "CR003", None),
    "pointer store through a shared loan": (single(lambda b: (b.raw("shared 1 3 @20"),
                                                              b.pointer(2, 128, "null", slot=3),
                                                              b.raw("end 3 @21"))[1]), "CR003", None),
    "store while a reader is live": (single(lambda b: (b.put(1, INT), b.raw("shared 1 3 @20"), b.put(7, INT),
                                                       b.raw("end 3 @21"))[2]), "CR003", None),
    "unsigned store that would wrap": (single(lambda b: (b.put(-1, "0 uint 32 0"), b.put(3, "1 int 32 32"),
                                                         b.load("1 int 32 32"))[2],
                                              layout=UNSIGNED, extent=8, alignment=8), "CR008", None),
    "record larger than the allocation": (single(lambda b: (b.put(7, INT), b.load(INT))[1], extent=16), "CR008", None),
    "allocator alignment below the record's": (single(lambda b: (b.put(7, INT), b.load(INT))[1], alignment=4),
                                               "CR008", None),
    # Kind and layout errors are unsupported in both engines.
    "integer store into a pointer member": (single(lambda b: (b.put(7, "2 long 64 128"), b.load(INT))[1]),
                                            "unsupported", None),
    "pointer test of an integer member": (single(lambda b: (b.put(7, INT), b.test(0, 0))[1]), "unsupported", None),
    "member type differs from the declaration": (single(lambda b: (b.put(7, "0 long 64 0"), b.load(INT))[1]),
                                                 "unsupported", None),
    "member offset differs from the declaration": (single(lambda b: (b.put(7, "0 int 32 32"), b.load(INT))[1]),
                                                   "unsupported", None),
    "overlapping members": (single(lambda b: (b.put(7, INT), b.load(INT))[1],
                                   layout="typed_record 0 24 8 64 int:32:0:4 long:64:2:8 ptr:64:16:8"),
                            "unsupported", None),
    "misaligned member": (single(lambda b: (b.put(7, INT), b.load(INT))[1],
                                 layout="typed_record 0 24 8 64 int:32:0:4 long:64:4:8 ptr:64:16:8"),
                          "unsupported", None),
    "member beyond the record": (single(lambda b: (b.put(7, INT), b.load(INT))[1],
                                        layout="typed_record 0 24 8 64 int:32:0:4 long:64:8:8 ptr:64:24:8"),
                                 "unsupported", None),
    "record alignment below a member's": (single(lambda b: (b.put(7, INT), b.load(INT))[1],
                                                 layout="typed_record 0 24 4 64 int:32:0:4 long:64:8:8 ptr:64:16:8"),
                                          "unsupported", None),
    "pointer width differs from the target": (single(lambda b: (b.put(7, INT), b.load(INT))[1],
                                                     layout="typed_record 0 24 8 64 int:32:0:4 long:64:8:8 ptr:32:16:8"),
                                              "unsupported", None),
    "load without a loan": (single(lambda b: (b.raw("load_member 1 0 0 int 32 0 @23"),
                                              (3, 0))[1]), "unsupported", None),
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
    checks.write_text(VALUE + "".join(f"#guard returned {json.dumps(text)} = some {value}\n"
                                      for _, text, value in values))
    run = subprocess.run([opts.lean, checks], cwd=work, env=env, capture_output=True, text=True, timeout=600)
    print(f"{'ok  ' if run.returncode == 0 else 'FAIL'} Lean-derived return values of {len(values)} accepted graphs")
    if run.returncode:
        print(run.stdout[-2000:], run.stderr[-2000:])
        failed.append("return values")
    if failed:
        raise SystemExit(f"{len(failed)} typed-record checks failed: " + ", ".join(failed))
    print(f"{len(cases)} typed-record graphs judged identically by the kernel and Lean; "
          f"{len(values)} returned values derived in Lean")
