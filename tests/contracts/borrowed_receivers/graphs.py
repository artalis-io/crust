"""Borrowed-receiver provider graphs (entry premises E1, E2, E4-E7; E3 a loan).

A borrowed-receiver provider is lent one live typed record from a premised
allocator instance, with its descriptor member and a (nullable) owned child
related to an extent member. The caller keeps ownership. Every return must give
the record back in its entry lifetime with the entry invariant re-established;
a shared receiver admits reads only and must leave every cell unchanged. Each
hand-written graph is judged by the native kernel and by independent Lean
replay (over every premised entry state), which must agree with each other and
with the expected verdict. Not production evidence.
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
cli.add_argument("--only", help="run the cases whose name contains this text")
opts = cli.parse_args()
root = Path(__file__).resolve().parents[3]
sys.path.insert(0, str(root / "src/contracts"))

# typedef struct { struct vbase base; PoolAllocator *alloc; char *data; size_t len; size_t cap; } PoolBuf;
# on LP64: base (16 bytes) is unmodeled; members alloc 0, data 1, len 2, cap 3.
RECORD = "typed_record 0 48 8 64 desc:64:16:8 own:64:24:8 ulong:64:32:8 ulong:64:40:8"
CAP, LEN = "member 0 3 ulong 64 320", "member 0 2 ulong 64 256"


def header(layout=RECORD, entry_child="3 3 nullable", entry="1 0 2 8", descriptor="0 0", owned="3 0 1",
           drop="1 0 3", extra=(), instances=("0",), slots=(), mode="exclusive", shape="aggregate_borrow"):
    rows = ["crust-ir 1", "scalar_function void 32", layout, f"{shape} {drop}"]
    rows += [f"owned_field {owned}"] if owned else []
    rows += [f"entry_record {entry}"]
    rows += [f"entry_descriptor {descriptor}"] if descriptor else []
    rows += [f"entry_child {entry_child}"] if entry_child else []
    rows += [f"receiver {mode}"] if mode else []
    rows += [f"allocator_instance {i}" for i in instances] + list(extra)
    rows += ["size_bits 64", "extent_literal 2 48", "slot 0 allocator", "slot 1 owner", "slot 2 symbol",
             "slot 3 owner", "slot 4 loan", "slot 5 loan", "slot 6 allocator", *slots]
    return "\n".join(rows) + "\n"


def body(*blocks, **kw):
    return header(**kw) + "".join(blocks)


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


def store_len(at=0):
    """b->len = 0, defined by instruction `at` of block 0."""
    return ["define_int 0 @18", f"store_member 1 0 2 ulong 64 256 0 {at} @18"]


STORE_LEN = store_len()
STORE_CAP = ["define_int 16 @18", "store_member 1 0 3 ulong 64 320 0 0 @18"]
# A read of the descriptor member (established by E4); the owned member is tested by `present`.
READS = load(4)
# The extent member holds K by E6, but the instance route carries it as the relation, not as an
# initialized typed cell: a typed load of it is refused (incompleteness, increment 2).
READ_CAP = ["shared 1 5 @21", "load_member 5 0 3 ulong 64 320 @21", "end 5 @21"]
# The length member is not premised initialized at entry (E1-E7 say nothing of it).
READ_LEN = ["shared 1 5 @21", "load_member 5 0 2 ulong 64 256 @21", "end 5 @21"]


def guarded(then, other=(), **kw):
    """if (b->data) { then } else { other }; return."""
    return body(block(0, [], "present 3 @19 1 2"), block(1, list(then), "return"), block(2, list(other), "return"), **kw)


cases = {
    # Preservation (accepted by both engines, over the null and the live child).
    "exclusive: (void)self": (body(block(0, [], "return")), "accepted"),
    "shared: (void)self": (body(block(0, [], "return"), mode="shared"), "accepted"),
    "shared: descriptor read": (body(block(0, READS, "return"), mode="shared"), "accepted"),
    "shared: null test, both returns": (guarded([], mode="shared"), "accepted"),
    "live child premise: (void)self": (body(block(0, [], "return"), entry_child="3 3 live"), "accepted"),
    # Authorized mutation through an exclusive receiver.
    "exclusive: store to the length member": (body(block(0, STORE_LEN, "return")), "accepted"),
    "exclusive: reads then a store": (body(block(0, READS + store_len(len(READS)), "return")), "accepted"),
    "exclusive: store then read the stored member": (body(block(0, STORE_LEN + READ_LEN, "return")), "accepted"),
    # Missing field initialization: a member the entry does not establish cannot be read.
    "shared: read of an unestablished member": (body(block(0, READ_LEN, "return"), mode="shared"), "CR008"),
    "exclusive: read of an unestablished member": (body(block(0, READ_LEN, "return")), "CR008"),
    "shared: typed load of the extent member (not an entry cell)": (body(block(0, READ_CAP, "return"), mode="shared"),
                                                                    "CR008"),
    # Unauthorized mutation through a shared receiver: outside its permission.
    "shared: store to the length member": (body(block(0, STORE_LEN, "return"), mode="shared"), "unsupported"),
    "shared: child release": (guarded(child_release(), mode="shared"), "unsupported"),
    "shared: exclusive loan of the record": (body(block(0, ["exclusive 1 4 @18", "end 4 @18"], "return"), mode="shared"),
                                             "unsupported"),
    # Receiver release or transfer.
    # Receiver release or transfer: outside an exclusive receiver's authority (operation level).
    "receiver released": (guarded(child_release() + record_release(), record_release()), "unsupported"),
    # A move is outside the record-provider profile: no transfer of the receiver is admitted.
    "receiver moved to another owner": (body(block(0, ["move 1 7 @18"], "return"), slots=["slot 7 owner"]),
                                        "unsupported"),
    # Owned child released without restoration (only on the live path).
    "child released, not restored": (guarded(child_release()), "CR007"),
    "child moved out": (guarded(["move 3 7 @18"], slots=["slot 7 owner"]), "unsupported"),
    "child moved out and back": (guarded(["move 3 7 @18", "move 7 3 @18"], slots=["slot 7 owner"]), "unsupported"),
    # Releasing the child is authorized only when the entry admits a null child.
    "live-only entry: child released and member nulled": (
        guarded(child_release() + ["set_null 3 @22"], entry_child="3 3 live"), "unsupported"),
    "nullable entry: child released and member nulled": (guarded(child_release() + ["set_null 3 @22"]), "accepted"),
    # Allocator designation substitution in the body: the descriptor member rewritten.
    # Re-pointing the descriptor member is outside an exclusive receiver's authority, whatever it
    # stores (the allocator designation is the caller's).
    "descriptor member rewritten to other storage": (body(block(0, ["store_descriptor 1 0 0 128 6 @18"], "return")),
                                                     "unsupported"),
    "descriptor member rewritten to the same storage": (body(block(0, ["store_descriptor 1 0 0 128 0 @18"], "return")),
                                                        "unsupported"),
    "pointer store into the owned member": (body(block(0, ["store_pointer 1 0 1 192 null @18"], "return")),
                                            "unsupported"),
    "shared: descriptor member rewritten": (body(block(0, ["store_descriptor 1 0 0 128 0 @18"], "return"), mode="shared"),
                                            "unsupported"),
    # Invalidated extent relation.
    "extent member overwritten": (body(block(0, STORE_CAP, "return")), "CR008"),
    # Outstanding loans at return.
    "record loan outstanding": (body(block(0, ["shared 1 4 @18"], "return")), "CR003"),
    "child loan outstanding": (guarded(["shared 3 4 @18"]), "CR003"),
    # Multiple returns where one violates.
    "one of two returns releases the child": (guarded(child_release(), []), "CR007"),
    "one of two returns releases the record": (guarded([], record_release()), "unsupported"),
    "one of two returns leaves a loan": (guarded(["shared 1 4 @18"], []), "CR003"),
    # Entry declarations that break the contract's shape: unsupported in both engines.
    "receiver mode without a borrow shape": (body(block(0, [], "return"), shape="aggregate_drop"), "unsupported"),
    "borrow shape without a receiver mode": (body(block(0, [], "return"), mode=None), "unsupported"),
    "incorrect receiver identity (entry root differs from the shape root)": (
        body(block(0, [], "return"), entry="3 0 2 8"), "unsupported"),
    "allocator designation substitution (entry instance differs from the shape)": (
        body(block(0, [], "return"), drop="1 6 3", instances=("0", "6")), "unsupported"),
    "descriptor premise references other storage": (body(block(0, [], "return"), descriptor="0 6", instances=("0", "6")),
                                                    "unsupported"),
    "borrowed provider acquires": (body(block(0, ["allocator_require 0 0 @9"], "try_alloc_sized 3 0 2 field 1 0 1 @9 1 1"),
                                        block(1, [], "return")), "unsupported"),
    "borrowed provider returns a scalar": (body(block(0, [], "return_int 0")), "unsupported"),
}


def kernel(text):
    run = subprocess.run([opts.kernel], input=text, capture_output=True, text=True, timeout=30)
    if run.returncode == 0:
        return "accepted"
    code = (run.stderr.split() or ["error"])[0]
    return "unsupported" if code in ("CR900", "CR902") else code


def kernel_exits(text):
    run = subprocess.run([opts.kernel, "--borrow-exits"], input=text, capture_output=True, text=True, timeout=30)
    return run.stdout.splitlines()


# Permanent differential control for a known representational difference: after `move`, the
# native record of the moved allocation keeps its `installed` relation, which Lean clears.
# No admitted profile may expose it. Every graph containing a move must be refused by both
# engines (MOVE_GUARD below and every case here); a profile expansion that admits a move fails
# this harness rather than silently inheriting the difference.
MOVE_GUARD = Path(__file__).resolve().parent / "move_guard"


def strip(value):
    """The native rendering's native-only annotation (as tests/contracts/exported_records/compose_compare.py)."""
    if isinstance(value, dict):
        return {k: strip(v) for k, v in value.items() if k != "native"}
    if isinstance(value, list):
        return [strip(v) for v in value]
    return value


def normalise(lines, allocators):
    """Canonical lines. An allocator slot with no established instance is rendered `n` natively
    and `-` (unbound) by Lean: the same fact, normalised for allocator slots only."""
    out = []
    for line in lines:
        row = strip(json.loads(line))
        if isinstance(row.get("state"), dict):
            row["state"]["slots"] = ["-" if i in allocators and b == "n" else b
                                     for i, b in enumerate(row["state"]["slots"])]
        out.append(json.dumps(row, sort_keys=True))
    return out


def compare_exits(native, replay):
    """Exit states: every return state native reached is one Lean reached, with the same check
    result. An accepted provider's return states are exactly Lean's, and all hold. Native stops at
    its first violation, so a rejected provider's states need only be among Lean's."""
    n_states, l_states = native[:-1], [x for x in replay[:-1] if x != '{"state": "unreached"}']
    if native[-1:] != replay[-1:]:
        return f"exit verdicts differ: {native[-1:]} {replay[-1:]}"
    if not set(n_states) <= set(l_states):
        return f"native exit states not reached by Lean: {sorted(set(n_states) - set(l_states))[:1]}"
    if native[-1] == '{"verdict":"accepted"}' and (set(n_states) != set(l_states) or
                                                   any('"holds": false' in x for x in l_states)):
        return "accepted provider with differing or failing exit states"
    return None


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

    def lean_exits(text):
        path = Path(work) / "graph.ir"
        path.write_text(text)
        run = subprocess.run([opts.lean, "--run", Path(work) / "Run.lean", "borrow-exits", path], cwd=work, env=env,
                             capture_output=True, text=True, timeout=120)
        return run.stdout.splitlines()

    failed = []
    compared = 0
    # The move guard: every case with a move is refused by both engines, and so are the local-call
    # profile's graphs that move an owned child before the call (its baseline is accepted by both).
    for name, (text, expected) in cases.items():
        if any(line.strip().startswith("move ") for line in text.splitlines()) and expected != "unsupported":
            failed.append(f"move guard: {name} is expected to be admitted")
    for path in sorted(MOVE_GUARD.glob("*.ir")):
        want = "accepted" if path.stem.endswith("baseline") else "unsupported"
        text = path.read_text()
        native = subprocess.run([opts.kernel, "--expect-return", "0"], input=text, capture_output=True, text=True,
                                timeout=60)
        native = "accepted" if native.returncode == 0 else "unsupported" if native.returncode == 2 else "rejected"
        replay = lean(text)
        ok = native == replay == want
        print(f"{'ok  ' if ok else 'FAIL'} move guard {path.stem}: kernel {native}, Lean {replay}")
        if not ok:
            failed.append("move guard " + path.stem)
    for name, (text, expected) in cases.items():
        if opts.only and opts.only not in name:
            continue
        native, replay = kernel(text), lean(text)
        lean_expected = {"accepted": "accepted", "unsupported": "unsupported"}.get(expected, "rejected")
        ok = native == expected and replay == lean_expected
        states = ""
        if ok and expected != "unsupported":
            allocators = {int(line.split()[1]) for line in text.splitlines() if line.startswith("slot ") and
                          line.split()[2] == "allocator"}
            n_exits, l_exits = normalise(kernel_exits(text), allocators), normalise(lean_exits(text), allocators)
            problem = compare_exits(n_exits, l_exits)
            ok = problem is None
            compared += 1
            states += f"; exit states {len(n_exits) - 1} native, {len(l_exits) - 1} Lean" + (f" ({problem})" if problem else "")
        print(f"{'ok  ' if ok else 'FAIL'} {name}: kernel {native}, Lean {replay}{states}")
        if not ok:
            failed.append(name)
    if failed:
        raise SystemExit(f"{len(failed)} borrowed-receiver graph checks failed: " + ", ".join(failed))
    print(f"{len(cases)} borrowed-receiver graphs judged identically by the kernel and Lean; "
          f"exit states compared for {compared}")
