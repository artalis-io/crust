"""D3c graphs: ownership-bearing members of typed records.

An owned member is represented only by its child owner slot, which the
local-storage shape binds to the record (`owned_field`). Acquisition into the
field installs a child; a move installs or extracts one; record release
requires every child to be discharged and clears the field states. Each
hand-written graph is judged by the native kernel and by independent Lean
replay, which must agree with each other and with the expected verdict.
Several cases (loan conflicts, kind misuse, malformed declarations) have no
counterpart in the admitted source subset and are graph-level capability only.
Not production evidence.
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

# struct holder { PoolAllocator *alloc; long size; char *data; char *spare; } on LP64.
RECORD = "typed_record 0 32 8 64 desc:64:0:8 long:64:8:8 own:64:16:8 own:64:24:8"
DATA, SPARE = 8, 9          # child owner slots
MEMBER = {DATA: 2, SPARE: 3}


def header(fields=((DATA, 0, 2), (SPARE, 0, 3)), children=(DATA, SPARE), instances=True, record=RECORD):
    rows = ["crust-ir 1", "scalar_function int 32", record,
            "aggregate_storage 2 default " + " ".join(map(str, children))]
    rows += [f"owned_field {c} {r} {m}" for c, r, m in fields]
    rows += ["allocator_alignment 0 16"]
    if instances:
        rows += ["allocator_instance 0", "allocator_instance 1"]
    rows += ["size_bits 64", "extent_literal 3 32", "extent_literal 7 8",
             "slot 0 allocator", "slot 1 allocator", "slot 2 owner", "slot 3 symbol",
             "slot 4 loan", "slot 5 loan", "slot 6 owner", "slot 7 symbol",
             f"slot {DATA} owner", f"slot {SPARE} owner"]
    return "\n".join(rows) + "\n"


class Body:
    def __init__(self, block):
        self.block, self.lines, self.term = block, [], None

    def end(self, term):
        self.term = term
        return self

    def raw(self, line):
        self.lines.append(line)
        return self

    def release(self, slot, via, size, at=30):
        k = len(self.lines)
        self.raw(f"define_int {size} @{at}")
        self.raw(f"define_int 0 @{at}")
        return self.raw(f"release_sized {slot} {via} {self.block} {k} {self.block} {k+1} @{at}")

    def child(self, slot=DATA, via=0, size=8):
        return self.release(slot, via, size, at=31)

    def record(self):
        return self.release(2, 0, 32, at=32)

    def text(self, default=None):
        lines = self.lines + ([self.term or default] if (self.term or default) else [])
        return f"block {self.block}\n" + "".join(f"  {line}\n" for line in lines)


ENTRY = ("block 0\n  allocator_require 0 0 @5\n  try_alloc_sized 2 0 3 @5 1 1\n"
         "block 1\n  present 2 @6 3 2\nblock 2\n  return_int 0\n")


def acquire(slot, via, field=True, require=True):
    """The terminator lines for an acquisition of `slot` through instance `via`."""
    lines = [f"allocator_require {via} {via} @10"] if require else []
    dest = f" field 2 0 {MEMBER[slot]}" if field and slot in MEMBER else ""
    return lines, f"try_alloc_sized {slot} {via} 7{dest} @10"


def flow(pre=None, live=None, null=None, after=None, slot=DATA, via=0, field=True, require=True,
         release_record=True, **kw):
    """r is live. Run `pre`, acquire `slot`, then `live` or `null`, then `after`;
    finally release the record (unless told not to) and return."""
    b3 = Body(3)
    (pre or (lambda b: None))(b3)
    lines, term = acquire(slot, via, field, require)
    for line in lines:
        b3.raw(line)
    b3.raw(f"{term} 4 5")
    b4, b5, b6 = Body(4), Body(5), Body(6)
    (live or (lambda b: b.child(slot, via)))(b4)
    (null or (lambda b: None))(b5)
    (after or (lambda b: None))(b6)
    if release_record:
        b6.record()
    b6.raw("return_int 1")
    return header(**kw) + ENTRY + b3.text() + b4.text("edges 6") + b5.text("edges 6") + b6.text()


def straight(fill, **kw):
    """r is live; one straight-line body."""
    b3 = Body(3)
    fill(b3)
    b3.raw("return_int 1")
    return header(**kw) + ENTRY + b3.text()


def installed(before_install, after_install, via=1, null_after=None):
    """r is live; acquire local 6 through `via`; on success run the installation
    body, on failure just release the record."""
    b3 = Body(3)
    (before_install or (lambda b: None))(b3)
    b3.raw(f"allocator_require {via} {via} @12")
    b3.raw(f"try_alloc_sized 6 {via} 7 @12 4 5")
    b4, b5 = Body(4), Body(5)
    after_install(b4)
    b4.record()
    b4.raw("return_int 1")
    (null_after or (lambda b: None))(b5)
    b5.record()
    b5.raw("return_int 2")
    return header() + ENTRY + "".join(b.text() for b in (b3, b4, b5))


def reacquire(between, after):
    """r is live with an acquired child on success; release, reacquire r, then `after`."""
    b3 = Body(3)
    lines, term = acquire(DATA, 0)
    for line in lines:
        b3.raw(line)
    b3.raw(f"{term} 4 5")
    b4, b5 = Body(4), Body(5)
    between(b4)
    b6 = Body(6)
    b6.record()
    b6.raw("allocator_require 0 0 @50")
    b6.raw("try_alloc_sized 2 0 3 @50 7 8")
    b7, b8 = Body(7), Body(8)
    b7.raw("present 2 @51 9 8")
    b8.raw("return_int 2")
    b9, b10, b11 = Body(9), Body(10), Body(11)
    after(b9, b10, b11)
    return (header() + ENTRY + b3.text() + b4.text("edges 6") + b5.text("edges 6") +
            "".join(b.text() for b in (b6, b7, b8, b9, b10, b11) if b.lines or b.term))


def store_desc(b, storage, owner=2):
    return b.raw(f"store_descriptor {owner} 0 0 0 {storage} @20")


def load_desc(b, claim, loan=4):
    b.raw(f"shared 2 {loan} @21")
    b.raw(f"load_descriptor {loan} 0 0 0 {claim} @21")
    return b.raw(f"end {loan} @21")


def store_size(b, value=8):
    k = len(b.lines)
    b.raw(f"define_int {value} @22")
    return b.raw(f"store_member 2 0 1 long 64 64 {b.block} {k} @22")


def load_size(b):
    b.raw("shared 2 4 @23")
    b.raw("load_member 4 0 1 long 64 64 @23")
    return b.raw("end 4 @23")


def two_children():
    """Acquire data through instance 0 and spare through instance 1; release each."""
    b3 = Body(3)
    b3.raw("allocator_require 0 0 @10").end(f"try_alloc_sized {DATA} 0 7 field 2 0 2 @10 4 6")
    b4 = Body(4)
    b4.raw("allocator_require 1 1 @11").end(f"try_alloc_sized {SPARE} 1 7 field 2 0 3 @11 5 7")
    b5 = Body(5)
    b5.child(SPARE, 1).child(DATA, 0).record().end("return_int 1")
    b6 = Body(6)
    b6.record().end("return_int 2")
    b7 = Body(7)
    b7.child(DATA, 0).record().end("return_int 3")
    return header() + ENTRY + "".join(b.text() for b in (b3, b4, b5, b6, b7))


def undeclared_destination():
    """An acquisition names a field destination for a slot that is neither a
    child of the shape nor declared by owned_field."""
    b3 = Body(3)
    b3.raw("allocator_require 0 0 @10").end("try_alloc_sized 6 0 7 field 2 0 2 @10 4 5")
    b4, b5 = Body(4), Body(5)
    b4.child(6, 0).record().end("return_int 1")
    b5.record().end("return_int 2")
    return header() + ENTRY + "".join(b.text() for b in (b3, b4, b5))


def test_uninitialized():
    b3 = Body(3)
    b3.end("present 8 @11 4 5")
    b4, b5 = Body(4), Body(5)
    b4.record().end("return_int 1")
    b5.record().end("return_int 2")
    return header() + ENTRY + "".join(b.text() for b in (b3, b4, b5))


def install_over_live():
    """data holds a live child; a local owner is then moved into the same field."""
    b3 = Body(3)
    b3.raw("allocator_require 0 0 @10").end(f"try_alloc_sized {DATA} 0 7 field 2 0 2 @10 4 6")
    b4 = Body(4)
    b4.raw("allocator_require 1 1 @12").end("try_alloc_sized 6 1 7 @12 5 7")
    b5 = Body(5)
    b5.raw("move 6 8 @15").child(DATA, 0).child(6, 1).record().end("return_int 1")
    b6 = Body(6)
    b6.record().end("return_int 2")
    b7 = Body(7)
    b7.child(DATA, 0).record().end("return_int 3")
    return header() + ENTRY + "".join(b.text() for b in (b3, b4, b5, b6, b7))


def fresh_child(b9, b10, b11):
    b9.raw("allocator_require 0 0 @52").end("try_alloc_sized 8 0 7 field 2 0 2 @52 10 11")
    b10.child().record().end("return_int 1")
    b11.record().end("return_int 3")


def stale_test(b9, b10, b11):
    b9.end("present 8 @53 10 11")
    b10.record().end("return_int 1")
    b11.record().end("return_int 3")


def stale_release(b9, b10, b11):
    """The first lifetime's child is never released; the record release before
    reacquisition must already be refused."""
    b9.child().record().end("return_int 1")


cases = {
    # Acquisition directly into the field, nullable, and discharge.
    "acquire into the field and release": (flow(), "accepted"),
    "failed acquisition leaves a null field": (flow(null=lambda b: b.end("present 8 @11 6 6")), "accepted"),
    "two children through two instances": (two_children(), "accepted"),
    "child released through the other instance": (flow(live=lambda b: b.child(DATA, 1)), "CR006"),
    "child released with a different extent": (flow(live=lambda b: b.child(DATA, 0, size=16)), "CR008"),
    "record released with an outstanding child": (flow(live=lambda b: None), "CR003"),
    "child leaked at return": (flow(live=lambda b: None, release_record=False,
                                    null=lambda b: b.record(), after=lambda b: None), "CR004"),
    "double release of the child": (flow(live=lambda b: (b.child(), b.child())), "CR001"),
    "child acquired twice into one field": (flow(live=lambda b: b.raw("allocator_require 0 0 @13")
                                                 .end("try_alloc_sized 8 0 7 field 2 0 2 @13 6 6")), "CR002"),
    # Field state: null, uninitialized, overwrite.
    "null field assigned and released record": (straight(lambda b: (b.raw("set_null 8 @14"), b.record())), "accepted"),
    "null over a live child": (flow(live=lambda b: (b.raw("set_null 8 @14"), b.child())), "CR002"),
    "release of an uninitialized field": (straight(lambda b: (b.child(), b.record())), "CR001"),
    "release of a null field": (straight(lambda b: (b.raw("set_null 8 @14"), b.child(), b.record())), "CR001"),
    # Installation from a local owner, extraction, uniqueness.
    "install a local owner into the field": (installed(None, lambda b: (b.raw("move 6 8 @15"), b.child(DATA, 1))),
                                             "accepted"),
    "same local installed twice": (installed(None, lambda b: (b.raw("move 6 8 @15"), b.raw("move 6 9 @15"))),
                                   "CR001"),
    "install over a live child": (install_over_live(), "CR002"),
    "local still used after installation": (installed(None, lambda b: (b.raw("move 6 8 @15"), b.child(6, 1),
                                                                       b.child(DATA, 1))), "CR001"),
    "installed child left at record release": (installed(None, lambda b: b.raw("move 6 8 @15")), "CR003"),
    "extract the child and release it locally": (flow(live=lambda b: (b.raw("move 8 6 @16"), b.raw("set_null 8 @16"),
                                                                      b.child(6, 0))), "accepted"),
    "field used after extraction": (flow(live=lambda b: (b.raw("move 8 6 @16"), b.child(), b.child(6, 0))), "CR001"),
    "child moved into its sibling field": (flow(live=lambda b: (b.raw("move 8 9 @16"), b.child(SPARE))),
                                           "unsupported"),
    "record moved into a field": (straight(lambda b: (b.raw("move 2 8 @16"),)), "unsupported"),
    # Provenance: descriptor fields do not change captured instances.
    "acquire through a loaded descriptor member": (flow(pre=lambda b: (store_desc(b, 0), load_desc(b, 0)),
                                                        live=lambda b: (load_desc(b, 0), b.child(DATA, 0))),
                                                   "accepted"),
    "descriptor overwritten after child acquisition": (flow(pre=lambda b: (store_desc(b, 0), load_desc(b, 0)),
                                                            live=lambda b: (store_desc(b, 1), load_desc(b, 1),
                                                                            b.child(DATA, 1))), "CR006"),
    "copy-out before descriptor overwrite": (flow(pre=lambda b: (store_desc(b, 0), load_desc(b, 0)),
                                                  live=lambda b: (load_desc(b, 0), store_desc(b, 1),
                                                                  b.child(DATA, 0))), "accepted"),
    # Typed cells beside owned fields.
    "integer member beside a live child": (flow(pre=store_size, live=lambda b: (load_size(b), b.child())),
                                           "accepted"),
    "pointer store into an owned member": (straight(lambda b: (b.raw("store_pointer 2 0 2 128 null @24"), b.record())),
                                           "unsupported"),
    "integer store into an owned member": (straight(lambda b: (b.raw("define_int 0 @24"),
                                                               b.raw("store_member 2 0 2 long 64 128 3 0 @24"),
                                                               b.record())), "unsupported"),
    "descriptor store into an owned member": (straight(lambda b: (b.raw("store_descriptor 2 0 2 128 0 @24"),
                                                                  b.record())), "unsupported"),
    "typed access through a child": (flow(live=lambda b: (b.raw("define_int 8 @25"),
                                                          b.raw("store_member 8 0 1 long 64 64 4 0 @25"),
                                                          b.child())), "CR003"),
    # Permissions.
    "child released while the record is lent": (flow(live=lambda b: (b.raw("shared 2 4 @26"), b.child(),
                                                                      b.raw("end 4 @26"))), "CR003"),
    "child acquired while the record is lent": (flow(pre=lambda b: b.raw("shared 2 5 @26"),
                                                     live=lambda b: (b.child(), b.raw("end 5 @26")),
                                                     null=lambda b: b.raw("end 5 @26")), "CR003"),
    "child access after record release": (straight(lambda b: (b.record(), b.child())), "CR001"),
    # Lifetime: reacquisition inherits nothing.
    "reacquisition then a fresh child": (reacquire(lambda b: b.child(), fresh_child), "accepted"),
    "stale null field after reacquisition": (reacquire(lambda b: b.child(), stale_test), "CR001"),
    "stale child after reacquisition": (reacquire(lambda b: None, stale_release), "CR003"),
    # Empty fields (uninitialized, extracted or discharged) admit no test,
    # extraction or release; discharge is never read as an implicit null.
    "test of an uninitialized field": (test_uninitialized(), "CR001"),
    "extraction from an uninitialized field": (straight(lambda b: (b.raw("move 8 6 @16"), b.child(6, 0),
                                                                   b.record())), "CR001"),
    "extraction from a discharged field": (flow(live=lambda b: (b.child(), b.raw("move 8 6 @16"), b.child(6, 0))),
                                           "CR001"),
    "test after release without null assignment": (flow(live=lambda b: b.child().end("present 8 @17 6 6")), "CR001"),
    "test after extraction without null assignment": (flow(live=lambda b: (b.raw("move 8 6 @16"), b.child(6, 0))
                                                           and b.end("present 8 @17 6 6")), "CR001"),
    # Declarations: one representation per member; nothing outside the profile.
    "acquisition into an undeclared slot": (undeclared_destination(), "unsupported"),
    "owned field naming a descriptor member": (flow(fields=((DATA, 0, 0), (SPARE, 0, 3))), "unsupported"),
    "owned field naming an integer member": (flow(fields=((DATA, 0, 1), (SPARE, 0, 3))), "unsupported"),
    "child without an owned-field declaration": (flow(fields=((SPARE, 0, 3),)), "unsupported"),
    "acquisition into a field without a destination": (flow(field=False), "unsupported"),
    "acquisition into a field without an instance check": (flow(require=False), "unsupported"),
    "owned fields outside the instance profile": (flow(instances=False), "unsupported"),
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
        native = kernel(text)
        replay = lean(text)
        lean_expected = {"accepted": "accepted", "unsupported": "unsupported"}.get(expected, "rejected")
        ok = native == expected and replay == lean_expected
        print(f"{'ok  ' if ok else 'FAIL'} {name}: kernel {native}, Lean {replay}")
        if not ok:
            failed.append(name)
    if failed:
        raise SystemExit(f"{len(failed)} D3c graph checks failed: " + ", ".join(failed))
    print(f"{len(cases)} D3c graphs judged identically by the kernel and Lean")
