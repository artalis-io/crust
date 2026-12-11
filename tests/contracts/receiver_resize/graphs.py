"""Receiver child reallocation (M3): graph qualification.

An exclusive borrowed receiver may resize its owned child through the allocator instance that
designates it (`resize_child CHILD TMP ALLOC OLD NEW`): `OLD` must denote exactly the symbol the
child's extent member holds (the child's captured extent) and `NEW` must be established positive by
the path facts. Failure leaves every binding as it was and `TMP` null. Success retires the child's
lifetime and gives `TMP` a fresh one from the same instance, capturing `NEW`'s symbol as its extent,
with no initialized prefix; it records a pending replacement. The pending replacement is discharged
only by installing exactly that lifetime into exactly the child member (a `move`) and then storing
exactly its captured extent into the extent member (`store_value`). While it is pending, a block may
contain only those operations and scalar computations, and no provider returns.

Two kinds of evidence, never only agreement between the two implementations:

1. deterministic controls with expected verdicts fixed by hand (success, failure, growth, repeated
   resizes; and the refusals the M3 authorization requires: replacement authorization, unrelated
   owners, incomplete sequences, extent-symbol consistency, the window, positivity, instance
   designation, shared receivers and legacy profiles);
2. native and Lean verdicts, and every return state (both outcomes), compared on every graph.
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
sys.path.insert(0, str(root / "tests/contracts/path_arithmetic"))
from graph_text import FREE, LOADS, MAX64, block, header, load, loads  # noqa: E402

# LimitBuf with a live (non-null) owned child in slot 3 whose extent member is `cap` (member 3,
# entry symbol 5, loaded into local 12); the size formal is local 7 (symbol 8); slots 100 and 101 are
# local owners for the replacement.


def hdr(nullable=False, bits=64, mode="exclusive", extra=()):
    h = header(bits, mode=mode)
    if not nullable:
        h = h.replace("entry_child 3 3 nullable", "entry_child 3 3 live")
    return h + "slot 100 owner\nslot 101 owner\n" + "".join(x + "\n" for x in extra)


def resize(old=12, new=7, tmp=100, yes=3, no=2, via=0):
    return f"resize_child 3 {tmp} {via} {old} {new} @13 {yes} {no}"


def install(tmp=100):
    return f"move {tmp} 3 @14"


def store(v=7, member="cap", bits=64):
    offset = {("cap", 64): 320, ("len", 64): 256, ("cap", 32): 160, ("len", 32): 128}[member, bits]
    return f"store_value 1 0 {3 if member == 'cap' else 2} {offset} {v} @15"


def guarded(term, success, cond=("gt", "v:7", "c:0"), failure=(), bits=64, **kw):
    """Loads; if cond, the resize term (success to block 3, failure to block 2), else return 0."""
    op, a, b = cond
    return (hdr(bits=bits, **kw) + block(0, loads(bits), f"compare_branch {op} {a} {b} @11 1 2") +
            block(1, [], term) + block(2, list(failure), "return_int 0") + block(3, success, "return_int 1"))


def mul(a, k, n=0):
    return f"value_mul {FREE[n]} {a} c:{k} {FREE[n] + 1} @12"


def add(a, b, n=0):
    return f"value_add {FREE[n]} {a} {b} {FREE[n] + 1} @12"


OK = [install(), store()]
def dense(text):
    """Renumber blocks in their order of appearance so that every edge names an existing block."""
    lines, order = text.splitlines(), []
    for line in lines:
        if line.startswith("block "):
            order.append(line.split()[1])
    mapping = {old: str(new) for new, old in enumerate(order)}
    out = []
    for line in lines:
        words = line.split()
        if words and words[0] == "block":
            out.append(f"block {mapping[words[1]]}")
        elif words and words[0] in ("compare_branch", "resize_child", "present"):
            out.append("  " + " ".join(words[:-2] + [mapping[words[-2]], mapping[words[-1]]]))
        else:
            out.append(line)
    return "\n".join(out) + "\n"


def program(*blocks, **kw):
    """Blocks as (name, ops, term) with symbolic targets; block 'entry' first."""
    text = hdr(**kw)
    for name, ops, term in blocks:
        text += block(name, ops, term)
    return dense(text)


E = [("entry", LOADS, "compare_branch gt v:7 c:0 @11 r z")]
Z = [("z", [], "return_int 0")]

cases = {
    # Success and failure, both outcomes checked at their returns.
    "resize, install, re-relate": (guarded(resize(), OK), "accepted"),
    "the failure outcome preserves the child (return without touching it)": (guarded(resize(), OK), "accepted"),
    "scalar computation inside the replacement window": (
        guarded(resize(), [add("v:7", "c:0"), install(), store()]), "accepted"),
    "growth: cap * 2 after 0 < cap < 2^63": (program(
        ("entry", LOADS, "compare_branch gt v:12 c:0 @11 a z"),
        ("a", [], f"compare_branch lt v:12 c:{2 ** 63} @11 b z"),
        ("b", [mul("v:12", 2)], f"resize_child 3 100 0 12 {FREE[0]} @13 ok z"),
        ("ok", [install(), store(FREE[0])], "return_int 1"), *Z), "accepted"),
    "growth without the upper bound (cap * 2 may wrap)": (program(
        ("entry", LOADS, "compare_branch gt v:12 c:0 @11 b z"),
        ("b", [mul("v:12", 2)], f"resize_child 3 100 0 12 {FREE[0]} @13 ok z"),
        ("ok", [install(), store(FREE[0])], "return_int 1"), *Z), "CR008"),
    "two resizes in sequence (the second from the re-related extent)": (program(
        *E, ("r", [], "resize_child 3 100 0 12 7 @13 ok z"),
        ("ok", [install(), store()], "resize_child 3 101 0 7 7 @13 ok2 z"),
        ("ok2", [install(101), store()], "return_int 1"), *Z), "accepted"),
    "32-bit: resize, install, re-relate": (guarded(resize(), [install(), store(bits=32)], bits=32), "accepted"),
    "nullable child tested present first": (program(
        ("entry", LOADS, "present 3 @9 p z"), ("p", [], "compare_branch gt v:7 c:0 @11 r z"),
        ("r", [], "resize_child 3 100 0 12 7 @13 ok z"), ("ok", OK, "return_int 1"), *Z, nullable=True), "accepted"),
    # Positivity of the request.
    "request not established positive": (guarded(resize(), OK, cond=("ge", "v:7", "c:0")), "CR008"),
    "request without any guard": (program(("entry", LOADS, "resize_child 3 100 0 12 7 @13 ok z"),
                                          ("ok", OK, "return_int 1"), *Z), "CR008"),
    # Extent-symbol consistency: OLD is exactly the captured extent; the replacement is related only by
    # its own captured symbol, never by a distinct symbol, even an arithmetically equal one.
    "old extent is not the child's captured extent (len)": (guarded(resize(old=11), OK), "CR008"),
    "old extent is a stale symbol after re-relation": (program(
        *E, ("r", [], "resize_child 3 100 0 12 7 @13 ok z"),
        ("ok", [install(), store()], "resize_child 3 101 0 12 7 @13 ok2 z"),
        ("ok2", [install(101), store()], "return_int 1"), *Z), "CR008"),
    "re-relation by a distinct but equal symbol (n + 0)": (
        guarded(resize(), [add("v:7", "c:0"), install(), store(FREE[0])]), "CR008"),
    "re-relation by a different extent (len)": (guarded(resize(), [install(), store(11)]), "CR008"),
    # Incomplete replacement sequences.
    "return without install or re-relation": (guarded(resize(), []), "CR008"),
    "install without re-relation": (guarded(resize(), [install()]), "CR008"),
    "re-relation without install": (guarded(resize(), [store()]), "CR008"),
    "re-relation before install": (guarded(resize(), [store(), install()]), "CR008"),
    "a second resize while a replacement is pending": (program(
        *E, ("r", [], "resize_child 3 100 0 12 7 @13 ok z"),
        ("ok", [], "resize_child 3 101 0 12 7 @13 ok2 z"),
        ("ok2", [install(101), store()], "return_int 1"), *Z), "CR008"),
    "store into another member during the replacement": (
        guarded(resize(), [install(), store(member="len"), store()]), "CR008"),
    # The window: nothing else between the resize and the discharge.
    "a loan and load inside the replacement window": (
        guarded(resize(), [install()] + load(2, 11) + [store()]), "CR003"),
    "nulling the child member inside the window": (
        guarded(resize(), [install(), "set_null 3 @16", store()]), "CR003"),
    # Replacement authorization: only the resize's own temporary into the child member.
    "install from an owner that no resize produced": (guarded(resize(), [install(101), store()]), "unsupported"),
    "install of the receiver itself": (guarded(resize(), ["move 1 3 @14", store()]), "unsupported"),
    "install from another resize's temporary that is vacant on this path": (program(
        *E, ("r", [], "resize_child 3 100 0 12 7 @13 ok z"),
        ("ok", [install(101), store()], "return_int 1"),
        ("other", [], "resize_child 3 101 0 12 7 @13 z z"), *Z), "CR001"),
    "install on the failure edge (the temporary is null)": (program(
        *E, ("r", [], "resize_child 3 100 0 12 7 @13 ok bad"),
        ("ok", OK, "return_int 1"), ("bad", OK, "return_int 0"), *Z), "CR005"),
    # Instance designation and receiver modes.
    "resize through a non-instance allocator slot": (guarded(resize(via=14), OK), "unsupported"),
    "shared receiver": (guarded(resize(), OK, mode="shared"), "unsupported"),
    "resize of a slot that is not the premised child": (
        guarded("resize_child 100 101 0 12 7 @13 3 2", []), "unsupported"),
    # Legacy profile: a provider without a child resize is judged by the legacy invariant, unchanged
    # (the M1 child-preserving return is accepted; a child-replacing move is outside its authority).
    "legacy: return with the entry child untouched": (
        hdr() + block(0, LOADS, "return_int 1"), "accepted"),
    "legacy: move into the child without a resize": (
        hdr() + block(0, LOADS + ["move 100 3 @14"], "return_int 1"), "unsupported"),
}


def kernel(text):
    run = subprocess.run([opts.kernel], input=text, capture_output=True, text=True, timeout=60)
    if run.returncode == 0:
        return "accepted"
    code = (run.stderr.split() or ["error"])[0]
    return "unsupported" if code in ("CR900", "CR902") else code


def strip(value):
    if isinstance(value, dict):
        return {k: strip(v) for k, v in value.items() if k != "native"}
    if isinstance(value, list):
        return [strip(v) for v in value]
    return value


def normalise(lines):
    return [json.dumps(strip(json.loads(line)), sort_keys=True) for line in lines]


with tempfile.TemporaryDirectory() as work:
    if opts.modules:
        modules = opts.modules
    else:
        sys.path.insert(0, str(root / "src/contracts"))
        from lean_model import model_directory
        modules = model_directory(opts.lean, ("ResourceCFG",), scratch=work, formal=root / "formal/lean").path
    env = {"PATH": "/usr/bin:/bin", "LC_ALL": "C", "LEAN_PATH": str(modules)}
    (Path(work) / "Run.lean").write_text("import ResourceCFG\n")

    def lean(command, text):
        path = Path(work) / "graph.ir"
        path.write_text(text)
        return subprocess.run([opts.lean, "--run", Path(work) / "Run.lean", command, path], cwd=work, env=env,
                              capture_output=True, text=True, timeout=300).stdout

    failed, compared = [], 0
    for name, (text, expected) in cases.items():
        if opts.only and opts.only not in name:
            continue
        native, replay = kernel(text), lean("invocation", text).strip()
        want = {"accepted": "accepted", "unsupported": "unsupported"}.get(expected, "rejected")
        ok = native == expected and replay == want
        detail = ""
        if ok and expected == "accepted":
            n_exits = normalise(subprocess.run([opts.kernel, "--borrow-exits"], input=text, capture_output=True,
                                               text=True, timeout=60).stdout.splitlines())
            l_exits = normalise(lean("borrow-exits", text).splitlines())
            n_states = set(n_exits[:-1])
            l_states = {x for x in l_exits[:-1] if x != '{"state": "unreached"}'}
            same = (n_exits[-1:] == l_exits[-1:] and n_states == l_states and bool(n_states) and
                    all('"holds": true' in x for x in l_states))
            ok, compared = same, compared + 1
            detail = f"; return states {len(n_states)} native, {len(l_states)} Lean" + ("" if same else " DIFFER")
        print(f"{'ok  ' if ok else 'FAIL'} {name}: kernel {native}, Lean {replay}{detail}")
        if not ok:
            failed.append(name)
    if failed:
        raise SystemExit(f"{len(failed)} receiver-resize graph checks failed")
    print(f"{len(cases)} receiver-resize graphs judged identically by the kernel and Lean; return states compared "
          f"for {compared}")
