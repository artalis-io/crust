"""Buffer-state invariants (M4): graph qualification.

Opt-in relational exit obligations (`exit_relation`): a declared relation over size members is
checked at every return of a borrowed provider, over the members' current values (their current
symbols), entailed by the path facts at that return; an entry relation that is not declared is only
an entry premise. Initialized-prefix evidence (`entry_initialized MEMBER`): the child's first MEMBER
bytes are initialized at entry, and must be at every return. A child resize preserves the evidence
only under R5 (`resize_preserves_prefix`, the published content-preservation contract), and then only
up to the replacement's captured extent; failure preserves it; nothing establishes newly added bytes.

Deterministic controls with expected verdicts fixed by hand; native and Lean verdicts and every
return state compared on every graph.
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
    # M4 declarations belong with the entry declarations, before the path facts.
    h = h.replace("path_facts 9\n", "".join(x + "\n" for x in extra) + "path_facts 9\n")
    if not nullable:
        h = h.replace("entry_child 3 3 nullable", "entry_child 3 3 live")
    return h + "slot 100 owner\nslot 101 owner\n"


def resize(old=12, new=7, tmp=100, yes=3, no=2, via=0):
    return f"resize_child 3 {tmp} {via} {old} {new} @13 {yes} {no}"


def install(tmp=100):
    return f"move {tmp} 3 @14"


def store(v=7, member="cap", bits=64):
    offset = {("cap", 64): 320, ("len", 64): 256, ("max", 64): 384, ("cap", 32): 160, ("len", 32): 128,
              ("max", 32): 192}[member, bits]
    return f"store_value 1 0 {dict(cap=3, len=2, max=4)[member]} {offset} {v} @15"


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
        elif words and words[0] == "edges":
            out.append("  edges " + " ".join(mapping[w] for w in words[1:]))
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

LE = "exit_relation le 2 3"                    # len <= cap
MAXREL = "exit_relation le_if_positive 4 2 4"    # max_size > 0 => len <= max_size
INIT = "entry_initialized 2"                      # the first len bytes of the child
R5 = "resize_preserves_prefix"


def prog(entry_term, *blocks, extra=(), nullable=False):
    return program(("entry", LOADS, entry_term), *blocks, extra=extra, nullable=nullable)


def store_len(v):
    return store(v, member="len")


SUM = add("v:11", "v:7")                       # len + n -> local FREE[0]
L1 = f"v:{FREE[0]}"
ROOM = f"compare_branch gt v:7 v:{FREE[1]} @11 z ok"   # n > cap - len ? fail : ok
ROOMSUB = f"value_sub {FREE[1]} v:12 v:11 {FREE[1] + 1} @12"

cases = {
    # Opt-in: an entry relation that is not declared as an exit obligation constrains nothing at return.
    "undeclared: len := n (unbounded) is accepted": (
        prog("edges w", ("w", [store_len(7)], "return_int 1")), "accepted"),
    "declared len <= cap: len := n (unbounded)": (
        prog("edges w", ("w", [store_len(7)], "return_int 1"), extra=[LE]), "CR008"),
    "declared len <= cap: no store (the entry relation, re-established)": (
        prog("edges w", ("w", [], "return_int 1"), extra=[LE]), "accepted"),
    "declared len <= cap: len := len + n after n <= cap - len": (
        prog("edges r", ("r", [ROOMSUB], ROOM), ("ok", [SUM, store_len(FREE[0])], "return_int 1"), *Z, extra=[LE]),
        "accepted"),
    "declared len <= cap: len := len + n without the room test": (
        program(("entry", LOADS, f"compare_branch lt v:7 c:{MAX64 // 2} @11 ok z"),
                ("ok", [SUM, store_len(FREE[0])], "return_int 1"), *Z, extra=[LE]), "CR008"),
    # Stale facts: a fact about the old cap symbol is not a fact about the rewritten member.
    "a room test on the old cap, then cap := len (stale), then len := len + n": (
        prog("edges r", ("r", [ROOMSUB], ROOM),
             ("ok", [SUM, store(11), store_len(FREE[0])], "return_int 1"), *Z, extra=[LE]), "CR008"),
    "restoration: max_size := n after n >= len (declared len <= max_size; the current values related again)": (
        prog("compare_branch ge v:7 v:11 @11 ok els", ("ok", [store(7, member="max")], "return_int 1"),
             ("els", [store(12, member="max")], "return_int 0"), extra=["exit_relation le 2 4"]), "accepted"),
    "len <= max_size declared, max_size unchanged on one path (only conditionally related at entry)": (
        prog("compare_branch ge v:7 v:11 @11 ok z", ("ok", [store(7, member="max")], "return_int 1"), *Z,
             extra=["exit_relation le 2 4"]), "CR008"),
    "max_size := n without n >= len (declared len <= max_size)": (
        prog("edges ok", ("ok", [store(7, member="max")], "return_int 1"), extra=["exit_relation le 2 4"]), "CR008"),
    "cap := n after n >= len with a live child (the child's extent relation ends; M1 rule)": (
        prog("compare_branch ge v:7 v:11 @11 ok z", ("ok", [store(7)], "return_int 1"), *Z, extra=[LE]), "CR008"),
    # The conditional maximum-size relation.
    "declared max_size > 0 => len <= max_size: len := len + n after max_size > 0 && n <= max_size - len": (
        program(("entry", LOADS, "compare_branch gt v:13 c:0 @11 lim unl"),
                ("lim", [f"value_sub {FREE[2]} v:13 v:11 {FREE[2] + 1} @12"],
                 f"compare_branch gt v:7 v:{FREE[2]} @11 z ok"),
                ("unl", [f"value_sub {FREE[4]} v:12 v:11 {FREE[4] + 1} @12"],
                 f"compare_branch gt v:7 v:{FREE[4]} @11 z ok2"),
                ("ok", [SUM, store_len(FREE[0])], "return_int 1"),
                ("ok2", [add("v:11", "v:7", 3), store_len(FREE[3])], "return_int 1"), *Z, extra=[MAXREL]),
        "accepted"),
    "declared max_size > 0 => len <= max_size: an early return with no store (premise activated under x >= 1)": (
        program(("entry", LOADS, "compare_branch gt v:7 c:5 @11 z w"), ("w", [], "return_int 1"), *Z,
                extra=[MAXREL]), "accepted"),
    "declared max_size > 0 => len <= max_size: the limit test dropped": (
        program(("entry", LOADS, f"compare_branch lt v:7 c:{MAX64 // 2} @11 ok z"),
                ("ok", [SUM, store_len(FREE[0])], "return_int 1"), *Z, extra=[MAXREL]), "CR008"),
    # Multiple return paths: every return is checked.
    "one return path violates the declared relation": (
        program(("entry", LOADS, "compare_branch gt v:7 c:5 @11 a b"),
                ("a", [store_len(7)], "return_int 1"), ("b", [], "return_int 0"), extra=[LE]), "CR008"),
    # Initialized prefix.
    "prefix: len unchanged": (prog("edges w", ("w", [], "return_int 1"), extra=[INIT]), "accepted"),
    "prefix: len := len + n without a copy (new bytes are not initialized)": (
        prog("edges r", ("r", [ROOMSUB], ROOM), ("ok", [SUM, store_len(FREE[0])], "return_int 1"), *Z,
             extra=[INIT]), "CR008"),
    "prefix: len := len - 1 after len > 0": (
        program(("entry", LOADS, "compare_branch gt v:11 c:0 @11 ok z"),
                ("ok", [f"value_sub {FREE[0]} v:11 c:1 {FREE[0] + 1} @12", store_len(FREE[0])], "return_int 1"),
                *Z, extra=[INIT]), "accepted"),
    "prefix, R5: growth (n >= len) preserves the old prefix; failure preserves it": (
        prog("compare_branch ge v:7 v:11 @11 g z", ("g", [], "compare_branch gt v:7 c:0 @11 r z"),
             ("r", [], "resize_child 3 100 0 12 7 @13 ok z"), ("ok", OK, "return_int 1"), *Z,
             extra=[INIT, R5]), "accepted"),
    "prefix, no R5: the resize keeps no evidence (conservative)": (
        prog("compare_branch ge v:7 v:11 @11 g z", ("g", [], "compare_branch gt v:7 c:0 @11 r z"),
             ("r", [], "resize_child 3 100 0 12 7 @13 ok z"), ("ok", OK, "return_int 1"), *Z,
             extra=[INIT]), "CR008"),
    "prefix, R5: a resize that may shrink below len": (
        prog("compare_branch gt v:7 c:0 @11 r z", ("r", [], "resize_child 3 100 0 12 7 @13 ok z"),
             ("ok", OK, "return_int 1"), *Z, extra=[INIT, R5]), "CR008"),
    "prefix, R5: shrink with len truncated to the request": (
        prog("compare_branch gt v:7 c:0 @11 c z", ("c", [], "compare_branch le v:7 v:11 @11 r z"),
             ("r", [], "resize_child 3 100 0 12 7 @13 ok z"), ("ok", OK + [store_len(7)], "return_int 1"), *Z,
             extra=[INIT, R5]), "accepted"),
    "prefix, R5: growth, then len := the request (claims the new bytes)": (
        prog("compare_branch ge v:7 v:11 @11 g z", ("g", [], "compare_branch gt v:7 c:0 @11 r z"),
             ("r", [], "resize_child 3 100 0 12 7 @13 ok z"), ("ok", OK + [store_len(7)], "return_int 1"), *Z,
             extra=[INIT, R5]), "CR008"),
    "prefix with a nullable child: the null child with len possibly positive": (
        prog("edges w", ("w", [], "return_int 1"), extra=[INIT], nullable=True), "CR008"),
    "prefix and len <= cap together, R5 growth with len unchanged": (
        prog("compare_branch ge v:7 v:11 @11 g z", ("g", [], "compare_branch gt v:7 c:0 @11 r z"),
             ("r", [], "resize_child 3 100 0 12 7 @13 ok z"), ("ok", OK, "return_int 1"), *Z,
             extra=[INIT, R5, LE]), "accepted"),
    # Declarations outside the profile.
    "R5 without a resize": (prog("edges w", ("w", [], "return_int 1"), extra=[R5]), "unsupported"),
    "an exit relation over an undeclared member": (
        prog("edges w", ("w", [], "return_int 1"), extra=["exit_relation le 2 5"]), "unsupported"),
    # M3 behaviour without declarations is unchanged.
    "M3: resize, install, re-relate (no declarations)": (guarded(resize(), OK), "accepted"),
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
        raise SystemExit(f"{len(failed)} buffer-invariant graph checks failed")
    print(f"{len(cases)} buffer-invariant graphs judged identically by the kernel and Lean; return states compared "
          f"for {compared}")
