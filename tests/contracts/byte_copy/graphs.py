"""Symbolic byte copy (M5): graph qualification.

`copy_bytes CHILD OFF N END SRC` is `memcpy(child + off, src, n)` into an exclusive receiver's owned
child, with END the checked `off + n` (a preceding value_add). It requires the byte source's trusted
caller premises, each declared separately (`source_region SRC LEN`: a readable region, initialized and
valid throughout the invocation, of at least the value of the size formal LEN; `source_disjoint SRC`;
`source_unshared SRC`), and establishes from the path facts: `END = OFF + N`, `N <= L`, `END <= cap`
(the destination's capacity) and `OFF <=` every initialized-prefix bound (no gap). The prefix evidence
then stays the old one when END is entailed at most every old bound, otherwise it becomes [END].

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

SRC = ["source_region 1 2", "source_disjoint 1", "source_unshared 1"]
INIT = "entry_initialized 2"
LE = "exit_relation le 2 3"
R5 = "resize_preserves_prefix"
FULL = SRC + [INIT, LE]
END = f"v:{FREE[0]}"


def endsum(off="v:11", n="v:7", k=0):
    return f"value_add {FREE[k]} {off} {n} {FREE[k] + 1} @12"


def copy(off=11, n=7, end=FREE[0], src=1):
    return f"copy_bytes 3 {off} {n} {end} {src} @39"


def store_len(v):
    return store(v, member="len")


ROOMSUB = f"value_sub {FREE[1]} v:12 v:11 {FREE[1] + 1} @12"
ROOM = f"compare_branch gt v:7 v:{FREE[1]} @11 z ok"   # n > cap - len ? fail : ok
APPEND = [endsum(), copy(), store_len(FREE[0])]


def prog(entry_term, *blocks, extra=FULL, nullable=False, mode="exclusive"):
    return program(("entry", LOADS, entry_term), *blocks, extra=extra, nullable=nullable, mode=mode)


def room(ops, extra=FULL, **kw):
    return prog("edges r", ("r", [ROOMSUB], ROOM), ("ok", ops, "return_int 1"), *Z, extra=extra, **kw)


cases = {
    # The append: copy at len, n bytes, then len += n.
    "append after the room test (exact boundary: end may equal cap)": (room(APPEND), "accepted"),
    "append without the room test (destination extent)": (
        prog("edges ok", ("ok", APPEND, "return_int 1")), "CR008"),
    "offset plus length may wrap (the checked end refused)": (
        prog(f"compare_branch lt v:7 c:{MAX64 - 5} @11 ok z", ("ok", APPEND, "return_int 1"), *Z), "CR008"),
    "a length beyond the source's declared extent (n + 1)": (
        room([f"value_add {FREE[2]} v:7 c:1 {FREE[2] + 1} @12", endsum("v:11", f"v:{FREE[2]}"),
              copy(n=FREE[2]), store_len(FREE[0])]), "CR008"),
    "a gap: the copy at len + 1": (
        room([f"value_add {FREE[2]} v:11 c:1 {FREE[2] + 1} @12", endsum(f"v:{FREE[2]}", "v:7"),
              copy(off=FREE[2]), store_len(FREE[0])]), "CR008"),
    "a copy within the initialized prefix (offset 0, n <= len), len unchanged": (
        prog("compare_branch le v:7 v:11 @11 ok z",
             ("ok", [f"value_add {FREE[2]} c:0 c:0 {FREE[2] + 1} @12", endsum(f"v:{FREE[2]}", "v:7"),
                     copy(off=FREE[2])], "return_int 1"), *Z), "accepted"),
    "zero-length copy at len (end = len): every obligation holds with n = 0": (
        prog("edges ok", ("ok", [f"value_add {FREE[2]} c:0 c:0 {FREE[2] + 1} @12", endsum("v:11", f"v:{FREE[2]}"),
                                 copy(n=FREE[2])], "return_int 1"), extra=SRC + [INIT, LE]), "accepted"),
    "zero-length copy without the source premises (no pointer validity from n = 0)": (
        prog("edges ok", ("ok", [f"value_add {FREE[2]} c:0 c:0 {FREE[2] + 1} @12", endsum("v:11", f"v:{FREE[2]}"),
                                 copy(n=FREE[2])], "return_int 1"), extra=[INIT, LE]), "unsupported"),
    "the final length beyond the copied bytes (len := cap after the copy)": (
        room([*APPEND[:2], store_len(12)]), "CR008"),
    "the copy, then len := end (the copied bytes exactly)": (room(APPEND), "accepted"),
    "len += n twice (beyond the copied bytes)": (
        room(APPEND + [f"value_add {FREE[3]} {END} v:7 {FREE[3] + 1} @12", store_len(FREE[3])]), "CR008"),
    # Premises: each separately required; nothing inferred from the scalar formal (even for n = 0).
    "no source region premise": (room(APPEND, extra=["source_disjoint 1", "source_unshared 1", INIT, LE]),
                                 "unsupported"),
    "no non-overlap premise": (room(APPEND, extra=["source_region 1 2", "source_unshared 1", INIT, LE]),
                               "unsupported"),
    "no interference premise": (room(APPEND, extra=["source_region 1 2", "source_disjoint 1", INIT, LE]),
                                "unsupported"),
    "a shared receiver (no destination authority)": (room(APPEND, mode="shared"), "unsupported"),
    # Reallocation: the source premises do not depend on the child's lifetime.
    "growth (R5), install, re-relate, then the append into the replacement": (
        prog("edges w", ("w", [f"value_sub {FREE[5]} c:{MAX64} v:11 {FREE[5] + 1} @12"], f"compare_branch gt v:7 v:{FREE[5]} @11 z r"), ("r", [ROOMSUB], f"compare_branch gt v:7 v:{FREE[1]} @11 g ok"),
             ("g", [add("v:11", "v:7", 4)], f"resize_child 3 100 0 12 {FREE[4]} @27 gok z"),
             ("gok", [install(), store(FREE[4])], "edges ok"),
             ("ok", APPEND, "return_int 1"), *Z, extra=FULL + [R5]), "accepted"),
    "growth without R5: the replacement has no prefix evidence (a gap)": (
        prog("edges w", ("w", [f"value_sub {FREE[5]} c:{MAX64} v:11 {FREE[5] + 1} @12"], f"compare_branch gt v:7 v:{FREE[5]} @11 z r"), ("r", [ROOMSUB], f"compare_branch gt v:7 v:{FREE[1]} @11 g ok"),
             ("g", [add("v:11", "v:7", 4)], f"resize_child 3 100 0 12 {FREE[4]} @27 gok z"),
             ("gok", [install(), store(FREE[4])], "edges ok"),
             ("ok", APPEND, "return_int 1"), *Z, extra=FULL), "CR008"),
    "a copy inside the replacement window (before the install)": (
        prog("edges w", ("w", [f"value_sub {FREE[5]} c:{MAX64} v:11 {FREE[5] + 1} @12"], f"compare_branch gt v:7 v:{FREE[5]} @11 z r"), ("r", [ROOMSUB], f"compare_branch gt v:7 v:{FREE[1]} @11 g z"),
             ("g", [add("v:11", "v:7", 4)], f"resize_child 3 100 0 12 {FREE[4]} @27 gok z"),
             ("gok", [endsum(), copy(), install(), store(FREE[4])], "return_int 1"), *Z, extra=FULL + [R5]),
        "CR003"),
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
        raise SystemExit(f"{len(failed)} byte-copy graph checks failed")
    print(f"{len(cases)} byte-copy graphs judged identically by the kernel and Lean; return states compared "
          f"for {compared}")
