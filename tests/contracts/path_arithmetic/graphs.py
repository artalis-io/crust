"""Checked size_t arithmetic and comparisons in record providers (M2c): graph qualification.

A record provider with path facts (`path_facts`) may compare size_t values
(`compare_branch`: each outcome adds its linear fact) and compute checked sums and
differences (`value_add`, `value_sub`): the operation's mathematical result must be
established within [0, 2^bits − 1] from the facts at that point (path facts, symbol
ranges, entry relations; a conditional relation only when its condition is itself
established), by Fourier–Motzkin elimination with a checked certificate. Its result is
then a fresh symbol defined by the operation.

Three kinds of evidence, never only agreement between the two implementations:

1. deterministic controls, at exact full-width boundaries (2^64 − 1), with expected
   verdicts fixed by hand;
2. an exhaustive small-domain comparison: random path facts bound every variable to
   [0, 5], so the true domain is that small; each admitted operation's obligation is
   checked against brute-force enumeration with Python's arbitrary-precision
   integers (soundness: no admitted operation may wrap on any satisfying valuation);
3. native and Lean verdicts, and return states, compared on every graph.
"""
import argparse
import itertools
import json
import random
import subprocess
import sys
import tempfile
from pathlib import Path

cli = argparse.ArgumentParser(description=__doc__)
cli.add_argument("--kernel", required=True)
cli.add_argument("--lean", required=True)
cli.add_argument("--modules", type=Path, help="compiled model directory (LEAN_PATH); built if omitted")
cli.add_argument("--only", help="run the cases whose name contains this text")
cli.add_argument("--random", type=int, default=200, help="number of small-domain cases")
cli.add_argument("--seed", type=int, default=20261209)
opts = cli.parse_args()
root = Path(__file__).resolve().parents[3]
sys.path.insert(0, str(Path(__file__).resolve().parent))
from graph_text import *  # noqa: E402,F401,F403  (MAX64, header, load, block, straight, ...)

cases = {
    # Exact SIZE_MAX boundaries; addition overflow and subtraction underflow.
    "n + 0": (straight([add(N, "c:0")]), "accepted"),
    "n + 1 (n may be SIZE_MAX)": (straight([add(N, "c:1")]), "CR008"),
    "n + 1 after n < SIZE_MAX": (guarded(("lt", N, M), [add(N, "c:1")]), "accepted"),
    "n + 1 after n <= SIZE_MAX (no bound)": (guarded(("le", N, M), [add(N, "c:1")]), "CR008"),
    "n + 2 after n < SIZE_MAX": (guarded(("lt", N, M), [add(N, "c:2")]), "CR008"),
    "n - 0": (straight([sub(N, "c:0")]), "accepted"),
    "n - 1 (n may be 0)": (straight([sub(N, "c:1")]), "CR008"),
    "n - 1 after n > 0": (guarded(("gt", N, "c:0"), [sub(N, "c:1")]), "accepted"),
    "n - 1 after n >= 0 (no bound)": (guarded(("ge", N, "c:0"), [sub(N, "c:1")]), "CR008"),
    "SIZE_MAX - len": (straight([sub(M, L)]), "accepted"),
    "len + n (both full range)": (straight([add(L, N)]), "CR008"),
    "SIZE_MAX + SIZE_MAX (no wrap in the verifier)": (straight([add(M, M)]), "CR008"),
    "SIZE_MAX - SIZE_MAX": (straight([sub(M, M)]), "accepted"),
    "1 + (SIZE_MAX - 1)": (straight([add("c:1", f"c:{MAX64 - 1}")]), "accepted"),
    "2 + (SIZE_MAX - 1)": (straight([add("c:2", f"c:{MAX64 - 1}")]), "CR008"),
    "0 - 1": (straight([sub("c:0", "c:1")]), "CR008"),
    # Integer widths.
    "32-bit: n + 1 after n < 2^32 - 1": (guarded(("lt", N, f"c:{2**32 - 1}"), [add(N, "c:1")], bits=32), "accepted"),
    "32-bit: n + 2 after n < 2^32 - 1": (guarded(("lt", N, f"c:{2**32 - 1}"), [add(N, "c:2")], bits=32), "CR008"),
    "32-bit: cap - len": (straight([sub(C, L)], bits=32), "accepted"),
    "32-bit: len + n (wraps at 2^32, not 2^64)": (guarded(("lt", N, f"c:{2**32 - 1}"), [add(L, N)], bits=32), "CR008"),
    "32-bit: a comparison constant outside size_t": (guarded(("lt", N, f"c:{2**32}"), [add(N, "c:1")], bits=32),
                                                    "unsupported"),
    "32-bit: an arithmetic constant outside size_t": (straight([add(N, M)], bits=32), "unsupported"),
    # Entry relations, unconditional and conditional.
    "cap - len (len <= cap)": (straight([sub(C, L)]), "accepted"),
    "len - cap": (straight([sub(L, C)]), "CR008"),
    "max - len after max > 0": (guarded(("gt", X, "c:0"), [sub(X, L)]), "accepted"),
    "max - len without max > 0": (straight([sub(X, L)]), "CR008"),
    "max - len after max >= 0 (the condition is not established)": (guarded(("ge", X, "c:0"), [sub(X, L)]), "CR008"),
    "max - len on the max > 0 false edge": (guarded(("gt", X, "c:0"), ["define_int 0 @12"], (f"return_int 0",)) .replace(
        "block 2\n  return_int 0\n", f"block 2\n  {sub(X, L)}\n  return_int 0\n"), "CR008"),
    "cap - len without the relation": (straight([sub(C, L)], relations=()), "CR008"),
    # Short-circuit: the guarded difference only where its guard holds.
    "len + n after max > 0 and n <= max - len": (
        header() + block(0, LOADS, "compare_branch gt v:13 c:0 @11 1 3") +
        block(1, [sub(X, L, 0)], f"compare_branch gt v:7 v:{FREE[0]} @11 3 2") +
        block(2, [add(L, N, 1)], "return_int 1") + block(3, [], "return_int -1"), "accepted"),
    "max - len before its guard": (
        header() + block(0, LOADS + [sub(X, L, 0)], "compare_branch gt v:13 c:0 @11 1 2") +
        block(1, [], "return_int 1") + block(2, [], "return_int 0"), "CR008"),
    # Branch-local facts.
    "a fact used on its own edge": (guarded(("le", N, "c:10"), [add(N, "c:5")]), "accepted"),
    "a fact used after the join": (
        header() + block(0, LOADS, "compare_branch le v:7 c:10 @11 1 2") + block(1, [], "edges 3") +
        block(2, [], "edges 3") + block(3, [add(N, M)], "return_int 1"), "CR008"),
    "a fact from the sibling edge": (guarded(("le", N, "c:10"), ["define_int 0 @12"], ("return_int 0",)).replace(
        "block 2\n  return_int 0\n", f"block 2\n  {add(N, M)}\n  return_int 0\n"), "CR008"),
    # One unsafe path among safe ones.
    "one unsafe path among safe ones": (
        header() + block(0, LOADS, "compare_branch gt v:13 c:0 @11 1 3") +
        block(1, [sub(X, L, 0)], f"compare_branch gt v:7 v:{FREE[0]} @11 2 3") + block(2, [], "return_int -1") +
        block(3, [sub(C, L, 1)], f"compare_branch gt v:7 v:{FREE[1]} @14 4 5") +
        block(4, [add(L, N, 2)], "return_int 1") + block(5, [], "return_int 0"), "CR008"),
    # Equal premises; infeasible paths are sound, and never hide a feasible unsafe path.
    "len <= cap and cap <= len": (straight([sub(C, L), sub(L, C, 1)], relations=("le 2 3", "le 3 2")), "accepted"),
    "an infeasible path": (
        header() + block(0, LOADS, "compare_branch gt v:7 c:10 @11 1 3") +
        block(1, [], "compare_branch lt v:7 c:5 @11 2 3") + block(2, [add(N, M)], "return_int 1") +
        block(3, [], "return_int 0"), "accepted"),
    "an infeasible path beside an unsafe feasible one": (
        header() + block(0, LOADS, "compare_branch gt v:7 c:10 @11 1 3") +
        block(1, [], "compare_branch lt v:7 c:5 @11 2 3") + block(2, [add(N, M)], "return_int 1") +
        block(3, [add(N, "c:1", 1)], "return_int 0"), "CR008"),
    # Symbol integrity.
    "a result symbol reused": (straight([add(N, "c:0", 0), f"value_add {FREE[1]} v:7 c:0 {FREE[0] + 1} @12"]),
                               "unsupported"),
    "a result symbol that is an entry symbol": (straight(["value_add 20 v:7 c:0 4 @12"]), "unsupported"),
    "a result symbol that is the formal's symbol": (straight(["value_add 20 v:7 c:0 8 @12"]), "unsupported"),
    "a load claiming another member's symbol": (
        header() + block(0, load(2, 11, claim=5) + load(3, 12), "return_int 1"), "CR008"),
    # Stale relations after writes.
    "a load of len after len was rewritten": (
        header() + block(0, ["define_int 0 @9", "store_member 1 0 2 ulong 64 256 0 0 @9"] + load(2, 11), "return_int 1"),
        "CR008"),
    "len's entry value read before len was rewritten": (
        header() + block(0, load(2, 11) + load(3, 12) + ["define_int 0 @11",
                                                       "store_member 1 0 2 ulong 64 256 0 6 @11", sub(C, L)],
                         "return_int 1"), "accepted"),
    # The verifier's own limits: a long dependent chain outgrows the elimination bound (at most 96
    # premises) and is refused, not decided with wrapped arithmetic.
    "a short dependent chain": (straight([sub(N if k == 0 else f"v:{FREE[k - 1]}", "c:0", k) for k in range(8)]),
                                "accepted"),
    "a long dependent chain exceeds the elimination bound": (
        straight([sub(N if k == 0 else f"v:{FREE[k - 1]}", "c:0", k) for k in range(40)]), "CR008"),
    # Shape: arithmetic and comparisons need the path facts; shared receivers may compute.
    "arithmetic without path facts": (straight([add(N, "c:0")], facts=False).replace(" v:7 ", " c:0 "), "unsupported"),
    "shared: checked arithmetic": (straight([sub(C, L)], mode="shared"), "accepted"),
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
    out = []
    for line in lines:
        row = strip(json.loads(line))
        if isinstance(row.get("state"), dict):
            row["state"]["slots"] = ["-" if i == 0 and b == "n" else b for i, b in enumerate(row["state"]["slots"])]
        out.append(json.dumps(row, sort_keys=True))
    return out


# ---- exhaustive small domain ----
VARS = {"n": N, "len": L, "cap": C}
OPS = ["gt", "ge", "lt", "le", "eq", "ne"]
HOLDS = {"gt": lambda a, b: a > b, "ge": lambda a, b: a >= b, "lt": lambda a, b: a < b, "le": lambda a, b: a <= b,
         "eq": lambda a, b: a == b, "ne": lambda a, b: a != b}
BOUND = 5


def small_case(rng):
    """Bound every variable to [0, BOUND] by path facts, add up to three random facts, then one checked
    operation reachable only through the true edges. Returns (graph, facts, operation)."""
    facts = [("le", v, ("c", BOUND)) for v in VARS]
    for _ in range(rng.randrange(0, 4)):
        a = rng.choice(list(VARS))
        b = ("v", rng.choice([x for x in VARS if x != a])) if rng.random() < 0.6 else ("c", rng.randrange(0, BOUND + 1))
        facts.append((rng.choice(OPS), a, b))
    kind = rng.choice(["sub", "sub", "add"])
    x, y = rng.choice(list(VARS)), rng.choice(list(VARS))
    if kind == "add":
        operation = ("add", ("v", x), ("c", MAX64 - rng.randrange(0, 2 * BOUND + 1)))
    else:
        operation = ("sub", ("v", x), ("v", y) if rng.random() < 0.7 else ("c", rng.randrange(0, BOUND + 2)))
    text = header(relations=())
    blocks, last = [], len(facts)
    for k, (op, a, b) in enumerate(facts):
        rhs = VARS[b[1]] if b[0] == "v" else f"c:{b[1]}"
        body = LOADS if k == 0 else []
        blocks.append(block(k, body, f"compare_branch {op} {VARS[a]} {rhs} @11 {k + 1} {last + 1}"))
    o = lambda t: VARS[t[1]] if t[0] == "v" else f"c:{t[1]}"
    blocks.append(block(last, [(add if operation[0] == "add" else sub)(o(operation[1]), o(operation[2]))],
                        "return_int 1"))
    blocks.append(block(last + 1, [], "return_int 0"))
    return text + "".join(blocks), facts, operation


def safe(facts, operation):
    """Brute force: the operation's mathematical result is in [0, 2^64 - 1] on every valuation in the
    small domain satisfying the facts (the facts include the bounds, so this domain is exact)."""
    names = list(VARS)
    value = lambda env, t: env[t[1]] if t[0] == "v" else t[1]
    for values in itertools.product(range(BOUND + 1), repeat=len(names)):
        env = dict(zip(names, values))
        if not all(HOLDS[op](env[a], value(env, b)) for op, a, b in facts):
            continue
        kind, l, r = operation
        result = value(env, l) + value(env, r) if kind == "add" else value(env, l) - value(env, r)
        if not 0 <= result <= MAX64:
            return False
    return True


with tempfile.TemporaryDirectory() as work:
    if opts.modules:
        modules = opts.modules
    else:
        import sys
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
            same = n_exits[-1:] == l_exits[-1:] and n_states <= l_states and (
                expected != "accepted" or (n_states == l_states and all('"holds": true' in x for x in l_states)))
            ok, compared = same, compared + 1
            detail = f"; return states {len(n_states)} native, {len(l_states)} Lean" + ("" if same else " DIFFER")
        print(f"{'ok  ' if ok else 'FAIL'} {name}: kernel {native}, Lean {replay}{detail}")
        if not ok:
            failed.append(name)

    rng = random.Random(opts.seed)
    tally = {"accepted_safe": 0, "rejected_safe": 0, "rejected_unsafe": 0, "accepted_unsafe": 0}
    for k in range(0 if opts.only else opts.random):
        text, facts, operation = small_case(rng)
        native, replay = kernel(text), lean("invocation", text).strip()
        truth = safe(facts, operation)
        accepted = native == "accepted"
        tally[f"{'accepted' if accepted else 'rejected'}_{'safe' if truth else 'unsafe'}"] += 1
        agree = (native == "accepted") == (replay == "accepted") and native in ("accepted", "CR008")
        if not agree or (accepted and not truth):
            failed.append(f"small domain {k}: facts {facts}, operation {operation}: kernel {native}, Lean {replay}, "
                          f"brute force {'safe' if truth else 'unsafe'}")
            print("FAIL " + failed[-1])
    if not opts.only:
        print(f"small domain: {opts.random} cases, {tally} (accepted_unsafe must be 0; rejected_safe is the "
              f"procedure's incompleteness)")
    if failed:
        raise SystemExit(f"{len(failed)} path-arithmetic graph checks failed")
    print(f"{len(cases)} path-arithmetic graphs judged identically by the kernel and Lean; return states compared "
          f"for {compared}; {opts.random} small-domain cases sound against brute force")
