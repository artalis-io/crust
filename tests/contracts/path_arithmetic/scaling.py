"""Reassigned scalar locals, multiplication and division by constants (M2d): graph qualification.

A record provider with path facts may reassign a scalar local (`value_set`: the local denotes
another symbol; the earlier symbol and its facts are unchanged and no longer describe the
local), multiply by a constant (`value_mul`: `k·a ≤ 2^bits − 1` must be entailed) and divide
by a positive constant (`value_div`: the exact quotient `⌊a / k⌋`, by its integer rows
`k·d ≤ a ≤ k·d + k − 1`). Reading an unassigned local is CR001.

Evidence, never only agreement between the two implementations:
  1. deterministic cases at exact full-width boundaries, verdicts fixed by hand;
  2. a seeded small-domain comparison: every variable bounded to [0, 6] by path facts, random
     facts, then a multiplication (a full-width boundary factor) or a division and a check on
     the quotient; each admitted operation and each accepted quotient check is compared with
     brute-force enumeration in Python's arbitrary-precision integers;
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
cli.add_argument("--modules", type=Path, required=True)
cli.add_argument("--only")
cli.add_argument("--random", type=int, default=160)
cli.add_argument("--seed", type=int, default=20261210)
opts = cli.parse_args()
sys.path.insert(0, str(Path(__file__).resolve().parent))
from graph_text import FREE, LOADS, MAX64, C, L, N, X, add, block, guarded, header, straight, sub  # noqa: E402


def mul(a, k, j=0):
    return f"value_mul {FREE[j]} {a} c:{k} {FREE[j] + 1} @12"


def div(a, k, j=0):
    return f"value_div {FREE[j]} {a} c:{k} {FREE[j] + 1} @12"


def assign(target, source):
    return f"value_set {target} {source} @12"


R = lambda j: f"v:{FREE[j]}"   # the result local of operation j
U = 90                          # an extent local never assigned (FREE stops below it)
H = (MAX64 - 1) // 2            # floor((2^64 - 1) / 2) = 2^63 - 1

cases = {
    # Multiplication at exact representability boundaries.
    "n * 1": (straight([mul(N, 1)]), "accepted"),
    "n * 2 (n may exceed 2^63 - 1)": (straight([mul(N, 2)]), "CR008"),
    "n * 2 after n <= 2^63 - 1": (guarded(("le", N, f"c:{H}"), [mul(N, 2)]), "accepted"),
    "n * 2 after n <= 2^63 (one too many)": (guarded(("le", N, f"c:{H + 1}"), [mul(N, 2)]), "CR008"),
    "n * 3 after n <= (2^64 - 1) / 3": (guarded(("le", N, f"c:{MAX64 // 3}"), [mul(N, 3)]), "accepted"),
    "n * 3 after n <= (2^64 - 1) / 3 + 1": (guarded(("le", N, f"c:{MAX64 // 3 + 1}"), [mul(N, 3)]), "CR008"),
    "SIZE_MAX * 1": (straight([mul(f"c:{MAX64}", 1)]), "accepted"),
    "SIZE_MAX * 2 (no wrap in the verifier)": (straight([mul(f"c:{MAX64}", 2)]), "CR008"),
    "n * SIZE_MAX after n <= 1": (guarded(("le", N, "c:1"), [mul(N, MAX64)]), "accepted"),
    "n * SIZE_MAX after n <= 2": (guarded(("le", N, "c:2"), [mul(N, MAX64)]), "CR008"),
    "n * 0 (not a positive constant)": (straight([mul(N, 0)]), "unsupported"),
    "n * 2^64 (outside size_t)": (straight([mul(N, 2 ** 64)]), "unsupported"),
    "n * v (a symbolic factor)": (straight([mul(N, 1).replace(" c:1 ", f" {L} ")]), "unsupported"),
    # Division: exact quotients, truncation, zero divisors.
    "n / 1": (straight([div(N, 1)]), "accepted"),
    "n / 0": (straight([div(N, 0)]), "unsupported"),
    "SIZE_MAX / 2 is 2^63 - 1": (straight([div(f"c:{MAX64}", 2), sub(f"c:{H}", R(0), 1), sub(R(0), f"c:{H}", 2)]),
                                 "accepted"),
    "SIZE_MAX / 2 is not 2^63": (straight([div(f"c:{MAX64}", 2), sub(R(0), f"c:{H + 1}", 1)]), "CR008"),
    "7 / 2 is 3 (truncation)": (straight([div("c:7", 2), sub("c:3", R(0), 1), sub(R(0), "c:3", 2)]), "accepted"),
    "7 / 2 is not 4": (straight([div("c:7", 2), sub(R(0), "c:4", 1)]), "CR008"),
    "n / 2 <= n": (straight([div(N, 2), sub(N, R(0), 1)]), "accepted"),
    "2 * (n / 2) <= n": (straight([div(N, 2), mul(R(0), 2, 1), sub(N, R(1), 2)]), "accepted"),
    "n <= 2 * (n / 2) does not hold for odd n": (straight([div(N, 2), mul(R(0), 2, 1), sub(R(1), N, 2)]), "CR008"),
    # Capacity doubling (buf_on_data lines 17-20): cap * 2 only where cap <= SIZE_MAX / 2.
    "cap * 2 after cap <= SIZE_MAX / 2": (
        header() + block(0, LOADS + [div(f"c:{MAX64}", 2)], f"compare_branch gt {C} {R(0)} @11 1 2") +
        block(1, [], "return_int 1") + block(2, [mul(C, 2, 1)], "return_int 0"), "accepted"),
    "cap * 2 on the cap > SIZE_MAX / 2 edge": (
        header() + block(0, LOADS + [div(f"c:{MAX64}", 2)], f"compare_branch gt {C} {R(0)} @11 1 2") +
        block(1, [mul(C, 2, 1)], "return_int 1") + block(2, [], "return_int 0"), "CR008"),
    "cap * 2 after cap <= SIZE_MAX / 2 + 1": (
        header() + block(0, LOADS + [div(f"c:{MAX64}", 2), add(R(0), "c:1", 1)],
                         f"compare_branch gt {C} {R(1)} @11 1 2") +
        block(1, [], "return_int 1") + block(2, [mul(C, 2, 2)], "return_int 0"), "CR008"),
    # Reassigned locals: definite initialization, stale facts, branch-specific assignments.
    "an unassigned local compared": (straight([]).replace("return_int 1", f"compare_branch gt v:{U} c:0 @12 1 1") +
                                     block(1, [], "return_int 0"), "CR001"),
    "an unassigned local multiplied": (straight([mul(f"v:{U}", 2)]), "CR001"),
    "an assignment from an unassigned local": (straight([assign(FREE[0], U)]), "CR001"),
    "assigned, then compared": (straight([assign(U, 7)]).replace("return_int 1", f"compare_branch gt v:{U} c:0 @12 1 1") +
                                block(1, [], "return_int 0"), "accepted"),
    "reassigned: the new value's facts apply": (
        guarded(("le", N, "c:10"), [assign(U, 12), assign(U, 7), mul(f"v:{U}", 2, 1)]), "accepted"),
    "reassigned: the old value's facts do not apply": (
        guarded(("le", N, "c:10"), [assign(U, 7), assign(U, 12), mul(f"v:{U}", 2, 1)]), "CR008"),
    "assigned on one branch only, read after the join": (
        header() + block(0, LOADS, f"compare_branch le {N} c:10 @11 1 2") + block(1, [assign(U, 7)], "edges 3") +
        block(2, [], "edges 3") + block(3, [mul(f"v:{U}", 1)], "return_int 1"), "CR001"),
    "assigned differently on each branch, each path judged": (
        header() + block(0, LOADS, f"compare_branch le {N} c:10 @11 1 2") + block(1, [assign(U, 7)], "edges 3") +
        block(2, [assign(U, 12)], "edges 3") + block(3, [mul(f"v:{U}", 2, 1)], "return_int 1"), "CR008"),
    "assigned differently on each branch, both safe": (
        header() + block(0, LOADS, f"compare_branch le {N} c:10 @11 1 2") + block(1, [assign(U, 7)], "edges 3") +
        block(2, [div(f"c:{MAX64}", 4), assign(U, FREE[0])], "edges 3") + block(3, [mul(f"v:{U}", 2, 1)],
                                                                                 "return_int 1"), "accepted"),
    "an assignment to itself": (straight([assign(7, 7)]), "unsupported"),
    "a result symbol reused by a scaling": (straight([mul(N, 1), mul(N, 1).replace(f"value_mul {FREE[0]}", f"value_mul {FREE[2]}")]),
                                            "unsupported"),
    "shared: scaling and assignment": (straight([div(N, 2), assign(U, FREE[0])], mode="shared"), "accepted"),
    # The verifier's own limits: large factors grow coefficients; refusal, never wrapping.
    "a chain of doublings within the elimination bound": (
        guarded(("le", N, "c:1"), [mul(N, 2, 0)] + [mul(R(j), 2, j + 1) for j in range(6)]), "accepted"),
    "a chain beyond the elimination bound": (
        guarded(("le", N, "c:1"), [mul(N, 2, 0)] + [mul(R(j), 2, j + 1) for j in range(38)]), "CR008"),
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


VARS = {"n": N, "len": L, "cap": C}
HOLDS = {"gt": lambda a, b: a > b, "ge": lambda a, b: a >= b, "lt": lambda a, b: a < b, "le": lambda a, b: a <= b,
         "eq": lambda a, b: a == b, "ne": lambda a, b: a != b}
BOUND = 6


def small_case(rng):
    facts = [("le", v, ("c", BOUND)) for v in VARS]
    for _ in range(rng.randrange(0, 3)):
        a = rng.choice(list(VARS))
        b = ("v", rng.choice([x for x in VARS if x != a])) if rng.random() < 0.6 else ("c", rng.randrange(0, BOUND + 1))
        facts.append((rng.choice(list(HOLDS)), a, b))
    x = rng.choice(list(VARS))
    if rng.random() < 0.5:
        k = rng.choice([1, 2, 3, MAX64 // BOUND, MAX64 // BOUND + 1, MAX64 // 5, MAX64 // 7 + 1])
        operation = ("mul", x, k, None)
    else:
        k = rng.randrange(1, 5)
        c = rng.randrange(0, BOUND + 2)
        operation = ("div", x, k, (rng.choice(["le", "ge"]), c))   # then check quotient op c
    blocks, last = [], len(facts)
    for j, (op, a, b) in enumerate(facts):
        rhs = VARS[b[1]] if b[0] == "v" else f"c:{b[1]}"
        blocks.append(block(j, LOADS if j == 0 else [], f"compare_branch {op} {VARS[a]} {rhs} @11 {j + 1} {last + 1}"))
    kind, var, k, check = operation
    if kind == "mul":
        ops = [mul(VARS[var], k)]
    else:
        ops = [div(VARS[var], k)] + ([sub(f"c:{check[1]}", R(0), 1)] if check[0] == "le" else
                                     [sub(R(0), f"c:{check[1]}", 1)])
    blocks.append(block(last, ops, "return_int 1"))
    blocks.append(block(last + 1, [], "return_int 0"))
    return header(relations=()) + "".join(blocks), facts, operation


def safe(facts, operation):
    names = list(VARS)
    value = lambda env, t: env[t[1]] if t[0] == "v" else t[1]
    kind, var, k, check = operation
    for values in itertools.product(range(BOUND + 1), repeat=len(names)):
        env = dict(zip(names, values))
        if not all(HOLDS[op](env[a], value(env, b)) for op, a, b in facts):
            continue
        if kind == "mul" and not env[var] * k <= MAX64:
            return False
        if kind == "div":
            q = env[var] // k   # the exact unsigned quotient
            if (check[0] == "le" and q > check[1]) or (check[0] == "ge" and q < check[1]):
                return False
    return True


with tempfile.TemporaryDirectory() as work:
    env = {"PATH": "/usr/bin:/bin", "LC_ALL": "C", "LEAN_PATH": str(opts.modules)}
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
            ok = n_exits[-1:] == l_exits[-1:] and n_states == l_states and all('"holds": true' in x for x in l_states)
            compared += 1
            detail = f"; return states {len(n_states)} native, {len(l_states)} Lean" + ("" if ok else " DIFFER")
        print(f"{'ok  ' if ok else 'FAIL'} {name}: kernel {native}, Lean {replay}{detail}")
        if not ok:
            failed.append(name)

    rng = random.Random(opts.seed)
    tally = {"accepted_safe": 0, "rejected_safe": 0, "rejected_unsafe": 0, "accepted_unsafe": 0}
    for j in range(0 if opts.only else opts.random):
        text, facts, operation = small_case(rng)
        native, replay = kernel(text), lean("invocation", text).strip()
        truth = safe(facts, operation)
        accepted = native == "accepted"
        tally[f"{'accepted' if accepted else 'rejected'}_{'safe' if truth else 'unsafe'}"] += 1
        agree = (native == "accepted") == (replay == "accepted") and native in ("accepted", "CR008")
        if not agree or (accepted and not truth):
            failed.append(f"small domain {j}: facts {facts}, operation {operation}: kernel {native}, Lean {replay}, "
                          f"brute force {'safe' if truth else 'unsafe'}")
            print("FAIL " + failed[-1])
    if not opts.only:
        print(f"small domain: {opts.random} cases, {tally} (accepted_unsafe must be 0)")
    if failed:
        raise SystemExit(f"{len(failed)} scaling and assignment graph checks failed")
    print(f"{len(cases)} scaling and assignment graphs judged identically by the kernel and Lean; return states "
          f"compared for {compared}; {opts.random} small-domain cases sound against brute force")
