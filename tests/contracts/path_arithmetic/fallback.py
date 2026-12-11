"""The entailment's plain-elimination fallback: permanent controls (M4 closure).

`pathEntails` (Lean) and its native port decide whether path facts entail a goal row: the goal is a
nonpositive constant, or the premises with the negated goal are shown infeasible. The primary attempt
(M2d) eliminates after equality substitution. When it establishes nothing, a fallback eliminates over
the original premises. Both attempts keep the elimination's limits (96 premises, 1024 pairs per
column, the coefficient bounds), so the total is at most two bounded eliminations, each concluding
only from a checked infeasibility certificate.

The probes (`crust-ir --entails-rows`, Lean `entails-rows`; the first row is the goal) report which
attempt establishes the goal: `primary`, `fallback` or `undecided`. With expected verdicts fixed by
hand, identical in both engines:

1. the production-derived case (buf_on_data's growth path at ee63966: after substitution one column
   needs 25 x 58 = 1450 pairs, over the limit; plain elimination closes it with 840): `fallback`;
2. a primary-only success: an equality fan-out that plain elimination cannot handle within the pair
   limit, and substitution reduces: `primary`;
3. dual refusals: an unentailed goal; and reasoning-limit controls: a true entailment over more than
   96 premises, and one whose every attempt exceeds the pair limit, are `undecided` (exhausting a
   limit never yields success);
4. a seeded small-domain comparison: random systems bounding every variable to [0, 3]; every goal
   either engine establishes (by either attempt) must hold for every integer valuation satisfying the
   premises (brute force), and the two engines must agree.

The run also reports the time of each probe.
"""
import argparse
import itertools
import random
import subprocess
import tempfile
import time
from pathlib import Path

cli = argparse.ArgumentParser(description=__doc__)
cli.add_argument("--kernel", required=True)
cli.add_argument("--lean", required=True)
cli.add_argument("--modules", type=Path, required=True, help="compiled model directory (LEAN_PATH)")
cli.add_argument("--random", type=int, default=60)
cli.add_argument("--seed", type=int, default=20261211)
opts = cli.parse_args()
here = Path(__file__).resolve().parent


def text(rows):
    return "\n".join(" ".join(str(c) for c in r) for r in rows) + "\n"


def unit(n, k, c=1):
    r = [0] * (n + 1)
    r[k + 1] = c
    return r


def row(n, const, **coeffs):
    r = [const] + [0] * n
    for k, c in coeffs.items():
        r[int(k[1:]) + 1] = c
    return r


def fanout(width):
    """z (x0) equals each of x1..x{width}: 2*width premise rows over column 1, so plain elimination of
    z needs width*(width+1) pairs; x1 <= 5; goal z <= 5. Substitution eliminates the equalities."""
    n = width + 1
    rows = [row(n, -5, x0=1)]  # goal: z - 5 <= 0
    for i in range(1, width + 1):
        rows.append(row(n, 0, x0=1, **{f"x{i}": -1}))
        rows.append(row(n, 0, x0=-1, **{f"x{i}": 1}))
    rows.append(row(n, -5, x1=1))
    return rows


production = [[int(c) for c in line.split()] for line in
              (here / "fixtures/fallback_growth.rows").read_text().splitlines() if line.split()]
N = 3
cases = {
    "production-derived: buf_on_data growth (1450 pairs after substitution, 840 plain)": (production, "fallback"),
    "primary only: a 33-way equality fan-out (1122 plain pairs)": (fanout(33), "primary"),
    "primary: a direct consequence (x0 <= 2 from x0 <= 1)": ([row(N, -2, x0=1), row(N, -1, x0=1)], "primary"),
    "constant goal": ([row(N, -1)], "primary"),
    "dual refusal: x0 <= 4 from x0 <= 5": ([row(N, -4, x0=1), row(N, -5, x0=1)], "undecided"),
    "dual refusal: an unrelated premise": ([row(N, 0, x0=1, x1=-1), row(N, -5, x2=1)], "undecided"),
    "reasoning limit: a true entailment over 97 premises": (
        [row(N, -1, x0=1), row(N, -1, x0=1)] + [row(N, -7, x2=1)] * 96, "undecided"),
    "reasoning limit: every attempt over the pair limit (x0 first: 33 x 34 pairs, no equalities)": (
        [row(N, -1, x1=1)] + [row(N, -k, x0=1, x1=-1) for k in range(1, 34)] +
        [row(N, -k, x0=-1, x1=1) for k in range(1, 34)] + [row(N, -1, x1=1)], "undecided"),
    "fallback only: the production-derived case with an unrelated premise added": (
        production + [[-3] + [0] * (len(production[0]) - 2) + [1]], "fallback"),
}


def brute(goal, premises, bound=3):
    n = len(goal) - 1
    value = lambda r, env: r[0] + sum(c * x for c, x in zip(r[1:], env))
    return all(value(goal, env) <= 0 for env in itertools.product(range(bound + 1), repeat=n)
               if all(value(p, env) <= 0 for p in premises))


def small(rng, n=3):
    premises = []
    for k in range(n):  # 0 <= xk <= 3
        premises.append(row(n, 0, **{f"x{k}": -1}))
        premises.append(row(n, -3, **{f"x{k}": 1}))
    for _ in range(rng.randrange(1, 5)):  # random facts, and some equalities
        r = [rng.randrange(-4, 5)] + [rng.randrange(-2, 3) for _ in range(n)]
        premises.append(r)
        if rng.random() < 0.3:
            premises.append([-c for c in r])
    goal = [rng.randrange(-4, 5)] + [rng.randrange(-2, 3) for _ in range(n)]
    return [goal] + premises


with tempfile.TemporaryDirectory() as work:
    (Path(work) / "Run.lean").write_text("import ResourceCFG\n")
    env = {"PATH": "/usr/bin:/bin", "LC_ALL": "C", "LEAN_PATH": str(opts.modules)}

    def probe(rows):
        path = Path(work) / "rows.txt"
        path.write_text(text(rows))
        t0 = time.perf_counter()
        native = subprocess.run([opts.kernel, "--entails-rows"], input=text(rows), capture_output=True, text=True,
                                timeout=600).stdout.strip()
        t1 = time.perf_counter()
        lean = subprocess.run([opts.lean, "--run", Path(work) / "Run.lean", "entails-rows", path], cwd=work, env=env,
                              capture_output=True, text=True, timeout=1200).stdout.strip()
        return native, lean, (t1 - t0) * 1000

    failed = []
    for label, (rows, expected) in cases.items():
        native, lean, ms = probe(rows)
        ok = native == lean == expected
        print(f"{'ok  ' if ok else 'FAIL'} {label}: native {native}, Lean {lean} (native {ms:.1f} ms)")
        if not ok:
            failed.append(label)

    rng = random.Random(opts.seed)
    tally = {"primary": 0, "fallback": 0, "undecided": 0}
    for k in range(opts.random):
        rows = small(rng)
        native, lean, _ = probe(rows)
        truth = brute(rows[0], rows[1:])
        claimed = native in ("primary", "fallback") or lean in ("primary", "fallback")
        if native != lean or (claimed and not truth) or native not in tally:
            failed.append(f"small domain {k}: native {native}, Lean {lean}, brute force {truth}: {rows}")
            print("FAIL " + failed[-1])
        else:
            tally[native] += 1
    print(f"small domain: {opts.random} systems, {tally} (every established goal holds by brute force)")
    if failed:
        raise SystemExit(f"{len(failed)} fallback controls failed")
    print(f"{len(cases)} fallback controls and {opts.random} small-domain systems: native and Lean agree, sound")
