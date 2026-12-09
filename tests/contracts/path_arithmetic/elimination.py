"""The M2c elimination limits (Fourier–Motzkin with exact integers): permanent controls.

Both engines decide `close(rows)`: is the system {c + Σ aᵢ·xᵢ ≤ 0} shown infeasible? The
native kernel (`crust-ir --close-rows`) computes in checked __int128 and drops a derived
row whose computation would overflow. Lean (`close-rows`) uses unbounded integers and
drops a derived row with a coefficient of magnitude ≥ 2^512. Both refuse more than 96
premises or more than 1024 pairs in one column. A dropped derived row only removes
consequences, so the controls establish, with expected verdicts fixed by hand:

1. the exact __int128 boundaries: a combination whose sum is just inside is kept, and one
   just outside is dropped, and native then answers `undecided` (never wrapped, never
   `infeasible` from a corrupted row);
2. the documented conservative difference: systems Lean shows infeasible that native
   leaves undecided because a product exceeds __int128; and Lean's own 2^512 bound;
3. the premise and pair limits at exactly the limit, and one past it: past it, a trivially
   infeasible system is `undecided` in both (exhausting a limit never yields success);
4. malformed input;
5. a seeded random differential over bounded systems (every variable in [0, 3]) whose
   rows are scaled toward the native limit: an `infeasible` verdict from either engine
   must agree with brute force, and native `infeasible` must imply Lean `infeasible`.
"""
import argparse
import itertools
import random
import subprocess
import tempfile
from pathlib import Path

cli = argparse.ArgumentParser(description=__doc__)
cli.add_argument("--kernel", required=True)
cli.add_argument("--lean", required=True)
cli.add_argument("--modules", type=Path, required=True, help="compiled model directory (LEAN_PATH)")
cli.add_argument("--random", type=int, default=40)
cli.add_argument("--seed", type=int, default=20261209)
opts = cli.parse_args()

I128 = 2 ** 127  # __int128 holds [-2^127, 2^127 - 1]
P = 2 ** 63


def text(rows):
    return "".join(" ".join(str(v) for v in r) + "\n" for r in rows)


def boundary(q2):
    """p: 2^63·x0 + 2^63·x1 <= 0; q: 1 - 2^63·x0 + q2·x1 <= 0; x1 >= 0. Infeasible (p + q gives
    1 + (2^63 + q2)·x1 <= 0). Eliminating x0 forms 2^63·2^63 + 2^63·q2 in the x1 column."""
    return [[0, P, P], [1, -P, q2], [0, 0, -1]]


def product(a):
    """a·x0 - x1 <= 0 and 1 - a·x0 + x1 <= 0: infeasible (their sum is 1 <= 0); eliminating x0
    forms the products a·a and a·(-a) before they cancel."""
    return [[0, a, -1], [1, -a, 1]]


def limit_premises(n):
    """A constant contradiction (1 <= 0) among n premises."""
    return [[1, 0]] + [[0, 0]] * (n - 1)


def limit_pairs(pos, neg):
    """i + x <= 0 for i < pos, and -j - x <= 0 for j < neg: one column with pos·neg pairs;
    infeasible (i = 1, j = 0 gives 1 <= 0)."""
    return [[i, 1] for i in range(pos)] + [[-j, -1] for j in range(neg)]


# label: (rows or raw text, truly infeasible?, expected native, expected Lean)
CASES = {
    "a unit contradiction": ([[0, 1], [1, -1]], True, "infeasible", "infeasible"),
    "a feasible system": ([[0, 1], [0, -1]], False, "undecided", "undecided"),
    "__int128: the eliminated sum is 2^127 - 2^63 (kept)": (boundary(P - 1), True, "infeasible", "infeasible"),
    "__int128: the eliminated sum is 2^127 (dropped)": (boundary(P), True, "undecided", "infeasible"),
    "__int128: a product 2^120 (kept)": (product(2 ** 60), True, "infeasible", "infeasible"),
    "__int128: a product 2^140 (dropped; the conservative difference)": (product(2 ** 70), True, "undecided",
                                                                       "infeasible"),
    "__int128: the most negative coefficient is read": ([[0, -I128], [1, 0]], True, "infeasible", "infeasible"),
    "Lean: a derived coefficient 2^600 (dropped; native refuses the input)": (
        [[0, 2 ** 300, 2 ** 300], [1, -2 ** 300, 0], [0, 0, -1]], True, "malformed", "undecided"),
    "96 premises": (limit_premises(96), True, "infeasible", "infeasible"),
    "97 premises (past the limit)": (limit_premises(97), True, "undecided", "undecided"),
    "1024 pairs in a column": (limit_pairs(32, 32), True, "infeasible", "infeasible"),
    "1056 pairs in a column (past the limit)": (limit_pairs(33, 32), True, "undecided", "undecided"),
    "malformed: a coefficient 2^127": ([[0, I128], [1, 0]], None, "malformed", "infeasible"),
    "malformed: a non-numeric token": ("0 1\n1 x\n", None, "malformed", "malformed"),
    "malformed: a doubled sign": ("0 1\n--1 0\n", None, "malformed", "malformed"),
    "malformed: rows of different widths": ("0 1\n1\n", None, "malformed", "malformed"),
}


def brute(rows, bound=3):
    names = len(rows[0]) - 1
    return not any(all(r[0] + sum(a * x for a, x in zip(r[1:], xs)) <= 0 for r in rows)
                   for xs in itertools.product(range(bound + 1), repeat=names))


with tempfile.TemporaryDirectory() as work:
    (Path(work) / "Run.lean").write_text("import ResourceCFG\n")
    env = {"PATH": "/usr/bin:/bin", "LC_ALL": "C", "LEAN_PATH": str(opts.modules)}
    rows_file = Path(work) / "rows.txt"

    def judge(body):
        rows_file.write_text(body)
        native = subprocess.run([opts.kernel, "--close-rows"], stdin=rows_file.open(), capture_output=True,
                                text=True, timeout=60).stdout.strip()
        lean = subprocess.run([opts.lean, "--run", Path(work) / "Run.lean", "close-rows", rows_file], cwd=work,
                              env=env, capture_output=True, text=True, timeout=300).stdout.strip()
        return native, lean

    failed = []
    for label, (rows, truth, want_native, want_lean) in CASES.items():
        native, lean = judge(rows if isinstance(rows, str) else text(rows))
        sound = truth is not False or (native != "infeasible" and lean != "infeasible")
        ok = native == want_native and lean == want_lean and sound and not (native == "infeasible" != lean)
        print(f"{'ok  ' if ok else 'FAIL'} {label}: native {native}, Lean {lean}")
        if not ok:
            failed.append(label)

    rng = random.Random(opts.seed)
    tally = {"both": 0, "lean_only": 0, "neither": 0}
    for k in range(opts.random):
        names = rng.randrange(2, 4)
        # Every variable in [0, 3] (x - 3 <= 0, -x <= 0), so brute force over that box is exact.
        rows = ([[-3] + [1 if i == v else 0 for i in range(names)] for v in range(names)] +
                [[0] + [-1 if i == v else 0 for i in range(names)] for v in range(names)])
        for _ in range(rng.randrange(1, 4)):
            scale = rng.choice([1, 2 ** rng.randrange(1, 64), rng.randrange(1, 2 ** 62)])
            row = [rng.randrange(-4, 5) for _ in range(names + 1)]
            rows.append([scale * v for v in row])
        native, lean = judge(text(rows))
        truth = brute(rows)
        ok = (native in ("infeasible", "undecided") and lean in ("infeasible", "undecided") and
              (native != "infeasible" or lean == "infeasible") and
              (native != "infeasible" or truth) and (lean != "infeasible" or truth))
        tally["both" if native == "infeasible" else "lean_only" if lean == "infeasible" else "neither"] += 1
        if not ok:
            failed.append(f"random {k}: {rows}: native {native}, Lean {lean}, truly infeasible {truth}")
            print("FAIL " + failed[-1])
    print(f"random: {opts.random} bounded systems scaled toward the native limit: infeasible in both "
          f"{tally['both']}, Lean only {tally['lean_only']} (native conservative), neither {tally['neither']}; "
          f"every infeasible verdict confirmed by brute force")
    if failed:
        raise SystemExit(f"{len(failed)} elimination controls failed")
    print(f"All {len(CASES)} elimination controls and {opts.random} random systems qualified.")
