"""Exhaustive finite-product check of concrete implementation witness admission."""
import itertools
import subprocess
import sys
import tempfile
from pathlib import Path


def main():
    lean, binary = sys.argv[1:]
    cases = list(itertools.product((0, 1), (0, 1), (0, 1), range(4),
                                   (1, 2), (1, 2), (1, 2), (64, 128)))
    inputs = "".join(" ".join(map(str, case)) + "\n" for case in cases)
    here = Path(__file__).resolve().parent
    model = here.parents[1] / "formal" / "lean" / "Package.lean"
    with tempfile.TemporaryDirectory() as directory:
        fixture = Path(directory) / "Seal.lean"
        fixture.write_text(model.read_text() + "\n" + (here / "package_seal.lean").read_text())
        reference = subprocess.run([lean, "--run", fixture], text=True, input=inputs,
                                   stdout=subprocess.PIPE, check=True).stdout.splitlines()
    results = subprocess.run([binary], text=True, input=inputs, check=True,
                             stdout=subprocess.PIPE).stdout.splitlines()
    if len(reference) != len(cases) or len(results) != len(cases):
        raise SystemExit("incomplete witness results")
    accepted = 0
    for case, lhs, rhs in zip(cases, reference, results):
        alias, target, reversed_order, count, ca, cs, pa, ps = case
        exact = not alias and not target and not reversed_order and count == 2
        ok = exact and (ca, cs, pa, ps) == (1, 1, 2, 128)
        expected = "accept" if ok else "reject"
        if lhs != expected or rhs != expected:
            raise SystemExit(f"witness {case}: expected {expected}, Lean {lhs}, C++ {rhs}")
        accepted += ok
    print(f"{len(cases)} concrete witness checks agreed, {accepted} accepted")


if __name__ == "__main__":
    main()
