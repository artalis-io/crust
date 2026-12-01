"""Replay external C++ witness facts with the Lean package transition rules."""
import os
from pathlib import Path
import subprocess
import sys
import tempfile

ROOT = Path(__file__).resolve().parents[2]


def main():
    lean, producer = sys.argv[1:]
    program = "b0 end m01 r1 d1"
    claims = subprocess.run([producer, "--batch"], input=program + "\n",
                            capture_output=True, text=True, check=True).stdout.strip().split(";")
    with tempfile.TemporaryDirectory() as tmp:
        build = Path(tmp)
        subprocess.run([lean, "-o", build / "Package.olean", "formal/lean/Package.lean"],
                       cwd=ROOT, check=True)
        env = dict(os.environ, LEAN_PATH=tmp)
        ir, witness = build / "public.ir", build / "proof.trace"
        def check(code, states, expected):
            ir.write_text(code + "\n")
            witness.write_text(";".join(states) + "\n")
            result = subprocess.run([lean, "--run", "formal/lean/PackageWitness.lean", ir, witness],
                                    cwd=ROOT, env=env, text=True, capture_output=True)
            assert result.returncode == (0 if expected else 1), (code, states, result)
            assert result.stdout.strip() == ("accepted" if expected else "rejected"), result

        check(program, claims, True)
        corrupt = [claims[1:], claims + [claims[-1]], [claims[1], *claims[1:]],
                   [*claims[:2], "1 0 -1", *claims[3:]], [*claims[:-1], "0 1 -1"],
                   [*claims[:-1], "reject"]]
        for altered in corrupt:
            check(program, altered, False)
        check("b0 end m01 r1", claims[:-1], False)  # live exit
        check("b0 d0 m01 r1 d1", claims, False)    # destruction with active loan
        print("one complete C++ package lifecycle accepted, six corrupted witnesses and two invalid programs rejected")


if __name__ == "__main__":
    main()
