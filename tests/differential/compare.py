"""Compare Lean's concrete fresh allocation identities with C++ canonical identities."""
import argparse
from pathlib import Path
import random
import subprocess
import tempfile

parser = argparse.ArgumentParser()
parser.add_argument("lean")
parser.add_argument("kernel")
args = parser.parse_args()
rng = random.Random(9001)
seeds = [
    ["alloc 0", "move 0 1", "alloc 0", "destroy 1", "destroy 0"],
    ["alloc 0", "shared 0 2", "shared 0 3", "read 2", "end 3", "end 2", "destroy 0"],
    ["alloc 1", "exclusive 1 2", "write 2", "end 2", "destroy 1"],
]
programs = [[]]
for seed in seeds:
    programs.append(seed)
    for i in range(len(seed)):
        programs.extend([seed[:i] + seed[i+1:], seed[:i] + seed[i:i+1] + seed[i:]])
    for _ in range(16):
        shuffled = seed.copy()
        rng.shuffle(shuffled)
        programs.append(shuffled)

def lean_op(ins):
    op, *slots = ins.split()
    if op in ("shared", "exclusive"):
        return f".borrow .{op} " + " ".join(slots)
    if op in ("write", "read"):
        place = "loan" if int(slots[0]) >= 2 else "owner"
        return f".access {str(op == 'write').lower()} (.{place} {slots[0]})"
    return "." + " ".join(["finish" if op == "end" else op, *slots])

model = Path(__file__).resolve().parents[2] / "formal/lean/Ownership.lean"
with tempfile.TemporaryDirectory() as directory:
    main = Path(directory) / "Reference.lean"
    lines = ["\nopen CRust", "def main : IO Unit := do"]
    for program in programs:
        lines.append("  IO.println (verify [" + ", ".join(map(lean_op, program)) + "])")
    main.write_text(model.read_text() + "\n".join(lines) + "\n")
    run = subprocess.run([args.lean, "--run", main], text=True, stdout=subprocess.PIPE)
    if run.returncode:
        raise SystemExit(run.stdout)
    output = run.stdout
answers = output.splitlines()
assert len(answers) == len(programs)
for program, answer in zip(programs, answers):
    ir = ["crust-ir 1", "slot 0 owner", "slot 1 owner", "slot 2 loan", "slot 3 loan", "block 0"]
    ir.extend(ins + " @1" for ins in program)
    result = subprocess.run([args.kernel], input="\n".join(ir + ["return", ""]),
                            capture_output=True, text=True)
    expected = {"true": 0, "false": 1}[answer]
    if result.returncode != expected:
        raise SystemExit(f"disagreement on {program}: Lean {answer}, C++ {result}")
print(f"{len(programs)} sequential fixtures agreed")
