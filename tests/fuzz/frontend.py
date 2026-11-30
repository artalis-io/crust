"""Seeded malformed-source smoke campaign for the complete frontend process."""
import argparse
import json
import random
import subprocess
import tempfile
from pathlib import Path

parser = argparse.ArgumentParser()
parser.add_argument("executable")
parser.add_argument("--cases", type=int, default=256)
args = parser.parse_args()
rng = random.Random(37504)
seeds = [p.read_bytes() for p in (Path(__file__).resolve().parents[1] / "frontend").glob("*.c")]
tokens = [b"CR_MOVE", b"CR_CHILD", b"CR_END", b"_Generic", b"struct",
          b"*", b"{", b"}", b";", b"\x00", b"/*", b"goto", b"return"]
with tempfile.TemporaryDirectory() as tmp:
    path = Path(tmp) / "mutation.c"
    for case in range(args.cases):
        data = rng.choice(seeds)
        at = rng.randrange(len(data))
        end = min(len(data), at + rng.randrange(16))
        token = rng.choice(tokens)
        data = data[:at] + token + data[end:]
        path.write_bytes(data)
        result = subprocess.run([args.executable, "check", path], capture_output=True, timeout=10)
        if result.returncode not in (0, 1, 2) or b"Sanitizer" in result.stderr or b"runtime error:" in result.stderr:
            raise SystemExit(f"case {case}: {data!r}\n{result.stderr!r}")
        if result.returncode < 2:
            json.loads(result.stdout)
print(f"{args.cases} frontend mutations completed")
