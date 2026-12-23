"""Check Git objects without modifying the checkout or the original manifests."""
import hashlib
import json
from pathlib import Path
import subprocess

out = {}
for d, short in (("scalar-release", "f749d75"), ("scalar-release", "8e3d286"), ("l0-executable", "f7e30c45")):
    rev = subprocess.check_output(["git", "rev-parse", short], text=True).strip()
    path = Path("ci/evidence") / (d + "-2026-12-22") / "release/manifest.sha256"
    files = {f: h for h, f in (line.split("  ./", 1) for line in path.read_text().splitlines())}
    missing = []
    with subprocess.Popen(["git", "cat-file", "--batch"], stdin=subprocess.PIPE, stdout=subprocess.PIPE) as p:
        for f, sha in files.items():
            p.stdin.write((rev + ":" + f + "\n").encode())
            p.stdin.flush()
            head = p.stdout.readline()
            if head.endswith(b" missing\n"):
                missing.append(f)
                continue
            content = p.stdout.read(int(head.split()[-1]))
            if p.stdout.read(1) != b"\n" or hashlib.sha256(content).hexdigest() != sha:
                raise ValueError(f)
        p.stdin.close()
        if p.wait():
            raise SystemExit("git cat-file failed")
    out[rev] = {"total": len(files), "matched": len(files) - len(missing), "missing": missing}
print(json.dumps(out, indent=2))
