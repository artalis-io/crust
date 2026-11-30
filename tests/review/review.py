"""Every fixture must explicitly fail. Missing inventory rows count as failures."""
from pathlib import Path
import subprocess
import sys

for path in sorted(Path(__file__).parent.glob("*.c")):
    verdict = subprocess.run([sys.argv[1], "check", str(path)], capture_output=True)
    if verdict.returncode not in (1, 2):
        raise SystemExit(f"{path.name} unexpectedly returned {verdict.returncode}: {verdict.stdout!r}")
