"""Compare the nominated Keel checkout with the frozen production profile.

The ordinary-host pass runs only in this opt-in qualification test with the
reviewed Keel inputs. The analyzer itself always uses the restricted VFS.
"""
from pathlib import Path
import hashlib
import subprocess
import sys

root = Path(__file__).resolve().parents[2]
sys.path.insert(0, str(root / "src/production"))
from translation import Translation

keel = Path(sys.argv[2]).resolve()
sources = [keel / "src/allocator.c", keel / "src/protocols/http/http_body_reader_buffer.c",root / "tests/production/reader_client.c"]
tx = Translation(sys.argv[1], sources,[keel/"include"],[keel/"src"],sys.argv[3:])
try:
    for source in sources:
        digests = []
        for isolated in [False, True]:
            tokens = subprocess.check_output([*tx.compile_args(isolated), "-E", "-P", source],
                cwd=tx.work,env=tx.env,timeout=30)
            digests.append(hashlib.sha256(tokens).hexdigest())
        if digests[0] != digests[1]:
            raise SystemExit(f"preprocessor mismatch: {source}: {digests}")
        print(f"{source.name}: {digests[0]}")
finally:
    tx.close()
