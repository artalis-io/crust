"""The identical opaque client's ownership CFG survives a changed private layout."""
import json
from pathlib import Path
import subprocess
import sys
import tempfile

fixture = Path(__file__).resolve().parent
driver = Path(sys.argv[1]).resolve()

def verify(source, contracts):
    command = [driver, "--source", source, "--client", fixture / "client.c",
               "--contracts", contracts]
    run = subprocess.run(command, capture_output=True, text=True, timeout=30, check=True)
    receipt = json.loads(run.stdout)
    assert receipt["status"] == "verified_with_trust"
    return receipt["established"]

original = verify(fixture / "provider.c", fixture / "effects.json")
with tempfile.TemporaryDirectory() as work:
    path = Path(work)
    code = (fixture / "provider.c").read_text().replace("    void **second;\n", "")
    begin = code.index("    r->second = ")
    end = code.index("    return r;", begin)
    (path / "provider.c").write_text(code[:begin] + code[end:])
    overlay = json.loads((fixture / "effects.json").read_text())
    del overlay["resources"]["bundle"]["fields"]["second"]
    (path / "effects.json").write_text(json.dumps(overlay))
    alternate = verify(path / "provider.c", path / "effects.json")

assert original["client"]["ir"] == alternate["client"]["ir"]
assert original["constructor"]["ir"] != alternate["constructor"]["ir"]
print("Two different checked resource layouts produce byte-identical opaque client CFGs.")
