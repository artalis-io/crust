"""Checked origins, owning movement and private child obligations at an opaque API."""
import json
from pathlib import Path
import subprocess
import sys
import tempfile

here = Path(__file__).parent
provider = (here / "projected.c").read_text()
client = (here / "projected_client.c").read_text()
contract = (here / "projected.json").read_text()

def trial(root, source, caller, overlay, expected):
    (root / "provider.c").write_text(source)
    (root / "client.c").write_text(caller)
    (root / "contract.json").write_text(overlay)
    run = subprocess.run([sys.argv[1], "--source", root/"provider.c", "--client", root/"client.c",
                          "--contracts", root/"contract.json"], capture_output=True, text=True, check=False)
    receipt = json.loads(run.stdout)
    if (run.returncode == 0) != expected or (not expected and receipt["status"] not in {"unsupported","rejected"}):
        raise AssertionError((expected, receipt.get("reason"), receipt["status"]))
    if expected:
        assert receipt["public_contract"]["handle"] == "struct handle *"
        assert receipt["public_contract"]["consumer"]["evidence"] == "verified_definition"
        return receipt["established"]["client"]["ir"]

with tempfile.TemporaryDirectory() as directory:
    root = Path(directory)
    reference = trial(root, provider, client, contract, True)
    alternate = provider.replace("struct owner", "struct backing").replace("base", "surface")
    replacement = contract.replace('"record": "owner"', '"record": "backing"').replace('"base"', '"surface"')
    assert trial(root, alternate, client, replacement, True) == reference
    for old, new in [
        ("struct handle base;\n    void **items;", "void **items;\n    struct handle base;"),
        ("return &p->base;", "return (struct handle *)p->items;"),
        ("release(p->items);", "(void)p;"),
        ("release(p);\n}", "release(h);\n}"),
        ("struct handle { int reserved;", "struct handle { int *reserved;"),
        ("struct owner *p = (struct owner *)h;", "struct owner *p = (struct owner *)0;"),
    ]:
        assert old in provider
        trial(root, provider.replace(old, new), client, contract, False)
    external = "static struct handle *retained;\n" + client.replace(
        "struct handle *moved = h;", "retained = h; struct handle *moved = retained;")
    trial(root, provider, external, contract, False)
    trial(root, provider, client.replace("discard(moved);", "discard(moved); discard(h);"), contract, False)
print("Two private representations preserve the opaque client graph; eight violations refused")
