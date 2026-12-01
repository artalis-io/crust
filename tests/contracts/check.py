"""Public contract and trust regressions for a two-field resource and opaque client."""
import json
from pathlib import Path
import subprocess
import sys
import tempfile

root = Path(__file__).parent
provider = (root / "provider.c").read_text()
client = (root / "client.c").read_text()
schema = json.loads((root / "effects.json").read_text())
trials = [
    ("verified_with_trust", provider, client),
    ("rejected", provider.replace("domain_put(r->first);", ""), client),
    ("rejected", provider, client.replace("if (r) discard_rack(r);", "if (r) return;")),
    ("unsupported", provider.replace("r->slots = 2;", "unknown(r); r->slots = 2;")
        .replace("void discard_rack", "void unknown(void *);\nvoid discard_rack"), client),
]
with tempfile.TemporaryDirectory() as work:
    folder = Path(work)
    for expected, src, caller in trials:
        fn, app, contract = [folder / x for x in ("provider.c", "client.c", "effects.json")]
        fn.write_text(src)
        app.write_text(caller)
        contract.write_text(json.dumps(schema))
        run = subprocess.run([sys.argv[1], "--source", fn, "--client", app, "--contracts", contract],
                             text=True, capture_output=True, timeout=30)
        report = json.loads(run.stdout)
        if report["status"] != expected or (run.returncode == 0) != (expected == "verified_with_trust"):
            raise AssertionError((expected, report))
        if run.returncode == 0:
            trust = report["trusted"]
            assert set(trust["primitives"]) == {"domain_get", "domain_put"}
            assert set(trust["destructor"]) == {"discard_rack"}
            assert report["established"]["constructor"]["function"] == "make_rack"
            assert report["established"]["client"]["function"] == "run"
print("Checked trusted and established contracts, two cleanup failures and one unsupported call")
