#!/usr/bin/env python3
"""Benchmark keel-http-response-52: rerun every registered function against a verifier build, unchanged.

Each function's contract is its registered preparation contract (attempts/NN-*/prep-*.contract.json). A
borrowed-record contract is restated with the direct designation (DC1/DC2: `"designation": "direct"`, no
`first_member`), the only change. Every other contract is rerun as registered. Both routes are run, and each
function's furthest benchmark level is recorded (README: form, receiver and signature admission, lowering, resource
verification, the registered property). Passing a gate is never counted as verification.

    rerun.py --root KEEL --crust CRUST --driver DRIVER --lean LEAN --system SDKINC --label NAME --out DIR
"""
import argparse
import hashlib
import json
import re
import subprocess
from pathlib import Path

HERE = Path(__file__).resolve().parent
REG = json.loads((HERE / "registration.json").read_text())
LEVELS = ["form_admission", "receiver_admission", "signature_admission", "lowering", "resource_verification",
          "registered_property"]
# The first level a refusal fails, by its reason (both routes report the same reason; the native one is used).
FORM = ["outside the native configured route", "unsupported standalone contract clause", "unsupported result or outgoing",
        "unsupported exclusive method effects", "malformed standalone contract"]
RECEIVER = ["unsupported borrowed-receiver entry contract", "consumed receiver is not", "direct receiver is not",
            "a const direct receiver admits only a shared loan", "unsupported direct-record"]
SIGNATURE = ["provider signature differs", "outside its admitted use", "adjusted or variably modified parameter",
             "array declarator without an admitted explicit literal bound", "provider formal type differs"]


def first_reason(reason):
    """The first specific diagnostic of a refusal (a CR851 line), or the plain reason."""
    found = re.findall(r"CR8\d\d: ([^\n]*)", reason or "")
    return found[0] if found else (reason or "")


def level_of(status, reason):
    """The levels reached: a list of booleans in LEVELS order (registered_property is decided separately)."""
    if status in ("native_verified", "verified_with_trust"):
        return [True] * 5 + [False]
    r = first_reason(reason)
    if any(k in r for k in FORM) or r.startswith("contract declaration binding failed"):
        return [False] * 6
    if any(k in r for k in RECEIVER):
        return [True] + [False] * 5
    if any(k in r for k in SIGNATURE):
        return [True, True] + [False] * 4
    if status == "rejected":
        return [True] * 4 + [False] * 2
    return [True, True, True] + [False] * 3  # refused in body lowering or correspondence


def main():
    cli = argparse.ArgumentParser(description=__doc__)
    for flag in ("root", "crust", "driver", "lean", "system", "out"):
        cli.add_argument("--" + flag, required=True, type=Path)
    cli.add_argument("--label", required=True)
    o = cli.parse_args()
    root = o.root.resolve()
    source = root / REG["unit"]
    assert hashlib.sha256(source.read_bytes()).hexdigest() == REG["unit_sha256"], "unit differs from the registration"
    make = subprocess.run(["make", "-C", str(root), "alloc-alignment"], capture_output=True, text=True, timeout=600)
    configured = root / re.search(r"configured include directory[^:]*: (\S+)", make.stdout).group(1)
    inc = sum((["-I", str(i)] for i in [configured, root / "include", root / "src", root / "src/protocols/http",
                                         root / "src/protocols/http2", root / "vendor/llhttp"]), []) + ["--system", str(o.system)]
    o.out.mkdir(parents=True, exist_ok=True)
    rows = []
    for f in sorted(REG["functions"], key=lambda x: x["attempt"]):
        name = f["function"]
        prep = HERE / "attempts" / ("%02d-%s" % (f["attempt"], name)) / ("prep-%s.contract.json" % name)
        contract = json.loads(prep.read_text())
        last = contract[-1]
        if "entry" in last:  # DC1/DC2: the direct designation, the only change
            last["entry"] = {k: v for k, v in last["entry"].items() if k != "first_member"} | {"designation": "direct"}
        path = o.out / ("%02d-%s.contract.json" % (f["attempt"], name))
        path.write_text(json.dumps(contract, indent=1))
        nat = subprocess.run([str(o.crust), "verify", "--function", name, "--contracts", str(path), *inc, str(source)],
                             capture_output=True, text=True, timeout=3600)
        ref = subprocess.run([str(o.driver), "--source", str(source), "--admit-function", name, "--contracts", str(path),
                              "--lean", str(o.lean), *inc], capture_output=True, text=True, timeout=7200)
        try:
            n = json.loads(nat.stdout)
        except ValueError:
            n = {"status": "error", "reason": nat.stderr[-500:]}
        try:
            r = json.loads(ref.stdout.strip().splitlines()[-1])
        except (ValueError, IndexError):
            r = {"status": "error", "reason": (ref.stderr or ref.stdout)[-500:]}
        reached = level_of(n.get("status", ""), n.get("reason"))
        rows.append(dict(attempt=f["attempt"], function=name, category=f["category"], direct="entry" in last,
                         first_reason=first_reason(n.get("reason")),
                         native=dict(status=n.get("status"), reason=n.get("reason")),
                         reference=dict(status=r.get("status"), reason=r.get("reason") or r.get("refusal")),
                         routes_agree=(n.get("status") == "native_verified") == (r.get("status") == "verified_with_trust")
                         and first_reason(n.get("reason")) == first_reason(r.get("reason") or r.get("refusal")),
                         levels=dict(zip(LEVELS, reached))))
        print(name, n.get("status"), first_reason(n.get("reason"))[:120])
    totals = {k: sum(x["levels"][k] for x in rows) for k in LEVELS}
    (o.out / "rerun.json").write_text(json.dumps(dict(label=o.label, totals=totals, rows=rows), indent=1))
    print(o.label, json.dumps(totals))


if __name__ == "__main__":
    main()
