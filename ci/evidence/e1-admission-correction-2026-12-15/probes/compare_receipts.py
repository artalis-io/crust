import json, sys
from pathlib import Path
R = Path("/Users/mark/artalis.io/src/crust/tests/ownership_adoption/keel/dispatch/ee63966dcffc")
Q = Path(sys.argv[1])
pairs = [("on_body", R / "on_body.receipt.json", Q / "on_body/on_body.receipt.json"),
         ("conn_body_error", R / "conn_body_error.receipt.json", Q / "s4/conn_body_error.receipt.json"),
         ("conn_body_complete", R / "conn_body_complete.receipt.json", Q / "s2/conn_body_complete.receipt.json")]
strip = lambda ps: [{k: v for k, v in p.items() if k != "status"} for p in ps or []]
bad = 0
for name, old, new in pairs:
    a, b = json.loads(old.read_text()), json.loads(new.read_text())
    diffs = []
    for k in ("status", "graph_sha256", "kernel_graph_sha256", "source_sha256", "trusted_premises", "ensures"):
        if a["native"].get(k) != b["native"].get(k): diffs.append("native." + k)
    if strip(a["native"].get("dispatch_providers")) != strip(b["native"].get("dispatch_providers")): diffs.append("native.dispatch_providers")
    for k in ("status", "kernel_graph_sha256", "lean"):
        if a["reference"].get(k) != b["reference"].get(k): diffs.append("reference." + k)
    if a.get("member_writes") != b.get("member_writes"): diffs.append("member_writes")
    ca = [(c["control"], c["native"], c["reference"]) for c in a["controls"]]
    cb = [(c["control"], c["native"], c["reference"]) for c in b["controls"]]
    if ca != cb: diffs.append("controls")
    ka = [(c["check"], c["ok"]) for c in a["checks"]]; kb = [(c["check"], c["ok"]) for c in b["checks"]]
    if ka != kb: diffs.append("checks")
    bad += bool(diffs)
    print(("ok   " if not diffs else "DIFF ") + name + ": " + ("identical in every semantic field (status, graphs, kernel graph, "
          "premises, ensures, bindings, Lean verdict, controls, checks)" if not diffs else ", ".join(diffs)))
sys.exit(1 if bad else 0)
