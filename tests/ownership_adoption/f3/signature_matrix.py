"""Supplementary source matrix for a frozen configured verifier."""
import argparse
import json
from pathlib import Path
import subprocess
import tempfile

ap = argparse.ArgumentParser(description=__doc__)
ap.add_argument("candidate",type=Path)
cfg = ap.parse_args().candidate.resolve()
with tempfile.TemporaryDirectory() as work:
    folder = Path(work).resolve()
    source = folder/"inspect.c"
    overlay = folder/"contract.json"
    overlay.write_text(json.dumps([dict(function="read_n",linkage="external",evidence="definition",
        permissions=[dict(parameter=0,permission="nullable_shared")],effects=[],
        result=dict(member_of=0,member="n",on_null=0))]))
    for spelling,wire in [("int","int"),("unsigned","uint"),("long","long"),("unsigned long","ulong"),
                          ("long long","llong"),("unsigned long long","ullong")]:
        source.write_text(f"typedef {spelling} T; struct nums {{ T n; }};\n"
                          "T read_n(const struct nums *v) { return v ? v->n : 0; }\n")
        receipt = json.loads(subprocess.check_output([cfg/"build/src/contracts/crust-contracts","--source",source,
            "--contracts",overlay,"--admit-function","read_n","--lean",cfg/"modules/cached-lean"]))
        assert receipt["status"] == "verified_provider" and receipt["witness"]["verdict"] == "accepted"
        assert receipt["bound_inspection"]["type"] == wire
        print(spelling,wire,receipt["bound_inspection"]["width_bits"],receipt["witness"]["graph_sha256"])
