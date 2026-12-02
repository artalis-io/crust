"""Check leaf consumption independently of record names and wrapper identity."""
import argparse
import json
from pathlib import Path
import tempfile
import subprocess

ap = argparse.ArgumentParser(description=__doc__)
ap.add_argument("--driver",type=Path,required=True)
ap.add_argument("--lean",type=Path,required=True)
args = ap.parse_args()
with tempfile.TemporaryDirectory() as work:
    folder = Path(work)
    code = folder/"release.c"
    overlay = folder/"signature.json"
    overlay.write_text(json.dumps([dict(function=n,linkage="external",effect="consume",parameter=0,
        evidence=mode) for n,mode in [("release","assumed"),("drop","definition")]]))
    for name,prefix,member,ok in [
        ("named","","int n;",True),
        ("nested","typedef struct { double v; } point;","point v;",True),
        ("pointer field","","int *child;",False),
        ("hidden pointer field","typedef struct { int *owned; } point;","point v;",False)]:
        code.write_text(prefix+"struct record { "+member+" }; void release(void *); "
                        "void drop(struct record *base) { release(base); }")
        proc = subprocess.run([args.driver,"--source",code,"--contracts",overlay,"--admit-function","drop",
                               "--lean",args.lean],capture_output=True,text=True)
        r = json.loads(proc.stdout)
        if ok:
            assert r.get("ownership")=="checked" and r["witness"]["functions"]["drop"]["verdict"]=="accepted",r
            assert r["source_correspondence"].startswith("straight-line") and r["external_assumptions"]
        else:
            assert proc.returncode==2 and "contract declaration binding failed" in r["reason"],r
        print(name,r["status"])
