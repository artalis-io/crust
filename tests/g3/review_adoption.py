"""Measure concrete adoption blockers of the G3 contracts on read-only pinned sources."""
import argparse
import json
from pathlib import Path
import subprocess
import sys
import tempfile
import time

ROOT = Path(__file__).resolve().parents[2]
sys.path.insert(0,str(ROOT / "tests/g2"))
from frozen import TARGETS, digest, engine_manifest


def overlay(target, fixture):
    create, mutate, consume = fixture["entries"]
    backing, count = fixture["child"], fixture["capacity"]
    if target == "bitnet":
        # The real operation returns a dependent pointer through an output slot.
        # Propose the nearest expressible contract; the missing inventory MUST stop admission.
        return {"version":3,"profile":"acquired_byte_views","record":fixture["record"],
                "entry":"probe","family":"heap","fields":{
                    backing:{"kind":"owned_bytes","count":count,"initialized_prefix":0},
                    count:{"kind":"size","entry":16}},
                "views":{mutate:{"backing":backing,"offset":0,"length":1,"permission":"shared"}},
                "primitives":{"realloc":{"effect":"replace_positive","family":"heap"},
                              "free":{"effect":"release","family":"heap"}}}
    # The first-member projection is real. Remaining contracts are a partial
    # encoding: the ABI also needs allocator instances, sized release and callbacks.
    return {"version":2,
        "primitives":{n:{"effect":e,"family":"heap"} for n,e in zip(
            fixture["primitives"],("allocate_nullable","replace_positive","release"),strict=True)},
        "resources":{"pkg":{"record":fixture["record"],"family":"heap","fields":{
            "base":{"kind":"first_member","record":"KlHttpBodyReader"},
            backing:{"kind":"owned_array","count":count},count:{"kind":"size"}}}},
        "functions":{create:{"effect":"construct","resource":"pkg","parameters":[]},
                     mutate:{"effect":"mutate","resource":"pkg","parameters":["package","size"]},
                     consume:{"effect":"consume","resource":"pkg","evidence":"definition"},
                     "probe":{"effect":"client","parameters":[]}}}


def run(args, target):
    spec = TARGETS[target]
    checkout = getattr(args,target).resolve()
    src = checkout / spec["source"]
    if digest(src) != spec["sha256"]:
        raise ValueError(f"{target}: source changed")
    with tempfile.TemporaryDirectory() as work:
        work = Path(work)
        cli = work / "client.c"
        cli.write_text('''#include "backend_session.c"
void probe(BnBackendSession *session) {
    void *view;
    int capacity;
    (void)bn_backend_session_ensure_gpu_lowering_values(session, 1, 1, &view, &capacity);
}
''' if target == "bitnet" else spec["client"])
        c = work / "overlay.json"
        proposal = overlay(target,spec)
        c.write_text(json.dumps(proposal))
        includes = ["-I",checkout/"src","-I",checkout/"include"]
        subprocess.run([args.clang,"-std=c11","-fsyntax-only",*includes,src,cli],check=True)
        cmd = [sys.executable,"-B",ROOT/"src/contracts/check.py","--source",src,"--client",cli,
               "--contracts",c,"--clang",args.clang,"--kernel",args.kernel,"--audit",args.audit,*includes]
        for folder in args.system:
            cmd.extend(["--system",folder])
        start = time.monotonic()
        result = subprocess.run(cmd,text=True,capture_output=True,timeout=90)
        record = json.loads(result.stdout)
        if result.returncode == 0 or record["status"] != "unsupported":
            raise ValueError(f"{target}: unexpected {record}")
        return {"revision":subprocess.check_output(["git","-C",checkout,"rev-parse","HEAD"],text=True).strip(),
                "source":spec["source"],"sha256":digest(src),"overlay":proposal,
                "status":record["status"],"message":record.get("reason"),
                "syntax":"passed","ms":round(1000*(time.monotonic()-start))}


if __name__ == "__main__":
    parser = argparse.ArgumentParser(description=__doc__)
    for name in ("kernel","audit","clang","bitnet","keel"):
        parser.add_argument("--"+name,type=Path,required=True)
    parser.add_argument("--system",action="append",default=[])
    args = parser.parse_args()
    manifest = engine_manifest(args)
    results = {target:run(args,target) for target in TARGETS}
    if engine_manifest(args) != manifest:
        raise RuntimeError("implementation changed during trial")
    print(json.dumps({"frozen":manifest,"targets":results},sort_keys=True,indent=2))
