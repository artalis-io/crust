"""Measure standalone admission of three unchanged cohorts using a frozen verifier directory."""
import argparse
import concurrent.futures
import json
from pathlib import Path
import sys
import tempfile
import time
from run import adoption, HERE, PIN


def main():
    parser = argparse.ArgumentParser(description=__doc__)
    for key in ("snapshot", "clang", "system", "keel", "hull", "curl", "output"):
        parser.add_argument("--"+key, type=lambda s: Path(s).resolve(), required=True)
    args = parser.parse_args()
    cohorts = {group: HERE.parent / group / "cohort.json" for group in ("corpus","holdout_next","f1_holdout")}
    if adoption.digest(cohorts["f1_holdout"]) != PIN:
        raise ValueError("holdout membership changed")
    revisions = json.loads(cohorts["corpus"].read_bytes())["revisions"]
    snap = args.snapshot
    manifest = {p.relative_to(snap).as_posix():p for p in snap.rglob("*")
                if p.is_file() and "__pycache__" not in p.parts}
    stamp = adoption.stamp(manifest)
    with tempfile.TemporaryDirectory() as work:
        stage = Path(work)
        keel, hull = args.keel, args.hull
        args.keel, args.hull = stage/"keel", stage/"hull"
        adoption.archive(keel, revisions["Keel"], ["src","include"], args.keel)
        adoption.archive(hull, revisions["Hull"], ["src","include","vendor/sh_arena",
                         "vendor/miniz","vendor/lua","vendor/stb","vendor/sh_json","vendor/log.c"], args.hull)
        sub = adoption.checked(["git","-C",hull,"rev-parse",revisions["Hull"]+":vendor/keel"]).strip()
        adoption.archive(hull/"vendor/keel",sub,["include"],args.hull/"vendor/keel")
        roots = dict(hull=args.hull, keel=args.keel, repo=adoption.REPO, curl=args.curl)
        def trial(entry):
            group, item = entry
            fn = item["function"]
            src = roots[item.get("root","hull")] / item["source"]
            if adoption.digest(src) != item["sha256"]:
                raise ValueError("wrong source for "+fn)
            inc = [src.parent]
            prefix = ""
            if item["project"] in ("Keel","Hull","stb_image","miniz"):
                extra, prefix = adoption.native_profile(item,args)
                inc.extend(extra)
            elif item["project"] == "curl":
                inc.extend([args.curl/"include",args.curl/"lib",HERE.parent/"curl"])
                prefix = '#include "profile.h"\n'
            elif group=="f1_holdout":
                inc.append(args.hull/"vendor/sh_arena")
            source = src
            if src.suffix==".h" or prefix:
                source = stage/(fn+".c")
                source.write_bytes(prefix.encode()+src.read_bytes())
            cmd = [sys.executable,"-B",snap/"src/contracts/check.py","--source",source,"--admit-function",fn,
                   "--clang",args.clang,"--audit",snap/"bin/libcrust-admission-audit.so",
                   "--kernel",snap/"bin/crust-ir","--system",args.system,
                   *(flag for folder in dict.fromkeys(inc) for flag in ("-I",folder))]
            start = time.monotonic()
            result = adoption.call(cmd)
            elapsed = round(1000*(time.monotonic()-start))
            if result.returncode not in (0,1,2):
                raise ValueError(result.stderr)
            receipt = json.loads(result.stdout)
            aud = receipt["status"]=="source_audited"
            if aud and (result.returncode or any(receipt[k]!="not_run" for k in ("witness","arithmetic","ownership"))):
                raise ValueError("admission verdict changed scope")
            return dict(cohort=group, function=fn,project=item["project"], source_sha256=item["sha256"],
                        status=receipt["status"], reason=receipt.get("reason","").replace(str(stage),"<trial>"),
                        verification_ms=elapsed, dependency_count=len(receipt.get("dependencies",[])),
                        source_designations=0,external_effect_assumptions=[],upstream_edits=0,
                        ownership="not_run",arithmetic="not_run",independent_proof="not_run")
        entries = [(g,i) for g,p in cohorts.items() for i in json.loads(p.read_bytes())["cases"]]
        with concurrent.futures.ThreadPoolExecutor(max_workers=2) as pool:
            rows = list(pool.map(trial,entries))
    if adoption.stamp(manifest)!=stamp:
        raise ValueError("frozen engine changed")
    args.output.write_text(json.dumps(dict(engine=stamp, cohort_sha256={k:adoption.digest(v) for k,v in cohorts.items()},
                                           compiler_sha256=adoption.digest(args.clang), rows=rows),indent=2)+"\n")


if __name__=="__main__":
    main()
