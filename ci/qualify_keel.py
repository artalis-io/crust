"""Regenerate production qualification receipts from an existing native Darwin build."""
import argparse
import hashlib
from legacy_receipts import label
from keel_inventory import inventory, m11_inventory
import json
from pathlib import Path
import subprocess
import sys

root = Path(__file__).resolve().parents[1]
p = argparse.ArgumentParser(description=__doc__)
for opt in ("build","keel","clang","system"):
    p.add_argument("--"+opt, type=Path, required=True)
p.add_argument("--hull", type=Path, help="also qualify M11 parser, producer and linked consumer scopes")
args=p.parse_args()
build,keel=args.build.resolve(),args.keel.resolve()
src=root/"src/production"
target=build/"src/production"
plugins=[v for v in target.glob("*crust-production-audit.*") if v.suffix in {".so",".dylib"}]
if len(plugins)!=1:
    raise SystemExit("build must contain one production audit plugin")
out=build/"certificates"
out.mkdir(exist_ok=True)
http=keel/"src/protocols/http"
includes=["-I",keel/"include","-I",keel/"src","--headers",keel/"src","--system",args.system.resolve()]
linked=[target/"crust-production","--provider",http/"http_body_reader_buffer.c",src/"keel.json",
        "--allocator-source",keel/"src/allocator.c"]
multipart=["--source",http/"http_body_reader_multipart.c","--clang",args.clang.resolve(),"--audit",plugins[0]]

policy=json.loads((root/"ci/keel-m10-policy.json").read_bytes())
m11_policy=json.loads((root/"ci/keel-m11-policy.json").read_bytes()) if args.hull else {}
receipts={}
labels={}
def certify(name, args, *, milestone11=False):
    run=subprocess.run([str(item) for item in args],capture_output=True,text=True,timeout=120)
    if run.returncode:
        raise SystemExit(f"{name} failed: {run.stdout[:512]} {run.stderr[:512]}")
    report=json.loads(run.stdout)
    if report.get("status",report.get("verdict"))!="verified_with_trust":
        raise SystemExit(f"{name}: unexpected judgment {report['status']}")
    observed=m11_inventory(name,report) if milestone11 else inventory(report)
    expected=(m11_policy if milestone11 else policy).get(name)
    if observed != expected:
        raise SystemExit(f"{name}: coverage, scope or trust differs from the reviewed inventory")
    labels[name] = label(name, run.stdout.encode())
    receipts[name]=hashlib.sha256(run.stdout.encode()).hexdigest()
    # Publish each receipt only after its verifier has returned an affirmative judgment.
    path=out/(name+".json")
    tmp=path.with_suffix(".tmp")
    tmp.write_text(run.stdout)
    tmp.replace(path)
    print(path)

certify("buffer-stream",[*linked,"--method",src/"keel-mutation.json","representable-append",
        "--client",root/"tests/production/mutable_client.c","feed_reader",*includes])
certify("llhttp-forwarder",[*linked,"--method",src/"keel-mutation.json","positive-limit",
        "--client",http/"http1_parser_llhttp.c","on_body","--forwarder",src/"caller-llhttp.json",
        "-I",keel/"vendor/llhttp",*includes])
for name,script,roles in [
    ("multipart-errors","error_frame.py",["--inventory",src/"multipart.json","--roles",src/"keel-errors.json"]),
    ("multipart-destructor","multipart.py",["--overlay",src/"multipart.json"]),
    ("multipart-construction","construction10.py",["--inventory",src/"multipart.json","--roles",src/"construction10.json","--window",src/"keel-window.json"]),
    ("multipart-growth","growth.py",["--overlay",src/"growth.json"]),
    ("multipart-window","window.py",["--overlay",src/"keel-window.json"]),
    ("multipart-compaction","window.py",["--compaction","--overlay",src/"keel-compact.json"]),
    ("multipart-slice-export","slice_export.py",["--overlay",src/"keel-slice-export.json"]),
]:
    certify(name,[sys.executable,"-B",src/script,*multipart,*roles,*includes])
if receipts.keys()!=policy.keys():
    raise SystemExit("incomplete production certificate set")
if args.hull:
    certify("multipart-input-composition",[sys.executable,"-B",src/"compose_input.py",*multipart,*includes],milestone11=True)
    certify("multipart-search",[sys.executable,"-B",src/"search_prefix.py",*multipart,*includes],milestone11=True)
    certify("multipart-event-results",[sys.executable,"-B",src/"slice_export.py",*multipart,
            "--overlay",src/"keel-slice-export.json","--event-helpers",src/"multipart.json",src/"keel-errors.json",*includes],milestone11=True)
    certify("llhttp-entry",[*linked,"--method",src/"keel-mutation.json","positive-limit","--client",
            http/"http1_parser_llhttp.c","on_body","--forwarder",src/"caller-llhttp.json",
            "--parser-entry","llhttp_parse","-I",keel/"vendor/llhttp",*includes],milestone11=True)
    certify("hull-pull-consumer",[sys.executable,"-B",src/"consumer11.py","--hull",args.hull.resolve(),
            "--clang",args.clang.resolve(),"--audit",plugins[0],"--system",args.system.resolve()],milestone11=True)
if set(receipts) != policy.keys() | m11_policy.keys():
    raise SystemExit("incomplete M11 production certificate set")
index=out/"index.json"
temp=index.with_suffix(".tmp")
temp.write_text(json.dumps(receipts,sort_keys=True,indent=2)+"\n")
temp.replace(index)

label_path=out/"evidence-labels.json"
temp=label_path.with_suffix(".tmp")
temp.write_text(json.dumps(labels,sort_keys=True,indent=2)+"\n")
temp.replace(label_path)
