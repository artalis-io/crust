"""Keel corrected track only. Keep the original registered property and denominator."""
import argparse
import json
from pathlib import Path
import re
import subprocess
import sys
import tempfile

here = Path(__file__).resolve().parent
repo = here.parents[2]
sys.path[:0] = [str(repo / "src/contracts"), str(here.parent / "l0")]
from l1 import CONTRACT, BLOCKS, lower, verify, sha
from audit import audit

cli = argparse.ArgumentParser(description=__doc__)
for key in ("crust","clang","lean","audit","system","results","keel"):
    cli.add_argument("--"+key, type=Path, required=True)
o = cli.parse_args()
out = o.results
out.mkdir(parents=True, exist_ok=True)
report = {}


def check(label, passed, **details):
    report[label] = dict(passed=bool(passed), **details)
    (out / "qualification.json").write_text(json.dumps(report, indent=2, sort_keys=True)+"\n")
    print("ok" if passed else "FAIL", label, flush=True)
    if not passed:
        raise ValueError((label, details))


k = o.keel.resolve()
registration = repo / "tests/ownership_adoption/generality"
reg = json.loads((registration / "registration.json").read_text())
corr, = json.loads((registration / "corrections.json").read_text())["corrections"]
unit = k / reg["unit"]
original, = [f for f in reg["functions"] if f["function"] == "hdr_append"]
check("registered input", len(reg["functions"]) == 52 and corr["original_property"] == original["property"]
      and corr["function"] == "hdr_append" and sha(unit.read_bytes()) == reg["unit_sha256"]
      and corr["body_sha256"] == original["body_sha256"] == sha(b"\n".join(unit.read_bytes().splitlines()[174:191]))
      and subprocess.check_output(["git","-C",k,"rev-parse","HEAD"],text=True).strip() == reg["keel_revision"],
      corrected=corr["corrected_property"], pin=reg["keel_revision"])
configured = subprocess.run(["make","-C",k,"alloc-alignment"], capture_output=True, text=True, timeout=600, check=True)
inc = [k / re.search(r"configured include directory[^:]*: (\S+)",configured.stdout).group(1)]
inc += [k/d for d in ("include","src","src/protocols/http","src/protocols/http2","vendor/llhttp")]
flags = [v for i in inc for v in ("-I",i)]
spec = here / "append.l1"
wire = CONTRACT + BLOCKS
edits = {
    "missing R5": ("cap R5","cap"),
    "prefix": ("min(len,double)","double"),
    "content": ("R5 original","R5 arbitrary"),
    "identity": ("retire current fresh next","retain current"),
    "store": ("rename 17 5","rename 17 4"),
    "stale facts": ("reset facts","retain facts"),
    "copy": ("exact concat","initialized only"),
    "frame": ("preserve frame","modify frame"),
    "loan": ("no loans","live loan"),
    "invariant": ("len <= initialized","len > initialized"),
    "preservation": ("store cap 17","store cap 5"),
    "failure": ("6 return -1 current","6 return -1 incoming"),
    "allocator": ("1 2 3 6 7","1 2 0 6 7"),
    "null edge": ("7 4 6","7 4 4"),
    "scratch": ("clear 7 15 16 17","clear 7 15 17"),
    "arithmetic": ("MAX/2","MAX/3"),
    "cut": ("cut 4 1","cut 3 1"),
    "layout": ("root344","root32"),
    "source": ("stable disjoint","stable overlapping"),
    "length": ("store len end","store len count"),
    "trailing": ("-1 current\n","-1 current\nrelease 0\n"),
}


def mutate(text,a,b):
    if text.count(a)!=1:
        raise ValueError(a)
    return text.replace(a,b)


bad = {key:mutate(wire,*pair) for key,pair in edits.items()}


def opts(source, graph=None, contract=spec):
    return argparse.Namespace(source=source, function="hdr_append", graph=graph, contracts=contract,
        I=list(map(str,inc)), system=[str(o.system)], clang=o.clang, audit=o.audit, lean=o.lean)


def native(x):
    args = [o.crust,"verify-l1","--function",x.function,"--contracts",x.contracts,*flags,"--system",o.system]
    if x.graph:
        args += ["--graph",x.graph]
    proc = subprocess.run([*args,x.source],capture_output=True,text=True,timeout=3600)
    receipt = json.loads(proc.stdout)
    if proc.returncode not in (0,2) or receipt.get("failure") in ("infrastructure","internal"):
        raise RuntimeError(receipt)
    return receipt


def refuse(label,x,independent=True):
    n = native(x)
    try:
        lower(x)
    except ValueError as exc:
        reason = str(exc)
    else:
        reason = ""
    check(label,n["status"]=="unsupported" and reason and
          (not independent or n["reason"]=="independent L1 correspondence refused"),
          native=n.get("reason"),reference=reason)


old = audit(o.lean,out)
check("historical L0", old["historical"]==123 and
      (out/"statements.txt").read_bytes()==(repo/"ci/evidence/l0-executable-2026-12-22/statements.txt").read_bytes())
(out/"statements.txt").rename(out/"l0-statements.txt")
n = native(opts(unit))
check("native configured",n["status"]=="l1_native_verified",reason=n.get("reason"))
p = verify(opts(unit), list(bad.values()), out)
check("integrated proof audit", (out/"statements.txt").read_bytes()==(here/"statements.txt").read_bytes())
for route,receipt in (("native",n),("reference",p)):
    (out/f"hdr_append.{route}.json").write_text(json.dumps(receipt,sort_keys=True,indent=2)+"\n")
# The two compilers may spell a relative include with or without ../.
# Keep both raw inventories and require a bijection of physical paths and bytes.
def files(receipt):
    deps = receipt["dependencies"]
    actual = {Path(path).resolve(strict=True):digest for path,digest in deps.items()}
    if len(actual)!=len(deps) or any(sha(path.read_bytes())!=digest for path,digest in actual.items()):
        raise ValueError("ambiguous dependency or changed bytes")
    return actual


check("configured dependencies", files(n)==files(p), count=len(n["dependencies"]))
fields = ("source_sha256","contracts_sha256","graph_sha256","graph","function",
          "production_analysis_tokens_sha256","requires","ensures","evidence_class")
check("corrected hdr_append",all(n[f]==p[f] for f in fields) and p["proof"]["base_model"]["key"]==old["model"],
      differences=[f for f in fields if n[f]!=p[f]],graph=n["graph_sha256"],dependencies=len(n["dependencies"]))
with tempfile.TemporaryDirectory() as name:
    work = Path(name)
    graph = work/"append.ir"
    for label,packet in {"valid":wire,**bad}.items():
        graph.write_text(packet)
        run = subprocess.run([o.crust,"check-l1",graph],capture_output=True,text=True,timeout=60)
        good = label=="valid"
        check("cut "+label,run.returncode==(0 if good else 2) and
              run.stdout.strip()==("accepted" if good else "refused"),native=run.stdout.strip(),lean=good)
    source = work/unit.name
    code = unit.read_text()
    for label,a,b,change in (
        ("coordinated source graph","if (res->hdr_cap > SIZE_MAX / 2)","if (res->hdr_cap > SIZE_MAX / 3)","arithmetic"),
        ("wrong size","res->hdr_cap, new_cap);","res->hdr_len, new_cap);",None),
        ("stale capacity","res->hdr_cap = new_cap;","res->hdr_cap = res->hdr_len;",None),
        ("null success","if (!new_buf) return -1;","if (!new_buf) return 0;",None),
        ("copy","memcpy(res->hdr_buf + res->hdr_len, data, len);","memcpy(res->hdr_buf, data, len);",None),
        ("loop","while (res->hdr_len + len > res->hdr_cap)","if (res->hdr_len + len > res->hdr_cap)",None),
        ("frame","res->hdr_buf = new_buf;","res->status = 1; res->hdr_buf = new_buf;",None)):
        source.write_text(mutate(code,a,b))
        graph.write_text(bad[change] if change else wire)
        refuse("source "+label,opts(source,graph))
    graph.write_text(bad["identity"])
    refuse("correspondence identity",opts(unit,graph))
    weak = work/"weak.l1"
    weak.write_text(spec.read_text().replace(" R5 "," "))
    refuse("contract R5",opts(unit,None,weak),False)
check("unchanged production source",sha(unit.read_bytes()) == reg["unit_sha256"])
print(len(report),"checks passed")
