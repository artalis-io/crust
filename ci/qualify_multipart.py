"""Recompute the bounded M12 production judgment on revision-bound source snapshots."""
import argparse
from legacy_receipts import label
import hashlib
import json
from pathlib import Path
import subprocess
import sys

ROOT=Path(__file__).resolve().parents[1]
sys.path.insert(0,str(ROOT/"src/production"))
from consumer11 import check_linked
from factory12 import verify as factory
from loop12 import verify as parser
from loop_witness12 import certify
from lua_copy12 import verify as copy_contract
from retirement12 import verify as retirement
from translation import Translation, sha


def git(root,*args):
    return subprocess.check_output(["git","--no-replace-objects","-C",root,*args],timeout=30)


class Revision:
    """Compare frozen bytes to tracked Git blobs, independent of worktree status."""
    def __init__(self, path):
        self.path=path
        self.commit=git(path,"rev-parse","HEAD^{commit}").decode().strip()
        self.algorithm=git(path,"rev-parse","--show-object-format").decode().strip()
        tree=git(path,"ls-tree","-r","-z",self.commit)
        self.objects={}
        for row in tree.split(b"\0"):
            if row:
                info,name=row.split(b"\t",1)
                _,kind,ident=info.split()
                self.objects[name.decode()]=(kind.decode(),ident.decode())

    def bind(self,path,data):
        rel=path.relative_to(self.path).as_posix()
        h=hashlib.new(self.algorithm)
        h.update(f"blob {len(data)}\0".encode())
        h.update(data)
        if self.objects.get(rel)!=("blob",h.hexdigest()):
            raise ValueError(f"{path} differs from tracked source at {self.commit}")
        return rel


def attest(tx,revisions):
    indexed={r.commit:{} for r in revisions}
    for path,digest in tx.files.items():
        for r in revisions:  # most specific root first
            if Path(path).is_relative_to(r.path):
                data=(tx.work/digest).read_bytes()
                if sha(data)!=digest:
                    raise ValueError("frozen bytes changed")
                indexed[r.commit][r.bind(Path(path),data)]=digest
                break
    return {k:{"files":len(files),"snapshot_sha256":sha(json.dumps(files,sort_keys=True).encode())}
            for k,files in indexed.items() if files}


def implementation_inputs(plugin):
    patterns=("src/production/*.py","src/production/*.ir","src/production/*.rules","src/production/*.json",
              "src/admission/audit.cpp","src/production/audit.cpp","src/production/*.inc","src/admission/translation.py","ci/legacy_receipts.py","formal/lean/ParserCFG.lean","ci/qualify_multipart.py")
    sources={str(p.relative_to(ROOT)):sha(p.read_bytes()) for g in patterns for p in ROOT.glob(g)}
    return {"base_commit":git(ROOT,"rev-parse","HEAD").decode().strip(),
            "working_sources_sha256":sha(json.dumps(sources,sort_keys=True).encode()),
            "files":sources,"audit_plugin_sha256":sha(plugin.read_bytes())}


def verify(args):
    from hull_limits12 import verify as options
    sibling=Revision(args.keel.resolve())
    hull=Revision(args.hull.resolve())
    vendor=Revision(hull.path/"vendor/keel")
    if hull.objects.get("vendor/keel")!=("commit",vendor.commit):
        raise ValueError("vendored Keel revision differs from Hull gitlink")
    unit=Path("src/protocols/http/http_body_reader_multipart.c")
    ku=sibling.path/unit
    src=hull.path/"src/hull"
    wrap=src/"cap/body.c"
    driver=src/"runtime/lua/mod_request.c"
    vu=vendor.path/unit
    lua=hull.path/"vendor/lua"
    api,strings=lua/"lapi.c",lua/"lstring.c"
    audit=args.audit.resolve(strict=True)
    implementation=implementation_inputs(audit)
    if args.lean.resolve(strict=True).name != "lean":
        raise ValueError("expected Lean executable")
    lean_version=subprocess.check_output([args.lean,"--version"],text=True,timeout=10).strip()
    if "version 4.19.0," not in lean_version:
        raise ValueError("M12 witness requires Lean 4.19.0")
    keeltx=Translation(args.clang,[ku],[sibling.path/"include",sibling.path/"src"],[sibling.path/"src"],[args.system])
    try:
        kf=factory(keeltx,ku,audit)
        kp=parser(keeltx,ku,audit)
        kw=certify(args.lean,kp)
        kb=attest(keeltx,[sibling])
    finally: keeltx.close()
    htx=Translation(args.clang,[wrap,driver,vu,api,strings],
                    [hull.path/"include",lua,vendor.path/"include",hull.path/"vendor/sh_arena",vendor.path/"src"],
                    [driver.parent],[args.system])
    try:
        hf=factory(htx,vu,audit)
        defaults=options(htx,wrap,vu,audit)
        # A zero total cap is the weakest substitution for this disjunct:
        # independent bounded input, header and part caps suffice for any total.
        limits=dict(defaults["native_defaults"],max_total_size=0)
        hp=parser(htx,vu,audit,limits)
        _,consumer=check_linked(htx,driver,vu,audit)
        copied=copy_contract(htx,api,strings,audit)
        detached=retirement(htx,wrap,driver,audit)
        hb=attest(htx,[vendor,hull])
    finally: htx.close()
    if implementation_inputs(audit)!=implementation:
        raise ValueError("checker changed during qualification")
    return {"status":"verified_with_trust","scope":"sequential multipart lifecycle under checked bounds and entry contracts",
            "whole_request":"unverified","unrestricted_configuration":"unsupported",
            "revisions":{"keel":sibling.commit,"hull":hull.commit,"hull_vendor_keel":vendor.commit},
            "source_binding":{"sibling":kb,"hull_build":hb},"implementation":implementation,"lean":lean_version,
            "keel":{"construction":kf,"parser":kp,"independent_cfg_witness":kw},
            "hull":{"vendored_construction":hf,"vendored_parser":hp,"route_defaults":defaults,
                    "consumer":consumer,"positive_length_copy":copied,"teardown":detached},
            "composition":["Factory input, search helpers and allocation cut were checked on the same immutable TU as the parser transitions.",
                "Parser byte credit discharges zero max_part_size additions; admitted caps bound pointer differences and signed part count.",
                "The linked consumer uses fresh output places and copies only on the data branch. A stable readable span and independent VM heap are required through the last input read.",
                "The copy result is VM-owned under the enumerated Lua layout/GC contracts; no parser output pointer is passed to the park.",
                "The cancellation dispatch judgment ends at dynamic continuation callbacks; no physical retirement verdict is issued."]}


def main():
    cli=argparse.ArgumentParser(description=__doc__)
    for key in ("keel","hull","clang","audit","lean","system","output"):
        cli.add_argument("--"+key,type=Path,required=True)
    args=cli.parse_args()
    try:
        report=verify(args)
        encoded=(json.dumps(report,indent=2,sort_keys=True)+"\n").encode()
        # Exclusive new output avoids mistaking an old certificate for this run.
        profile = label("multipart-m12", encoded)
        with args.output.open("xb") as f: f.write(encoded)
        args.output.with_suffix(".labels.json").write_text(json.dumps(profile, indent=2, sort_keys=True)+"\n")
        print(f"{report['status']} {sha(encoded)} {args.output}")
    except (ValueError,TypeError,KeyError,IndexError,OSError,RuntimeError,subprocess.SubprocessError) as err:
        print(json.dumps({"status":"unsupported","reason":str(err)}),file=sys.stderr)
        return 1
    return 0


if __name__=="__main__":
    raise SystemExit(main())
