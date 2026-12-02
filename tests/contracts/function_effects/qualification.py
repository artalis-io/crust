"""Independent checks for typed provider certificates and contract normalisation."""
import argparse
import json
from pathlib import Path
import subprocess
import sys
import tempfile

root = Path(__file__).resolve().parents[3]
sys.path[:0] = [str(root/"src/contracts"),str(root/"src/admission")]
from translation import Translation
from standalone_correspondence import check_inspection
from function_effects import normalize
from function_proof import check_candidate, suggest

ap = argparse.ArgumentParser(description=__doc__)
for name in ("driver","lean","clang","plugin","modules"):
    ap.add_argument("--"+name,required=True,type=Path)
args = ap.parse_args()
import os
env = dict(os.environ,LEAN_PATH=str(args.modules))
with tempfile.TemporaryDirectory() as work:
    folder = Path(work).resolve()
    src = folder/"probe.c"
    src.write_text("typedef unsigned long count_t; struct pair { count_t n, twin; };\n"
                   "count_t count(struct pair *p) { return p ? p->n : 0; }\n")
    declaration = dict(function="count",linkage="external",evidence="definition",
                       permissions=[dict(parameter=0,permission="nullable_shared")],effects=[],
                       result=dict(member_of=0,member="n",on_null=0))
    overlay = folder/"contract.json"
    overlay.write_text(json.dumps([declaration]))
    cmd = [args.driver,"--source",src,"--admit-function","count","--contracts",overlay,"--lean",args.lean]
    receipt = json.loads(subprocess.check_output(cmd,env=env))
    assert receipt["status"] == "verified_provider" and receipt["witness"]["verdict"] == "accepted"
    row = normalize(declaration)
    tx = Translation(args.clang,[src],[],[],[],scoped_admission=True)
    try:
        ast,_ = tx.parse(src,args.plugin,["count"],resource_operands=True,layout_operands=True,
                         function_contracts=json.dumps([row]).encode())
        bound = tx.bound_inspections["count"]
        graph = bound["ir"]
        def compare(b):
            check_inspection(ast,"count",row,b,tx.layouts[str(src)]["count"],tx.integer_profile())
        compare(bound)
        for key,source,target,overrides in [
                ("signedness","ulong","long",dict(type="long")),
                ("width","ulong 64","ulong 32",dict(width_bits=32)),
                ("rank","ulong","ullong",dict(type="ullong")),
                ("null value","return_int 0","return_int 1",{}),
                ("substitution","read_field 0 0 0","read_field 0 0 1",{})]:
            assert source in graph
            try:
                compare(dict(bound,ir=graph.replace(source,target),**overrides))
            except ValueError:
                print("source correspondence refused",key)
            else:
                raise AssertionError(key)
        alt = dict(bound,type="long",ir=graph.replace("ulong","long"))
        (folder/"program.ir").write_text(alt["ir"])
        passed,_ = check_candidate(args.lean,folder,env,suggest(alt["ir"],alt),bound)
        assert not passed, "proof of a different result type applied to the original declaration"
    finally:
        tx.close()
    src.write_text("struct pair { unsigned n; }; unsigned count(struct pair *p) { return p ? p->n : 4294967295U; }")
    maximum = dict(declaration,result=dict(member_of=0,member="n",on_null=4294967295))
    overlay.write_text(json.dumps([maximum]))
    assert json.loads(subprocess.check_output(cmd,env=env))["witness"]["verdict"] == "accepted"
    for change in [dict(permissions=[]),dict(effects=[{"consume":0}]),
                   dict(permissions=[dict(parameter=0,permission="exclusive")]),
                   dict(result=dict(member_of=1,member="n",on_null=0)),
                   dict(postcondition="initialized")]:
        try:
            normalize(dict(declaration,**change))
        except ValueError:
            continue
        raise AssertionError(change)
print("typed provider replayed; incompatible theorem and unsupported effect claims refused")

with tempfile.TemporaryDirectory() as work:
    folder = Path(work).resolve()
    src = folder/"release.c"
    src.write_text("void release(void *); void subset(void *keep, void *owner) { release(owner); }")
    def consume(fn, evidence, position, shared):
        return dict(function=fn,linkage="external",evidence=evidence,
                    permissions=[dict(parameter=i,permission="shared") for i in shared] +
                                [dict(parameter=position,permission="owned")],
                    effects=[dict(consume=position)],result={"void":True})
    rows = [consume("release","assumed",0,[]),consume("subset","definition",1,[0])]
    overlay = folder/"contract.json"
    overlay.write_text(json.dumps(rows))
    proc = subprocess.check_output([args.driver,"--source",src,"--admit-function","subset",
                                    "--contracts",overlay,"--lean",args.lean])
    receipt = json.loads(proc)
    assert receipt["ownership"] == "checked" and receipt["source_correspondence"].startswith("straight-line")
    assert receipt["witness"]["functions"]["subset"]["verdict"] == "accepted"
    from standalone_correspondence import check
    ast = json.loads(subprocess.check_output([args.clang,"-std=c11","-Xclang","-ast-dump=json","-fsyntax-only",src]))
    from standalone_correspondence import external_consumptions
    assert receipt["external_assumptions"] == [dict(function="release",type="void (void *)",linkage="external",parameters=[0])]
    try:
        external_consumptions(ast,"subset",[normalize(row) for row in rows],[])
    except ValueError:
        pass
    else:
        raise AssertionError("omitted external trust accepted")
    graph = receipt["lowering"]["ir"]
    for old,new in [("destroy 2","destroy 0"),("end 1","end 0"),("slot 1 loan","slot 1 owner")]:
        assert old in graph
        try:
            check(ast,"subset",[normalize(row) for row in rows],graph.replace(old,new))
        except ValueError:
            continue
        raise AssertionError("incorrect frame correspondence accepted")
print("mixed shared and owned inputs replayed; substituted frame and release refused")
