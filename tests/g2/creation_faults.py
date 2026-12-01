"""Hold the constructor's Clang AST fixed while mutating its claimed numerical semantics."""
import argparse
from copy import deepcopy
import json
from pathlib import Path
import sys
import tempfile
from unittest.mock import patch

HERE = Path(__file__).resolve().parent
sys.path.insert(0,str(HERE.parents[1] / "src/contracts"))
from check import check, check_correspondence
from schema import Unsupported
from lower import Lower

parser=argparse.ArgumentParser()
for name in ("clang","audit","kernel","system"):
    parser.add_argument("--"+name,type=Path,required=True)
args=parser.parse_args()
source=HERE.parent/"g1/json-c-0.18"
args.client,args.contracts=HERE/"client.c",HERE/"contracts.json"
args.system,args.include,args.dump_dir,args.lean=[args.system],[source],None,None
refusals=[]


def inject(graph,rows,ast,selected,effects,*rest):
    good=check_correspondence(graph,rows,ast,selected,effects,*rest)
    if not graph.splitlines()[1].startswith("aggregate_result"):
        return good
    checks=good["typed_source_operands"]
    assert checks["creation_requests"]==2 and checks["reaching_definitions"]>0
    assert not checks.get("substituted_leaves_outside_check")
    lines=graph.splitlines()
    def reject(label,new_lines,new_rows,reason):
        try:
            check_correspondence("\n".join(new_lines)+"\n",new_rows,ast,selected,effects,*rest)
        except Unsupported as exc:
            assert reason in str(exc), (label,str(exc))
            refusals.append(label)
        else:
            raise AssertionError(label)
    def replace_effect(row,parts,label,reason):
        changed=lines.copy()
        changed_rows=deepcopy(rows)
        idx=rows.index(row)
        start=changed.index("block "+str(row["block"]))+1
        pc=start+sum(r["block"]==row["block"] for r in rows[:idx])
        if parts is None:
            del changed[pc]
            del changed_rows[idx]
        else:
            changed_rows[idx]["effect"]=" ".join(parts)
            old_loc=next(w for w in changed[pc].split() if w.startswith("@"))
            changed[pc]=" ".join(old_loc if w=="@{loc}" else w for w in parts)
        reject(label,changed,changed_rows,reason)
    root,child=[r for r in rows if r["effect"].startswith("try_alloc_with ")]
    request=root["effect"].split()
    wrong_place=request.copy()
    wrong_place[1]=child["effect"].split()[1]
    replace_effect(root,wrong_place,"changed allocation destination","destination differs")
    request[3]=child["effect"].split()[3]
    replace_effect(root,request,"another operation's byte count","source sizeof differs")
    request=child["effect"].split()
    request[4]="positive"
    replace_effect(child,request,"changed size policy","allocation policy")
    replace_effect(child,request[:3]+request[5:],"omitted byte count and policy","missing creation extent")
    root_term=root["effect"].split()[3]
    line=next(j for j,v in enumerate(lines) if v.startswith("scalar_term "+root_term+" "))
    altered=lines.copy()
    altered[line]=altered[line].replace("u64r4","u32r3")
    reject("wrong native sizeof result type",altered,rows,"source integer type")
    # Two distinct C stores target the same field. Reuse the old value in
    # every place the subsequent multiplication is evaluated or consumed.
    byte_term=child["effect"].split()[3]
    idx=next(j for j,v in enumerate(lines) if v.startswith("scalar_term "+byte_term+" "))
    parts=lines[idx].split()
    assert parts[3]=="mul",parts
    zero=next(v.split()[1] for v in lines if v.startswith("scalar_term ") and " u64r4 cast " in v
              and any(t.endswith(" s32r3 lit 0") and t.split()[1]==v.split()[4] for t in lines))
    altered=lines.copy()
    parts[4]=zero
    altered[idx]=" ".join(parts)
    reject("stale field value after reassignment",altered,rows,"source parameter differs")
    load=next(r for r in rows if r["effect"].startswith("scalar_load "))
    replace_effect(load,None,"deleted scalar field load and trace","missing result field load")
    write=next(r for r in rows if r["effect"].startswith("write "))
    replace_effect(write,None,"deleted scalar field write and trace","immediately follow")
    return good

with tempfile.TemporaryDirectory() as work:
    args.source=Path(work)/"provider.c"
    original=(source/"arraylist.c").read_text()
    args.source.write_text(original.replace("arr->size = initial_size;", "arr->size = 0; arr->size = initial_size;",1))
    with patch("check.check_correspondence",side_effect=inject):
        assert check(args)["status"]=="verified_with_trust"
    original_lower=Lower.lower
    for declaration in ("scalar_result","scalar_value"):
        def omit_postcondition(self):
            graph=original_lower(self)
            if self.role!="construct":
                return graph
            tag=next(v.split() for v in graph.splitlines() if v.startswith(declaration+" "))
            ordinal=tag[2] if declaration=="scalar_result" else tag[1]
            store="scalar_store "+ordinal+" "
            self.evidence[:]=[r for r in self.evidence if not r["effect"].startswith(store)]
            return "\n".join(v for v in graph.splitlines() if not v.startswith((declaration+" ",store)))+"\n"
        try:
            with patch.object(Lower,"lower",omit_postcondition):
                check(args)
        except Unsupported as exc:
            assert "typed result declarations" in str(exc),str(exc)
        else:
            raise AssertionError("deleting postcondition and stores escaped declaration checks")
    overlay=json.loads(args.contracts.read_text())
    overlay["primitives"]["malloc"]["size_policy"]="positive"
    args.contracts=Path(work)/"contracts.json"
    args.contracts.write_text(json.dumps(overlay))
    try:
        check(args)
    except Unsupported as exc:
        assert "positive creation size" in str(exc),str(exc)
    else:
        raise AssertionError("zero-size path admitted for positive-only allocator")
    args.source.write_text(original.replace("initial_size < 0 ||","initial_size <= 0 ||",1))
    assert check(args)["status"]=="verified_with_trust"
assert len(refusals)==8,refusals
print("Eight fixed-source allocation/store corruptions and two deleted postconditions rejected; positive-only creation requires a positive size on every path")
