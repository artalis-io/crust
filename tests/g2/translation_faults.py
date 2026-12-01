"""Hold the audited AST fixed while corrupting both its purported trace and CFG."""
import argparse
from pathlib import Path
import sys
from unittest.mock import patch

here=Path(__file__).resolve().parent
sys.path.insert(0,str(here.parents[1]/"src/contracts"))
from check import check, check_correspondence
from schema import Unsupported

parser=argparse.ArgumentParser()
for name in ("clang","audit","kernel"):
    parser.add_argument("--"+name,type=Path,required=True)
parser.add_argument("--system",action="append",default=[])
args=parser.parse_args()
source=here.parent/"g1/json-c-0.18"
args.source,args.client,args.contracts=source/"arraylist.c",here/"client.c",here/"contracts.json"
args.include,args.dump_dir,args.lean=[source],None,None
refused=[]

def inject(graph,rows,ast,selected,effects,*metadata):
    good=check_correspondence(graph,rows,ast,selected,effects,*metadata)
    if not graph.splitlines()[1].startswith("aggregate_mut"):
        return good
    for opcode,operand,reason in (("try_replace",1,"source call differs"),("extent_set",2,"metadata write differs")):
        i=next(i for i,row in enumerate(rows) if row["effect"].split()[0]==opcode)
        altered_rows=rows.copy()
        altered_graph=graph.splitlines()
        at=altered_graph.index("block "+str(rows[i]["block"]))+1
        while altered_graph[at].split()[0]!=opcode:
            at+=1
        words=rows[i]["effect"].split()
        words[operand]=str(int(words[operand])+1)
        altered_rows[i]={**rows[i],"effect":" ".join(words)}
        words=altered_graph[at].split()
        words[operand]=str(int(words[operand])+1)
        altered_graph[at]=" ".join(words)
        try:
            check_correspondence("\n".join(altered_graph)+"\n",altered_rows,ast,selected,effects)
        except Unsupported as exc:
            assert reason in str(exc), exc
            refused.append(opcode)
        else:
            raise AssertionError(f"undetected semantic substitution in {opcode}")
    def reject(label,graph,trace,diagnostic):
        try:
            check_correspondence(graph,trace,ast,selected,effects)
        except Unsupported as exc:
            assert diagnostic in str(exc), exc
            refused.append(label)
        else:
            raise AssertionError(f"undetected semantic substitution in {label}")

    # Alter the serialized statement and its purported source-effect trace
    # coherently. The independent checks still have the original Clang AST.
    i=next(i for i,row in enumerate(rows) if row["effect"].startswith("scalar_branch "))
    branch=rows[i]["effect"]
    words=branch.split()
    for label,altered,reason in (
            ("branch-op",branch.replace(words[1],"eq",1),"source comparison differs"),
            ("omitted-branch","edges "+" ".join(words[4:6]),"missing scalar comparison"),
            ("branch-inputs"," ".join([*words[:2],words[3],words[2],*words[4:]]),"source parameter differs")):
        trace=rows.copy()
        trace[i]={**rows[i],"effect":altered}
        reject(label,graph.replace(branch+"\n",altered+"\n",1),trace,reason)
    call=next(row["effect"].split() for row in rows if row["effect"].startswith("try_replace "))
    prefix=f"scalar_term {call[5]} "
    definition=next(line for line in graph.splitlines() if line.startswith(prefix))
    assert " mul " in definition
    reject("allocation-operator",graph.replace(definition,definition.replace(" mul "," add "),1),
           rows,"source operator differs")
    i=next(i for i,row in enumerate(rows) if row["effect"].startswith("scalar_eval "))
    absent=rows[i]["source_preorder"]
    function=rows[i]["function"]
    damaged=graph.splitlines()
    trace=[]
    removed=set()
    for row in rows:
        if row.get("source_preorder")==absent and row["function"]==function:
            start=damaged.index("block "+str(row["block"]))+1
            old=row["effect"].split()
            line=next(j for j in range(start,len(damaged)) if j not in removed and
                      damaged[j].split()[:2]==old[:2])
            removed.add(line)
        else:
            trace.append(row)
    reject("omitted-evaluation","\n".join(line for i,line in enumerate(damaged) if i not in removed)+"\n",
           trace,"missing evaluated source arithmetic operation")
    # Preserve the second copy of this C expression in another specialized
    # block. Distinct-site coverage alone accepts the changed multiplicity.
    term = next(i for i,row in enumerate(rows) if row["effect"].startswith("try_replace "))
    event = rows[term - 1]
    assert event["effect"].startswith("scalar_eval ") and event["block"] == rows[term]["block"]
    parts = graph.splitlines()
    at = parts.index("block "+str(event["block"])) + 1
    while not parts[at].startswith("scalar_eval "):
        at += 1
    reject("one-eval-omitted", "\n".join(parts[:at]+parts[at+1:])+"\n",
           rows[:term-1]+rows[term:], "missing operand evaluation")
    reject("one-eval-duplicated", "\n".join(parts[:at]+[parts[at]]+parts[at:])+"\n",
           rows[:term-1]+[event]+rows[term-1:], "duplicate or out-of-order")
    # Reverse a dependent pair while retaining both evaluation nodes.
    for i,(a,b) in enumerate(zip(rows,rows[1:])):
        if (a["block"]==b["block"] and a["effect"].startswith("scalar_eval ")
                and b["effect"].startswith("scalar_eval ")):
            pos=parts.index("block "+str(a["block"]))+1
            if parts[pos].split()[:2]==a["effect"].split()[:2] and parts[pos+1].split()[:2]==b["effect"].split()[:2]:
                parts[pos],parts[pos+1]=parts[pos+1],parts[pos]
                reject("dependency-reversed","\n".join(parts)+"\n",
                       rows[:i]+[b,a]+rows[i+2:],"duplicate or out-of-order")
                break
    return good

with patch("check.check_correspondence",side_effect=inject):
    assert check(args)["status"]=="verified_with_trust"
assert refused==["try_replace","extent_set","branch-op","omitted-branch","branch-inputs","allocation-operator","omitted-evaluation",
                 "one-eval-omitted","one-eval-duplicated","dependency-reversed"]
print("Rejected ten fixed-source substitutions, omissions, duplications or order changes")
