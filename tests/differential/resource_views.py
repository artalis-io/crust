"""Cross-check bounded capabilities and independently replay altered C++ witnesses."""
import argparse
from itertools import product
import os
from pathlib import Path
import subprocess
import tempfile

ROOT = Path(__file__).resolve().parents[2]
import sys
sys.path.insert(0, str(Path(__file__).resolve().parents[2] / "src/contracts"))
from lean_model import model_directory  # noqa: E402
HEADER = """crust-ir 1
aggregate_mut 1 0 2
extent_relation 2 4 5
size_bits 32
extent_literal 5 8
extent_literal 6 16
view_range 7 3 4 shared
view_range 8 0 1 exclusive
slot 0 allocator
slot 1 owner
slot 2 owner
slot 3 owner
slot 4 extent
slot 5 symbol
slot 6 symbol
slot 7 view
slot 8 view
slot 9 loan
"""
CLOSE = "export_aggregate 1 @7\nreturn"
EDGE = "try_replace 2 3 0 6 @3 2 3"
PARKED = HEADER + f"""block 0
view_bind 2 7 @1
edges 1
block 1
read 7 @2
view_park 7 @2
{EDGE}
block 2
move 3 2 @4
extent_set 6 4 @4
view_bind 2 8 @4
write 8 @4
end 8 @4
{CLOSE}
block 3
view_resume 7 @5
read 7 @5
end 7 @6
{CLOSE}
"""
DROP = HEADER.replace("aggregate_mut", "aggregate_drop") + """block 0
view_bind 2 8 @1
view_park 8 @1
destroy_with 2 0 @1
edges 1
block 1
destroy_with 1 0 @1
return
"""
PROJECT = """crust-ir 1
interface_result Private iface Public
slot 0 owner
slot 1 allocator
slot 2 loan
block 0
try_alloc_with 0 1 @1 1 2
block 1
export_with 0 1 @2
return
block 2
export_null @3
return
"""


def cases():
    simultaneous = HEADER + "block 0\nview_bind 2 7 @1\nview_bind 2 8 @2\nread 7 @3\nwrite 8 @3\nend 7 @4\nend 8 @4\n" + CLOSE + "\n"
    yield simultaneous, "accepted"
    yield simultaneous.replace("0 1 exclusive", "2 1 exclusive"), "accepted"
    yield simultaneous.replace("0 1 exclusive", "2 2 exclusive"), "rejected"
    yield simultaneous.replace("3 4 shared", "3 4 exclusive"), "accepted"
    yield PARKED, "accepted"
    yield DROP, "accepted"
    yield PROJECT, "accepted"
    yield DROP.replace("destroy_with 1 0", "view_resume 8 @1\ndestroy_with 1 0"), "rejected"
    yield DROP.replace("view_park 8 @1\n", ""), "rejected"
    yield PROJECT.replace("export_with 0 1", "export 0"), "rejected"
    yield PROJECT.replace("export_with 0 1", "shared 0 2 @1\nexport_with 0 1"), "rejected"
    yield PROJECT.replace("Private iface Public", "Public iface Public"), "unsupported"
    yield PROJECT.replace("export_with 0 1 @2", "edges 3 4").replace("edges 3 4\nreturn","edges 3 4") + (
        "block 3\nexport 0 @2\nreturn\nblock 4\nexport_with 0 1 @2\nreturn\n"), "unsupported"
    yield PARKED.replace("view_park 7 @2\n", ""), "rejected"
    yield PARKED.replace("view_bind 2 8 @4","view_resume 7 @4\nview_bind 2 8 @4"), "rejected"
    yield PARKED.replace("view_park 7 @2", "view_park 7 @2\nread 7 @2"), "rejected"
    yield PARKED.replace("view_park 7 @2", "view_bind 2 8 @2\nview_park 7 @2"), "rejected"
    yield PARKED.replace("read 7 @2", "write 7 @2"), "rejected"
    yield PARKED.replace("view_resume 7 @5","view_bind 2 8 @5\nview_resume 7 @5"), "rejected"
    yield PARKED.replace("read 7 @2","write 2 @2"), "rejected"
    yield PARKED.replace("read 7 @2","exclusive 2 9 @2\nend 9 @2"), "rejected"
    yield PARKED.replace("read 7 @2","shared 2 9 @2\nend 9 @2"), "accepted"
    yield PARKED.replace("view_range 7 3 4 shared", "view_range 7 3 4 exclusive"), "accepted"
    yield PARKED.replace("extent_literal 5 8\n",""), "rejected"
    yield PARKED.replace("extent_literal 6 16","extent_literal 6 0"), "rejected"
    # Moving the owner transports all parked descriptors. Reinstall and reactivate.
    pair = "view_park 7 @2\nmove 2 3 @2\nview_resume 7 @2\nread 7 @2\nview_park 7 @2\nmove 3 2 @2"
    yield PARKED.replace("view_park 7 @2", pair), "accepted"
    yield PARKED.replace("view_park 7 @2", "move 2 3 @2\n" + pair), "rejected"
    yield PARKED.replace("view_resume 7 @5\nread 7 @5\nend 7 @6\n", ""), "accepted"
    for bits, offset, length in product((32,64),(0,7,8,2**32-1,2**64-1),(0,1,2,8)):
        inside = length > 0 and offset+length <= 8
        target = length > 0 and offset+length < 2**bits
        source = PARKED.replace("size_bits 32",f"size_bits {bits}").replace(
            "view_range 7 3 4",f"view_range 7 {offset} {length}")
        yield source,"accepted" if inside else ("rejected" if target else "unsupported")

    projection = "first_member Private handle Public"
    tag = projection + " 0\n"
    yield PARKED.replace("extent_relation",tag+"extent_relation",1), "accepted"
    yield PARKED.replace("extent_relation",tag.replace("handle","Private")+"extent_relation",1), "accepted"
    for wrong in (tag+tag, projection+" 1\n", projection+" 00\n",
                  tag.replace("Public","Private"), tag.replace("Public","_bad-")):
        yield PARKED.replace("extent_relation",wrong+"extent_relation",1), "unsupported"
    yield PARKED.replace("slot 1 owner",tag+"slot 1 owner",1), "unsupported"
    yield PROJECT.replace("slot 0 owner",tag+"slot 0 owner",1), "unsupported"


def main():
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("--lean", type=Path, required=True)
    parser.add_argument("--kernel", type=Path, required=True)
    parser.add_argument("graphs", type=Path, nargs="*", help="additional accepted source-derived CFGs")
    args = parser.parse_args()
    kernel,lean=args.kernel.resolve(),args.lean.resolve()
    with tempfile.TemporaryDirectory() as work:
        tmp=Path(work)
        env=dict(os.environ,LEAN_PATH=str(model_directory(lean,scratch=tmp)))
        module=tmp/"Run.lean"
        module.write_text("import ResourceCFG\n")
        paths,expected,proofs,verdicts=[],[],[],[]
        def proof(path,text,expect):
            witness=tmp/f"proof-{len(verdicts)}"
            witness.write_text(text)
            proofs.extend([path,witness])
            verdicts.append(expect)
        programs = [*cases(), *((path.read_text(), "accepted") for path in args.graphs)]
        for i,(graph,want) in enumerate(programs):
            path=tmp/f"graph-{i}.ir"
            path.write_text(graph)
            paths.append(path)
            expected.append(want)
            run=subprocess.run([kernel,"--witness"],input=graph,capture_output=True,text=True)
            assert run.returncode=={"accepted":0,"rejected":1,"unsupported":2}[want],(i,want,run.stderr)
            if want!="accepted":
                continue
            proof(path,run.stdout,"accepted")
            # Remove individual block-entry facts, including the sole entry fact.
            for line in run.stdout.splitlines()[1:]:
                proof(path,run.stdout.replace(line+"\n","",1),"rejected")
            clauses=[line for line in graph.splitlines() if line.startswith("first_member ")]
            if clauses:
                clause,=clauses
                assert run.stdout.splitlines()[1] == clause
                for field in range(1,5):
                    parts=clause.split()
                    parts[field] += "2"
                    proof(path,run.stdout.replace(clause," ".join(parts),1),"rejected")
                proof(path,run.stdout.replace(clause,clause+"\n"+clause,1),"rejected")
                # A proof from the same semantic state graph cannot replace
                # a proof for a different declared private/public relationship.
                alternate=tmp/f"other-layout-{i}.ir"
                fields=clause.split()
                fields[2]+="Other"
                alternate.write_text(graph.replace(clause," ".join(fields),1))
                proof(alternate,run.stdout,"rejected")
            if graph == PROJECT:
                # The public projection must originate from the live private
                # owner allocated by family 1 on this path. Its C offset is
                # established by the native layout check outside the CFG.
                assert "at 1 a1 - -" in run.stdout
                for invalid in ("n", "o", "-"):
                    proof(path,run.stdout.replace("at 1 a1 - -","at 1 "+invalid+" - -"),"rejected")
            if graph == PARKED:
                # Keep the whole graph, source range table and resource slots fixed.
                window = next(row for row in run.stdout.splitlines() if row.startswith("arith_window "))
                # Individually misbind the view, target width, offset, length or endpoint.
                for column in range(1, 6):
                    fields = window.split()
                    fields[column] = str(int(fields[column]) + 1)
                    proof(path, run.stdout.replace(window, " ".join(fields), 1), "rejected")
                for cell,alternates in [("S2:3:4",["S1:3:4","S2:4:4","S2:3:5","X2:3:4","P2:3:4","-"]),
                                        ("P2:3:4",["P1:3:4","S2:3:4","-"])]:
                    assert cell in run.stdout
                    for changed in alternates:
                        proof(path,run.stdout.replace(cell,changed,1),"rejected")
                # Resurrect the old descriptor only on success at the same address.
                rows=run.stdout.splitlines()
                idx=next(j for j,r in enumerate(rows) if r.startswith("at 2 "))
                cells=rows[idx].split()
                assert cells[2+7]=="-"
                cells[2+7]="P2:3:4"
                rows[idx]=" ".join(cells)
                proof(path,"\n".join(rows)+"\n","rejected")
        def compare(mode,inputs,answers):
            result=subprocess.run([lean,"--run",module,mode,*inputs],env=env,text=True,capture_output=True,check=True)
            assert result.stdout.splitlines()==answers, list(zip(answers,result.stdout.splitlines()))
        compare("decisions",paths,expected)
        compare("batch",proofs,verdicts)
        print(f"{len(paths)} CFGs agreed, {expected.count('accepted')} accepted, "
              f"{expected.count('rejected')} violations, {expected.count('unsupported')} unsupported; "
              f"{verdicts.count('accepted')} independently replayed and {verdicts.count('rejected')} corrupted proofs rejected")

if __name__=="__main__":
    main()
