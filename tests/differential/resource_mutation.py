"""Cross-check G2 state transitions on the canonical resource CFG, including failure states."""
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
# a=0, root=1, child=2, result=3, relation metadata=4, old/new=5/6,
# loan=7, incompatible allocator=8. Extents are SSA values of effective bytes.
HEADER = """crust-ir 1
aggregate_mut 1 0 2
extent_relation 2 4 5
slot 0 allocator
slot 1 owner
slot 2 owner
slot 3 owner
slot 4 extent
slot 5 symbol
slot 6 symbol
slot 7 loan
slot 8 allocator
"""
CLOSE = "export_aggregate 1 @4\nreturn"
EDGE = "try_replace 2 3 0 6 @1 1 2"
INSTALL = "move 3 2 @2\nextent_set 6 4 @3"
BASE = HEADER + f"block 0\n{EDGE}\nblock 1\n{INSTALL}\n{CLOSE}\nblock 2\n{CLOSE}\n"
DROP = HEADER.replace("aggregate_mut","aggregate_drop") + """block 0
destroy_with 2 0 @1
destroy_with 1 0 @2
return
"""


def variants():
    for allocator, value, capacity, move, premature, retained in product(
            [0,8],[5,6],[5,6], [False,True],[False,True],[False,True]):
        selected = f"try_replace 2 3 {allocator} {value} @1 1 2"
        if premature:
            selected = "extent_set 6 4 @1\n" + selected
        if retained:
            selected = "shared 2 7 @1\n" + selected
        source = BASE.replace(EDGE,selected).replace(INSTALL,
                ("move 3 2 @2\n" if move else "") + f"extent_set {capacity} 4 @3")
        expected = "accepted" if allocator == 0 and value == capacity and move and not (premature or retained) else "rejected"
        yield source,expected


def focused():
    yield BASE, "accepted"
    yield DROP, "accepted"
    yield BASE.replace("extent_set 6 4 @3","extent_set 6 4 @3\nextent_set 4 4 @3"), "accepted"
    # Fail/succeed repeatedly, including replacing from the same extent SSA
    # value. The closed-state relation must hold for both paths and on revisits.
    yield BASE.replace(CLOSE,"edges 0 3") + f"block 3\n{CLOSE}\n", "accepted"
    yield BASE.replace(EDGE,"shared 2 7 @1\nend 7 @1\n"+EDGE), "accepted"
    yield BASE.replace(EDGE,"shared 2 7 @1\n"+EDGE), "rejected"
    yield BASE.replace(EDGE,"exclusive 2 7 @1\n"+EDGE), "rejected"
    yield BASE.replace(INSTALL,"read 2 @2\n"+INSTALL), "rejected"
    yield BASE.replace(INSTALL,INSTALL+"\ndestroy_with 3 0 @4"), "rejected"
    yield BASE.replace(EDGE,"alloc 3 @1\n"+EDGE), "rejected"
    yield BASE.replace(EDGE,EDGE.replace("0 6","8 6")), "rejected"
    yield BASE.replace(EDGE,EDGE.replace("2 3","2 2")), "unsupported"
    yield BASE.replace("extent_relation 2 4 5","extent_relation 2 4 5\nextent_relation 2 4 6"), "unsupported"
    yield DROP.replace("destroy_with 2 0 @1\n",""), "rejected"
    yield DROP.replace("destroy_with 2 0 @1\n","shared 2 7 @1\ndestroy_with 2 0 @2\n"), "rejected"
    yield DROP.replace("destroy_with 2 0 @1","destroy_with 2 8 @1"), "rejected"
    yield DROP.replace("destroy_with 1 0 @2","destroy_with 1 0 @2\nextent_set 6 4 @3"), "rejected"
    # Metadata from an unrelated extent slot has no initialization.
    yield BASE.replace("slot 8 allocator","slot 8 allocator\nslot 9 extent").replace(EDGE,EDGE.replace("0 6","0 9")), "rejected"
    pair = BASE.replace("aggregate_mut 1 0 2","aggregate_mut 1 0 2 9")
    pair = pair.replace("extent_relation 2 4 5","extent_relation 2 4 5\nextent_relation 9 10 5")
    pair = pair.replace("slot 8 allocator","slot 8 allocator\nslot 9 owner\nslot 10 extent")
    yield pair,"accepted"
    yield pair.replace("extent_set 6 4","extent_set 6 10"),"rejected"
    yield pair.replace(EDGE,"shared 9 7 @1\n"+EDGE).replace(CLOSE,"end 7 @4\n"+CLOSE),"accepted"
    yield pair.replace(EDGE,"shared 9 7 @1\n"+EDGE),"rejected"
    yield BASE.replace(EDGE,"move 2 3 @1\nshared 1 7 @1\nextent_set 6 4 @1\n"+EDGE),"rejected"
    # An open mutable root must remain the same object, even on an otherwise
    # fully discharged path.
    yield DROP.replace("aggregate_drop","aggregate_mut"), "unsupported"


def output(args, **kw):
    return subprocess.run(args,capture_output=True,text=True,timeout=120,**kw)


def main():
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("--kernel", required=True, type=Path)
    parser.add_argument("--lean", type=Path)
    parser.add_argument("graphs", type=Path, nargs="*")
    cfg = parser.parse_args()
    kernel = cfg.kernel.resolve()
    with tempfile.TemporaryDirectory() as work:
        tmp = Path(work)
        verdicts, programs, emitted = [],[],[]
        def check(ir,want):
            n = len(verdicts)
            path = tmp/f"{n}.ir"
            path.write_text(ir)
            programs.append(path)
            run = output([kernel,"--witness"],input=ir)
            verdicts.append({0:"accepted",1:"rejected",2:"unsupported"}[run.returncode])
            assert verdicts[-1] == want,(ir,want,run)
            if want == "accepted":
                assert run.stdout.startswith("crust-witness 1\n")
                emitted.append((path,run.stdout))
        for ir,want in [*focused(),*variants()]:
            check(ir,want)
        for graph in cfg.graphs:
            check(graph.read_text(),"accepted")
        print(f"{len(programs)} canonical CFGs exercised; {verdicts.count('accepted')} accepted and "
              f"{verdicts.count('rejected')} rejected; {verdicts.count('unsupported')} unsupported",flush=True)
        if cfg.lean is None:
            return

        lean = cfg.lean.resolve()
        env = dict(os.environ,LEAN_PATH=str(model_directory(lean,scratch=tmp)))
        module = tmp/"Run.lean"
        module.write_text("import ResourceCFG\n")
        reference = output([lean,"--run",module,"decisions",*programs],env=env,check=True)
        assert reference.stdout.splitlines() == verdicts, [
            (i,v,want) for i,(v,want) in enumerate(zip(reference.stdout.splitlines(),verdicts)) if v != want
        ]
        proof_args, expected = [],[]
        def replay(path,text,verdict):
            dest = tmp/f"wit-{len(expected)}"
            dest.write_text(text)
            proof_args.extend((path,dest))
            expected.append(verdict)
        for (path,text) in emitted:
            replay(path,text,"accepted")
        # Corrupt intermediate values while retaining the fixed graph. New
        # storage and the old child have different permissions after success,
        # even if their concrete addresses and extents happen to match.
        path,trace = emitted[0]
        rows = trace.splitlines()
        for row in rows[1:]:
            replay(path,trace.replace(row+"\n",""),"rejected")
        replacements = [("a0:5","a8:5"),("a0:6","a0:5"),("v5","v6")]
        for old,new in replacements:
            assert old in trace
            replay(path,trace.replace(old,new,1),"rejected")
        for (path,text) in emitted[-len(cfg.graphs):] if cfg.graphs else []:
            for row in text.splitlines()[1:]:
                replay(path,text.replace(row+"\n",""),"rejected")
            # Corrupt resource identities on the actual source CFG at the
            # branch cut, preserving its opcodes, destinations and locations.
            lines = text.splitlines()
            for instr in path.read_text().splitlines():
                words = instr.split()
                if not words or words[0] != "try_replace":
                    continue
                child,temp = int(words[1]),int(words[2])
                success,failure = int(words[-2]),int(words[-1])
                def states(pc):
                    return [row.split()[2:] for row in lines[1:] if int(row.split()[1]) == pc]
                ok = next(values for values in states(success)
                          if values[child] == "-" and ":" in values[temp])
                failed = next(values for values in states(failure)
                              if ":" in values[child] and values[temp] == "n")
                for pc,values,slot,altered in [(success,ok,child,failed[child]),
                                               (failure,failed,child,"-"),
                                               (failure,failed,temp,ok[temp])]:
                    old = " ".join(["at",str(pc),*values])
                    new = values.copy()
                    new[slot] = altered
                    replay(path,text.replace(old+"\n"," ".join(["at",str(pc),*new])+"\n"),"rejected")
        ref = output([lean,"--run",module,"batch",*proof_args],env=env,check=True)
        assert ref.stdout.splitlines() == expected, ref.stdout
        print(f"Lean agreed on all {len(programs)} verdicts; {len(emitted)} C++ witnesses replayed; "
              f"{expected.count('rejected')} corrupted proofs rejected")

if __name__ == "__main__":
    main()
