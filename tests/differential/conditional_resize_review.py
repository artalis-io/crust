"""Independently exercise nullable resize outcomes and inspect every C++ successor fact."""
import argparse
import os
from pathlib import Path
import subprocess
import tempfile

ROOT = Path(__file__).resolve().parents[2]
import sys
sys.path.insert(0, str(Path(__file__).resolve().parents[2] / "src/contracts"))
from lean_model import model_directory  # noqa: E402

def lifecycle(policy, extent=8):
    failure = ("view_resume 6 @7\nread 6 @7\nend 6 @7\ndestroy_with 1 2 @7\n"
               if policy == "preserve" else "")
    return f"""crust-ir 1
size_bits 32
extent_literal 3 4
extent_literal 4 {extent}
view_range 5 0 2 exclusive
view_range 6 0 1 shared
view_range 7 0 1 shared
slot 0 owner
slot 1 owner
slot 2 allocator
slot 3 symbol
slot 4 symbol
slot 5 view
slot 6 view
slot 7 view
slot 8 allocator
block 0
set_null 0 @1
try_resize 0 1 2 3 {policy} @1 1 2
block 1
view_bind 1 5 @2
init_bytes 5 @2
end 5 @2
view_bind 1 6 @3
read 6 @3
view_park 6 @3
try_resize 1 0 2 4 {policy} @4 3 4
block 2
return
block 3
view_bind 0 7 @5
read 7 @5
end 7 @5
destroy_with 0 2 @6
return
block 4
{failure}return
"""

def mutate(graph, old, new):
    assert graph.count(old) == 1, old
    return graph.replace(old, new)

def shrink_then_regrow(read_offset, resurrect):
    graph = lifecycle("preserve",1)
    graph = mutate(graph,"extent_literal 4 1","extent_literal 4 1\nextent_literal 9 8")
    graph = mutate(graph,"slot 8 allocator","slot 8 allocator\nslot 9 symbol")
    graph = mutate(graph,"view_range 7 0 1",f"view_range 7 {read_offset} 1")
    graph = mutate(graph, "block 3\nview_bind 0 7 @5\nread 7 @5\nend 7 @5\ndestroy_with 0 2 @6\nreturn",
                   "block 3\ntry_resize 0 1 2 9 consume @5 5 6")
    # Old slot 1 is reused for the second replacement. Its parked view was
    # retired by the first replacement; slot reuse cannot reactivate it.
    stale = "view_resume 6 @9\n" if resurrect else ""
    return graph + "block 5\n" + stale + "view_bind 1 7 @9\nread 7 @9\nend 7 @9\ndestroy_with 1 2 @9\nreturn\nblock 6\nreturn\n"

def cases():
    preserving = lifecycle("preserve")
    consuming = lifecycle("consume")
    yield "preserving", preserving, True
    yield "consuming", consuming, True
    yield "shrink-clips-prefix", lifecycle("preserve",1), True
    yield "regrow-keeps-only-surviving-prefix", shrink_then_regrow(0,False), True
    yield "regrow-resurrected-byte", shrink_then_regrow(1,False), False
    yield "recycled-place-stale-view", shrink_then_regrow(0,True), False
    for name, old, new in [
        ("undefined-input", "set_null 0 @1\n", ""),
        ("success-owner-forgotten", "destroy_with 0 2 @6\n", ""),
        ("null-success-keeps-two-owners", "block 1\n", "block 1\ndestroy_with 0 2 @1\n"),
        ("null-failure-invented-owner", "block 2\n", "block 2\ndestroy_with 1 2 @1\n"),
        ("fresh-prefix-invented", "init_bytes 5 @2", "read 5 @2"),
        ("parked-success-view", "block 3\n", "block 3\nview_resume 6 @5\n"),
        ("active-view-resize", "view_park 6 @3\n", ""),
        ("unrelated-family", "try_resize 1 0 2 4", "try_resize 1 0 8 4"),
        ("wrong-extent-key", "try_resize 1 0 2 4", "try_resize 1 0 2 8"),
        ("same-result-slot", "try_resize 1 0 2 4", "try_resize 1 1 2 4"),
        ("return-under-stronger-prefix", "view_range 7 0 1", "view_range 7 2 1"),
        ("past-replacement-extent", "view_range 7 0 1", "view_range 7 8 1"),
        ("retired-owner", "block 3\n", "block 3\ndestroy_with 1 2 @5\n"),
        ("preserving-treated-as-consuming", "destroy_with 1 2 @7\n", ""),
        ("consuming-treated-as-preserving", "4 preserve @4", "4 consume @4"),
        ("zero-size", "extent_literal 4 8", "extent_literal 4 0"),
        ("exceeds-size-t", "extent_literal 4 8", "extent_literal 4 4294967296"),
        ("missing-size", " 4 preserve @4", " preserve @4"),
        ("missing-policy", " 4 preserve @4", " 4 @4"),
        ("unknown-policy", " 4 preserve @4", " 4 either @4"),
        ("swapped-results", "@4 3 4", "@4 4 3"),
        ("extra-created-failure-owner", "block 4\n", "block 4\ndestroy_with 0 2 @7\n"),
    ]:
        yield name, mutate(preserving, old, new), False
    yield "parked-consumed-failure-view", mutate(consuming,"block 4\n","block 4\nview_resume 6 @7\n"), False
    yield "shrink-view-exceeds-new-end", mutate(lifecycle("consume",1),"view_range 7 0 1","view_range 7 1 1"), False

def changed_fact(wire, pc, slot, replacement):
    lines = wire.splitlines()
    rows = [i for i,line in enumerate(lines) if line.startswith(f"at {pc} ")]
    assert len(rows) == 1
    n, = rows
    cells = lines[n].split()
    assert cells[2+slot] != replacement
    cells[2+slot] = replacement
    lines[n] = " ".join(cells)
    return "\n".join(lines)+"\n"

def main():
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("--kernel", required=True, type=Path)
    parser.add_argument("--lean", type=Path, help="also check independent decisions and corrupted witnesses")
    args = parser.parse_args()
    with tempfile.TemporaryDirectory() as work:
        folder = Path(work)
        graphs, decisions, proofs, verdicts = [], [], [], []
        for name, graph, safe in cases():
            path = folder / (name+".ir")
            path.write_text(graph)
            run = subprocess.run([args.kernel.resolve(),"--witness"],input=graph,text=True,capture_output=True)
            assert run.returncode in ((0,) if safe else (1,2)), (name,run.returncode,run.stderr)
            graphs.append(path)
            decisions.append(safe)
            if not safe:
                continue
            states = {int(row[1]):row[2:] for row in map(str.split,run.stdout.splitlines()) if row[0]=="at"}
            repeated = name.startswith("regrow")
            prefix = 1 if name=="shrink-clips-prefix" or repeated else 2
            if repeated:
                assert states[5][:2] == ["-","a2:9:1"] and states[5][6] == "-", states[5]
                assert states[6][:2] == ["-","n"], states[6]
            assert states[1][1]=="a2:3:0" and states[2][1]=="n", states
            assert states[3][:2]==[f"a2:4:{prefix}","-"] and states[3][6]=="-", states[3]
            expected = ["n","-"] if name=="consuming" else ["n","a2:3:2"]
            assert states[4][:2]==expected, states[4]
            assert states[4][6] == ("-" if name=="consuming" else "P1:0:1"), states[4]
            corruptions=[(1,1,"n"),(1,1,"a2:3:1"),(2,1,"a2:3:0"),(3,0,f"a2:3:{prefix}"),
                         (3,0,f"a8:4:{prefix}"),(3,0,f"a2:4:{prefix+1}"),(3,1,"a2:3:2"),
                         (3,6,"P1:0:1"),(4,1,"a2:3:2" if name=="consuming" else "-")]
            if repeated:
                corruptions += [(5,1,"a2:9:2"),(5,6,"P1:0:1"),(6,0,"a2:4:1")]
            for index, wire in enumerate([run.stdout,*[changed_fact(run.stdout,*c) for c in corruptions]]):
                witness = folder / f"{name}-{index}.facts"
                witness.write_text(wire)
                proofs.extend([path,witness])
                verdicts.append("accepted" if index==0 else "rejected")

        if args.lean:
            lean = args.lean.resolve()
            formal=ROOT/"formal"/"lean"
            env=dict(os.environ,LEAN_PATH=str(model_directory(lean,scratch=folder,formal=formal)))
            runner=folder/"Run.lean"
            runner.write_text("import ResourceCFG\n")
            def output(mode, inputs):
                return subprocess.check_output([lean,"--run",runner,mode,*inputs],env=env,cwd=folder,text=True).splitlines()
            actual=output("decisions",graphs)
            assert len(actual)==len(decisions) and all((a=="accepted")==s and a in {"accepted","rejected","unsupported"}
                                                      for a,s in zip(actual,decisions)), actual
            assert output("batch",proofs)==verdicts
            for i, verdict in enumerate(verdicts):
                if verdict == "accepted":
                    assert output("admit-complete",proofs[2*i:2*i+2])==["accepted"]
            print(f"{len(graphs)} independent decisions, {verdicts.count('accepted')} original and {verdicts.count('rejected')} corrupted witnesses matched")
        print(f"{len(graphs)} kernel decisions matched with exact nullable result states")
if __name__=="__main__":
    main()
