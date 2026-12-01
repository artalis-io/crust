"""Replay C++ CFG certificates and adversarially edit the supplied proof and IR independently."""
import argparse
import os
from pathlib import Path
import subprocess
import tempfile

ROOT = Path(__file__).resolve().parents[2]

# No application names or allocator implementation enter the executable checker.
TREE = """crust-ir 1
aggregate_result 0 2 1
slot 0 owner
slot 1 owner
slot 2 allocator
slot 3 allocator
slot 4 loan
block 0
try_alloc_with 0 2 @1 1 4
block 1
try_alloc_with 1 2 @2 2 3
block 2
export_aggregate 0 @3
return
block 3
destroy_with 0 2 @4
export_null @4
return
block 4
export_null @5
return
"""
BRANCH = """crust-ir 1
slot 0 owner
slot 1 owner
slot 2 loan
block 0
alloc 0 @1
edges 1 2
block 1
move 0 1 @2
edges 3
block 2
move 0 1 @3
edges 3
block 3
shared 1 2 @4
read 2 @4
end 2 @4
edges 3 4
block 4
destroy 1 @5
return
"""


def main():
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("lean")
    parser.add_argument("kernel")
    parser.add_argument("programs", nargs="*", type=Path, help="additional real lowered canonical CFGs")
    args = parser.parse_args()
    kernel, lean = str(Path(args.kernel).resolve()), str(Path(args.lean).resolve())
    with tempfile.TemporaryDirectory() as work:
        tmp = Path(work)
        module = "formal/lean/ResourceCFG.lean"
        subprocess.run([lean,"-o",tmp/"Ownership.olean","formal/lean/Ownership.lean"],cwd=ROOT,check=True)
        env = dict(os.environ,LEAN_PATH=str(tmp))
        subprocess.run([lean, "-o", tmp/"ResourceCFG.olean", module], cwd=ROOT, env=env,
                       check=True)
        subprocess.run([lean, "tests/contracts/shared_field/FieldCases.lean"], cwd=ROOT, env=env,
                       check=True, timeout=30)
        subprocess.run([lean, "tests/contracts/shared_field/LifetimeCases.lean"], cwd=ROOT, env=env,
                       check=True, timeout=30)
        import runpy
        runpy.run_path(str(ROOT / "tests/contracts/shared_field/return_witness.py"))["exercise"](
            lean, tmp, env, kernel)
        runner = tmp/"Run.lean"
        runner.write_text("import ResourceCFG\n")
        inputs, expected = [], []

        def trial(ir, witness, verdict):
            i = len(expected)
            cfg, proof = tmp/f"{i}.ir", tmp/f"{i}.facts"
            cfg.write_text(ir)
            proof.write_text(witness)
            inputs.extend([cfg, proof])
            expected.append(verdict)

        def emitted(ir):
            r = subprocess.run([kernel,"--witness"],input=ir,capture_output=True,text=True,timeout=10)
            assert r.returncode == 0 and r.stdout.startswith("crust-witness 1\n"),r
            trial(ir,r.stdout,"accepted")
            return r.stdout

        tree = emitted(TREE)
        emitted(BRANCH)
        real_missing = 0
        for cfg in args.programs:
            ir = cfg.read_text()
            observed = emitted(ir).splitlines()
            for index in range(1,len(observed)):
                trial(ir,"\n".join(observed[:index] + observed[index+1:]) + "\n","rejected")
                real_missing += 1
            # Verify against the original CFG even when a trusted producer
            # generated internally consistent facts from an incomplete graph.
            for line in ir.splitlines():
                words = line.split()
                if len(words) >= 3 and words[0] == "edges" and words[1] != words[2]:
                    altered = ir.replace(line,"edges " + words[1],1)
                    truncated = subprocess.run([kernel,"--witness"],input=altered,capture_output=True,
                                               text=True,timeout=10)
                    assert truncated.returncode == 0,truncated
                    if set(truncated.stdout.splitlines()) != set(observed):
                        trial(ir,truncated.stdout,"rejected")
                        real_missing += 1
                        break
        # Keep the source program fixed and remove one disjunct, replace its
        # family, alter a child or manufacture a dangling shared loan.
        assert "at 2 a2 a2 - - -" in tree
        for claim in ("", "at 2 a2 a3 - - -\n", "at 2 a2 - - -\n", "at 2 a2 a2 - - s1\n"):
            trial(TREE, tree.replace("at 2 a2 a2 - - -\n",claim), "rejected")
        trial(TREE, tree.replace("at 0 - - - - -","at 0 n - - - -"), "rejected")

        # Both validators must detect invalid transitions. The old witness can
        # only attest the original reachable states.
        bad = [
            TREE.replace("destroy_with 0 2 @4\n",""),
            TREE.replace("export_aggregate 0 @3","shared 1 4 @3\nexport_aggregate 0 @3"),
            TREE.replace("try_alloc_with 1 2 @2","try_alloc_with 1 3 @2"),
            TREE.replace("destroy_with 0 2 @4","destroy_with 0 3 @4"),
            TREE.replace("try_alloc_with 0 2 @1 1 4","try_alloc_with 0 2 @1 4 1"),
            TREE.replace("try_alloc_with 1 2 @2 2 3","move 0 1 @2\nedges 1"),
        ]
        for ir in bad:
            assert subprocess.run([kernel],input=ir,text=True,capture_output=True).returncode == 1
            trial(ir,tree,"rejected")
        trial(TREE.replace("aggregate_result 0 2 1","aggregate_result 0 2 0"),tree,"unsupported")
        trial(TREE.replace("export_aggregate 0 @3","export_aggregate 1 @3"),tree,"unsupported")

        # Cross both families, both allocation outcomes and errors in the two
        # success/failure continuations. Compare Lean's independent exploration
        # even when the C++ analyzer refuses to provide any witness.
        from itertools import product
        corpora, decisions = [], []
        for parent, child, release, root_return, cleanup, loan in product(
                [2,3],[2,3],[2,3],["export_aggregate 0","export_null"],
                ["keep","drop"],["none","live","end"]):
            ir = TREE.replace("try_alloc_with 0 2",f"try_alloc_with 0 {parent}")
            ir = ir.replace("try_alloc_with 1 2",f"try_alloc_with 1 {child}")
            ir = ir.replace("destroy_with 0 2",f"destroy_with 0 {release}")
            if cleanup == "drop":
                ir = ir.replace(f"destroy_with 0 {release} @4\n","")
            pre = {"none":"","live":"shared 1 4 @3\n",
                   "end":"shared 1 4 @3\nend 4 @3\n"}[loan]
            ir = ir.replace("export_aggregate 0 @3",pre+root_return+" @3")
            path = tmp/f"decision-{len(corpora)}.ir"
            path.write_text(ir)
            cpp = subprocess.run([kernel],input=ir,capture_output=True,text=True,timeout=10)
            assert cpp.returncode in (0,1),cpp
            corpora.append(path)
            decisions.append("accepted" if cpp.returncode == 0 else "rejected")
        reference = subprocess.run([lean,"--run",runner,"decisions",*corpora],cwd=ROOT,env=env,
                                   capture_output=True,text=True,check=True,timeout=120)
        assert reference.stdout.splitlines() == decisions, reference.stdout
        print(f"{len(corpora)} CFGs agreed on independent exploration, {decisions.count('accepted')} accepted")
        runs = subprocess.run([lean,"--run",runner,"batch",*inputs],cwd=ROOT,env=env,
                              capture_output=True,text=True,check=True,timeout=120)
        actual = runs.stdout.splitlines()
        assert actual == expected,(actual,expected,runs.stderr)
        print(f"{real_missing} incomplete real-function proofs checked against their original CFGs")
        print(f"{actual.count('accepted')} C++ CFG witnesses accepted, "
              f"{actual.count('rejected')} altered witnesses or programs rejected, "
              f"{actual.count('unsupported')} ill-typed programs refused")


if __name__ == "__main__":
    main()
