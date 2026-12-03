"""Differentiate ownership witnesses, individual requests and the whole-CFG arithmetic gate."""
import argparse
import os
from pathlib import Path
import subprocess
import tempfile

ROOT = Path(__file__).resolve().parents[2]
import sys
sys.path.insert(0, str(Path(__file__).resolve().parents[2] / "src/contracts"))
from lean_model import model_directory  # noqa: E402
LITERAL = """crust-ir 1
size_bits 32
extent_literal 2 4
view_range 3 0 1 exclusive
slot 0 owner
slot 1 allocator
slot 2 symbol
slot 3 view
block 0
try_alloc_sized 0 1 2 @1 1 2
block 1
view_bind 0 3 @2
init_bytes 3 @3
read 3 @4
view_park 3 @5
view_resume 3 @6
end 3 @7
destroy_with 0 1 @8
return
block 2
return
"""


def trials():
    yield "literal", LITERAL, True
    for name, old, new in [
        ("width", "size_bits 32", "size_bits 8"),
        ("wrong-capacity", "extent_literal 2 4", "extent_literal 2 4294967296"),
        ("write-offset", "3 0 1 exclusive", "3 1 1 exclusive"),
        ("range-length", "3 0 1 exclusive", "3 0 5 exclusive"),
        ("missing-window", "view_range 3 0 1 exclusive\n", ""),
        ("uninitialized-read", "init_bytes 3 @3\n", ""),
        ("wrong-resource", "view_bind 0 3", "view_bind 1 3"),
        ("unsized", "try_alloc_sized 0 1 2", "try_alloc_with 0 1"),
        ("sized-release", "destroy_with 0 1 @8", "destroy_with 0 1 2 @8"),
        ("opaque-branch", "block 2\nreturn", "block 2\nedges 3\nblock 3\nreturn"),
        ("initialization-order", "init_bytes 3 @3\nread 3 @4", "read 3 @4\ninit_bytes 3 @3"),
    ]:
        yield name, LITERAL.replace(old, new), False
    # A dormant or disconnected block still participates in schema classification.
    for name, instruction in [("dead-unsized", "try_alloc_with 0 1 @9 2 2"),
                              ("dead-opaque-edge", "edges 2")]:
        yield name, LITERAL + "block 3\n" + instruction + "\n", False


def provider_cases(graph):
    lines = graph.splitlines()
    owner, count, _ = next(w[1:] for l in lines if (w := l.split())[0] == "scalar_result")
    child = next(l for l in lines if l.startswith("try_alloc_with " + owner + " "))
    allocation = child.split()
    count_store = next(l for l in lines if l.startswith("scalar_store "+count+" "))
    constant_store = next(l for l in lines if l.startswith("scalar_store ") and l != count_store)
    zero = constant_store.split()[2]
    load = next(l for l in lines if l.startswith("scalar_load "))
    yield "provider", graph, True
    # Each inserted instruction has a valid field ordinal and type. The block
    # is reachable before the parent allocation, so it has no field storage.
    empty_return = next(line for line in lines if line.startswith("export_null "))
    for op, instruction in (("store", constant_store), ("load", load)):
        yield "vacant-root-" + op, graph.replace(empty_return, instruction + "\n" + empty_return, 1), False
    for name, old, new in [
        ("export-count-overwritten", count_store, count_store + "\nscalar_store "+count+" "+zero+" @1"),
        ("missing-count-store", count_store + "\n", ""),
        ("stale-loaded-value", load, " ".join([*load.split()[:2],zero,load.split()[-1]])),
        ("missing-scalar-result-store", constant_store + "\n", ""),
        ("always-zero-child-request", child, " ".join([*allocation[:3],zero,*allocation[4:]])),
        ("zero-path-positive-only", child, child.replace("zero_allowed","positive")),
        ("legacy-creation", child, " ".join([*allocation[:3],*allocation[5:]])),
        ("incorrect-result-value", "scalar_value 1 u64r4 0", "scalar_value 1 u64r4 1"),
    ]:
        assert old in graph, name
        yield name, graph.replace(old, new), False


def main():
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("--lean", type=Path, required=True)
    parser.add_argument("--kernel", type=Path, required=True)
    parser.add_argument("--provider-graph", type=Path)
    args = parser.parse_args()
    lean, kernel = args.lean.resolve(), args.kernel.resolve()
    formal = ROOT / "formal/lean"
    with tempfile.TemporaryDirectory() as work:
        folder = Path(work)
        env = dict(os.environ, LEAN_PATH=str(model_directory(lean, scratch=folder, formal=formal)))
        cases = list(trials())
        if args.provider_graph:
            cases.extend(provider_cases(args.provider_graph.read_text()))
        good = subprocess.check_output([kernel, "--witness"], input=LITERAL, text=True)
        provider_facts = None
        for i, (name, graph, _) in enumerate(cases):
            proof = subprocess.run([kernel, "--witness"], input=graph, text=True, capture_output=True)
            facts = proof.stdout if proof.returncode == 0 else good
            if name == "provider":
                assert proof.returncode == 0, proof.stderr
                provider_facts = proof.stdout
            if name.startswith("vacant-root-"):
                assert proof.returncode != 0, (name, "native ownership checker accepted vacant root")
                # The inserted operations do not change the supplied block-entry
                # states. Replay the original witness to test Lean's guard too.
                assert provider_facts is not None
                facts = provider_facts
            (folder/f"graph-{i}").write_text(graph)
            (folder/f"facts-{i}").write_text(facts)
        runner = folder/"Run.lean"
        runner.write_text('import ResourceCFG\n#eval do\n'
                          f'  for i in [:{len(cases)}] do\n'
                          '    let rc ← main ["admit-complete","graph-" ++ toString i,"facts-" ++ toString i]\n'
                          '    IO.println ("result " ++ toString rc)\n')
        result = subprocess.check_output([lean,runner], cwd=folder, env=env, text=True)
        statuses = [int(s.split()[1]) for s in result.splitlines() if s.startswith("result ")]
        assert len(statuses) == len(cases), result
        for (name, _, valid), rc in zip(cases, statuses):
            assert (rc == 0 if valid else rc in (1, 2)), (name, rc)
        print(f"{len(cases)} complete-judgment cases matched, including the initialized-view lifecycle")


if __name__ == "__main__":
    main()
