"""Replay corruptions of real provider CFGs and identify the whole-operation source omission boundary."""
import argparse
import os
from pathlib import Path
import subprocess
import tempfile

ROOT = Path(__file__).resolve().parents[2]


def mutations(graph):
    rows = graph.splitlines()

    def edit(row, index, value):
        tokens = row.split()
        tokens[index] = str(value)
        return " ".join(tokens)

    def substitute(row, new):
        assert rows.count(row) == 1, row
        return "\n".join(new if r == row else r for r in rows if r != row or new) + "\n"

    def headers(tag):
        return [r for r in rows if r.split()[:1] == [tag]]

    uses = headers("try_replace")
    branches = headers("scalar_branch")
    extents = headers("scalar_extent")
    terms = {r.split()[1]: r for r in headers("scalar_term")}
    assert len(uses) >= 2 and branches, "production graph must exercise multiple replacements and branches"
    by_slot = {r.split()[1]: r.split()[2] for r in extents}
    for use in uses:
        _, child, _, _, slot, size, loc, _, _ = use.split()
        other = next(r.split()[4] for r in uses if by_slot[r.split()[4]] != by_slot[slot])
        yield "other replacement slot at " + loc, substitute(use, edit(use, 4, other))
        yield "count used as byte extent at " + loc, substitute(use, edit(use, 5, by_slot[slot]))
        yield "owner used as extent slot at " + loc, substitute(use, edit(use, 4, child))
        yield "unbound size term at " + loc, substitute(use, edit(use, 5, max(map(int,terms)) + 1))
    extent = next(r for r in extents if r.split()[1] == uses[0].split()[4])
    yield "missing extent", substitute(extent, "")
    yield "duplicate extent", substitute(extent, extent + "\n" + extent)
    relation = headers("extent_relation")[0].split()
    view = max(int(row.split()[1]) for row in headers("slot")) + 1
    # The incoming element count can be one. A second, unrelated byte
    # interpretation of the same token previously authorized offset 4096.
    mixed = graph.replace("crust-ir 1\n",
        f"crust-ir 1\nsize_bits 64\nextent_literal {relation[3]} 8192\nview_range {view} 4096 1 shared\n")
    mixed = mixed.replace("block 0\n", f"slot {view} view\nblock 0\nview_bind {relation[1]} {view} @1\n"
                          f"read {view} @1\nend {view} @1\n", 1)
    yield "literal extent shadows captured count", mixed
    entry = next(r for r in extents if r.split()[1] == relation[3])
    param = next(i for i,row in terms.items() if row.split()[3] == "param")
    yield "entry inventory replaced by unrelated integer parameter", substitute(entry, edit(entry, 2, param))
    use = uses[0]
    yield "stale entry count substituted for requested count", substitute(use, edit(use, 4, relation[3]))
    # Mutate a unique branch row without depending on block numbering.
    branch = next(r for r in branches if rows.count(r) == 1)
    limit = max(int(r.split()[1]) for r in headers("block"))+1
    yield "foreign true destination", substitute(branch, edit(branch, -3, limit))
    yield "foreign false destination", substitute(branch, edit(branch, -2, limit))
    yield "unbound branch condition", substitute(branch, edit(branch, 2, max(map(int,terms))+1))
    yield "invalid comparator", substitute(branch, edit(branch, 1, "invalid"))
    yield "missing branch predicate", substitute(branch, "")
    pruned = next(r for r in branches if r.split()[-1] in ("true", "false") and rows.count(r) == 1)
    _, _, _, _, yes, no, mask = pruned.split()
    live = yes if mask == "true" else no
    yield "scalar guard laundered into a bare pruned edge", substitute(pruned, "edges " + live)
    yield "repeated successor disguises a pruned edge", substitute(pruned, "edges " + live + " " + live)
    unrestricted = next(r for r in branches if r.split()[-1] == "both" and rows.count(r) == 1)
    yield "feasible successor omitted", substitute(unrestricted, edit(unrestricted, -1, "true"))
    target = headers("scalar_target")[0]
    yield "invalid pointer element width", substitute(target, edit(target, -3, 0))
    field = headers("scalar_field")[0]
    yield "incompatible element width", substitute(field, edit(field, 2, int(field.split()[2])+1))
    size = uses[0].split()[5]
    product = terms[size]
    assert product.split()[3] == "mul", product
    yield "evaluate guarded extent before parameter refinement", substitute("block 0","block 0\nscalar_eval " + size + " @1")
    yield "cyclic term", substitute(product, edit(product, -1, size))
    yield "addition substituted for byte scaling", substitute(product, edit(product, 3, "add"))


def main():
    parser = argparse.ArgumentParser(description=__doc__)
    for name in ("graph", "kernel", "lean"):
        parser.add_argument("--"+name, required=True, type=Path)
    args = parser.parse_args()
    graph = args.graph.read_text()
    kernel = args.kernel.resolve()
    lean = args.lean.resolve()
    formal = ROOT / "formal/lean"
    with tempfile.TemporaryDirectory() as work:
        folder = Path(work)
        env = dict(os.environ, LEAN_PATH=str(folder))
        for module in ("Ownership", "ResourceCFG"):
            subprocess.run([lean,"-o",folder/(module+".olean"),formal/(module+".lean")],
                           cwd=formal,env=env,check=True)
        baseline = subprocess.run([kernel,"--witness"],input=graph,text=True,capture_output=True,check=True)
        fresh = 0
        # Removing the entire operation and all of its descendants at one site
        # can produce a different, well-formed graph. Its safety proof alone
        # cannot establish that the C operation was lowered in the first place.
        use = next(r for r in graph.splitlines() if r.startswith("try_replace "))
        owner = next(r.split()[1] for r in graph.splitlines() if r.startswith("aggregate_mut "))
        loc = next(t for t in use.split() if t.startswith("@"))
        omission = graph.replace(use+"\n", f"export_aggregate {owner} {loc}\nreturn\n", 1)
        byte_term = use.split()[5]
        guarded = graph.replace(use+"\n",f"scalar_eval {byte_term} {loc}\n{use}\n",1)
        positives = [("original",graph), ("omitted source operation",omission), ("guarded evaluation",guarded)]
        cases = positives + list(mutations(graph))
        for index, (label, ir) in enumerate(cases):
            (folder/f"graph-{index}").write_text(ir)
            emitted = subprocess.run([kernel,"--witness"],input=ir,text=True,capture_output=True,timeout=60)
            if label == "literal extent shadows captured count":
                assert emitted.returncode == 2 and "both literal and typed" in emitted.stderr, emitted
                standalone = folder / "Decide.lean"
                standalone.write_text("import ResourceCFG\n")
                decision = subprocess.run([lean,"--run",standalone,"decisions",folder/f"graph-{index}"],
                                          cwd=folder,env=env,text=True,capture_output=True,check=True)
                assert decision.stdout.splitlines() == ["unsupported"], decision
            # If native ownership accepts a modified graph, use fresh states.
            # Otherwise Lean still sees the malformed graph with a valid baseline witness.
            (folder/f"facts-{index}").write_text(emitted.stdout if emitted.returncode == 0 else baseline.stdout)
            if index < len(positives):
                assert emitted.returncode == 0, (label,emitted)
            elif emitted.returncode == 0:
                fresh += 1
        # Invoke the same standalone CLI entry on every pair in one Lean process.
        # This avoids repeatedly loading the kernel and compiled model.
        runner = folder/"Run.lean"
        runner.write_text("import ResourceCFG\n#eval do\n"
                          f"  for i in [:{len(cases)}] do\n"
                          '    let rc ← main ["admit-extents", "graph-" ++ toString i, "facts-" ++ toString i]\n'
                          '    IO.println ("status " ++ toString i ++ " " ++ toString rc)\n')
        run = subprocess.run([lean,runner],cwd=folder,env=env,text=True,capture_output=True,timeout=300)
        assert not run.returncode, (run.stdout,run.stderr)
        statuses = [tuple(map(int,line.split()[1:])) for line in run.stdout.splitlines() if line.startswith("status ")]
        assert len(statuses) == len(cases), (run.stdout,run.stderr)
        for expected_index, (index,rc) in enumerate(statuses):
            assert index == expected_index and (rc == 0 if index < len(positives) else rc in (1,2)), (cases[index][0],rc)
        count = len(cases)-len(positives)
        print("Omitting a whole source operation together with its reachable witness states preserves graph-only admission")
        print(f"Production graph admitted and {count} graph binding corruptions refused, {fresh} with fresh native ownership witnesses")


if __name__ == "__main__":
    main()
