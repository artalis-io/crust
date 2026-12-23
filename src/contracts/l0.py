"""One pure scalar loop. Independent configured C correspondence and Lean cut replay."""
import argparse
import hashlib
import json
from pathlib import Path
import re
import subprocess
import sys
import tempfile

sys.path.insert(0, str(Path(__file__).resolve().parents[1] / "admission"))
from translation import Translation
from lean_model import model_directory

CONTRACT = ("l0 1 size_t u64 rank4 cur need\n"
            "requires need <= 9223372036854775807\n"
            "invariant 0 ncap >= 0\n"
            "ensures result >= need nowrap\n")


def require(ok, reason):
    if not ok:
        raise ValueError(reason)


def correspondence(ast, source, name, profile, contract):
    """Match the complete function, never a loop found inside another body."""
    require(contract == CONTRACT, "unsupported scalar contract")
    require(profile["size_type"] == "unsigned long" and profile["unsigned long"] == (0, 2**64-1)
            and profile["int"] == (-2**31, 2**31-1), "unsupported target")
    fn, = [f for f in ast["inner"] if f["kind"] == "FunctionDecl" and f.get("name") == name
           and any(x["kind"] == "CompoundStmt" for x in f.get("inner", []))]
    loc = fn["loc"]
    require("includedFrom" not in loc and "offset" in loc and
            ("file" not in loc or Path(loc["file"]).resolve() == source), "definition outside main file")
    require(fn.get("storageClass") == "static" and fn["type"]["qualType"] == "size_t (size_t, size_t)",
            "wrong signature")

    def word(t):
        return t["qualType"] == "size_t" and t.get("desugaredQualType") == "unsigned long"

    def children(node, kind, count):
        require(node["kind"] == kind and len(node.get("inner", [])) == count, "expected " + kind)
        return node.get("inner", [])

    def use(n, binding, load=True):
        if load:
            require(n.get("castKind") == "LValueToRValue" and word(n["type"]), "wrong read")
            n, = children(n, "ImplicitCastExpr", 1)
        children(n, "DeclRefExpr", 0)
        require(n["referencedDecl"]["id"] == binding["id"] and word(n["type"]), "wrong scalar identity")

    def value(n, expected):
        require(n.get("castKind") == "IntegralCast" and word(n["type"]), "wrong conversion")
        i, = children(n, "ImplicitCastExpr", 1)
        children(i, "IntegerLiteral", 0)
        require(i["type"]["qualType"] == "int" and i["value"] == str(expected), "wrong constant")

    cur, need, block = children(fn, "FunctionDecl", 3)
    decl, loop, exit_node = children(block, "CompoundStmt", 3)
    local, = children(decl, "DeclStmt", 1)
    for var, ident in ((cur, "cur"), (need, "need"), (local, "ncap")):
        require(var["name"] == ident and word(var["type"]) and "storageClass" not in var, "wrong local or formal")
    children(cur, "ParmVarDecl", 0)
    children(need, "ParmVarDecl", 0)
    init, = children(local, "VarDecl", 1)
    test, yes, fallback = children(init, "ConditionalOperator", 3)
    require(word(init["type"]), "initializer type")
    use(test, cur)
    use(yes, cur)
    value(fallback, 16384)
    cond, step = children(loop, "WhileStmt", 2)
    a, b = children(cond, "BinaryOperator", 2)
    require(cond["opcode"] == "<" and cond["type"]["qualType"] == "int", "wrong loop condition")
    use(a, local)
    use(b, need)
    lhs, rhs = children(step, "CompoundAssignOperator", 2)
    require(step["opcode"] == "*=" and all(word(step[k]) for k in ("type", "computeLHSType", "computeResultType")),
            "wrong back edge")
    use(lhs, local, False)
    value(rhs, 2)
    result, = children(exit_node, "ReturnStmt", 1)
    use(result, local)
    return (contract + "init 2 select 0 0 16384\n"
            "head 0 local 2 symbol 0 frame 3 symbol 1 facts 4 fresh 5\n"
            "0 ult 2 3 then 1 else 2\n"
            "1 checked_mul 2 2 to 5 definition 0\n"
            "cut 1 0 carry 5 to 0 forget 0 5 preserve 1\n"
            "2 return local 2\n")


def replay(lean, packets):
    # The input is a private data file. No graph text is elaborated as Lean code.
    with tempfile.TemporaryDirectory() as work:
        scratch = Path(work).resolve()
        model = model_directory(lean, ("L0Accept",), scratch=scratch)
        script = scratch / "Check.lean"
        script.write_text("""import L0Accept
open CRust.ResourceCFG.L0
#eval show IO Unit from do
  for s in (← IO.FS.readFile "wire").splitOn "\\x00" do
    IO.println (accept s)
""")
        require(all("\0" not in s for s in packets), "invalid wire")
        (scratch / "wire").write_bytes("\0".join(packets).encode("ascii"))
        proc = subprocess.run([lean, script], capture_output=True,
                              cwd=scratch, text=True, timeout=120, env={"PATH": "/usr/bin:/bin",
                              "LC_ALL": "C", "LEAN_PATH": str(model.path), "TMPDIR": str(scratch)})
        answers = proc.stdout.splitlines()
        require(proc.returncode == 0 and len(answers) == len(packets) and set(answers) <= {"true", "false"},
                "Lean execution failed " + (proc.stderr or proc.stdout)[-500:])
        return [s == "true" for s in answers], model.receipt()


def verify(o):
    source = o.source.resolve(strict=True)
    require(re.fullmatch(r"[a-zA-Z_]\w*", o.function, re.ASCII), "bad function name")
    require(o.contracts.stat().st_size <= 65536, "oversize contract")
    contract = o.contracts.read_bytes().decode("ascii")
    tx = Translation(o.clang, [source], o.I, [], o.system, scoped_admission=True)
    try:
        tokens = tx.check_production_tokens(source)
        ast, deps = tx.parse(source, o.audit, [o.function])
        graph = correspondence(ast, source, o.function, tx.integer_profile(), contract)
        if o.graph:
            require(o.graph.stat().st_size <= 4096 and o.graph.read_bytes() == graph.encode(), "cut mismatch")
        answers, model = replay(o.lean.resolve(strict=True), [graph])
        require(answers == [True], "cut refused")
        return dict(status="l0_reference_verified", function=o.function, graph=graph,
                    graph_sha256=hashlib.sha256(graph.encode()).hexdigest(),
                    contracts_sha256=hashlib.sha256(contract.encode()).hexdigest(),
                    source_sha256=deps[str(source)], dependencies=deps, production_analysis_tokens_sha256=tokens,
                    model=model, theorem="CRust.ResourceCFG.L0.sound", requires="need <= SIZE_MAX / 2",
                    ensures="result >= need and every doubling is free of wrap",
                    evidence_class="finite normal return partial correctness, no termination claim")
    finally:
        tx.close()


if __name__ == "__main__":
    cli = argparse.ArgumentParser(description=__doc__)
    for key in ("clang", "audit", "lean", "contracts"):
        cli.add_argument("--" + key, type=Path, required=True)
    cli.add_argument("--graph", type=Path)
    cli.add_argument("--function", required=True)
    cli.add_argument("-I", action="append", default=[])
    cli.add_argument("--system", action="append", default=[])
    cli.add_argument("source", type=Path)
    try:
        print(json.dumps(verify(cli.parse_args()), indent=2, sort_keys=True))
    except (ValueError, KeyError, TypeError, OSError, subprocess.SubprocessError) as error:
        print(json.dumps(dict(status="unsupported", reason=str(error))))
        sys.exit(2)
