"""One exclusive direct receiver. Configured Clang correspondence and checked Lean cut."""
import argparse
import hashlib
import json
import os
from pathlib import Path
import re
import subprocess
import sys
import tempfile

ROOT = Path(__file__).resolve().parents[2]
sys.path.insert(0, str(ROOT / "src/admission"))
from translation import Translation
from lean_model import model_directory

CONTRACT = """l1 1 direct exclusive u64 rank4 i32 root344 align8
requires live root writable stable allocator descriptor ops ctx unique child positive extent cap
requires len <= initialized <= cap R5 same allocator replacement fresh NULL unchanged
requires source live initialized count stable disjoint full root and all child lifetimes no interference
ensures 0 length len+count content original++source initialized length cap monotone
ensures -1 length len content original cap monotone current live child no rollback
"""

BLOCKS = """layout 0:alloc 16:child 24:len 32:cap width8
0 load len cap checked remaining MAX-len count>remaining 6 1
1 checked end len+count end>cap 2 5
2 cap>MAX/2 6 3
3 checked double cap resize_child 1 2 3 6 7 4 6
4 install 2 1 store cap 17 retire current fresh next transfer prefix min(len,double) R5 original
cut 4 1 carry 4 8 rename 17 5 clear 7 15 16 17 reset facts no loans preserve frame
5 copy_bytes child len count end source exact concat store len end return 0
6 return -1 current
"""

EXPECTED = """FunctionDecl {0} int ({1} *, const char *, size_t)
 ParmVarDecl res {1} *
 ParmVarDecl data const char *
 ParmVarDecl len size_t unsigned long
 CompoundStmt
  IfStmt
   BinaryOperator > int
    ImplicitCastExpr LValueToRValue size_t unsigned long
     DeclRefExpr len size_t unsigned long
    BinaryOperator - unsigned long
     IntegerLiteral 18446744073709551615 unsigned long
     ImplicitCastExpr LValueToRValue size_t unsigned long
      MemberExpr {6} size_t unsigned long
       ImplicitCastExpr LValueToRValue {1} *
        DeclRefExpr res {1} *
   ReturnStmt
    UnaryOperator - int
     IntegerLiteral 1 int
  WhileStmt
   BinaryOperator > int
    BinaryOperator + size_t unsigned long
     ImplicitCastExpr LValueToRValue size_t unsigned long
      MemberExpr {6} size_t unsigned long
       ImplicitCastExpr LValueToRValue {1} *
        DeclRefExpr res {1} *
     ImplicitCastExpr LValueToRValue size_t unsigned long
      DeclRefExpr len size_t unsigned long
    ImplicitCastExpr LValueToRValue size_t unsigned long
     MemberExpr {7} size_t unsigned long
      ImplicitCastExpr LValueToRValue {1} *
       DeclRefExpr res {1} *
   CompoundStmt
    DeclStmt
     VarDecl new_cap size_t unsigned long
    IfStmt
     BinaryOperator > int
      ImplicitCastExpr LValueToRValue size_t unsigned long
       MemberExpr {7} size_t unsigned long
        ImplicitCastExpr LValueToRValue {1} *
         DeclRefExpr res {1} *
      BinaryOperator / unsigned long
       IntegerLiteral 18446744073709551615 unsigned long
       ImplicitCastExpr IntegralCast unsigned long
        IntegerLiteral 2 int
     ReturnStmt
      UnaryOperator - int
       IntegerLiteral 1 int
    BinaryOperator = size_t unsigned long
     DeclRefExpr new_cap size_t unsigned long
     BinaryOperator * size_t unsigned long
      ImplicitCastExpr LValueToRValue size_t unsigned long
       MemberExpr {7} size_t unsigned long
        ImplicitCastExpr LValueToRValue {1} *
         DeclRefExpr res {1} *
      ImplicitCastExpr IntegralCast size_t unsigned long
       IntegerLiteral 2 int
    DeclStmt
     VarDecl new_buf char *
      ImplicitCastExpr BitCast char *
       CallExpr  void *
        ImplicitCastExpr FunctionToPointerDecay void *(*)({2} *, void *, size_t, size_t)
         DeclRefExpr {3} void *({2} *, void *, size_t, size_t)
        ImplicitCastExpr LValueToRValue {2} *
         MemberExpr {4} {2} *
          ImplicitCastExpr LValueToRValue {1} *
           DeclRefExpr res {1} *
        ImplicitCastExpr BitCast void *
         ImplicitCastExpr LValueToRValue char *
          MemberExpr {5} char *
           ImplicitCastExpr LValueToRValue {1} *
            DeclRefExpr res {1} *
        ImplicitCastExpr LValueToRValue size_t unsigned long
         MemberExpr {7} size_t unsigned long
          ImplicitCastExpr LValueToRValue {1} *
           DeclRefExpr res {1} *
        ImplicitCastExpr LValueToRValue size_t unsigned long
         DeclRefExpr new_cap size_t unsigned long
    IfStmt
     UnaryOperator ! int
      ImplicitCastExpr LValueToRValue char *
       DeclRefExpr new_buf char *
     ReturnStmt
      UnaryOperator - int
       IntegerLiteral 1 int
    BinaryOperator = char *
     MemberExpr {5} char *
      ImplicitCastExpr LValueToRValue {1} *
       DeclRefExpr res {1} *
     ImplicitCastExpr LValueToRValue char *
      DeclRefExpr new_buf char *
    BinaryOperator = size_t unsigned long
     MemberExpr {7} size_t unsigned long
      ImplicitCastExpr LValueToRValue {1} *
       DeclRefExpr res {1} *
     ImplicitCastExpr LValueToRValue size_t unsigned long
      DeclRefExpr new_cap size_t unsigned long
  CallExpr  void *
   ImplicitCastExpr BuiltinFnToFnPtr void *(*)(void *, const void *, __size_t, __size_t)
    DeclRefExpr __builtin___memcpy_chk <builtin fn type>
   ImplicitCastExpr BitCast void *
    BinaryOperator + char *
     ImplicitCastExpr LValueToRValue char *
      MemberExpr {5} char *
       ImplicitCastExpr LValueToRValue {1} *
        DeclRefExpr res {1} *
     ImplicitCastExpr LValueToRValue size_t unsigned long
      MemberExpr {6} size_t unsigned long
       ImplicitCastExpr LValueToRValue {1} *
        DeclRefExpr res {1} *
   ImplicitCastExpr BitCast const void *
    ImplicitCastExpr LValueToRValue const char *
     DeclRefExpr data const char *
   ImplicitCastExpr LValueToRValue size_t unsigned long
    DeclRefExpr len size_t unsigned long
   CallExpr  __size_t unsigned long
    ImplicitCastExpr BuiltinFnToFnPtr __size_t (*)(const void *, int)
     DeclRefExpr __builtin_object_size <builtin fn type>
    ImplicitCastExpr BitCast const void *
     BinaryOperator + char *
      ImplicitCastExpr LValueToRValue char *
       MemberExpr {5} char *
        ImplicitCastExpr LValueToRValue {1} *
         DeclRefExpr res {1} *
      ImplicitCastExpr LValueToRValue size_t unsigned long
       MemberExpr {6} size_t unsigned long
        ImplicitCastExpr LValueToRValue {1} *
         DeclRefExpr res {1} *
    IntegerLiteral 0 int
  CompoundAssignOperator += size_t unsigned long
   MemberExpr {6} size_t unsigned long
    ImplicitCastExpr LValueToRValue {1} *
     DeclRefExpr res {1} *
   ImplicitCastExpr LValueToRValue size_t unsigned long
    DeclRefExpr len size_t unsigned long
  ReturnStmt
   IntegerLiteral 0 int
"""

OFFSETS = [0,8,16,24,32,40,44,48,56,64,72,80,88,96,104,112,116,120,128,
           232,240,248,252,256,264,272,280,288,296,304,312,320,328,336]


def require(ok, reason):
    if not ok:
        raise ValueError(reason)


def correspondence(ast, layouts, profile, roles):
    """Recognize the ordered typed tree, with declaration identity separate from spelling."""
    name, record_name, allocator_type, resize, descriptor, child, length, capacity = roles
    require(profile["size_type"] == "unsigned long" and profile["unsigned long"] == (0, 2**64-1)
            and profile["int"] == (-2**31, 2**31-1), "integer target")
    require(layouts["struct " + record_name] == [(344*8, 64, [8*x for x in OFFSETS])], "full layout")

    def function(name):
        f, = [x for x in ast["inner"] if x.get("name") == name and x["kind"] == "FunctionDecl"]
        return f

    fn = function(name)
    require(fn.get("storageClass") == "static" and "includedFrom" not in fn["loc"]
            and not fn.get("variadic"), "main-file static receiver function")
    record, = [x for x in ast["inner"] if x.get("name") == record_name and
               x["kind"] == "RecordDecl" and x.get("completeDefinition")]
    fields = [x for x in record["inner"] if x["kind"] == "FieldDecl"]
    require(len(fields) == len(OFFSETS) and not any(x.get("isBitfield") for x in fields), "member footprint")
    members = {fields[i]["name"]: fields[i]["id"] for i in (0,2,3,4)}
    require(list(members) == [descriptor,child,length,capacity], "member projection")
    alloc = function(resize)
    require(not alloc.get("storageClass") and [x["kind"] for x in alloc["inner"]] ==
            ["ParmVarDecl"]*4 + ["FullComment"] and alloc["type"]["qualType"] ==
            f"void *({allocator_type} *, void *, size_t, size_t)", "allocator declaration")
    ids = {resize: alloc["id"]}
    for name in ("__builtin___memcpy_chk", "__builtin_object_size"):
        f = function(name)
        require(f.get("isImplicit") and any(x["kind"] == "BuiltinAttr" for x in f["inner"]), "builtin")
        ids[name] = f["id"]

    def visit(node, depth=0):
        kind = node["kind"]
        t = node.get("type", {})
        ref = node.get("referencedDecl", {})
        if kind in ("ParmVarDecl", "VarDecl"):
            require(node["name"] not in ids and "storageClass" not in node, "local")
            ids[node["name"]] = node["id"]
        if kind == "DeclRefExpr":
            require(ids.get(ref["name"]) == ref["id"], "declaration identity")
        if kind == "MemberExpr":
            require(node.get("isArrow") and members.get(node["name"]) == node["referencedMemberDecl"],
                    "receiver identity")
        if kind == "CompoundAssignOperator":
            require(all(node[k]["desugaredQualType"] == "unsigned long"
                        for k in ("computeLHSType", "computeResultType")), "length conversion")
        tags = [str(node[k]) for k in ("name", "opcode", "value", "castKind") if k in node]
        require(len(tags) <= 1, "ambiguous operation")
        label = tags[0] if tags else ref.get("name", "")
        row = " ".join((kind, label, t.get("qualType", ""), t.get("desugaredQualType", ""))).rstrip()
        return " "*depth + row + "\n" + "".join(visit(x, depth+1) for x in node.get("inner", []))

    require(visit(fn) == EXPECTED.format(*roles), "configured append operations")
    return CONTRACT + BLOCKS


def sha(data):
    return hashlib.sha256(data).hexdigest()


def bindings(spec):
    lines = spec.split("\n", 6)
    require(len(lines) == 7 and lines[-1] == CONTRACT, "append contract")
    marker, *roles = lines[0].split()
    require(marker == "bind" and len(set(roles)) == len(roles) == 8 and
            all(re.fullmatch(r"[a-zA-Z_]\w*", x, re.ASCII) for x in roles), "declaration bindings")
    tag, digest = lines[1].split()
    require(tag == "source" and re.fullmatch("[0-9a-f]{64}", digest), "source pin")
    headers = {}
    for line in lines[2:6]:
        tag, suffix, value = line.split()
        require(tag == "header" and suffix.startswith("/") and suffix not in headers and
                re.fullmatch("[0-9a-f]{64}", value), "header pin")
        headers[suffix] = value
    return roles, digest, headers


def lower(o):
    source = o.source.resolve(strict=True)
    require(o.contracts.stat().st_size <= 65536, "contract size")
    spec = o.contracts.read_bytes()
    roles, unit, headers = bindings(spec.decode("ascii"))
    require(o.function == roles[0], "selected function")
    tx = Translation(o.clang, [source], o.I, [], o.system, scoped_admission=True)
    try:
        tokens = tx.check_production_tokens(source)
        ast, deps = tx.parse(source, o.audit, [o.function])
        graph = correspondence(ast, tx.record_layouts(source), tx.integer_profile(), roles)
        if o.graph:
            require(o.graph.stat().st_size <= 4096 and o.graph.read_bytes() == graph.encode(), "cut mismatch")
        require(deps[str(source)] == unit, "registered translation unit")
        for suffix, digest in headers.items():
            require([v for k,v in deps.items() if k.endswith(suffix)] == [digest], "header " + suffix)
        return dict(function=o.function, graph=graph, graph_sha256=sha(graph.encode()),
                    contracts_sha256=sha(spec), source_sha256=deps[str(source)],
                    dependencies=deps, production_analysis_tokens_sha256=tokens,
                    requires=CONTRACT[CONTRACT.index("requires"):CONTRACT.index("ensures")],
                    ensures=CONTRACT[CONTRACT.index("ensures"):])
    finally:
        tx.close()


def replay(lean, packets, output=None):
    """Build the extension against exactly the pinned base model in a private directory."""
    evidence = ROOT / "ci/evidence"
    baseline = evidence / "l1-feasibility-2026-12-23"
    link = evidence / "l1a-linkage-2026-12-23"
    hashes = {}
    statements = []
    with tempfile.TemporaryDirectory() as name:
        work = Path(name).resolve()
        model = model_directory(lean, ("L0Accept",), scratch=work)
        env = dict(PATH="/usr/bin:/bin", LC_ALL="C", TMPDIR=str(work),
                   LEAN_PATH=os.pathsep.join([str(model.path), str(work)]))

        def compile_module(folder, module, expected=b""):
            src = module + ".lean"
            data = (folder / src).read_bytes()
            require(not re.search(rb"\b(axiom|admit|sorry|native_decide|unsafe)\b", data), "proof construct")
            hashes[src] = sha(data)
            (work / src).write_bytes(data)
            artifact = module + ".olean"
            check = subprocess.run([lean, "-o", artifact, src], cwd=work, env=env,
                                   capture_output=True, timeout=3600)
            require(check.returncode == 0 and not check.stderr and check.stdout == expected,
                    module + " proof or audit drift " + (check.stderr + check.stdout)[-500:].decode())
            hashes[artifact] = sha((work / artifact).read_bytes())

        for directory, modules, audit in (
                (baseline, ("L1", "History", "Review"), "Audit"),
                (link, ("Segment", "Reduce", "Contexts", "Valuation", "Link", "Witness", "Closure"), "Statements")):
            for module in modules:
                compile_module(directory, module)
            compile_module(directory, audit, (directory / "statements.txt").read_bytes())
        for module in ("L1Store", "L1Accept"):
            compile_module(ROOT / "formal/lean", module)
            for theorem in re.findall(r"^theorem (\w+)", (work / (module + ".lean")).read_text(), re.M):
                statements.append("CRust.ResourceCFG." + module + "." + theorem)
        audit = "import L1Accept\n" + "".join(f"#check {s}\n#print axioms {s}\n" for s in statements)
        (work / "AuditCut.lean").write_text(audit)
        text = subprocess.check_output([lean, "AuditCut.lean"], cwd=work, env=env, timeout=120, text=True)
        deps = re.findall(r"^'([^']+)' (.+)$", text, re.M)
        require([s for s, _ in deps] == statements and all(
            re.fullmatch(r"depends on axioms: \[(propext|propext, Quot.sound)\]", d) for _, d in deps),
            "cut audit drift")
        if output:
            (output / "statements.txt").write_text(text)
        require(all("\0" not in p for p in packets), "invalid wire")
        (work / "wire").write_bytes("\0".join(packets).encode("ascii"))
        (work / "Check.lean").write_text("""import L1Accept
open CRust.ResourceCFG.L1Accept
#eval show IO Unit from do
  for s in (← IO.FS.readFile "wire").splitOn "\\x00" do
    IO.println (accept s)
""")
        answers = subprocess.check_output([lean, "Check.lean"], cwd=work, env=env, timeout=60, text=True).splitlines()
        require(len(answers) == len(packets) and set(answers) <= {"true", "false"}, "Lean decision failed")
        return [s == "true" for s in answers], dict(base_model=model.receipt(), extension=hashes,
            audit_sha256=sha(text.encode()), theorem="CRust.ResourceCFG.L1Accept.integrated")


def verify(o, controls=(), output=None):
    receipt = lower(o)
    answers, model = replay(o.lean.resolve(strict=True), [receipt["graph"], *controls], output)
    require(answers == [True] + [False]*len(controls), "Lean decision mismatch")
    return dict(receipt, status="l1_reference_verified", proof=model,
                evidence_class="conditional finite normal returns, corrected property only")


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
