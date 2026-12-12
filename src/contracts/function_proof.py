"""Discover finite CFG paths and emit a Lean proof checked against the original graph.

The producer handles single-successor paths and direct scalar returns. Its
suggested paths and graph literal are untrusted. Only decimal operands can
enter generated Lean code. All proof tactics are fixed by the implementation.
"""
import re
from schema import need


def numeral(token, signed=False):
    pattern = r"-?[0-9]{1,20}" if signed else r"[0-9]{1,20}"
    need(re.fullmatch(pattern, token), "invalid numerical proof operand")
    return int(token)


def provider_type(formal):
    name = formal.get("type","int")
    ranks = {"int":3,"uint":3,"long":4,"ulong":4,"llong":5,"ullong":5}
    need(name in ranks, "unknown declaration result type")
    return ("false" if name.startswith("u") else "true"), ranks[name]


def suggest(graph, formal):
    rows = graph.splitlines()
    need(len(rows) < 1024 and rows[0] == "crust-ir 1", "function proof exceeds discovery profile")
    header = rows[1].split()
    need(len(header) == 9 and header[0] == "nullable_shared" and header[5] == formal.get("type","int"),
         "unsupported incoming permission")
    param, slot, record, member = map(numeral, header[1:5])
    width, offset = map(numeral, header[6:8])
    fallback = numeral(header[8], signed=True)
    need((param, slot, record, member, width, offset, fallback) ==
         (formal["source"], 0, 0, formal["ordinal"], formal["width_bits"],
          formal["offset_bits"], formal["on_null"]), "proof premise differs from declaration")
    need(rows[2] == "slot 0 loan", "unbound resource formal")
    blocks = []
    terms = []
    for line in rows[3:]:
        words = line.split()
        if words == ["block", str(len(blocks))]:
            need(len(terms) == len(blocks), "unterminated function proof block")
            blocks.append([])
            continue
        need(blocks and len(terms) < len(blocks), "invalid proof block")
        pc = len(blocks) - 1
        if words[0] == "read_field":
            need(len(words) == 8 and words[1:7] == [str(slot),str(record),str(member),header[5],str(width),str(offset)]
                 and re.fullmatch(r"@[0-9]+", words[7]), "unbound field read")
            blocks[-1].append(f".readField {slot} spec.field")
        elif words[0] == "present":
            need(len(words) == 5 and numeral(words[1]) == slot and re.fullmatch(r"@[0-9]+", words[2]),
                 "unexpected proof condition")
            targets = list(map(numeral, words[3:]))
            terms.append((f".present {slot} {targets[0]} {targets[1]}", targets))
        elif words[0] == "edges" and len(words) == 2:
            dest = numeral(words[1])
            terms.append((f".edges [{dest}]", [dest]))
        else:
            if words[0] == "return_int" and len(words) == 2:
                literal = numeral(words[1], signed=True)
                term = f".ret (.scalar (.literal ty ({literal})))"
            elif words[0] == "return_value" and len(words) == 3:
                producer = numeral(words[1])
                need(producer <= pc, "forward definition block")
                key = sum(map(len, blocks[:producer])) + numeral(words[2])
                term = f".ret (.scalar (.input ty {key}))"
            else:
                need(words == ["return"], "unsupported proof operation")
                term = ".ret .plain"
            terms.append((term, []))
    need(0 < len(blocks) == len(terms), "incomplete proof graph")
    rendered = [f"⟨[{','.join(ops)}],{term}⟩" for ops,(term,_) in zip(blocks,terms)]
    signed, rank = provider_type(formal)
    source = f"""import ResourceCFG
open CRust.ResourceCFG
set_option autoImplicit false
set_option maxRecDepth 8192
set_option maxHeartbeats 3000000
private def ty : CInt.Ty := ⟨{signed},{width},{rank}⟩
private def spec : SharedFormal := ⟨{param},{slot},⟨{record},{member},ty⟩,{offset},({fallback})⟩
private def pg : Program :=
  {{ slots := [.loan]
    shape := none
    blocks := [{','.join(rendered)}]
    scalarSignature := some ⟨[],ty⟩
    sharedFormal := some spec }}

private theorem certificate : SatisfiesSharedReturn pg spec := by
  refine ⟨rfl,rfl,?_⟩
  intro s h arg invocation pre
  cases pre with
"""
    for present in (False, True):
        if present:
            source += """  | present binding live shared readable cell tyEq fits =>
    rename_i backing v
    cases ha : h.live backing with
    | none => simp [initializedField, AllocationHistory.fieldEnv,ha] at cell
    | some alloc =>
"""
        else:
            source += "  | absent binding fits =>\n"
        pad = "      " if present else "    "
        lines = [f"change s[{slot}]? = _ at binding"]
        pc, visited = 0, set()
        while True:
            need(pc < len(blocks) and pc not in visited, "non-finite or invalid suggested proof path")
            visited.add(pc)
            _, targets = terms[pc]
            if not targets:
                break
            dest = targets[0 if present or len(targets) == 1 else 1]
            lines.extend([f"apply CheckedPath.step (next := ⟨{dest},{len(visited)},s,h,[],invocation⟩)",
                          "· exact ⟨_,rfl,rfl⟩",
                          "· rfl" if len(targets) == 1 else
                          "· simp [allNextPoints, evaluateEffects, Program.resizesChild, pg, spec, successors, fieldAccess, binding, "
                          + ("live, " if present else "") +
                          "guard, AllocationHistory.afterEdge, List.zipIdx, List.foldlM]"])
            pc = dest
        if not present:
            lines.extend(["apply CheckedPath.done", "· exact ⟨_,rfl,rfl⟩", "· rfl",
                          "· exact ⟨rfl,rfl,rfl,rfl,rfl⟩", "· rfl"])
        else:
            visit = len(visited) - 1
            key = sum(map(len, blocks[:pc]))
            lines.extend(f"""change apply pg s (.access {slot} false) = some s at readable
change initializedField h.fieldEnv backing spec.field = some v at cell
change v.ty = ty at tyEq
have load : loadSharedField pg s h.fieldEnv {slot} spec.field = some v := by
  simp [loadSharedField,binding,live,shared,readable,cell,tyEq,tyEq ▸ fits,guard]
  rfl
let captured : ScalarDefinition := ⟨v,.field {slot} ⟨alloc.identity,h.contentEpoch,spec.field⟩,{key},{visit},{pc},invocation⟩
let f : BlockValues := ⟨s,h,[({key},captured)],{key+1},{visit},{pc},invocation⟩
have observed : apply pg s (.readField {slot} spec.field) = some s := readable
have step : executeInstruction pg ⟨s,h,[],{key},{visit},{pc},invocation⟩ (.readField {slot} spec.field) = some f := by
  simp [executeInstruction,scalarResult,resourceTransition,copyTransition,applyWithHistory,readStampedField,
        binding,ha,load,observed,AllocationHistory.afterEffect,guard,captured,f]
have eval : evaluateEffects pg ⟨{pc},{visit},s,h,[],invocation⟩ [.readField {slot} spec.field] = some f := by
  simpa [evaluateEffects,Program.resizesChild,pg,List.foldlM] using step
let expr := CInt.Expr.input ty {key}
let out : ReturnEvidence := ⟨expr,[.instruction captured],v⟩
apply CheckedPath.done (frame := f) (result := out)
· exact ⟨_,rfl,rfl⟩
· simp [evaluateReturnAt,pg,evaluateEffects,Program.resizesChild,List.foldlM] at eval ⊢
  rw [eval]
  simp [expr,out,CInt.eval,returnEnvironment,executedOperand,f,captured,tyEq,tyEq ▸ fits,CInt.Expr.inputs,guard,List.lookup]
  simp [show (ty == ty) = true by rfl,tyEq,guard]
· exact ⟨rfl,rfl,captured,alloc,rfl,ha,rfl,rfl,rfl⟩
· simp [allNextPoints,pg,evaluateEffects,Program.resizesChild,List.foldlM] at eval ⊢
  rw [eval]
  simp [successors]""".splitlines())
        source += "".join(pad + line + "\n" for line in lines)
    return source + """
def functionWitness : GraphProof (fun p => SatisfiesSharedReturn p spec) := ⟨pg,certificate⟩
"""


def check_module(formal):
    # This module belongs to the checker. Bind the required theorem to the
    # audited declaration independently of the producer's graph literal.
    data = [formal[k] for k in ("source", "ordinal", "width_bits", "offset_bits", "on_null")]
    need(all(type(v) is int for v in data), "non-integer declaration operand")
    param, member, width, offset, fallback = data
    signed, rank = provider_type(formal)
    return f"""import Candidate
open CRust.ResourceCFG
private def required : SharedFormal := ⟨{param},0,⟨0,{member},⟨{signed},{width},{rank}⟩⟩,{offset},({fallback})⟩
private def checked : GraphProof (fun p => SatisfiesSharedReturn p required) := functionWitness
#print axioms checked
#eval show IO Unit from do
  let wire ← IO.FS.readFile "program.ir"
  IO.println (if checked.matches wire then "accepted" else "graph mismatch")
"""


def check_candidate(lean, folder, env, source, formal):
    import subprocess
    # Only callers inside CRust provide fixed-template modules. This API is
    # never exposed as an evaluator of external Lean programs.
    (folder / "Candidate.lean").write_text(source)
    proposal = subprocess.run([lean, "-DwarningAsError=true", "-o", "Candidate.olean", "Candidate.lean"],
                              cwd=folder, env=env, text=True, capture_output=True, timeout=60)
    if proposal.returncode or proposal.stdout or proposal.stderr:
        return False, (proposal.stdout + proposal.stderr)[:500]
    (folder / "Check.lean").write_text(check_module(formal))
    replay = subprocess.run([lean, "-DwarningAsError=true", "Check.lean"], cwd=folder, env=env,
                            text=True, capture_output=True, timeout=60)
    lines = replay.stdout.splitlines()
    if replay.returncode or len(lines) != 2 or lines[-1] != "accepted":
        return False, (replay.stdout + replay.stderr)[:500]
    report = lines[0].partition("depends on axioms: ")[2]
    allowed = {"propext", "Classical.choice", "Quot.sound"}
    clean = (lines[0].endswith("does not depend on any axioms") or
             (report.startswith("[") and report.endswith("]") and
              set(report[1:-1].split(", ")) <= allowed))
    return clean, lines[0]
