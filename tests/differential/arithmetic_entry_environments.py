"""Exercise the actual production graphs at concrete, separately specified entry values.

The test declarations import the compiled ResourceCFG and bind its private graph
parser, path explorer and initial constraints by their exact private names, so
the test uses them without exposing a fixture API from the independent checker.
"""
import argparse
import os
from pathlib import Path
import subprocess
import tempfile

ROOT = Path(__file__).resolve().parents[2]
import sys
sys.path.insert(0, str(Path(__file__).resolve().parents[2] / "src/contracts"))
from lean_model import model_directory  # noqa: E402
IMPORT = r"""import Lean
import ResourceCFG

/- The private declaration `id` of the imported checker module, by its exact
private name. Fails when the checker has no such private declaration. -/
open Lean Elab Term in
elab "checker_private% " id:ident : term => do
  let name := Name.mkNum `_private.ResourceCFG 0 ++ id.getId
  unless (← getEnv).contains name do
    throwError "no private checker declaration {id.getId}"
  mkConstWithLevelParams name
"""

CHECK = r"""
namespace CRust.ResourceCFG.GraphArithmetic

private abbrev parse := checker_private% CRust.ResourceCFG.GraphArithmetic.parse
private abbrev initialConstraints := checker_private% CRust.ResourceCFG.GraphArithmetic.initialConstraints
private abbrev Pending := checker_private% CRust.ResourceCFG.GraphArithmetic.Pending
private abbrev entryFrame := checker_private% CRust.ResourceCFG.GraphArithmetic.entryFrame
private abbrev step := checker_private% CRust.ResourceCFG.GraphArithmetic.step
private abbrev expr := checker_private% CRust.ResourceCFG.GraphArithmetic.expr
-- Field notation on the checker's private Graph and Node structures is refused
-- across modules, so their three projections are bound like the definitions above.
private abbrev terms := checker_private% CRust.ResourceCFG.GraphArithmetic.Graph.terms
private abbrev atoms := checker_private% CRust.ResourceCFG.GraphArithmetic.Graph.atoms
private abbrev op := checker_private% CRust.ResourceCFG.GraphArithmetic.Node.op

private def probe (p : Program) (params fields : Int) :
    Option (List (Nat × Int)) := do
  let g ← parse p
  let env := fun (i : Nat) =>
    if op ((terms g)[(atoms g)[i]!]!) == "param" then params else fields
  let holds := fun (cs : Context) => cs.all (fun r => decide (value r env ≤ 0))
  let entry := initialConstraints g
  guard (holds entry)
  let mut pending : List Pending := [(0,entry,[],entryFrame p)]
  let mut observed : List (Nat × Int) := []
  for _ in [:8192] do
    let x :: xs := pending | return observed.reverse
    let (pc,ctx,_,_) := x
    let request := (p.scalarCreations.lookup pc).map Prod.fst <|> p.scalarRequests.lookup pc
    if let some term := request then
      let bytes := value (← expr g ctx term) env
      if !observed.contains (pc,bytes) then observed := (pc,bytes)::observed
    let successors ← step p g x
    pending := successors.filter (fun y => holds y.2.1) ++ xs
  none

-- Exercise concrete transitions separately. Only the entry filter is shared
-- with the symbolic probe; no generated successors or affine rows are used.
private def concreteRequests (p : Program) (params fields : Int) :
    Option (List (Nat × Int)) := do
  let g ← parse p
  let env := fun (i : Nat) =>
    if op ((terms g)[(atoms g)[i]!]!) == "param" then params else fields
  guard ((initialConstraints g).all fun r => decide (value r env ≤ 0))
  let mut pending := [machineEntry p]
  let mut observed : List (Nat × Int) := []
  let mut packages := 0
  let mut failures := 0
  for _ in [:8192] do
    let state :: rest := pending | do
      if p.intent == .construct then
        guard ((packages,failures) == (if params < 0 then (0,1) else (1,2)))
      return observed.reverse
    let pc := state.1
    let request := (p.scalarCreations.lookup pc).map Prod.fst <|> p.scalarRequests.lookup pc
    if let some term := request then
      let bytes ← machineValue g env term
      if !observed.contains (pc,bytes) then observed := (pc,bytes)::observed
    let (post,children) ← machineStep p g env state
    if p.intent == .construct then
      let block ← p.blocks[pc]?
      let c ← post
      match block.term with
      | .ret (.package _) =>
        -- Independent fixture expectation for array_list_new2: parent bytes,
        -- pointer-vector byte count, stored capacity and initialized length.
        guard (c.sizes.lookup 1 == some 32 && c.sizes.lookup 2 == some (8*params) &&
               c.fields.lookup 2 == some params && c.fields.lookup 1 == some 0)
        packages := packages + 1
      | .ret .null =>
        guard (c.sizes.isEmpty && c.store.all vacant)
        failures := failures + 1
      | _ => pure ()
    pending := children ++ rest
  none

private def checkInputs (role : String) (rows : List (Int × Int × Option (List (Nat × Int)))) : IO Unit := do
  let source ← IO.FS.readFile (role ++ ".ir")
  let some p := parseProgram source | throw (IO.userError ("unparsed graph: " ++ role))
  -- The wire parser normally constructs the projected edge list from the
  -- mask. Reject a manually supplied Program whose resource graph lost it.
  let some (pc,_) := p.scalarBranches.head? | throw (IO.userError "missing production branch")
  let some b := p.blocks[pc]? | throw (IO.userError "unbound production branch")
  let .edges retained := b.term | throw (IO.userError "missing resource edge list")
  let some wrong := (List.range p.blocks.length).find? (!retained.contains ·)
    | throw (IO.userError "missing independent destination")
  let mismatch := {p with blocks := p.blocks.set pc {b with term := .edges [wrong]}}
  unless (verify mismatch).isNone do throw (IO.userError "accepted mismatched scalar/resource edges")
  for (param,field,expected) in rows do
    let concrete := concreteRequests p param field
    unless concrete == expected do
      throw (IO.userError s!"{role} {param} {field} expected {repr expected}, concrete {repr concrete}")
    let actual := probe p param field
    unless actual == expected do
      throw (IO.userError s!"{role} {param} {field} expected {repr expected}, observed {repr actual}")

#eval do
  -- The inputs use the order (scalar parameter, entry capacity). These are
  -- single scalar witnesses for nonvacuity, not an enumeration of C programs.
  checkInputs "construct" [
    (-1,0,some []), (0,0,some [(4,32),(13,0)]),
    (7,0,some [(4,32),(13,56)]), (2147483647,0,some [(4,32),(13,17179869176)]),
    (2147483648,0,none), (-2147483649,0,none)]
  checkInputs "mutate" [
    (9,2,some [(26,72)]), (3,2,some [(31,32)]),
    (0,2,some [(44,8)]), (1,2,some [(49,8)]), (2,2,some []),
    (18446744073709551615,2,some []), (-1,2,none), (0,2305843009213693952,none)]
  checkInputs "consume" [(0,0,some []),(0,2,some []),(0,-1,none)]
  let make ← IO.FS.readFile "construct.ir"
  let drop ← IO.FS.readFile "consume.ir"
  let cases := [
    (make, "zero_allowed @50", "positive @50", true),
    (make, "zero_allowed @56", "positive @56", false),
    (make, "scalar_result 2 2 8", "scalar_result 2 2 7", false),
    (drop, "invariant 1 0", "invariant 1 1", false)]
  for (source,old,new,expected) in cases do
    let changed := source.replace old new
    unless changed != source && (parseProgram changed).isSome == expected do
      throw (IO.userError ("wrong result for changed supplied obligation " ++ old))
  let cycle := make.replace "scalar_branch lt 0 1 1 2 both" "scalar_branch lt 0 1 0 2 both"
  unless cycle != make && (parseProgram cycle).isNone do
    throw (IO.userError "admitted a reachable back edge without an induction invariant")
  -- The outer cast into size_t cannot repair the signed int overflow at INT_MAX.
  let extra := "scalar_term 14 s32r3 lit 1\nscalar_term 15 s32r3 add 0 14\nscalar_term 16 u64r4 cast 15\n"
  let intermediate := ((make.replace "slot 0 allocator" (extra ++ "slot 0 allocator")).replace
    "block 0\n" "block 0\nscalar_eval 16 @1\n")
  unless intermediate != make && (parseProgram intermediate).isNone do
    throw (IO.userError "a final conversion concealed an undefined intermediate")
  IO.println "17 symbolic/concrete entries and six changed graph obligations matched; three mismatched scalar/resource projections rejected"
end CRust.ResourceCFG.GraphArithmetic
"""


def main():
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("--lean", required=True, type=Path)
    args = parser.parse_args()
    formal = ROOT / "formal/lean"
    with tempfile.TemporaryDirectory() as work:
        folder = Path(work)
        for role in ("construct", "mutate", "consume"):
            (folder/f"{role}.ir").write_bytes((ROOT/f"tests/g2/cfg/{role}.ir").read_bytes())
        lean = args.lean.resolve()
        env = dict(os.environ, LEAN_PATH=str(model_directory(lean, scratch=folder, formal=formal)))
        source = folder/"Audit.lean"
        source.write_text(IMPORT+CHECK)
        subprocess.run([lean,source],cwd=folder,env=env,check=True)


if __name__ == "__main__":
    main()
