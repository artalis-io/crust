import Flow
namespace Crust2.Flow
open Lean Crust2.Link
set_option maxRecDepth 8192

-- Independent lowering directly from the checked tree. No Python instructions
-- or serialized discharge decisions are used to choose the rules.
def number (v : Json) (key : String) := (get v key).getNat?
def indexOfDecl (d : String) : J Nat := do
  let some i := (d.splitOn ":").getLast?.bind String.toNat? | throw "unbound declaration"
  pure i

structure Input where
  graph : Json
  effects : Array Json
  nodes : List Json
  layouts : Json

def projection (a : Input) (n : Json) : J Op := do
  let x ← project a.graph n a.effects
  let t := get n "type"
  let arg := (arr n "children")[0]?.getD Json.null
  match x.kind with
  | "FunctionDecl" | "CompoundStmt" | "ParmVarDecl" | "DeclStmt" | "ParenExpr" => return .nop
  | "VarDecl" => return .bind x.node
  | "DeclRefExpr" =>
    let ds := a.nodes.filter fun r => ["VarDecl","ParmVarDecl"].contains (str r "kind") && str r "decl" == x.decl
    if let [v] := ds then return .ref (← ordinal v)
    unless a.nodes.any (fun r => str r "target" == x.decl && x.decl != "") do throw "unresolved decl"
    return .val (.provider (← indexOfDecl x.decl))
  | "IntegerLiteral" =>
    let some v := x.literal.toInt? | throw "integer"
    unless x.domain == "i32" && CRust.ResourceCFG.CInt.fits i32 v do throw "conversion"
    return .val (.num v)
  | "UnaryOperator" =>
    unless x.op == "!" do throw "unary"
    return .invert
  | "BinaryOperator" =>
    if x.op == "=" && str (get arg "type") "canonical" == str t "canonical" then return .put
    unless x.domain == "i32" && ["<",">"].contains x.op do throw "binary"
    return .cmp (x.op == "<")
  | "CStyleCastExpr" | "ImplicitCastExpr" =>
    match str n "cast" with
    | "LValueToRValue" =>
      unless str (get arg "type") "canonical" == str t "canonical" do throw "load type"
      return .read
    | "NullToPointer" => return .nullCast
    | "BitCast" | "FunctionToPointerDecay" =>
      unless get t "bits" == toJson 64 && !(get t "pointee").isNull do throw "pointer"
      return .nop
    | _ => throw "cast"
  | "MemberExpr" =>
    let base := get (get arg "type") "pointee"
    let record := get a.layouts (str base "record")
    let [field] := (arr record "fields").toList.filter (fun f => str f "decl" == x.decl)
      | throw "field identity"
    let offset ← number field "offsetBits"
    let width ← number t "bits"
    unless get n "arrow" == toJson true && get field "type" == t && offset % 8 == 0 &&
      width % 8 == 0 && get field "bitfield" == toJson false do throw "layout"
    return .project (offset/8) (width/8)
  | "UnaryExprOrTypeTraitExpr" =>
    let ty := get arg "type"
    let layout := get a.layouts (str ty "record")
    let bits ← number layout "bits"
    unless str n "trait" == "sizeof" && get ty "bits" == toJson bits &&
      bits % 8 == 0 && get layout "alignBits" == toJson 64 do throw "extent"
    return .val (.bytes (bits/8))
  | "CallExpr" =>
    let d ← indexOfDecl (str n "target")
    match select x with
    | .acquire => return .obtainBytes d
    | .release => return .dropBytes d
    | _ => throw "no provider"
  | "ReturnStmt" => return .exit (!x.inputs.isEmpty)
  | _ => throw "unsupported form"

partial def compileTree (a : Input) (n : Json) : J (List Inst) := do
  let x ← project a.graph n a.effects
  let kids := (arr n "children").toList
  if x.kind == "IfStmt" then
    let [guardNode,yes] := kids | throw "branches"
    unless x.edges.length == 2 && x.edges.head? == some (Int.ofNat (← ordinal yes)) do throw "edge"
    let body ← compileTree a yes
    return (← compileTree a guardNode) ++ [⟨x.node,.test body.length⟩] ++ body
  let inst : Inst := ⟨x.node,← projection a n⟩
  if x.effect == "sizeof" then return [inst]
  let sub := (← kids.mapM (compileTree a)).flatten
  if x.kind == "FunctionDecl" || x.kind == "CompoundStmt" then return inst :: sub
  return sub ++ [inst]

def compileProgram (doc layouts : Json) : J (List Inst) := do
  let g := get doc "graph"
  let tree := get g "tree"
  let code ← compileTree ⟨g,arr doc "effects",flatten tree,layouts⟩ tree
  return if str (get tree "result") "canonical" == "void" then code ++ [⟨0,.exit false⟩] else code

def paths : List Inst → State → Option (List State)
  | [], s => some [s]
  | i::p, s => do
    let next ← step i s
    return (← next.mapM (paths p)).flatten

def report (p : List Inst) (rows : List (State × List Outcome)) : J Json := do
  let mut result := #[]
  for ((s,outs),k) in rows.zipIdx do
    unless accepts p s outs do throw "incomplete discharge"
    let some ends := paths p s | throw "invalid visit"
    for t in ends do
      result := result.push (.arr #[toJson k,toJson t.trace,toJson t.events])
  return .arr result

def runOne (input : Json) (code : List Inst) (rows : List (State × List Outcome)) : J Json := do
  let doc := get input "source"
  let packet ← generatePacket doc
  unless packet == get input "vc" do throw "packet drift"
  let blocked := (arr packet "conditions").filter fun r => str r "status" == "blocked"
  if !blocked.isEmpty then
    return Json.mkObj [("blocked",.arr (blocked.map (get · "id")))]
  let projected ← compileProgram doc (get input "layouts")
  unless projected == code && !rows.isEmpty do throw "reification mismatch"
  return Json.mkObj [("paths",← report projected rows)]

def replay (file : String) (code : List Inst) (rows : List (State × List Outcome)) : IO Unit := do
  let data ← IO.ofExcept (Json.parse (← IO.FS.readFile file))
  let t ← IO.monoNanosNow
  let result ← IO.ofExcept (runOne data code rows)
  let elapsed := (← IO.monoNanosNow) - t
  let accepted := (arr data "variants").map fun v =>
    get v "source" == get data "source" && get v "vc" == get data "vc" &&
    get v "layouts" == get data "layouts" && get v "receipt" == result
  IO.println (Json.mkObj [("result",result),("ns",toJson elapsed),("accepted",toJson accepted)]).compress
end Crust2.Flow
