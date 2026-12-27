import Conditions
import Lean.Data.Json
namespace Crust2.Link
open Lean CRust.ResourceCFG
abbrev J := Except String
def get (x : Json) (k : String) := x.getObjValD k
def str (x : Json) (k : String) := ((get x k).getStr?).toOption.getD ""
def arr (x : Json) (k : String) := ((get x k).getArr?).toOption.getD #[]

partial def flatten (n : Json) : List Json :=
  if n.isNull then [] else n :: (arr n "children").toList.flatMap flatten

def ordinal (n : Json) := (get n "id").getNat?
def domain (n : Json) : String :=
  let ts := (n :: (arr n "children").toList).map (fun v => get v "type")
  if ts.all (fun t => str t "canonical" == "int" && get t "bits" == toJson 32 &&
      get t "signed" == toJson true) then "i32"
  else if ts.all (fun t => !(get t "signed").isNull) then "integer" else "other"

def project (g n : Json) (es : Array Json) : J Site := do
  let i ← ordinal n
  let inputs ← ((arr n "children").toList.filter (!·.isNull)).mapM ordinal
  let edge := get (get g "edges") (toString i)
  let edges ← if edge.isNull then pure [] else (← edge.getArr?).toList.mapM Json.getInt?
  let effects := es.filter (fun e => get e "node" == toJson i)
  if effects.size > 1 then throw "duplicate effect"
  let effect := (effects[0]?.map (str · "operation")).getD ""
  return ⟨i,← (get n "kind").getStr?,str n "op",effect,inputs,edges,domain n,str n "decl",str n "literal"⟩

-- A relational predicate and its typed operand references. All predicates are
-- guarded by execution of this occurrence under the enclosing C context.
def rule (x : Site) (n : Json) : String :=
  if (generate x).contains "unresolved-effect" then "blocked"
  else if x.effect == "acquire" then "forkVC"
  else if x.effect == "release" then "releaseVC"
  else if x.kind == "IfStmt" then "branchVC"
  else if x.kind == "ReturnStmt" then "exit"
  else if x.effect == "read" then "read"
  else if x.effect == "write" then "assign"
  else if x.effect == "project" then "project"
  else if x.effect == "sizeof" then "sizeof"
  else if !((str n "cast").isEmpty) then "conversion"
  else if x.kind == "BinaryOperator" && ["<",">"].contains x.op then "compare"
  else if x.kind == "BinaryOperator" || x.kind == "UnaryOperator" then "expression"
  else "structural"

def predicate (x : Site) : String :=
  match select x with
  | .reference => "reference"
  | .bind => "binding"
  | .literal => "literal"
  | .staticSize => "static-size"
  | .sequence => "sequence"
  | .truth => "logical-not"
  | .lazy => "short-circuit"
  | .exit => "return-value"
  | .deref => "dereference"
  | .read => "read-cell"
  | .write => "write-cell"
  | .project => "project-member"
  | .pointer => "pointer-conversion"
  | .acquire => "acquire"
  | .release => "release"
  | .compare => "compare-i32"
  | .branch => "scalar-branch"
  | .conversion => "integer-conversion"
  | .expression => "integer-binary"
  | .blocked => "blocked"
  | .pending => "pending"

def row (x : Site) (n : Json) (block : Nat) (parent : Int) (effect : Json) : Json :=
  Json.mkObj [("domain",toJson x.domain),("predicate",toJson (predicate x)),("id",toJson x.node),("kind",toJson x.kind),("op",toJson x.op),
    ("effect",effect),("inputs",toJson x.inputs),("edges",toJson x.edges),
    ("when",toJson [Int.ofNat block,parent]),("rule",toJson (rule x n)),
    ("facts",Json.mkObj ((["type","cast","literal","decl","target","result","trait","begin","end",
       "category","arrow","computeLeft","computeResult","name","postfix","argumentType"] : List String).map
       (fun k => (k,get n k)))),
    ("goals",toJson (generate x)),("status",toJson (if rule x n == "blocked" then "blocked" else "open"))]

partial def emit (g : Json) (es : Array Json) (n : Json) (b : Nat) (parent : Int) : J (List Json) := do
  if n.isNull then return []
  let x ← project g n es
  let block := if x.edges.isEmpty then b else x.node
  let e := (es.find? (fun v => get v "node" == toJson x.node)).getD Json.null
  let rest ← (arr n "children").toList.mapM fun c => emit g es c block x.node
  return row x n block parent e :: rest.flatten

def generatePacket (packet : Json) : J Json := do
  let g ← packet.getObjVal? "graph"
  let es ← (← packet.getObjVal? "effects").getArr?
  let start ← (← g.getObjVal? "entry").getNat?
  let rows ← emit g es (get g "tree") start (-1)
  if rows.isEmpty || (rows.filter (fun r => !(get r "effect").isNull)).length != es.size then
    throw "empty or unbound inventory"
  return Json.mkObj [("schema",toJson "crust2.vc.1"),("entry",toJson start),
    ("registered",get packet "registered"),("unitDigest",get packet "unitDigest"),
    ("conditions",toJson rows),("discharged",toJson ([] : List Nat))]

-- Only local operation applications on supplied values. No return property.
def probe (x : Site) (n : Nat) : Bool :=
  if x.effect == "acquire" then
    match fork x n 0 0, fork x n 0 1 with
    | some (yes,h), some (no,miss) =>
      yes.store == owned && no.store == failed && h.next == 1 && miss.next == 0 &&
      (h.live 0).any (fun a => a.identity == .created 0 &&
        decide (a.evidence = some ⟨2,n,some 8⟩)) && (miss.live 0).isNone
    | _,_ => false
  else if x.effect == "release" then
    let h := allocated n 0
    let view : View := ⟨0,.created 0,4096,0⟩
    let run := fun amount => release x (pool n) owned h view 2 amount
    (run n).any (fun (s,h') => s == empty && (h'.live 0).isNone) && (run (n+1)).isNone
  else false

def examples (packet : Json) : J (List Json) := do
  let g := get packet "graph"
  let ns := flatten (get g "tree")
  let es := arr packet "effects"
  let mut result := []
  for n in ns do
    let x ← project g n es
    if ["acquire","release"].contains x.effect then
      let some operand := x.inputs.getLast? | throw "no amount"
      let some value := ns[operand]? | throw "bad reference"
      if str value "trait" == "sizeof" then
        let some data := (arr value "children")[0]? | throw "expected expression"
        let bits ← (get (get data "type") "bits").getNat?
        if bits == 0 || bits % 8 != 0 then throw "incomplete size"
        let size := bits/8
        result := result ++ [toJson [x.node,size,if probe x size then 1 else 0]]
  return result

end Crust2.Link

open Lean Crust2.Link
def Crust2.Link.process (args : List String) : IO Unit := do
  for path in args do
    let raw ← IO.FS.readFile path
    let input ← IO.ofExcept (Json.parse raw)
    let packet := get input "packet"
    let output ← IO.ofExcept (generatePacket packet)
    let tests ← IO.ofExcept (examples packet)
    let accepted := (arr input "candidates").map fun candidate => candidate == output
    IO.println (Json.mkObj [("output",output),("agreement",toJson accepted),("probes",toJson tests)]).compress
