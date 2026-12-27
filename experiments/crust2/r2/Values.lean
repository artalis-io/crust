import Memory
namespace Crust2.Link
open CRust.ResourceCFG

-- Per-visit valuation. Identifiers are configured declaration identities, never
-- the human-readable function or variable name. Evaluation is path selective.
structure Evaluation where
  value : Nat → Option Datum
  referent : Nat → Option Place
  evaluated : Nat → Bool
  declaration : String → Option Place
  symbol : String → Option Datum
  argument : String → Option Datum
  byteSize : Nat → Option Nat
  resultType : CInt.Ty
  nextBlock : Int
  returned : Option Datum

def truth : Datum → Bool
  | .scalar z => z.z != 0
  | .null => false
  | .address _ | .function _ => true

def outBool (e : Evaluation) (x : Site) (b : Bool) : Prop :=
  e.value x.node = some (.scalar ⟨i32, if b then 1 else 0⟩)

def shortCircuit (x : Site) (e : Evaluation) : Prop :=
  ∃ lhs rhs a, x.inputs = [lhs,rhs] ∧ e.evaluated lhs = true ∧ e.value lhs = some a ∧
  if truth a = (x.op == "&&") then
    e.evaluated rhs = true ∧ ∃ b, e.value rhs = some b ∧ outBool e x (truth b)
  else e.evaluated rhs = false ∧ outBool e x (truth a)

def unaryTruth (x : Site) (e : Evaluation) : Prop :=
  ∃ arg a, x.inputs = [arg] ∧ e.evaluated arg = true ∧ e.value arg = some a ∧ outBool e x (!truth a)

def staticSize (x : Site) (e : Evaluation) : Prop :=
  ∃ arg size, x.inputs = [arg] ∧ e.evaluated arg = false ∧ e.byteSize arg = some size ∧
    0 < size ∧ CInt.fits u64 size = true ∧ e.value x.node = some (.scalar ⟨u64,size⟩)

def reference (x : Site) (e : Evaluation) : Prop :=
  x.decl ≠ "" ∧
  ((∃ p, e.declaration x.decl = some p ∧ e.referent x.node = some p) ∨
   (∃ d, e.symbol x.decl = some d ∧ e.value x.node = some d))

def localBinding (x : Site) (e : Evaluation) : Prop :=
  ∃ p, x.decl ≠ "" ∧ e.declaration x.decl = some p ∧ e.referent x.node = some p ∧
  (if x.kind = "ParmVarDecl" then ∃ d, e.argument x.decl = some d ∧ e.value x.node = some d
   else match x.inputs with
   | [] => e.value x.node = none
   | [init] => ∃ d, e.evaluated init = true ∧ e.value init = some d ∧ e.value x.node = some d
   | _ => False)

def literal (x : Site) (e : Evaluation) : Prop :=
  ∃ z, x.literal.toInt? = some z ∧ CInt.fits e.resultType z = true ∧
    e.value x.node = some (.scalar ⟨e.resultType,z⟩)

def sequence (x : Site) (e : Evaluation) : Prop :=
  if x.kind = "ParenExpr" then
    ∃ sub, x.inputs = [sub] ∧ e.evaluated sub = true ∧ e.value x.node = e.value sub ∧
      e.referent x.node = e.referent sub
  else x.edges = [e.nextBlock]

def normalExit (x : Site) (e : Evaluation) : Prop :=
  x.edges = [-1] ∧ (match x.inputs with
    | [] => e.returned = none
    | [arg] => ∃ d, e.evaluated arg = true ∧ e.value arg = some d ∧ e.returned = some d
    | _ => False)

-- A dereference designates a location. Reads and writes require additional checks.
def dereference (x : Site) (e : Evaluation) (w : World) (v : View) (r : Region) : Prop :=
  ∃ arg p, x.inputs = [arg] ∧ e.value arg = some (.address v) ∧
    e.referent x.node = some p ∧ p.base = .heap v.lifetime ∧ p.offset = v.offset ∧
    designates w v r p.bytes

theorem sizeSkipsOperand {x e} (ok : staticSize x e) :
    ∃ arg, x.inputs = [arg] ∧ e.evaluated arg = false := by
  obtain ⟨arg,_,one,no,_⟩ := ok
  exact ⟨arg,one,no⟩
theorem literalFits {x e} (ok : literal x e) :
    ∃ z, CInt.lower e.resultType ≤ z ∧ z ≤ CInt.upper e.resultType ∧
      e.value x.node = some (.scalar ⟨e.resultType,z⟩) := by
  obtain ⟨z,_,fits,val⟩ := ok
  have limits := of_decide_eq_true fits
  exact ⟨z,limits.1,limits.2,val⟩
end Crust2.Link
