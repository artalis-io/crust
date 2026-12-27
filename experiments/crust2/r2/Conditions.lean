import Values
namespace Crust2.Link
open CRust.ResourceCFG
set_option maxRecDepth 8192

-- Instantiations for an occurrence in a particular visit. A host cannot
-- supply its own truth values. Valuation and reachability belong to R3.
structure Visit where
  pre : World
  post : World
  p : Program
  amount : Nat
  serial : Nat
  descriptor : Nat
  view : View
  allocation : Region
  frameSlots : List Nat
  left : CInt.Val
  right : CInt.Val
  result : CInt.Val
  dest : Int
  access : Access
  parent : Place
  fieldOffset : Nat
  fieldWidth : Nat
  evaluation : Evaluation

inductive Rule
  | reference | bind | literal | staticSize | sequence | truth | lazy | exit | deref
  | read | write | project | pointer | acquire | release | compare | branch | conversion | expression | blocked | pending
  deriving DecidableEq, Repr

def select (x : Site) : Rule :=
  if (generate x).contains "unresolved-effect" then .blocked
  else if x.kind == "CallExpr" then
    if x.effect == "acquire" then .acquire else if x.effect == "release" then .release else .blocked
  else if x.kind == "DeclRefExpr" then .reference
  else if ["VarDecl","ParmVarDecl"].contains x.kind then .bind
  else if x.kind == "IntegerLiteral" then .literal
  else if x.effect == "sizeof" then .staticSize
  else if ["ParenExpr","CompoundStmt","DeclStmt"].contains x.kind then .sequence
  else if x.kind == "UnaryOperator" && x.op == "!" then .truth
  else if x.kind == "UnaryOperator" && x.op == "*" then .deref
  else if x.effect == "lazy" then .lazy
  else if x.kind == "ReturnStmt" then .exit
  else if x.effect == "read" then .read
  else if x.effect == "write" then .write
  else if x.effect == "project" then .project
  else if ["ImplicitCastExpr","CStyleCastExpr"].contains x.kind && x.domain == "other" then .pointer
  else if x.kind == "IfStmt" then .branch
  else if x.kind == "BinaryOperator" && x.domain == "i32" && ["<",">"].contains x.op then .compare
  else if x.kind == "BinaryOperator" && x.domain != "other" && ["+","-","*"].contains x.op then .expression
  else if ["ImplicitCastExpr","CStyleCastExpr"].contains x.kind && x.domain != "other" && x.effect != "read" then .conversion
  else .pending

def math (op : String) : Option CInt.Op :=
  match op with
  | "+" => some .add
  | "-" => some .sub
  | "*" => some .mul
  | _ => none

-- Only a necessary local conjunct of the whole VC. In particular a successful
-- integer conversion is not a proof of provenance or a pointer conversion.
def localCondition (x : Site) (v : Visit) : Prop :=
  match select x with
  | .acquire => forkVC x v.amount v.serial ∧ v.pre.history.next = v.serial ∧
      v.pre.history.Valid ∧ designated v.p v.pre.store v.descriptor = some v.allocation.allocator ∧
      v.amount = v.allocation.extent ∧ v.allocation.generation = .created v.serial
  | .release => releaseVC x v.p v.pre v.post v.view v.allocation v.descriptor v.amount v.frameSlots
  | .compare => compareVC x v.left v.right v.result
  | .branch => CInt.fits v.left.ty v.left.z = true ∧ branchVC x v.left.z v.dest
  | .conversion => CInt.fits v.left.ty v.left.z = true ∧
      CInt.convert v.result.ty v.left.z = some v.result.z
  | .expression => ∃ op, math x.op = some op ∧
      CInt.fits v.left.ty v.left.z = true ∧ CInt.fits v.right.ty v.right.z = true ∧
      CInt.binary op v.result.ty v.left v.right = some v.result.z
  | .reference => reference x v.evaluation
  | .bind => Crust2.Link.localBinding x v.evaluation
  | .literal => literal x v.evaluation
  | .staticSize => staticSize x v.evaluation
  | .sequence => sequence x v.evaluation
  | .truth => unaryTruth x v.evaluation
  | .lazy => shortCircuit x v.evaluation
  | .exit => normalExit x v.evaluation
  | .deref => dereference x v.evaluation v.pre v.view v.allocation
  | .read => accessVC v.pre v.view v.allocation v.access false
  | .write => accessVC v.pre v.view v.allocation v.access true
  | .project => projectVC v.parent v.access v.fieldOffset v.fieldWidth
  | .pointer => pointerVC v.pre v.access v.allocation
  | .blocked | .pending => False

-- No assumption that later concrete visits have already been enumerated.
def obligation (x : Site) (reaches : Visit → Prop) : Prop :=
  ∀ v, reaches v → localCondition x v

theorem blockedCannotPass {x : Site} (blocked : select x = .blocked)
    {reaches : Visit → Prop} (possible : ∃ v, reaches v) : ¬ obligation x reaches := by
  obtain ⟨v,h⟩ := possible
  intro ok
  have bad := ok v h
  simp [localCondition,blocked] at bad

theorem acquisitionDistinct {x : Site} {v : Visit} {slot a}
    (which : select x = .acquire) (ok : localCondition x v)
    (old : v.pre.history.live slot = some a) : a.identity ≠ v.allocation.generation := by
  simp only [localCondition,which] at ok
  rw [ok.2.2.2.2.2,← ok.2.1]
  exact AllocationHistory.fresh_distinct ok.2.2.1.1 old

theorem allocationPreservesUniqueness (h : AllocationHistory) (slot : Nat) (ev : AllocationEvidence)
    (ok : h.Valid) : (h.fresh slot (some ev)).Valid :=
  ⟨AllocationHistory.fresh_bounded ok.1,AllocationHistory.unique_fresh ok.2 ok.1⟩

theorem movedPreservesUniqueness (h : AllocationHistory) (src dst : Nat)
    (ok : h.Valid) : (h.move src dst).Valid :=
  ⟨AllocationHistory.move_bounded ok.1,AllocationHistory.unique_move ok.2⟩

theorem releaseMustRetire {x : Site} {v : Visit} (which : select x = .release)
    (ok : localCondition x v) : v.post.history.live v.view.slot = none := by
  simp only [localCondition,which] at ok
  exact ok.2.2.1
end Crust2.Link
