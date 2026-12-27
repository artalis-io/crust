import Link
namespace Crust2.Link
open CRust.ResourceCFG
set_option maxRecDepth 8192

-- Logical object names include non-heap objects. Allocation names are engine
-- lifetimes. Neither a view's address nor an owner slot is an allocation name.
structure Region where
  objectId : Nat
  allocationId : Nat
  generation : AllocationName
  base : Nat
  extent : Nat
  allocator : CRust.Slot
  alignBytes : Nat
  deriving DecidableEq, Repr

structure World where
  store : Store
  history : AllocationHistory
  region : AllocationName → Option Region

def designates (w : World) (v : View) (r : Region) (bytes : Nat) : Prop :=
  w.region v.lifetime = some r ∧ r.generation = v.lifetime ∧
  v.address = r.base + v.offset ∧ v.offset + bytes ≤ r.extent ∧
  ∃ live, w.history.live v.slot = some live ∧ live.identity = v.lifetime ∧
    live.evidence = some ⟨r.allocator,r.extent,some r.alignBytes⟩

def owns (w : World) (v : View) (r : Region) : Prop :=
  designates w v r r.extent ∧ current w.store w.history v = true ∧
  (∀ i a, w.history.live i = some a → a.identity = v.lifetime → i = v.slot)

theorem ownerBase {w v r} (h : owns w v r) :
    v.offset = 0 ∧ v.address = r.base ∧ (w.store[v.slot]?).any owner = true := by
  obtain ⟨⟨_,_,addr,bound,_⟩,ok,_⟩ := h
  exact ⟨by omega,by omega,needsOwner ok⟩

def isolated (w w' : World) (i : CRust.Slot) : Prop :=
  w.store[i]? = w'.store[i]? ∧ w.history.live i = w'.history.live i ∧
  w.history.installed i = w'.history.installed i ∧ w.history.related i = w'.history.related i ∧
  ∀ a, w.history.live i = some a → w.region a.identity = w'.region a.identity ∧
    w.history.prefixBounds a.identity = w'.history.prefixBounds a.identity

-- Conditions are demands on evidence. No implicit discharge. Source
-- argument values, evaluation contexts and pointwise invariants must still be bound.
def releaseVC (x : Site) (p : Program) (w w' : World) (v : View) (r : Region)
    (descriptor amount : Nat) (framed : List CRust.Slot) : Prop :=
  owns w v r ∧
  release x p w.store w.history v descriptor amount = some (w'.store,w'.history) ∧
  w'.history.live v.slot = none ∧ (∀ i ∈ framed, isolated w w' i)

theorem releaseVC_exact {x p w w' v r d n frameSlots}
    (ok : releaseVC x p w w' v r d n frameSlots) :
    designated p w.store d = some r.allocator ∧ n = r.extent ∧
    v.address = r.base ∧ w'.history.live v.slot = none := by
  obtain ⟨own,run,gone,_⟩ := ok
  obtain ⟨i,a,e,di,atSlot,ev,inst,size,_⟩ := releaseExact run
  obtain ⟨b,hb,_,he⟩ := own.1.2.2.2.2
  rw [atSlot] at hb
  cases hb
  rw [ev] at he
  cases he
  exact ⟨di.trans (congrArg some inst.symm),size.symm,(ownerBase own).2.1,gone⟩

-- Outcome index 0 is success, 1 is null. The extent is a concrete,
-- evaluated operand, never inferred from pointer truth.
def forkVC (x : Site) (n serial : Nat) : Prop :=
  fork x n serial 0 = some (⟨1,owned⟩, allocated n serial) ∧
  fork x n serial 1 = some (⟨2,failed⟩,vacantHistory serial)

theorem bothOutcomes (x : Site) (n j : Nat) (k : x.kind = "CallExpr")
    (a : x.effect = "acquire") (pos : 0 < n) (bounded : n < 2^64) :
    forkVC x n j := by
  have ok : ("success-fresh" ∈ generate x && "failure-frame" ∈ generate x) = true := by
    simp [generate,localGoals,k,a]
  have des : designated (pool n) empty 2 = some 2 := rfl
  unfold forkVC fork
  simp only [ok,pos,bounded,des,beq_self_eq_true,decide_true,Bool.and_self,
    successorWithHistory,choices n pos]
  exact ⟨rfl,rfl⟩

-- Actual signed typed operands, already promoted. No unsigned reinterpretation.
def compareVC (x : Site) (a b result : CInt.Val) : Prop :=
  x.kind = "BinaryOperator" ∧ a.ty = i32 ∧ b.ty = i32 ∧ result.ty = i32 ∧
  ((x.op = "<" ∧ signed .lt a.z b.z = some result.z) ∨
   (x.op = ">" ∧ signed .gt a.z b.z = some result.z))

def branchVC (x : Site) (z : Int) (dest : Int) : Prop :=
  x.kind = "IfStmt" ∧ x.edges.length = 2 ∧
  x.edges[if z = 0 then 1 else 0]? = some dest

def sourceStep (xs : List Site) (fromId : Nat) (toId : Int) : Prop :=
  ∃ x ∈ xs, x.node = fromId ∧ toId ∈ x.edges

theorem branchCovered {xs : List Site} {x : Site} {z dest} (mem : x ∈ xs)
    (ok : branchVC x z dest) : sourceStep xs x.node dest :=
  ⟨x,mem,rfl,List.mem_of_getElem? ok.2.2⟩

-- A frame guarantee cannot be obtained from a call with unconstrained outcomes.
def allPreserve (pre : World) (affected : CRust.Slot) (steps : World → Prop) : Prop :=
  ∀ post, steps post → isolated pre post affected

theorem unknownInvalidates {w : World} {i} (live : w.history.live i ≠ none) :
    ¬ allPreserve w i (fun _ => True) := by
  intro h
  have same := (h {w with history := w.history.retire i} trivial).2.1
  apply live
  rw [same]
  change (if i = i then none else w.history.live i) = none
  exact if_pos rfl
end Crust2.Link
