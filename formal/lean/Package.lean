import Std

namespace CRust.Package

-- A size is a symbolic SSA value, or a constant. Two occurrences of one SSA
-- value denote the same size throughout the lifetime of the allocation.
inductive Size where
  | literal (bytes : Nat)
  | value (name : Nat)
  deriving DecidableEq, Repr

structure Allocation where
  base : Nat
  allocator : Nat
  size : Size
  alignment : Nat
  deriving DecidableEq, Repr

structure Representation where
  child : Allocation
  parent : Allocation
  implementation : Nat
  installedTarget : Nat
  deriving DecidableEq, Repr

-- One-level tree. A release event records base identity, allocator and size.
-- Alignment is a persistent construction obligation rather than an argument
-- of the sized C free operation.
structure Release where
  base : Nat
  allocator : Nat
  size : Size
  deriving DecidableEq, Repr

def obligation (a : Allocation) : Release := ⟨a.base, a.allocator, a.size⟩
def allocations (w : Representation) := [w.child,w.parent]

def discharge : List Release → List Allocation → Option (List Allocation)
  | [], live => some live
  | _ :: _, [] => none
  | e :: es, a :: as => if e = obligation a then discharge es as else none

theorem discharge_exact {events live} (h : discharge events live = some []) :
    events = live.map obligation := by
  induction events generalizing live with
  | nil => simpa [discharge] using congrArg (Option.map (List.map obligation)) h.symm
  | cons e es ih =>
    cases live with
    | nil => simp [discharge] at h
    | cons a as =>
      simp only [discharge] at h
      split at h
      next he => simp [he, ih h]
      next => contradiction

-- A candidate destructor body is supplied as its ownership-relevant release
-- effects. The frontend must account independently for every C operation.
structure Implementation where
  representation : Nat
  target : Nat
  effects : Representation → List Release

def Valid (i : Implementation) (w : Representation) : Prop :=
  w.child.base ≠ w.parent.base ∧ w.implementation = i.representation ∧ w.installedTarget = i.target ∧
  discharge (i.effects w) (allocations w) = some []

def sealPackage (i : Implementation) (w : Representation) : Option Representation :=
  if w.child.base != w.parent.base && w.implementation == i.representation &&
      w.installedTarget == i.target &&
      discharge (i.effects w) (allocations w) == some [] then some w else none

theorem seal_conserves (h : sealPackage i w = some sealed) :
    sealed = w ∧ Valid i sealed := by
  unfold sealPackage at h
  split at h
  next checks =>
    simp at h; subst sealed
    simpa [Valid, and_assoc] using checks
  next => contradiction

-- Before construction, the two allocations are separate linear obligations.
-- The result is the whole successor state of this restricted construction.
structure Builder where
  child : Option Allocation
  parent : Option Allocation
  implementation : Nat
  installedTarget : Option Nat

def construct (i : Implementation) (b : Builder) : Option Representation := do
  let child ← b.child
  let parent ← b.parent
  let target ← b.installedTarget
  sealPackage i ⟨child,parent,b.implementation,target⟩

theorem construction_transfers_all (h : construct i b = some w) :
    b.child.toList ++ b.parent.toList = allocations w ∧ Valid i w := by
  obtain ⟨ch,pa,impl,fn⟩ := b
  cases ch <;> cases pa <;> cases fn <;> simp [construct] at h
  obtain ⟨rfl,valid⟩ := seal_conserves h
  exact ⟨rfl,valid⟩

inductive Slot | first | second deriving DecidableEq, Repr
inductive View
  | live (owner : Slot) (borrowed : Bool)
  | consumed
  deriving DecidableEq, Repr

inductive Action
  | move (src dst : Slot)
  | borrow (src : Slot)
  | finish
  | readOwner (src : Slot)
  | destroy (src : Slot)
  deriving DecidableEq, Repr

-- The client knows only its handle and the shared-loan bit.
def clientStep : View → Action → Option View
  | .consumed, _ => none
  | .live owner loan, op =>
    match op with
    | .move src dst => if owner == src && src != dst && !loan then some (.live dst false) else none
    | .borrow src => if owner == src && !loan then some (.live owner true) else none
    | .finish => if loan then some (.live owner false) else none
    | .readOwner src => if owner == src then some (.live owner loan) else none
    | .destroy src => if owner == src && !loan then some .consumed else none

inductive Concrete
  | live (hidden : Representation) (owner : Slot) (borrowed : Bool)
  | consumed
  deriving DecidableEq, Repr

def pack (w : Representation) : View → Concrete
  | .live owner borrowed => .live w owner borrowed
  | .consumed => .consumed

def heap : Concrete → List Allocation
  | .live w _ _ => allocations w
  | .consumed => []

def implementationStep (i : Implementation) : Concrete → Action → Option Concrete
  | .consumed, _ => none
  | .live w owner loan, op => do
    let next ← clientStep (.live owner loan) op
    match next with
    | .consumed =>
      guard (w.implementation == i.representation && w.installedTarget == i.target &&
        discharge (i.effects w) (allocations w) == some [])
      return .consumed
    | .live dst held => return .live w dst held

-- The same abstract step works for every valid hidden representation and
-- implementation, including different callback identities and allocators.
theorem step_refines (valid : Valid i w) (v : View) (a : Action) :
    implementationStep i (pack w v) a = (clientStep v a).map (pack w) := by
  cases v with
  | consumed => rfl
  | live o loan =>
    obtain ⟨_, layout, target, released⟩ := valid
    simp only [pack, implementationStep]
    cases hs : clientStep (.live o loan) a with
    | none => rfl
    | some next => cases next <;> simp [pack, layout, target, released, guard, bind, Option.bind, pure]

def run (step : α → Action → Option α) : α → List Action → Option α
  | s, [] => some s
  | s, op :: rest => (step s op).bind fun t => run step t rest

theorem client_composition (valid : Valid i w) (v : View) (ops : List Action) :
    run (implementationStep i) (pack w v) ops =
      (run clientStep v ops).map (pack w) := by
  induction ops generalizing v with
  | nil => rfl
  | cons a rest ih =>
    simp only [run, step_refines valid]
    cases h : clientStep v a with
    | none => rfl
    | some next => exact ih next

theorem live_preserves_allocations (v : Slot) (b : Bool) :
    heap (pack w (.live v b)) = [w.child,w.parent] := rfl

theorem borrow_excludes_consume (w : Representation) (s t : Slot) :
    implementationStep i (.live w s true) (.destroy t) = none := by
  simp [implementationStep, clientStep]

theorem successful_consume (valid : Valid i w) (s : Slot) :
    implementationStep i (.live w s false) (.destroy s) = some .consumed ∧
    i.effects w = (allocations w).map obligation := by
  obtain ⟨_, layout, target, released⟩ := valid
  exact ⟨by simp [implementationStep, clientStep, layout, target, released, guard, bind, Option.bind, pure],
    discharge_exact released⟩

def owns : View → Slot → Prop
  | .consumed, _ => False
  | .live owner _, slot => owner = slot

theorem owner_unique (ha : owns v a) (hb : owns v b) : a = b := by
  cases v with
  | consumed => exact False.elim ha
  | live owner loan => exact Eq.trans ha.symm hb

theorem rejects_replacement (h : w.installedTarget ≠ i.target) :
    sealPackage i w = none := by simp [sealPackage, h]

theorem live_after_client (valid : Valid i w) (h : run clientStep v ops = some (.live s loan)) :
    ∃ t, run (implementationStep i) (pack w v) ops = some t ∧
      heap t = [w.child,w.parent] := by
  exact ⟨pack w (.live s loan), by simp [client_composition valid, h], rfl⟩

theorem discharged_after_client (valid : Valid i w) (h : run clientStep v ops = some .consumed) :
    run (implementationStep i) (pack w v) ops = some .consumed ∧
      heap .consumed = [] := by
  exact ⟨by rw [client_composition valid, h]; rfl, rfl⟩

def publicView : Concrete → View
  | .consumed => .consumed
  | .live _ o b => .live o b

theorem public_pack (x : View) : publicView (pack w x) = x := by cases x <;> rfl

-- Any two closed implementations with the same public move/borrow/consume
-- contract have identical permission observations, including stuck executions.
theorem representation_independence (h₁ : Valid i₁ w₁) (h₂ : Valid i₂ w₂) :
    (run (implementationStep i₁) (pack w₁ v) ops).map publicView =
    (run (implementationStep i₂) (pack w₂ v) ops).map publicView := by
  rw [client_composition h₁, client_composition h₂]
  cases h : run clientStep v ops <;> simp [public_pack]

end CRust.Package
