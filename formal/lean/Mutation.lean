import Std

namespace CRust.Mutation

-- A single child identified by (parent, generation), independent of its address.
structure Payload where
  allocator : Nat
  generation : Nat
  fieldGeneration : Nat
  extent : Nat
  capacity : Nat
  used : Nat
  limit : Nat -- zero denotes an unbounded logical limit
  deriving DecidableEq, Repr

def Valid (p : Payload) : Prop :=
  p.fieldGeneration = p.generation ∧ p.capacity = p.extent ∧
  0 < p.extent ∧ p.used ≤ p.capacity ∧ (p.limit = 0 ∨ p.used ≤ p.limit)

instance (p : Payload) : Decidable (Valid p) := by unfold Valid; infer_instance

inductive Mode where | sealed | shared | opened
  deriving DecidableEq, Repr

structure State where
  mode : Mode
  p : Payload
  deriving DecidableEq, Repr

inductive Op where
  | enter | lend | endLoan
  | replace (allocator oldExtent newExtent : Nat) (succeeded : Bool)
  | install | capacity (n : Nat) | used (n : Nat)
  | close (returnedSuccess : Bool)

def step (s : State) : Op → Option State
  | .enter => if s.mode = .sealed ∧ Valid s.p then some {s with mode := .opened} else none
  | .lend => if s.mode = .sealed ∧ Valid s.p then some {s with mode := .shared} else none
  | .endLoan => if s.mode = .shared then some {s with mode := .sealed} else none
  | .replace a old new ok =>
    if s.mode = .opened ∧ a = s.p.allocator ∧ old = s.p.extent ∧ new > 0 ∧
       s.p.fieldGeneration = s.p.generation then
      if ok then some {s with p := {s.p with generation := s.p.generation + 1, extent := new}}
      else some s
    else none
  | .install => if s.mode = .opened then some {s with p := {s.p with fieldGeneration := s.p.generation}} else none
  | .capacity n => if s.mode = .opened then some {s with p := {s.p with capacity := n}} else none
  | .used n => if s.mode = .opened then some {s with p := {s.p with used := n}} else none
  | .close _ => if s.mode = .opened ∧ Valid s.p then some {s with mode := .sealed} else none

theorem valid_on_return (h : step s (.close result) = some t) :
    Valid t.p ∧ t.mode = .sealed ∧ t.p = s.p := by
  simp only [step] at h
  split at h
  next hp => cases h; exact ⟨hp.2, rfl, rfl⟩
  next => contradiction

theorem no_automatic_rollback : step s (.close true) = step s (.close false) := rfl

theorem shared_excludes_open (p : Payload) : step ⟨.shared,p⟩ .enter = none := by simp [step]

theorem failed_replace_preserves (h : step s (.replace a old new false) = some t) :
    s = t := by
  simp only [step] at h
  split at h <;> simp_all

theorem success_retires_field (h : step s (.replace a old new true) = some t) :
    t.p.fieldGeneration ≠ t.p.generation ∧ t.p.allocator = s.p.allocator ∧
    t.p.extent = new := by
  simp only [step] at h
  split at h
  next hp =>
    cases h
    simp [hp.2.2.2.2]
  next => contradiction

theorem stale_cannot_close (h : s.p.fieldGeneration ≠ s.p.generation) :
    step s (.close result) = none := by simp [step, Valid, h]

-- Predicates may be tightened by choosing a smaller pre/post relation per method.
-- The exposed resource has a valid private representation at every public boundary.
def Observable (s : State) : Prop := s.mode ≠ .opened → Valid s.p

theorem observable_step (hs : Observable s) (h : step s op = some t) :
    Observable t := by
  cases op <;> simp only [step] at h <;> split at h <;>
    first
    | contradiction
    | (split at h <;> cases h <;> simp_all [Observable])
    | (cases h <;> simp_all [Observable])

theorem frame_stable (h : step s op = some t) :
    t.p.allocator = s.p.allocator ∧ t.p.limit = s.p.limit := by
  cases op <;> simp only [step] at h <;> split at h <;>
    first | contradiction | (split at h <;> cases h <;> simp) | (cases h <;> simp)

def execute : State → List Op → Option State
  | s, [] => some s
  | s, op :: ops => (step s op).bind fun t => execute t ops

theorem observable_execution (hs : Observable s) (h : execute s ops = some t) :
    Observable t := by
  induction ops generalizing s with
  | nil => cases h; exact hs
  | cons op ops ih =>
    simp only [execute] at h
    cases hh : step s op with
    | none => simp [hh] at h
    | some next => exact ih (observable_step hs hh) (by simpa [hh] using h)

-- A client tracks cumulative input as a public upper bound. A method must
-- establish its own exit relation for either result before using this rule.
theorem append_budget_preserved {used next bound count max : Nat}
    (entry : used ≤ bound) (exitBound : next ≤ used + count)
    (fits : bound + count ≤ max) :
    used + count ≤ max ∧ next ≤ bound + count := by omega

inductive Base where
  | parent
  | child (generation : Nat)
  deriving DecidableEq

structure Release where
  base : Base
  allocator : Nat
  bytes : Nat
  deriving DecidableEq

def obligations (p : Payload) (parentBytes : Nat) : List Release :=
  [⟨.child p.generation, p.allocator, p.extent⟩, ⟨.parent, p.allocator, parentBytes⟩]

-- Each observed effect removes just the matching live allocation. Destruction
-- succeeds only after removing the complete child-before-parent ledger.
def retire : List Release → List Release → Option (List Release)
  | ledger, [] => some ledger
  | [], _ :: _ => none
  | head :: tail, effect :: effects =>
    if head = effect then retire tail effects else none

def destroy (s : State) (parentBytes : Nat) (effects : List Release) : Bool :=
  decide (s.mode = .sealed ∧ Valid s.p) &&
    decide (retire (obligations s.p parentBytes) effects = some [])

theorem retire_iff (ledger effects : List Release) :
    retire ledger effects = some [] ↔ ledger = effects := by
  induction effects generalizing ledger with
  | nil => simp [retire]
  | cons e es ih =>
    cases ledger with
    | nil => simp [retire]
    | cons h t =>
      by_cases eq : h = e <;> simp [retire, eq, ih]

theorem complete_updated_discharge (s : State) (n : Nat) (effects : List Release) :
    destroy s n effects = true ↔
      s.mode = .sealed ∧ Valid s.p ∧ effects = obligations s.p n := by
  simp only [destroy, Bool.and_eq_true, decide_eq_true_eq, retire_iff]
  constructor
  · rintro ⟨⟨sealed, valid⟩, exactEffects⟩
    exact ⟨sealed, valid, exactEffects.symm⟩
  · rintro ⟨sealed, valid, exactEffects⟩
    exact ⟨⟨sealed, valid⟩, exactEffects.symm⟩

end CRust.Mutation
