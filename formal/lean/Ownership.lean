import Std

namespace CRust

abbrev Slot := Nat
abbrev Rid := Nat

inductive Mode | shared | exclusive deriving DecidableEq, Repr
inductive Place | owner (s : Slot) | loan (s : Slot) deriving DecidableEq, Repr
structure Loan where
  slot : Slot
  mode : Mode
  deriving DecidableEq, Repr
structure Resource where
  owner : Slot
  loans : List Loan := []
  deriving DecidableEq, Repr

-- Index is a monotonically fresh identity. Destruction leaves a tombstone.
abbrev Store := List (Option Resource)
def rows (s : Store) := s.zipIdx.filterMap fun (r, i) => r.map fun v => (i, v)

def owns (s : Store) (r : Rid) (x : Slot) : Prop :=
  ∃ v, s[r]? = some (some v) ∧ v.owner = x

theorem unique_owner (ha : owns s r a) (hb : owns s r b) : a = b := by
  obtain ⟨v, hv, rfl⟩ := ha
  obtain ⟨w, hw, rfl⟩ := hb
  simp [hv] at hw
  rw [hw]

def byOwner (s : Store) (x : Slot) := (rows s).find? fun (_, r) => r.owner == x
def byLoan (s : Store) (x : Slot) :=
  (rows s).findSome? fun (i, r) =>
    (r.loans.find? fun l => l.slot == x).map fun l => (i, r, l.mode)

inductive Op where
  | alloc (x : Slot)
  | move (x y : Slot)
  | destroy (x : Slot)
  | borrow (m : Mode) (x y : Slot)
  | finish (x : Slot)
  | access (write : Bool) (p : Place)
  deriving Repr

def step (s : Store) : Op → Option Store
  | .alloc x => do
    guard (byOwner s x).isNone
    return s ++ [some ⟨x, []⟩]
  | .move x y => do
    let (i, r) ← byOwner s x
    guard (r.loans.isEmpty && (byOwner s y).isNone)
    return s.set i (some {r with owner := y})
  | .destroy x => do
    let (i, r) ← byOwner s x
    guard r.loans.isEmpty
    return s.set i none
  | .borrow m x y => do
    let (i, r) ← byOwner s x
    guard (byLoan s y).isNone
    guard (r.loans.all fun l => m == .shared && l.mode == .shared)
    return s.set i (some {r with loans := ⟨y, m⟩ :: r.loans})
  | .finish x => do
    let (i, r, _) ← byLoan s x
    return s.set i (some {r with loans := r.loans.filter fun l => l.slot != x})
  | .access write (.owner x) => do
    let (_, r) ← byOwner s x
    guard (r.loans.all fun l => !write && l.mode == .shared)
    return s
  | .access write (.loan x) => do
    let (_, _, m) ← byLoan s x
    guard (!write || m == .exclusive)
    return s

theorem destruction_exclusion (h : byOwner s x = some (i, r))
    (live : r.loans.isEmpty = false) : step s (.destroy x) = none := by
  have hn : r.loans ≠ [] := by intro he; simp [he] at live
  simp [step, h, hn, guard, bind, Option.bind, failure]

theorem move_identity (h : byOwner s x = some (i, r))
    (free : byOwner s y = none) (clear : r.loans = []) :
    step s (.move x y) = some (s.set i (some {r with owner := y})) := by
  simp [step, h, free, clear, guard, bind, Option.bind, pure]

def run : Store → List Op → Option Store
  | s, [] => some s
  | s, op :: ops => (step s op).bind fun next => run next ops

def verify (ops : List Op) := ((run [] ops).map fun s => (rows s).isEmpty).getD false

-- A successful run admits an execution derivation for every instruction.
inductive Executes : Store → List Op → Store → Prop where
  | nil : Executes s [] s
  | cons : step s op = some t → Executes t ops u → Executes s (op :: ops) u

theorem run_sound (h : run s ops = some u) : Executes s ops u := by
  induction ops generalizing s with
  | nil => simp [run] at h; subst u; exact .nil
  | cons op ops ih =>
    cases hs : step s op with
    | none => simp [run, hs] at h
    | some t => exact .cons hs (ih (by simpa [run, hs] using h))

theorem accepted_execution (h : verify ops = true) :
    ∃ final, Executes [] ops final ∧ (rows final).isEmpty = true := by
  cases result : run [] ops with
  | none => simp [verify, result] at h
  | some final =>
    exact ⟨final, run_sound result, by simpa [verify, result] using h⟩

example : verify [.alloc 0, .borrow .shared 0 0, .access false (.loan 0),
  .finish 0, .move 0 1, .destroy 1] = true := by decide
example : verify [.alloc 0, .borrow .exclusive 0 0, .access false (.owner 0),
  .finish 0, .destroy 0] = false := by decide

-- Snapshot validity for a future resettable region contract.
structure Region where
  generation : Nat
  live : Bool
def Valid (r : Region) (snapshot : Nat) := r.live = true ∧ snapshot = r.generation
def reset (r : Region) : Region := { r with generation := r.generation + 1 }
theorem reset_invalidates (h : Valid r g) : ¬ Valid (reset r) g := by
  obtain ⟨_, rfl⟩ := h
  simp [Valid, reset]

end CRust
