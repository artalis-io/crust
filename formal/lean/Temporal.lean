import Std

namespace CRust.Temporal

-- The source guard tests n > limit first. Only the false edge evaluates
-- limit - n, so subtraction and the subsequent addition agree with size_t.
theorem bounded_counter_fits (n used limit sizeMax : Nat) (within : n ≤ limit)
    (room : used ≤ limit - n) (represented : limit ≤ sizeMax) :
    used + n ≤ limit ∧ used + n ≤ sizeMax := by omega

-- One execution owns a single live parser initially. Allocation generations and
-- publication epochs have no ABI representation. Both increase monotonically.
structure Token where
  gen : Nat
  epoch : Nat
  offset : Nat
  count : Nat
  deriving DecidableEq, Repr

structure State where
  live : Bool := true
  gen : Nat := 0
  epoch : Nat := 0
  loan : Option Token := none
  saved : Option Token := none
  copied : Bool := false
  deriving DecidableEq, Repr

def valid (s : State) (v : Token) : Bool :=
  s.live && s.loan == some v && s.gen == v.gen && s.epoch == v.epoch

-- Fresh disjoint automatic outputs are a precondition of the output instruction.
-- The relative initialized range is supplied by the verified producer.
def output (s : State) (extent offset count : Nat) (data separate : Bool) : Option State := do
  guard (s.live && s.loan.isNone && separate)
  let next := s.epoch + 1
  if data then
    guard (decide (offset ≤ extent ∧ count ≤ extent - offset))
    return {s with epoch := next, loan := some ⟨s.gen,next,offset,count⟩}
  else return {s with epoch := next}

inductive Event where
  | observe | advance | deliver | replace | overwrite | destroy
  deriving DecidableEq, Repr

-- An effect set is a caller obligation about all possible intervening steps.
-- This first rule accepts preservation by arbitrary sequences of observations.
-- Other summaries need a post-state relation, even when there is no live loan.
def suspend (s : State) (allowed : List Event) : Option State :=
  if s.live && allowed.all (· == .observe) then some s else none

def change (s : State) (e : Event) : Option State := do
  guard s.live
  if e == .observe then return s
  guard s.loan.isNone
  let t := {s with epoch := s.epoch + 1}
  match e with
  | .replace => return {t with gen := t.gen + 1}
  | .destroy => return {t with live := false}
  | _ => return t

def finish (s : State) : Option State := do
  guard s.loan.isSome
  return {s with loan := none}

theorem data_output_valid (h : output s size i n true true = some t) :
    valid t ⟨s.gen,s.epoch+1,i,n⟩ := by
  simp [output, Option.bind, guard] at h
  split at h <;> simp_all
  split at h <;> simp_all [valid]
  subst t; simp

theorem nondata_has_no_loan (h : output s size i n false sep = some t) :
    t.loan = none := by
  simp [output, Option.bind, guard] at h
  split at h <;> simp_all
  subst t; rfl

theorem suspension_preserves (h : suspend s effects = some t) : t = s := by
  unfold suspend at h
  split at h <;> simp_all

theorem observation_sequence (h : suspend s effects = some t) :
    effects.foldlM change s = some t := by
  unfold suspend at h
  split at h
  next ok =>
    simp at h; subst t
    simp at ok
    induction effects with
    | nil => rfl
    | cons e rest ih =>
      simp at ok
      obtain ⟨live, rfl, remaining⟩ := ok
      simp [List.foldlM, change, guard, Option.bind, live, ih ⟨live, remaining⟩]
  next => contradiction

theorem cannot_mutate_live (loan : s.loan = some v) (effect : e ≠ .observe) :
    change s e = none := by
  simp [change, loan, effect, guard, Option.bind]
  split <;> rfl

theorem older_epoch_invalid (h : v.epoch < s.epoch) : valid s v = false := by
  simp [valid, Nat.ne_of_gt h]

theorem independent_copy_survives (h : change s e = some t) :
    t.copied = s.copied := by
  cases e <;> simp [change, guard, Option.bind] at h <;>
    repeat' first | split at h | contradiction | cases h | rfl

theorem output_epoch (h : output s size off n data sep = some t) :
    t.epoch = s.epoch + 1 := by
  cases data <;> simp [output, guard, Option.bind] at h <;>
    repeat' first | split at h | contradiction | cases h | rfl

theorem change_epoch (h : change s e = some t) :
    s.epoch ≤ t.epoch := by
  cases e <;> simp [change, guard, Option.bind] at h <;>
    repeat' first | split at h | contradiction | cases h | exact Nat.le_refl _ | exact Nat.le_succ _

theorem ended_invalid (h : finish s = some t) : valid t v = false := by
  simp [finish, guard, Option.bind] at h
  split at h <;> simp_all
  subst t; simp [valid]

theorem death_excludes_outstanding (h : change s .destroy = some t) :
    s.loan = none ∧ t.live = false := by
  simp [change, guard, Option.bind] at h
  split at h <;> simp_all
  split at h <;> simp_all
  subst t; rfl

-- A read, alias copy, explicit end, independent byte copy or stable yield
-- preserves the clock. Other allowed edges obtain their clock from publication
-- or a checked storage/protocol transition.
inductive ClockEdge (s t : State) : Prop where
  | unchanged (he : t.epoch = s.epoch)
  | publication (op : output s z off n data sep = some t)
  | event (op : change s e = some t)

inductive Chain : State → State → Prop where
  | nil : Chain s s
  | snoc : Chain s t → ClockEdge t u → Chain s u

theorem epoch_never_decreases (path : Chain s t) : s.epoch ≤ t.epoch := by
  induction path with
  | nil => exact Nat.le_refl _
  | snoc _ edge ih =>
    apply Nat.le_trans ih
    cases edge with
    | unchanged he => exact Nat.le_of_eq he.symm
    | publication op => rw [output_epoch op]; exact Nat.le_succ _
    | event op => exact change_epoch op

theorem expired_never_revives (old : v.epoch < s.epoch) (path : Chain s t) :
    valid t v = false :=
  older_epoch_invalid (Nat.lt_of_lt_of_le old (epoch_never_decreases path))

end CRust.Temporal

namespace CRust.Temporal

-- Small executable fixture with one three-byte initialized read-only span.
-- Observation encodes both the active output and an older client copy.
inductive Op where
  | data | badSpan | aliased | other | save | read | readSaved | copy | readCopy | finishLoan | advance | deliver | replace | overwrite | destroy | stable | unstable

def decode : String → Option Op
  | "data" => some .data
  | "bad-span" => some .badSpan
  | "aliased" => some .aliased
  | "other" => some .other
  | "save" => some .save
  | "read" => some .read
  | "read-saved" => some .readSaved
  | "copy" => some .copy
  | "read-copy" => some .readCopy
  | "end" => some .finishLoan
  | "advance" => some .advance
  | "deliver" => some .deliver
  | "replace" => some .replace
  | "overwrite" => some .overwrite
  | "destroy" => some .destroy
  | "stable" => some .stable
  | "unstable" => some .unstable
  | _ => none

def perform (s : State) : Op → Option State
  | .data => output s 3 1 2 true true
  | .badSpan => output s 3 2 2 true true
  | .aliased => output s 3 1 2 true false
  | .other => output s 3 0 0 false true
  | .save => do
    let v ← s.loan
    return {s with saved := some v}
  | .read => do
    let v ← s.loan
    guard (valid s v)
    return s
  | .readSaved => do
    let v ← s.saved
    guard (valid s v)
    return s
  | .copy => do
    let v ← s.loan
    guard (valid s v)
    return {s with copied := true}
  | .readCopy => if s.copied then some s else none
  | .finishLoan => finish s
  | .advance => change s .advance
  | .deliver => change s .deliver
  | .replace => change s .replace
  | .overwrite => change s .overwrite
  | .destroy => change s .destroy
  | .stable => suspend s [.observe]
  | .unstable => suspend s [.observe,.deliver]

theorem perform_clock_edge (h : perform s op = some t) : ClockEdge s t := by
  cases op <;> simp only [perform] at h
  all_goals first
    | exact .publication h
    | exact .event h
    | exact .unchanged (congrArg State.epoch (suspension_preserves h))
    | apply ClockEdge.unchanged
  all_goals
    simp [finish, guard, Option.bind] at h
    repeat' first | split at h | contradiction | cases h | rfl

  all_goals simp_all
  all_goals split at h <;> simp_all

  subst t; rfl

def snapshot (s : State) : String := Id.run do
  let token := fun (t : Token) =>
    String.intercalate "," [toString t.gen,toString t.epoch,toString t.offset,toString t.count]
  return String.intercalate "/" [toString s.live,toString s.gen,toString s.epoch,
    s.loan.elim "-" token,s.saved.elim "-" token,toString s.copied]

def observations (s : State) : List String → List String
  | [] => []
  | op :: rest =>
    match (decode op).bind (perform s) with
    | none => ["reject"]
    | some t => snapshot t :: observations t rest
end CRust.Temporal

def main : IO Unit := do
  let input ← IO.getStdin
  let out ← IO.getStdout
  repeat
    let line ← input.getLine
    if line.isEmpty then break
    out.putStrLn (String.intercalate ";" (CRust.Temporal.observations {} (line.trim.splitOn " ")))
