import Std

namespace CRust.Range

structure Span where
  start : Nat
  count : Nat
  deriving Repr, DecidableEq

-- Subtraction in the second conjunct is defined because the start is in bounds.
def Fits (r : Span) (limit : Nat) := r.start ≤ limit ∧ r.count ≤ limit - r.start
instance : Decidable (Fits r n) := by unfold Fits; infer_instance

def Apart (a b : Span) := a.count = 0 ∨ b.count = 0 ∨
  a.start + a.count ≤ b.start ∨ b.start + b.count ≤ a.start

instance : Decidable (Apart a b) := by unfold Apart; infer_instance

structure Loan where
  ticket : Nat
  gen : Nat
  span : Span
  exclusive : Bool
  deriving Repr, DecidableEq

structure State where
  live : Bool := true
  extent : Nat
  used : Nat
  gen : Nat := 0
  fresh : Nat := 0
  loans : List Loan := []
  callback : Option Nat := none
  deriving Repr, DecidableEq

def compatible (s : State) (r : Span) (exclusive : Bool) : Bool :=
  s.loans.all (fun l => decide (Apart r l.span) || (!exclusive && !l.exclusive))

def issue (s : State) (r : Span) (exclusive temporary : Bool) : Option State := do
  guard (s.live && s.callback.isNone && decide (Fits r s.used) && compatible s r exclusive)
  let loan := Loan.mk s.fresh s.gen r exclusive
  return {s with fresh := s.fresh + 1, loans := s.loans ++ [loan], callback := if temporary then some s.fresh else none}

def lookup (s : State) (ticket : Nat) : Option Loan :=
  s.loans.find? (fun l => l.ticket == ticket && l.gen == s.gen)

def remove (s : State) (ticket : Nat) : State :=
  {s with loans := s.loans.filter (fun l => l.ticket != ticket)}

inductive Op where
  | lend (r : Span) (exclusive : Bool)
  | callbackEnter (r : Span) | callbackExit
  | endLoan (ticket : Nat)
  | narrow (ticket : Nat) (relative : Span)
  | access (ticket : Nat) (relative : Span) (write : Bool)
  | write (r : Span) | moveBytes (source : Span) (destination : Nat)
  | append (count : Nat) | truncate (length : Nat)
  | compact (skip : Nat)
  | replace (extent : Nat) (success : Bool)
  | destroy | escape

def step (s : State) (op : Op) : Option State := do
  guard s.live
  match op with
  | .escape => none
  | .access id r write =>
    let l ← lookup s id
    guard ((s.callback.isNone || s.callback == some id) && (!write || l.exclusive) &&
           decide (Fits r l.span.count))
    return s
  | .callbackExit =>
    let id ← s.callback
    return {(remove s id) with callback := none}
  | .lend r x => issue s r x false
  | .callbackEnter r => issue s r false true
  | op =>
    guard s.callback.isNone
    match op with
    | .endLoan id =>
      let _ ← lookup s id
      return remove s id
    | .narrow id r =>
      let l ← lookup s id
      guard (decide (Fits r l.span.count))
      issue (remove s id) ⟨l.span.start + r.start,r.count⟩ l.exclusive false
    | .write r =>
      guard (decide (Fits r s.used) && compatible s r true)
      return s
    | .moveBytes src dest =>
      let dst := Span.mk dest src.count
      guard (decide (Fits src s.used ∧ Fits dst s.used) && compatible s src false && compatible s dst true)
      return s
    | .append n =>
      guard (decide (Fits ⟨s.used,n⟩ s.extent))
      return {s with used := s.used + n}
    | .truncate n =>
      guard (decide (n ≤ s.used) && s.loans.all (fun l => decide (Fits l.span n)))
      return {s with used := n}
    | .compact skip =>
      guard (decide (skip ≤ s.used))
      if skip == 0 then return s
      let n := s.used - skip
      guard (compatible s ⟨skip,n⟩ false && compatible s ⟨0,n⟩ true &&
             s.loans.all (fun l => decide (Fits l.span n)))
      return {s with used := n}
    | .replace n success =>
      guard (s.loans.isEmpty && decide (0 < n ∧ s.used ≤ n))
      if success then return {s with extent := n, gen := s.gen+1} else return s
    | .destroy =>
      guard s.loans.isEmpty
      return {s with live := false, used := 0, extent := 0}
    | _ => none

theorem incompatible_exclusive (s : State) (r : Span) (l : Loan)
    (mem : l ∈ s.loans) (conflict : ¬ Apart r l.span) : compatible s r true = false := by
  unfold compatible
  simp only [Bool.not_true, Bool.false_and, Bool.or_false]
  cases h : s.loans.all (fun a => decide (Apart r a.span)) with
  | false => rfl
  | true =>
    have := (List.all_eq_true.mp h) l mem
    simp [conflict] at this

theorem disjoint_allows_write (s : State) (r : Span) (h : ∀ l ∈ s.loans, Apart r l.span) :
    compatible s r true = true := by
  unfold compatible
  apply List.all_eq_true.mpr
  intro l hl
  simp [h l hl]

theorem subview_within (outer inner : Span) (fits : Fits outer length) (sub : Fits inner outer.count) :
    Fits ⟨outer.start + inner.start,inner.count⟩ length := by
  unfold Fits at *
  simp only at *
  omega

theorem escape_rejected (s : State) : step s .escape = none := by
  cases s with
  | mk live _ _ _ _ _ _ => cases live <;> rfl

theorem callback_cannot_destroy (s : State) (id : Nat) (active : s.callback = some id) :
    step s .destroy = none := by
  cases s with
  | mk live ex used gen fresh loans cb =>
    dsimp at active
    subst cb
    cases live <;> rfl

theorem ended_ticket_absent (s : State) (id : Nat) :
    lookup (remove s id) id = none := by
  unfold lookup remove
  apply List.find?_eq_none.mpr
  intro loan mem
  have h := (List.mem_filter.mp mem).2
  simp_all

theorem callback_exit_expires (s t : State) (id : Nat) (active : s.callback = some id)
    (done_ : step s .callbackExit = some t) : lookup t id = none := by
  cases s with
  | mk live ex used gen fresh loans cb =>
    dsimp at active
    subst cb
    cases live with
    | false => contradiction
    | true =>
      change some _ = some t at done_
      cases done_
      exact ended_ticket_absent ⟨true,ex,used,gen,fresh,loans,none⟩ id

theorem append_preserves_handles (s t : State) (done_ : step s (.append n) = some t) :
    t.loans = s.loans ∧ t.gen = s.gen := by
  cases s with
  | mk live ex used gen fresh loans cb =>
    cases live <;> cases cb <;> try contradiction
    by_cases fits : Fits ⟨used,n⟩ ex
    · simp [step,guard,fits] at done_
      cases done_
      exact ⟨rfl,rfl⟩
    · simp [step,guard,fits] at done_
      contradiction

end CRust.Range
