/-
Increment D: composing independently verified conditional contracts of one function.

A parametric layer, independent of the resource model (`ResourceCFG.lean` is neither imported nor changed): one
function's executions (entry states, normal returns, the run relation), two alternatives each verified under its
own condition and premises, and their combination. The composition establishes exhaustiveness and soundness and
preserves each alternative's premises and guarantees under its own condition. It discharges no premise and relates
nothing between the alternatives' guarantees (in particular, no allocation reached by one alternative's access path
is identified with one reached by the other's).

What links an `Alternative` to actual executions of a C function (its `verified` field) is that alternative's own
verification: source correspondence by two independent checkers, the per-graph soundness theorems and the
alternative's trusted premises. This layer adds no such link and no trust.
-/
namespace CRust.Alternatives

/-- One function's executions: entry states, normal returns and the run relation. Both alternatives are over the
same `Function`: the formal counterpart of the common configured function identity. -/
structure Function where
  Entry : Type
  Run : Type
  Returns : Entry → Run → Prop

/-- An independently verified conditional claim: under its condition and its premises, every normal return
satisfies its guarantee. -/
structure Alternative (F : Function) where
  condition : F.Entry → Prop
  premises : F.Entry → Prop
  guarantee : F.Entry → F.Run → Prop
  verified : ∀ e r, condition e → premises e → F.Returns e r → guarantee e r

/-- The conditions partition the entry states: exactly one holds. -/
def Partition {F : Function} (A B : Alternative F) : Prop :=
  ∀ e, (A.condition e ∨ B.condition e) ∧ ¬ (A.condition e ∧ B.condition e)

/-- The combined premises: each alternative's premises under its own condition only. -/
def combinedPremises {F : Function} (A B : Alternative F) (e : F.Entry) : Prop :=
  (A.condition e → A.premises e) ∧ (B.condition e → B.premises e)

/-- The combined guarantee: each alternative's guarantee under its own condition only (never an unconditional
conjunction of the two). -/
def combinedGuarantee {F : Function} (A B : Alternative F) (e : F.Entry) (r : F.Run) : Prop :=
  (A.condition e → A.guarantee e r) ∧ (B.condition e → B.guarantee e r)

/-- Soundness of the combined conditional contract. -/
theorem alternatives_sound {F : Function} (A B : Alternative F) :
    ∀ e r, combinedPremises A B e → F.Returns e r → combinedGuarantee A B e r := by
  intro e r hp hr
  exact ⟨fun hc => A.verified e r hc (hp.1 hc) hr, fun hc => B.verified e r hc (hp.2 hc) hr⟩

/-- Coverage: under a partition, every normal return from an entry satisfying the combined premises is covered by
exactly the alternative whose condition holds, with that alternative's guarantee. -/
theorem alternatives_cover {F : Function} (A B : Alternative F) (p : Partition A B) :
    ∀ e r, combinedPremises A B e → F.Returns e r →
      (A.condition e ∧ ¬ B.condition e ∧ A.guarantee e r) ∨ (B.condition e ∧ ¬ A.condition e ∧ B.guarantee e r) := by
  intro e r hp hr
  have g := alternatives_sound A B e r hp hr
  rcases (p e).1 with hA | hB
  · exact Or.inl ⟨hA, fun hB => (p e).2 ⟨hA, hB⟩, g.1 hA⟩
  · exact Or.inr ⟨hB, fun hA => (p e).2 ⟨hA, hB⟩, g.2 hB⟩

/-- Branch-specific premises are preserved: under each condition, the combined premises are exactly that
alternative's premises. -/
theorem premises_under_A {F : Function} (A B : Alternative F) (p : Partition A B) {e} (hA : A.condition e) :
    combinedPremises A B e ↔ A.premises e :=
  ⟨fun h => h.1 hA, fun h => ⟨fun _ => h, fun hB => absurd ⟨hA, hB⟩ (p e).2⟩⟩

theorem premises_under_B {F : Function} (A B : Alternative F) (p : Partition A B) {e} (hB : B.condition e) :
    combinedPremises A B e ↔ B.premises e :=
  ⟨fun h => h.2 hB, fun h => ⟨fun hA => absurd ⟨hA, hB⟩ (p e).2, fun _ => h⟩⟩

/-- Branch-specific guarantees are preserved: under each condition, the combined guarantee is exactly that
alternative's guarantee (no fact of the other alternative is added). -/
theorem guarantee_under_A {F : Function} (A B : Alternative F) (p : Partition A B) {e r} (hA : A.condition e) :
    combinedGuarantee A B e r ↔ A.guarantee e r :=
  ⟨fun h => h.1 hA, fun h => ⟨fun _ => h, fun hB => absurd ⟨hA, hB⟩ (p e).2⟩⟩

theorem guarantee_under_B {F : Function} (A B : Alternative F) (p : Partition A B) {e r} (hB : B.condition e) :
    combinedGuarantee A B e r ↔ B.guarantee e r :=
  ⟨fun h => h.2 hB, fun h => ⟨fun hA => absurd ⟨hA, hB⟩ (p e).2, fun _ => h⟩⟩

/-- The null partition: one entry value (S1: the entry value of `req->_server_ctx`), null or not (decidably:
no classical choice). -/
theorem null_partition {F : Function} {Ptr : Type} (isNull : Ptr → Prop) [DecidablePred isNull] (v : F.Entry → Ptr)
    (A B : Alternative F) (hA : ∀ e, A.condition e ↔ isNull (v e)) (hB : ∀ e, B.condition e ↔ ¬ isNull (v e)) :
    Partition A B := by
  intro e
  refine ⟨?_, fun ⟨a, b⟩ => (hB e).1 b ((hA e).1 a)⟩
  by_cases h : isNull (v e)
  · exact Or.inl ((hA e).2 h)
  · exact Or.inr ((hB e).2 h)

/-! ### Non-vacuity, no leakage, no inferred identity, no discharge (kernel-checked instances)

A model of S1's shape: the entry is the connection pointer (`none`: null; `some k`: a connection) and two
distinct readers' states (the request's own and the connection's), each `none` (no reader) or its value; a normal
return is the observed result. Alternative A (no connection) guarantees the request reader's result, under its
premise that the request reader is consistent; alternative B (a connection) the connection reader's, under its
premise. The two readers are distinct components: nothing relates them. -/

structure Entry where
  conn : Option Nat
  requestReader : Option Nat
  connReader : Option Nat
  deriving DecidableEq

/-- The run: the reader result the call observes, through the reader its branch reaches. -/
def returns (e : Entry) (r : Option Nat) : Prop :=
  r = (match e.conn with | none => e.requestReader | some _ => e.connReader)

def S1 : Function := ⟨Entry, Option Nat, returns⟩

/-- A: no connection; its premise bounds the request reader; it guarantees the request reader's result. -/
def altA : Alternative S1 where
  condition e := e.conn = none
  premises e := e.requestReader ≠ some 0
  guarantee e r := r = e.requestReader ∧ r ≠ some 0
  verified e r hc hp hr := by
    show r = e.requestReader ∧ r ≠ some 0
    have : r = e.requestReader := by simp [S1, returns] at hr; rw [hr, hc]
    exact ⟨this, this ▸ hp⟩

/-- B: a connection; its premise bounds the connection reader; it guarantees the connection reader's result. -/
def altB : Alternative S1 where
  condition e := e.conn ≠ none
  premises e := e.connReader ≠ some 0
  guarantee e r := r = e.connReader ∧ r ≠ some 0
  verified e r hc hp hr := by
    show r = e.connReader ∧ r ≠ some 0
    have : r = e.connReader := by
      simp [S1, returns] at hr
      cases h : e.conn with
      | none => exact absurd h hc
      | some _ => rw [hr, h]
    exact ⟨this, this ▸ hp⟩

theorem s1_partition : Partition altA altB :=
  null_partition (fun (c : Option Nat) => c = none) (fun e : Entry => e.conn) altA altB
    (fun _ => Iff.rfl) (fun _ => Iff.rfl)

def eA : Entry := ⟨none, some 7, none⟩        -- no connection; a request reader
def eB : Entry := ⟨some 1, none, some 9⟩      -- a connection; its reader

theorem condA_eA : altA.condition eA := show eA.conn = none from rfl
theorem premA_eA : altA.premises eA := show (some 7 : Option Nat) ≠ some 0 by decide
theorem not_condB_eA : ¬ altB.condition eA := show ¬ ((none : Option Nat) ≠ none) by decide
theorem condB_eB : altB.condition eB := show (some 1 : Option Nat) ≠ none by decide
theorem not_condA_eB : ¬ altA.condition eB := show ¬ ((some 1 : Option Nat) = none) by decide
theorem premB_eB : altB.premises eB := show (some 9 : Option Nat) ≠ some 0 by decide

theorem combined_eA : combinedPremises altA altB eA := ⟨fun _ => premA_eA, fun h => absurd h not_condB_eA⟩
theorem combined_eB : combinedPremises altA altB eB := ⟨fun h => absurd h not_condA_eB, fun _ => premB_eB⟩

/-- Non-vacuity for alternative A: its condition holds, the combined premises hold, a normal return exists, and
the coverage theorem yields A's guarantee for it. -/
theorem nonvacuous_A : altA.condition eA ∧ combinedPremises altA altB eA ∧ S1.Returns eA (some 7) ∧
    altA.guarantee eA (some 7) := by
  have hr : S1.Returns eA (some 7) := rfl
  refine ⟨condA_eA, combined_eA, hr, ?_⟩
  rcases alternatives_cover altA altB s1_partition eA (some 7) combined_eA hr with ⟨_, _, g⟩ | ⟨h, _, _⟩
  · exact g
  · exact absurd h not_condB_eA

/-- Non-vacuity for alternative B. -/
theorem nonvacuous_B : altB.condition eB ∧ combinedPremises altA altB eB ∧ S1.Returns eB (some 9) ∧
    altB.guarantee eB (some 9) := by
  have hr : S1.Returns eB (some 9) := rfl
  refine ⟨condB_eB, combined_eB, hr, ?_⟩
  rcases alternatives_cover altA altB s1_partition eB (some 9) combined_eB hr with ⟨h, _, _⟩ | ⟨_, _, g⟩
  · exact absurd h not_condA_eB
  · exact g

/-- No cross-alternative leakage: under B's condition the combination holds while A's guarantee fails (A's facts
are not derivable from it). -/
theorem leak_free : altB.condition eB ∧ combinedGuarantee altA altB eB (some 9) ∧ ¬ altA.guarantee eB (some 9) := by
  refine ⟨condB_eB, alternatives_sound altA altB eB (some 9) combined_eB rfl, ?_⟩
  show ¬ ((some 9 : Option Nat) = none ∧ (some 9 : Option Nat) ≠ some 0)
  decide

/-- No inferred allocation identity: the combined guarantee holds at an entry whose two readers differ, so nothing
identifies the request's reader with the connection's. -/
theorem no_identity : ∃ e r, combinedPremises altA altB e ∧ S1.Returns e r ∧ combinedGuarantee altA altB e r ∧
    e.requestReader ≠ e.connReader :=
  ⟨eB, some 9, combined_eB, rfl, alternatives_sound altA altB eB (some 9) combined_eB rfl,
   show (none : Option Nat) ≠ some 9 by decide⟩

/-- No implicit discharge of trusted premises: the partition holds, yet an entry exists whose combined premises
fail (the branch's premise is not established by the composition). -/
theorem premises_not_discharged : Partition altA altB ∧ ¬ combinedPremises altA altB ⟨some 1, none, some 0⟩ := by
  refine ⟨s1_partition, fun h => ?_⟩
  have hc : altB.condition ⟨some 1, none, some 0⟩ := show (some 1 : Option Nat) ≠ none by decide
  exact (show ¬ ((some 0 : Option Nat) ≠ some 0) by decide) (h.2 hc)

end CRust.Alternatives
