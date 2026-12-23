import DirectRecord
namespace CRust.ResourceCFG.Fields
open DirectRecord
def NoInts (cs : List (Option CellValue)) : Prop :=
  ∀ (i : Nat) (v : CInt.Val), cs[i]? ≠ some (some (.int v))

theorem empty (n : Nat) : NoInts (List.replicate n none) := by
  intro i v
  rw [List.getElem?_replicate]
  split <;> simp

theorem untouched {cs x} (ok : NoInts cs) (k : Nat)
    (other : ∀ v, x ≠ CellValue.int v) : NoInts (cs.set k (some x)) := by
  intro i v
  rw [List.getElem?_set]
  split
  · split
    · simp [other v]
    · simp
  · exact ok i v

theorem symbols (xs : List (Nat × Slot)) {cs} (ok : NoInts cs) :
    NoInts (xs.foldl (fun acc mk => acc.set mk.1 (some (.symbol mk.2))) cs) := by
  induction xs generalizing cs with
  | nil => exact ok
  | cons a xs ih => exact ih (untouched ok a.1 (by simp))

theorem no_entry_int (e : EntryRecord) (l : IntegerRecordLayout) {r}
    (h : (entryRoot e l).fields = some r) : NoInts r.cells := by
  simp only [entryRoot,LiveAllocation.fields,Option.some.injEq] at h
  subst r
  apply symbols
  cases e.descriptor with
  | none => exact empty _
  | some d => exact untouched (empty _) d.1 (by simp)

theorem no_entry_read {p : ScalarPlace} {e l r} (h : (entryRoot e l).fields = some r) :
    initializedField (fun _ => some r) e.root p = none := by
  have no := no_entry_int e l h p.member
  cases cell : r.cells[p.member]? with
  | none => simp [initializedField,cell,guard]
  | some x =>
    cases x with
    | none => simp [initializedField,cell,guard]
    | some c =>
      cases c with
      | int v => exact absurd cell (no v)
      | _ => simp [initializedField,cell,guard]

/-- Apply the original allocator-independence theorem only to live starts. -/
theorem live_and_null {p : Program} {e : EntryRecord} (he : p.entryRecord = some e)
    (sub : DC1Program p e.root) (a fuel : Nat)
    (nullOK : (nullRootStarts p).all (nullRootInvocation p fuel) = true)
    (scalar : p.voidResult = false) :
    (∀ q ∈ entryStarts p, borrowedScalarProviderInvocation p fuel q =
      checkOutcomes .scalar p [] (fun f _ => borrowedExit p (rebaseFrame e.root e.inst f))
        fuel (rebasePoint e.root a q)) ∧
    (∀ q ∈ nullRootStarts p, (∀ i, q.history.live i = none) ∧ q.history.pending = none ∧
      OutcomePath .scalar p [] (fun _ => True) (fun f _ => f.store.all vacant = true) q) := by
  refine ⟨fun _ h => (dc1_root_allocation_unobservable he sub h a fuel).2,?_⟩
  intro q h
  obtain ⟨noneLive,idle⟩ := nullRootStarts_premise_nothing h
  have ok := nullRootInvocation_sound (List.all_eq_true.mp nullOK q h)
  exact ⟨noneLive,idle,(ok.resolve_left (by simp [scalar])).2⟩

end CRust.ResourceCFG.Fields
