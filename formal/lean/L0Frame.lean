import L0Bridge
namespace CRust.ResourceCFG.Cut
open L0Loop GraphArithmetic
set_option maxHeartbeats 3000000
set_option maxRecDepth 8192

-- A second local pointing at the carried column would silently change at
-- projection. Check this separately from vacancy of the fresh symbol.
def Isolated (p : Plan) := ∀ j k, j ≠ p.localSlot →
  p.graph.slots[j]? = some .extent → p.head[j]? = some (.value k) → k ≠ p.column

theorem grow_isolated : Isolated Grow.grow := by
  intro j k other ty cell
  have bound : j < 6 := by obtain ⟨b,_⟩ := List.getElem?_eq_some_iff.mp ty; exact b
  match j with
  | 0 | 1 | 2 | 4 | 5 => simp [Grow.grow,L0Link.head,L0Link.store] at cell other
  | 3 =>
    change some (Binding.value 1) = some (.value k) at cell
    cases cell
    decide
  | j+6 => exact False.elim ((Nat.not_lt.mpr (Nat.le_add_left 6 j)) bound)

theorem framed {p h i v n e f r} (gate : Admitted p) (isolate : Isolated p)
    (input : Holds (pathContext p.graph p.head p.frame) e)
    (run : Runs p h i v n e f r) :
    Linked p h i v n e f r ∧ f.store = p.head ∧
    ∃ final : Env, Active p final ∧ Holds (p.goals f.pc) final ∧
      r.value = ⟨p.ty,final p.column⟩ ∧
      ∀ j k, j ≠ p.localSlot → p.graph.slots[j]? = some .extent →
        p.head[j]? = some (.value k) →
        localSymbol p.graph f.store j = some k ∧ final k = e k := by
  obtain ⟨paths,_,_,fs,last,off,active,val,post,_⟩ := linkage gate input run
  refine ⟨paths,fs,last,active,post,val,?_⟩
  intro j k other ty cell
  have ne := isolate _ _ other ty cell
  exact ⟨by simp [localSymbol,fs,ty,cell],off _ (by simp [ne])⟩

theorem need_unchanged {h i v n e f r} (ok : L0Link.Valid e)
    (run : Runs Grow.grow h i v n e f r) :
    localSymbol Grow.graph f.store 3 = some 1 ∧ e 1 ≤ r.value.z := by
  obtain ⟨rs,slot,real⟩ := (L0Link.entry_ok ok).2
  change some (Binding.facts [L0Link.bound]) = some (.facts rs) at slot
  cases slot
  obtain ⟨_,_,_,_,_,_,frame⟩ := framed Grow.admitted grow_isolated real run
  exact ⟨(frame 3 1 (by decide) rfl rfl).1,(Grow.linked ok run).2.2⟩
end CRust.ResourceCFG.Cut
