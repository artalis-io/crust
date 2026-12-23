import Lean
namespace CRust.ResourceCFG.L0Link
/-- Proof-only reduction of the pinned arithmetic search's Std.Range loop. -/
def unroll {β : Type} (r : Std.Range) (f : Nat → β → Id (ForInStep β)) :
    Nat → Nat → β → β
  | 0, _, b => b
  | n+1, i, b => if i < r.stop then
      match f i b with
      | .done z => z
      | .yield z => unroll r f n (i + r.step) z
    else b

theorem rangeReduction {β : Type} (r : Std.Range) (b : β) (f : Nat → β → Id (ForInStep β)) :
    forIn r b f = unroll r f r.stop r.start b := by
  have aux (n i : Nat) (x : β) (hs : (i - r.start) % r.step = 0)
      (hl : r.start ≤ i) (enough : r.stop ≤ i + n) :
      Std.Range.forIn'.loop (m := Id) r (fun j _ => f j) x i hs hl = unroll r f n i x := by
    induction n generalizing i x with
    | zero =>
      rw [Std.Range.forIn'.loop.eq_1, dif_neg (by omega), unroll]
      rfl
    | succ n ih =>
      rw [Std.Range.forIn'.loop.eq_1, unroll]
      by_cases h : i < r.stop
      · rw [dif_pos h, if_pos h]
        simp only [Id.bind_eq]
        cases f i x with
        | done z => rfl
        | yield z =>
          have := r.step_pos
          apply ih
          omega
      · rw [dif_neg h, if_neg h]
        rfl
  exact aux _ _ _ (by simp) (Nat.le_refl _) (by omega)
end CRust.ResourceCFG.L0Link
