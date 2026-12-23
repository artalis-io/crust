import L0Concrete
namespace CRust.ResourceCFG.L0Link
open L0Loop GraphArithmetic
set_option maxHeartbeats 3000000
set_option maxRecDepth 8192

theorem heads_valid {e q} (ok : Valid e) (path : Head Double.loop e q) :
    Valid q ∧ q 1 = e 1 := by
  induction path with
  | entry => exact ⟨ok,rfl⟩
  | @next a _ _ step ih =>
    cases step with
    | no _ p => cases p
    | yes cond p =>
      cases p with
      | write last =>
        cases last
        simp [Double.guardRow,value,CInt.Affine.dot] at cond
        have eq : value [0,2] a = 2 * a 0 := by simp [value,CInt.Affine.dot]
        rw [eq]
        exact ⟨(fresh_ok ih.1 (by omega)).2.1,ih.2⟩

/-- At every applicable head, the actual concrete comparison has a matching
    symbolic successor. Its concrete multiplication or literal result agrees
    with the value represented at the corresponding abstract point. -/
theorem linked_head {e q} (ok : Valid e) (path : Head Double.loop e q) (h i v) :
    let x := (q 0).toNat
    let y := (q 1).toNat
    let p := specialized x y
    Realizes head q ∧
    (∀ ns, allNextPoints p (atPC h i v 0 head) = some ns → ∀ u ∈ ns,
      ∃ s, edge cfg (atPC h i v 0 head) {u with store := s} ∧ Realizes s q) ∧
    (x < y →
      allNextPoints p (atPC h i (v+1) 1 head) =
        some [⟨0,v+2,head,h,definition x i (v+1),i⟩] ∧
      allNextPoints cfg (atPC h i (v+1) 1 body) = some [atPC h i (v+2) 0 back] ∧
      Realizes back (fresh q) ∧ Realizes head (update q) ∧
      (2 * x : Int) = fresh q 5 ∧ fresh q 5 = update q 0) ∧
    (y ≤ x → ∃ f, ∃ r : ReturnEvidence,
      evaluateOutcomeAt .scalar p (atPC h i (v+1) 2 head) [] = some (f,r) ∧
      f.history = h ∧ f.invocation = i ∧ r.value.z = q 0 ∧ e 1 ≤ r.value.z) := by
  obtain ⟨valid,frame⟩ := heads_valid ok path
  have limits := valid
  unfold Valid at limits
  have hx : (q 0).toNat < 2^64 := by omega
  have cast : ((q 0).toNat : Int) = q 0 := by omega
  refine ⟨(entry_ok valid).2,fun ns xs u mem => concrete_covered valid h i v ns xs u mem,?_,?_⟩
  · intro lt
    obtain ⟨backOK,nextOK,safe⟩ := fresh_ok valid (by omega)
    refine ⟨concrete_product _ _ hx ?_ _ _ _,multiply _ _ _,backOK,(entry_ok nextOK).2,?_,rfl⟩
    · rw [cast]; exact safe
    · rw [cast]; rfl
  · intro ge
    refine ⟨_,_,concrete_exit _ _ hx h i (v+1),rfl,rfl,cast,?_⟩
    change e 1 ≤ ((q 0).toNat : Int)
    omega

theorem final_head {e b u n} (path : Finite Double.loop n e b u) : Head Double.loop e u := by
  have aux : ∀ k a, Head Double.loop e a → Finite Double.loop k a b u → Head Double.loop e u := by
    intro k
    induction k with
    | zero =>
      intro a hd steps
      cases steps with
      | last p =>
        cases p with
        | yes _ r => cases r with | write last => cases last
        | no _ r => cases r; exact hd
    | succ k ih =>
      intro a hd steps
      cases steps with
      | more p rest => exact ih _ (.next hd p) rest
  exact aux n e .entry path

theorem linked_return {e b u n} (ok : Valid e) (path : Finite Double.loop n e b u) (h i v) :
    Covered h i v n e u ∧ Holds (Double.post b) u ∧
    ∃ f, ∃ r : ReturnEvidence,
      evaluateOutcomeAt .scalar (specialized (u 0).toNat (u 1).toNat)
        (atPC h i (v+2*n+1) 2 head) [] = some (f,r) ∧
      f.history = h ∧ f.invocation = i ∧ r.value.z = u 0 ∧ e 1 ≤ r.value.z := by
  obtain ⟨cover,same,ge,post,_⟩ := model_link ok path h i v
  exact ⟨cover,post,(linked_head ok (final_head path) h i (v+2*n)).2.2.2 (by omega)⟩
end CRust.ResourceCFG.L0Link
