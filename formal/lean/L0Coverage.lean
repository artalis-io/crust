import L0Generic
namespace CRust.ResourceCFG.L0Link
open L0Loop GraphArithmetic
set_option maxHeartbeats 3000000
set_option maxRecDepth 8192

def expr (x : Nat) := CInt.Expr.two .mul ty (.literal ty x) (.literal ty 2)

/-- Literal specialization selects exactly one target. The symbolic
    execution may have additional successors. -/
def specialized (x y : Nat) := { cfg with blocks :=
  [⟨[],.compare .lt (.const x) (.const y) 1 2⟩,
   ⟨[.defineScalar (expr x)],.edges [0]⟩,
   ⟨[],.ret (.scalar (.literal ty x))⟩] }

theorem cmp_literal {x y : Nat} (hx : x < 2^64) (hy : y < 2^64) : providerCompare (specialized x y) head .lt (.const x) (.const y) =
      some [(decide (x < y),head)] := by
  exact evaluate_literal _ _ (bits := 64) (by omega) (by omega) rfl rfl rfl rfl rfl

theorem literal_target {x y : Nat} (hx : x < 2^64) (hy : y < 2^64) : successors (specialized x y) head
      (.compare .lt (.const x) (.const y) 1 2) = some [⟨if x < y then 1 else 2,head⟩] := by
    have fs : (specialized x y).factsSlot = some 4 := rfl
    simp [successors, compareTargets, compareOutcomes, fs, cmp_literal hx hy]

theorem literal {x y : Nat} (hx : x < 2^64) (hy : y < 2^64) (h i v) :
    allNextPoints (specialized x y) (atPC h i v 0 head) =
      some [atPC h i (v+1) (if x < y then 1 else 2) head] := by
  exact evaluate_block _ _ ⟨head,h,[],0,v,0,i⟩ x y (if x < y then 1 else 2) rfl rfl (literal_target hx hy)

theorem concrete_covered {e : Env} (ok : Valid e) (h i v ns)
    (xs : allNextPoints (specialized (e 0).toNat (e 1).toNat) (atPC h i v 0 head) = some ns)
    (q : ExecutionPoint) (mem : q ∈ ns) :
    ∃ s, edge cfg (atPC h i v 0 head) {q with store := s} ∧ Realizes s e := by
  have valid := ok
  unfold Valid at valid
  rw [literal (by omega) (by omega)] at xs
  cases xs
  obtain rfl := List.mem_singleton.mp mem
  by_cases lt : (e 0).toNat < (e 1).toNat
  · rw [if_pos lt]
    exact ⟨body,(refine_branches ok h i v).1 (by omega)⟩
  · rw [if_neg lt]
    exact ⟨out,(refine_branches ok h i v).2 (by omega)⟩

/-- A proof of coverage, indexed by mathematical iterations. Each segment
    uses real CFG edges. Re-abstraction is a relation between valuations,
    not an executable CFG step. -/
inductive Covered (h : AllocationHistory) (i : Nat) : Nat → Nat → Env → Env → Prop where
  | stop : Realizes head e → edge cfg (atPC h i v 0 head) (atPC h i (v+1) 2 out) →
      Realizes out e → e 1 ≤ e 0 →
      evaluateOutcomeAt .scalar cfg (atPC h i (v+1) 2 out) [] =
        some (⟨out,h,[],1,v+1,2,i⟩,(⟨.literal ty 0,[],⟨ty,0⟩⟩ : ReturnEvidence)) →
      Covered h i v 0 e e
  | step : Realizes head e → edge cfg (atPC h i v 0 head) (atPC h i (v+1) 1 body) →
      Realizes body e → CInt.checked ty (2 * e 0) = some (2 * e 0) →
      edge cfg (atPC h i (v+1) 1 body) (atPC h i (v+2) 0 back) →
      Realizes back (fresh e) → Realizes head (update e) →
      AgreeOff [0] e (update e) → (update e) 0 = (fresh e) 5 →
      Covered h i (v+2) n (update e) u → Covered h i v (n+1) e u

theorem finite_coverage {n e b u} (ok : Valid e) (path : Finite Double.loop n e b u)
    (h i v) : Covered h i v n e u ∧ b = false ∧ u 1 ≤ u 0 ∧ u 1 = e 1 := by
  induction n generalizing e v with
  | zero =>
    cases path with
    | last p =>
      cases p with
      | yes _ rest => cases rest with | write last => cases last
      | no cond rest =>
        cases rest
        simp [Double.guardRow,value,CInt.Affine.dot] at cond
        have ge : u 1 ≤ u 0 := by omega
        obtain ⟨edgeOut,validOut⟩ := (refine_branches ok h i v).2 ge
        exact ⟨.stop (entry_ok ok).2 edgeOut validOut ge (terminal h i _).2,rfl,ge,rfl⟩
  | succ n ih =>
    cases path with
    | more p tail =>
      cases p with
      | no _ rest => cases rest
      | yes cond rest =>
        cases rest with
        | write last =>
          cases last
          simp [Double.guardRow,value,CInt.Affine.dot] at cond
          have lt : e 0 < e 1 := by omega
          obtain ⟨eb,hb⟩ := (refine_branches ok h i v).1 lt
          obtain ⟨freshValid,updated,check⟩ := fresh_ok ok lt
          have eq : value [0,2] e = 2 * e 0 := by simp [value,CInt.Affine.dot]
          rw [eq] at tail
          obtain ⟨more,flag,post,same⟩ := ih updated tail (v+2)
          refine ⟨.step (entry_ok ok).2 eb hb check ⟨_,multiply h i (v+1),by simp⟩
            freshValid (entry_ok updated).2 ?_ rfl more,flag,post,same⟩
          intro j hj
          simp [update,put,show j ≠ 0 from fun eq => hj (by simp [eq])]
end CRust.ResourceCFG.L0Link
