import L0Coverage
namespace CRust.ResourceCFG.L0Link
open L0Loop GraphArithmetic
set_option maxHeartbeats 4000000
set_option maxRecDepth 8192
set_option exponentiation.threshold 1024

theorem compact_refusal :
    pathEntails [Double.guardRow,Double.limit,Double.nonneg] Double.high = false := by
  unfold pathEntails GraphArithmetic.close
  exposeSearch
  simp only [rangeReduction]
  decide +kernel

theorem same_meaning (e : Env) :
    value Double.nonneg e = value nonneg e ∧ value Double.high e = value high e ∧
    value Double.low e = value low e := by
  simp [value,CInt.Affine.dot,Double.nonneg,nonneg,Double.high,high,Double.low,low]

/-- Boolean markers only. No claim that a size_t local can be returned
    through the pinned model's register-based return interface. -/
def shortCfg := {cfg with blocks :=
  [⟨[],cmp⟩,⟨[],.ret (.scalar (.literal ty 1))⟩,⟨[],.ret (.scalar (.literal ty 0))⟩]}

theorem early_accept (h i v) :
    checkOutcomes .scalar shortCfg [] (fun f r =>
      (f.pc == 1 && r.value.z == 1) || (f.pc == 2 && r.value.z == 0)) 2 (atPC h i v 0 head) = true := by
  rfl

theorem early_reject (h i v) :
    checkOutcomes .scalar shortCfg [] (fun _ r => r.value.z == 0) 2 (atPC h i v 0 head) = false := by
  rfl

theorem early_link {e b u} (ok : Valid e) (path : Finite Double.short 0 e b u) (h i v) :
    Holds (Double.shortPost b) u ∧
    ∃ pc s f, ∃ r : ReturnEvidence,
      edge shortCfg (atPC h i v 0 head) (atPC h i (v+1) pc s) ∧ Realizes s u ∧
      evaluateOutcomeAt .scalar shortCfg (atPC h i (v+1) pc s) [] = some (f,r) ∧
      r.value.z = (if b then 1 else 0) ∧ f.history = h ∧ f.invocation = i := by
  refine ⟨(model_scalar_cut init early (entry_ok ok).1).2 _ _ _ path,?_⟩
  have edges : allNextPoints shortCfg (atPC h i v 0 head) =
      some [atPC h i (v+1) 1 body,atPC h i (v+1) 2 out] := rfl
  cases path with
  | last p =>
    cases p with
    | yes cond rest =>
      cases rest
      simp [Double.guardRow,value,CInt.Affine.dot] at cond
      exact ⟨1,body,⟨body,h,[],0,v+1,1,i⟩,⟨.literal ty 1,[],⟨ty,1⟩⟩,
        ⟨_,edges,by simp⟩,((refine_branches ok h i v).1 (by omega)).2,rfl,rfl,rfl,rfl⟩
    | no cond rest =>
      cases rest
      simp [Double.guardRow,value,CInt.Affine.dot] at cond
      exact ⟨2,out,⟨out,h,[],0,v+1,2,i⟩,⟨.literal ty 0,[],⟨ty,0⟩⟩,
        ⟨_,edges,by simp⟩,((refine_branches ok h i v).2 (by omega)).2,rfl,rfl,rfl,rfl⟩

theorem model_link {e b u n} (ok : Valid e) (path : Finite Double.loop n e b u) (h i v) :
    Covered h i v n e u ∧ u 1 = e 1 ∧ e 1 ≤ u 0 ∧
    Holds (Double.post b) u ∧
    ∀ q, Head Double.loop e q → Holds (havoc spec entry) q ∧ Safe Double.loop q := by
  obtain ⟨cover,_,post,same⟩ := finite_coverage ok path h i v
  obtain ⟨heads,returns⟩ := model_scalar_cut init production (entry_ok ok).1
  exact ⟨cover,same,same ▸ post,returns _ _ _ path,heads⟩

theorem witnesses (h i v) :
    Covered h i v 0 (Double.start 8) (Double.start 8) ∧
    Covered h i v 1 (Double.start 4) (Double.start 8) ∧
    Covered h i v 3 (Double.start 1) (Double.start 8) :=
  ⟨(model_link (by unfold Valid; decide) Double.steps.1 h i v).1,
   (model_link (by unfold Valid; decide) Double.steps.2.1 h i v).1,
   (model_link (by unfold Valid; decide) Double.steps.2.2 h i v).1⟩

/-- At the next raw iteration the result slot is still occupied.
    This is independent of whether the arithmetic search succeeds. -/
def stale := back.set 4 (.facts ([bound,taken] ++ productRows ++
    compareRows cfg .lt (rowUnit cfg 5) (rowUnit cfg 1)))

theorem stale_branch (h i v) :
    edge cfg (atPC h i v 0 back) (atPC h i (v+1) 1 stale) := by
  refine ⟨[atPC h i (v+1) 1 stale,atPC h i (v+1) 2
    (back.set 4 (.facts ([bound,taken] ++ productRows ++
      compareRows cfg .ge (rowUnit cfg 5) (rowUnit cfg 1))))],rfl,by simp⟩

theorem stale_refusal : apply cfg stale op = none := by
  have fs : cfg.factsSlot = some 4 := rfl
  have row : stale[4]? = some (.facts ([bound,taken] ++ productRows ++
    compareRows cfg .lt (rowUnit cfg 5) (rowUnit cfg 1))) := rfl
  have size : cfg.sizeBits = some 64 := rfl
  have operand : operandRow cfg stale (.value 2) = some (rowUnit cfg 5) := rfl
  have occupied : (stale[5]? == some Binding.empty) = false := rfl
  simp only [op,apply,fs,row,size,operand,Option.bind_eq_bind,Option.some_bind,occupied,
    Bool.and_false, Bool.false_and]
  simp [guard]
end CRust.ResourceCFG.L0Link
