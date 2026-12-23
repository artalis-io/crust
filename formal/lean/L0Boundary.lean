import L0Endpoints
namespace CRust.ResourceCFG.L0Link
set_option maxHeartbeats 3000000
set_option maxRecDepth 8192

theorem follow {kind p args allowed post q u}
    (proof : OutcomePath kind p args allowed post q) (e : edge p q u) :
    OutcomePath kind p args allowed post u := by
  obtain ⟨ns,steps,mem⟩ := e
  cases proof with
  | done _ _ _ dead => rw [dead] at steps; contradiction
  | step _ s rest =>
    rw [s] at steps
    cases steps
    obtain rfl := List.mem_singleton.mp mem
    exact rest
  | branches _ s all =>
    rw [s] at steps
    cases steps
    exact all _ mem

theorem stale_stuck (h i v) : allNextPoints cfg (atPC h i v 1 stale) = none := by
  have stop : executeInstruction cfg ⟨stale,h,[],0,v,1,i⟩ op = none := by
    unfold executeInstruction resourceTransition
    rw [stale_refusal]
    rfl
  have eff : evaluateEffects cfg (atPC h i v 1 stale) [op] = none := by
    change (executeInstruction cfg ⟨stale,h,[],0,v,1,i⟩ op >>= fun x => some x) = _
    rw [stop]
    rfl
  have block : cfg.blocks[(atPC h i v 1 stale).pc]? = some ⟨[op],.edges [0]⟩ := rfl
  simp [allNextPoints,block,eff]

/-- More fuel cannot replace abstraction. The uncut model cannot verify
    this fragment even with an arbitrary return predicate. -/
theorem uncut_refuses (h i v fuel resume) :
    checkOutcomes .scalar cfg [] resume fuel (atPC h i v 0 head) = false := by
  cases run : checkOutcomes .scalar cfg [] resume fuel (atPC h i v 0 head) with
  | false => rfl
  | true =>
    have step1 : edge cfg (atPC h i v 0 head) (atPC h i (v+1) 1 body) :=
      ⟨_,branches h i v, by simp⟩
    have step2 : edge cfg (atPC h i (v+1) 1 body) (atPC h i (v+2) 0 back) :=
      ⟨_,multiply h i _, by simp⟩
    have bad := follow (follow (follow (checkOutcomes_sound run) step1) step2) (stale_branch h i _)
    have noReturn : evaluateOutcomeAt .scalar cfg (atPC h i (v+3) 1 stale) [] = none := rfl
    cases bad with
    | done _ s _ _ => rw [noReturn] at s; contradiction
    | step _ s _ => rw [stale_stuck] at s; contradiction
    | branches _ s _ => rw [stale_stuck] at s; contradiction
end CRust.ResourceCFG.L0Link
