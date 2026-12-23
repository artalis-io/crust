import Link
namespace CRust.ResourceCFG.L1a
open L1
set_option maxHeartbeats 15000000
set_option maxRecDepth 8192

theorem concrete {src n r t} (small : List.length src ≤ 3)
    (trace : L1.Returns sameAddress (ex src) n r t) :
    Run packet sameAddress (ex src) n r t ∧ Post (ex src) n r t := by
  have v := ex_valid src small
  have sep : Apart (ex src) := Or.inl (by simp [ex]; omega)
  have run := (correspondence accepts example_r5 example_disjoint v rfl sep).mpr trace
  exact ⟨run,(sound example_r5 example_disjoint v rfl sep run).2.1⟩

theorem zero_run : Run packet sameAddress (ex []) 0 0 (finish (ex [])) :=
  (concrete (by decide) zero.1).1

theorem one_run : Run packet sameAddress (ex [10]) 1 0 (finish (grow (ex [10]) 100 [42])) :=
  (concrete (by decide) one.1).1

theorem many_run : Run packet sameAddress s0 2 0 (finish s2) ∧
    (finish s2).content = [42,10,11,12] ∧ (finish s2).child = .created 1 :=
  ⟨(concrete (by decide) multiple.1).1,exact_append.1,exact_append.2.2.2.1⟩

theorem null_run : Run packet sameAddress s0 1 (-1) s1 ∧ s1.content = [42] ∧
    s1.cap = 2 ∧ s1.address = s0.address ∧ s1.child ≠ s0.child :=
  ⟨(concrete (by decide) fail_after_growth.1).1,rfl,rfl,no_rollback.1,no_rollback.2.1⟩

theorem no_stale {t} (run : Run packet sameAddress s0 1 (-1) t) :
    t.child ≠ s0.child ∧ t.frame = s0.frame ∧ t.cap > s0.cap ∧ t.content = s0.content := by
  have v : L1.Valid s0 := ex_valid _ (by decide)
  have sep : Apart s0 := Or.inl (by decide)
  have post := (sound example_r5 example_disjoint v rfl sep run).2.1
  have spec := (correspondence run.1 example_r5 example_disjoint v rfl sep).mp run
  have late := later_failure (project_r5 example_r5) example_disjoint v rfl sep spec
  exact ⟨late.2.2.2.1,post.frame,late.1,late.2.2.1⟩

theorem wrong_copy {t} (run : Run packet sameAddress s0 2 0 t) :
    t.content ≠ [42,10,11,99] := by
  have v : L1.Valid s0 := ex_valid _ (by decide)
  have post := (sound example_r5 example_disjoint v rfl (Or.inl (by decide)) run).2.1
  rcases post.result with h|h
  · have := h.1; omega
  · rw [h.2.2.1]; decide

theorem wrong_frame {t} (fr : t.frame.inst ≠ s0.frame.inst) :
    ¬ Run packet sameAddress s0 1 (-1) t := by
  intro run
  exact fr (congrArg Frame.inst (no_stale run).2.1)

theorem false_invariant : ¬ Seen s0 [1,1] := by
  intro h
  exact (by decide : ¬ s0.need ≤ s0.cap) (enough h).2

theorem failed_preservation : ¬ Carry s0 {s1 with cap := 1} := by
  intro h
  exact (by decide : valuation {s1 with cap := 1} 5 ≠ valuation s0 17) h.2.2.1

theorem corrupt_rejected : ¬ PhysicalR5 corrupt ∧ ¬ Carry s0 bad ∧ ¬ Post s0 1 (-1) bad := by
  refine ⟨fun law => bad_trace.2.2.2.2.2 (project_r5 law),?_,bad_trace.2.2.2.2.1⟩
  intro transfer
  exact (by decide : bad.content ≠ s0.content) transfer.2.2.2.2.2

-- The allocator premise is external. Even a checked graph cannot
-- guarantee byte equality for an implementation violating it.
theorem corrupt_counterexample : Run packet corrupt s0 1 (-1) bad := by
  have v : L1.Valid s0 := ex_valid _ (by decide)
  have g : canGrow s0 := ⟨by decide,by decide,by decide⟩
  have w := initialized_is_insufficient.1
  refine ⟨accepts,bad,?_,(exit_iff w).mpr (.null (by decide) (by decide) (by decide))⟩
  exact .repeatCut .initial (dispatch v g) (by unfold corrupt; decide)
    ⟨_,path7,holds7 v g⟩ ⟨_,path8,holds8 v g⟩ part6 ⟨_,path1,holds1 w (by decide)⟩

def noR5 : Packet := { packet with cfg :=
  {graph with entryRecord := some {entry with prefixPreserved := false}} }

theorem missing_r5 : accept noR5 = false := by
  have ne : noR5 ≠ packet := by
    intro h
    have := congrArg (fun p => p.cfg.entryRecord.map EntryRecord.prefixPreserved) h
    exact (by decide : (some false : Option Bool) ≠ some true) this
  simp [accept,ne]

theorem missing_source : accept {packet with cfg := {graph with sourceUnshared := []}} = false := by
  simp only [accept,Bool.and_eq_false_iff,decide_eq_false_iff_not]
  left
  intro h
  have := congrArg (fun p => p.cfg.sourceUnshared) h
  exact (by decide : ([] : List Nat) ≠ [1]) this

theorem stale_slot : accept {packet with clear := [7,15,17]} = false := by
  simp only [accept,Bool.and_eq_false_iff,decide_eq_false_iff_not]
  left
  intro h
  exact (by decide : ([7,15,17] : List Nat) ≠ [7,15,16,17]) (congrArg Packet.clear h)

theorem uncut : (successful.bind (allNextPoints graph)).isSome = false := by kernel_segment
end CRust.ResourceCFG.L1a
