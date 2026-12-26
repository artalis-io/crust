import Path
namespace CRust.ResourceCFG.Symbolic
open First AllocationHistory L1
set_option maxHeartbeats 8000000
set_option maxRecDepth 8192

-- Entry refinements are conditional on the registered pointer domain.
-- A captured extent is tied to symbol 5, never inferred from non-nullness.
def loan := {p with exitRecord := none}
def liveAt (lo hi : Nat) : ExecutionPoint :=
  {live with store := live.store.set 5 (.range lo hi)}
def nullAt := {absent with store := (absent.store.set 4 (.range 0 0)).set 5 (.range 0 0)}
theorem entrySplit : entryStarts loan = [live,absent] ∧
    liveAt 0 maxSize = live ∧ nullAt.history.live 1 = none ∧
    nullAt.store[4]? = some (.range 0 0) ∧ nullAt.store[5]? = some (.range 0 0) :=
  ⟨rfl,rfl,rfl,rfl,rfl⟩
theorem liveSplit {k l : Nat} (width : k ≤ maxSize) (len : l ≤ k) :
    incoming (liveAt k k) 3 k ∧ contains live.store 5 k ∧
    (k = 0 ∧ l = 0 ∨ 1 ≤ k ∧ legacyInput (liveAt k k) 3 k) := by
  have i : incoming (liveAt k k) 3 k := ⟨rfl,rfl,rfl,rfl,rfl⟩
  refine ⟨i,⟨0,maxSize,rfl,by omega,width⟩,?_⟩
  by_cases z : k = 0
  · exact Or.inl ⟨z,by omega⟩
  · exact Or.inr ⟨by omega,i,by omega⟩

-- Additional check before applying an E5+ consumer on a preserved
-- incoming child. All existing checks still required.
def exportOK (q : ExecutionPoint) : Bool :=
  childOutcomeAt loan (pointFrame q) == some .preserve &&
  childPositive loan (pointFrame q) 1 false &&
  borrowChildCurrent loan (pointFrame q) ent &&
  positiveKey loan q.store 5

theorem exportSound {q rows env} (ok : exportOK q = true)
    (prem : ExitPremises loan q.store rows env) : 1 ≤ env 5 := by
  simp only [exportOK,Bool.and_eq_true] at ok
  have h := ok.2
  have r := positiveKey_sound h (by intro n hn; cases hn) prem
  change 1 ≤ GraphArithmetic.value (rowUnit loan 5) env at r
  rw [value_rowUnit env (by decide)] at r
  exact r

theorem exportRange {lo hi k : Nat} (ok : exportOK (liveAt lo hi) = true)
    (sub : lo ≤ k) : legacyInput (liveAt k k) 3 k := by
  simp only [exportOK,Bool.and_eq_true] at ok
  have h := ok.2
  change decide (lo > 0) = true at h
  exact ⟨⟨rfl,rfl,rfl,rfl,rfl⟩,Nat.lt_of_lt_of_le (of_decide_eq_true h) sub⟩

theorem exportTests : childPositive loan (pointFrame live) 1 false = true ∧
    exportOK live = false ∧ exportOK nullAt = false ∧ exportOK (liveAt 0 0) = false ∧
    exportOK (liveAt 1 maxSize) = true ∧ exportOK (liveAt 16 16) = true := by decide +kernel

-- Transport to the accepted live-zero resize projection. The scalar
-- locals are deliberately rebuilt in nextPg's separate register file.
def zeroIn := {liveAt 0 0 with store := (liveAt 0 0).store.set 4 (.range 0 0)}
def setup (q : ExecutionPoint) :=
  {q with store := (((q.store.set 7 (.value 5)).set 10 .empty).set 11 (.value 10))}
theorem zeroGrowth :
    setup zeroIn = liveZero ∧ installed (setup zeroIn) = true ∧
    preserved (setup zeroIn) = true ∧ (First.step (setup zeroIn) 1).map (·.history) = some zeroIn.history ∧
    fromZero.history.Retired (.incoming 1) ∧ second.history.Retired (.created 0) := by
  exact ⟨rfl,zeroSuccess,zeroFailure,failureHistory.2,zeroRetires.1,retired⟩

-- Absence of R5 cannot discharge any live growth content contract.
def contentOK (r5 : Bool) (k d : Nat) (old new : Bytes) := r5 = true ∧ transfer k d old new
theorem needsR5 (k d old new) : ¬ contentOK false k d old new := fun h => by cases h.1
theorem liveContent {l a k m d old new flag}
    (init : l ≤ k) (width : k ≤ maxSize) (h : Reach l a k m d)
    (compliant : contentOK flag k d old new) :
    flag = true ∧ k < d ∧ new.take l = old.take l := by
  obtain ⟨_,more,_,_,eq⟩ := growthContents init width ((reachIff ..).mp h) compliant.2
  exact ⟨compliant.1,more,eq⟩
end CRust.ResourceCFG.Symbolic
