import L0Link
namespace CRust.ResourceCFG.L0Link
open L0Loop GraphArithmetic Double
set_option maxHeartbeats 6000000
set_option maxRecDepth 8192
set_option exponentiation.threshold 1024
-- Use the fallback disjunct of the original pathEntails definition. Convert
-- Std.Range to structural recursion by a proved equality before kernel reduction.
macro "production_search" : tactic => `(tactic| (
  apply Bool.or_eq_true_iff.mpr
  right
  unfold GraphArithmetic.close
  exposeSearch
  simp only [rangeReduction]
  decide +kernel))

-- Keep the same meanings as Double, padding every row to the same width.
def nonneg : Row := [0,-1,0]
def low : Row := [0,-2,0]
def high : Row := [-18446744073709551615,2,0]
def entry : Context := [limit, nonneg]
def spec : Spec := ⟨[0],[nonneg]⟩

theorem init_search : pathEntails entry nonneg = true := by production_search
theorem lo_search : pathEntails [guardRow,limit,nonneg] low = true := by production_search
theorem hi_search : pathEntails [guardRow,limit,nonneg] high = true := by production_search
theorem back_search : pathEntails [nonneg] nonneg = true := by production_search
theorem exit_search : pathEntails [negatedGoal guardRow,limit,nonneg] (negatedGoal guardRow) = true := by
  production_search
theorem early_search : pathEntails [guardRow,limit,nonneg] guardRow = true := by production_search
theorem init : establish pathEntails spec entry = true := by
  simpa [establish, spec] using init_search

theorem production : Derives pathEntails spec post (havoc spec entry) loop := by
  apply Derives.test
  · refine Derives.assign (lo := low) (hi := high) (d := [nonneg]) (by decide) ?_ ?_ lo_search hi_search
      ?_ (.back ?_)
    · intro e
      simp [value, CInt.Affine.dot, low, CInt.lower]
      omega
    · intro e
      simp [value, CInt.Affine.dot, high, CInt.upper, CInt.modulus]
      omega
    · intro a ha
      obtain rfl := List.mem_singleton.mp ha
      refine ⟨low, ?_, lo_search⟩
      intro e
      simp [value, CInt.Affine.dot, low, nonneg, put]
      omega
    · simpa [preserve, establish, spec] using back_search
  · apply Derives.done
    intro r hr
    obtain rfl := List.mem_singleton.mp hr
    exact exit_search

theorem early : Derives pathEntails spec shortPost (havoc spec entry) short := by
  apply Derives.test <;> apply Derives.done <;> intro r hr <;> obtain rfl := List.mem_singleton.mp hr
  · exact early_search
  · exact exit_search
end CRust.ResourceCFG.L0Link
