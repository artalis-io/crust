import L0Linked
namespace CRust.ResourceCFG.L0Link
open GraphArithmetic
set_option maxHeartbeats 6000000
set_option maxRecDepth 8192
set_option exponentiation.threshold 1024

/-- Full-width goals over actual facts and range slots, not the small
    arithmetic contexts used for the proof-language derivations. -/
theorem full_init : pathEntails (pathContext cfg head [bound])
    (rowScale (-1) (rowUnit cfg 0)) = true := by production_search

theorem full_preserve : pathEntails (pathContext cfg back ([bound,taken] ++ productRows))
    (rowScale (-1) (rowUnit cfg 5)) = true := by production_search

theorem full_exit : pathEntails (pathContext cfg out [bound,leave])
    (rowSub (rowUnit cfg 1) (rowUnit cfg 0)) = true := by production_search

theorem full_frame : pathEntails (pathContext cfg back ([bound,taken] ++ productRows))
    bound = true := by production_search

theorem missing_bound :
    pathEntails (pathContext cfg (store [taken]) [taken]) goal = false := by
  unfold pathEntails GraphArithmetic.close
  exposeSearch
  simp only [rangeReduction]
  decide +kernel
end CRust.ResourceCFG.L0Link
