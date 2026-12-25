import Next
open Lean Elab Tactic Meta
open CRust.ResourceCFG
set_option maxHeartbeats 15000000
set_option maxRecDepth 8192
-- Same proved range unfolding as the qualified L1 audit.
elab "exposeFirst" : tactic => liftMetaTactic1 fun g => do
  let names := [``borrowedExit,``exitObligations,``exitRelationHolds,``prefixHolds,``pathEntails,``GraphArithmetic.close]
  let t ← deltaExpand (← g.getType) (fun n => names.contains n || n.toString.endsWith ".discover")
  g.change t
macro "closeFirst" : tactic => `(tactic| (
  exposeFirst
  simp only [L0Link.rangeReduction]
  decide +kernel))
namespace CRust.ResourceCFG.First
theorem firstExit : borrowedExit nextPg (pointFrame first) = true := by closeFirst
theorem emptyExit : borrowedExit nextPg (pointFrame start) = true := by closeFirst
theorem zeroExit : borrowedExit nextPg (pointFrame liveZero) = true := by closeFirst
theorem secondExit : (success first).any (borrowedExit nextPg) = true := by closeFirst
end CRust.ResourceCFG.First
