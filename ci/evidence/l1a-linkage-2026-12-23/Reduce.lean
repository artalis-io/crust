import Segment
open Lean Elab Tactic Meta
open CRust.ResourceCFG L1a L0Link
set_option maxHeartbeats 15000000
set_option maxRecDepth 8192
elab "exposeChecks" : tactic => liftMetaTactic1 fun g => do
  let names := [``cut,``successful,``forks,``atCut,``L1a.bound,``checkedReturn,``backReady,``headReady,``path,``advance,``allNextPoints,``evaluateEffects,``frameSuccessors,``frameTargets,
    ``successors,``resizeChildStores,``executeInstruction,``resourceTransition,``apply,``executionHistory,
    ``copyTransition,``copyObligations,``copyChecks,``borrowedExit,``exitObligations,``exitRelationHolds,
    ``prefixHolds,``pathEntails,``GraphArithmetic.close]
  let t ← deltaExpand (← g.getType) (fun n => names.contains n || n.toString.endsWith ".discover")
  g.change t
macro "kernel_segment" : tactic => `(tactic| (
  exposeChecks
  simp only [rangeReduction]
  decide +kernel))
namespace CRust.ResourceCFG.L1a
theorem part0 : forks [] [6,1] = true := by kernel_segment
theorem part1 : forks [1] [2,5] = true := by kernel_segment
theorem part2 : forks [1,0] [6,3] = true := by kernel_segment
theorem part3 : forks [1,0,1] [4,6] = true := by kernel_segment
theorem part4 : forks [1,0,1,0] [1] = true := by kernel_segment
theorem part5 : headReady = true := by kernel_segment
theorem part6 : backReady = true := by kernel_segment
theorem part7 : checkedReturn [0] (-1) 4 = true := by kernel_segment
theorem part8 : checkedReturn [1,0,0] (-1) 4 = true := by kernel_segment
theorem part9 : checkedReturn [1,0,1,1] (-1) 4 = true := by kernel_segment
theorem part10 : checkedReturn [1,1] 0 16 = true := by kernel_segment
theorem admitted : segment = true := by
  simp only [segment,part0,part1,part2,part3,part4,part5,part6,part7,part8,part9,part10,Bool.and_self]
