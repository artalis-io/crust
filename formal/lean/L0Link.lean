import L0RangeProof
import L0Loop
open CRust.ResourceCFG GraphArithmetic
open Lean Elab Tactic Meta
elab "exposeSearch" : tactic => liftMetaTactic1 fun g => do
  let t ← deltaExpand (← g.getType) (fun n => n.toString.endsWith ".discover")
  g.change t
set_option maxHeartbeats 4000000
set_option maxRecDepth 8192
set_option exponentiation.threshold 1024

namespace CRust.ResourceCFG.L0Link
open L0Loop
def ty : CInt.Ty := ⟨false,64,4⟩
def op : Effect := .valueScale true 2 (.value 2) 2 5
def cmp : Term := .compare .lt (.value 2) (.value 3) 1 2
def cfg : Program := { Double.fragment with
  blocks := [⟨[],cmp⟩, ⟨[op], .edges [0]⟩, ⟨[],.ret (.scalar (.literal ty 0))⟩]
  scalarSignature := some ⟨[],ty⟩ }
def bound : Row := [-9223372036854775807,0,1,0,0,0,0]
def taken : Row := [1,1,-1,0,0,0,0]
def leave : Row := [0,-1,1,0,0,0,0]
def maxU : Nat := 18446744073709551615
def store (rs : GraphArithmetic.Context) : Store :=
  [.range 0 maxU, .range 0 maxU, .value 0, .value 1, .facts rs, .empty]
def body := store [bound,taken]
def goal := scaleGoal cfg 64 2 (rowUnit cfg 0)
def rows := pathContext cfg body [bound,taken]

theorem search : pathEntails rows goal = true := by
  apply Bool.or_eq_true_iff.mpr
  right
  change GraphArithmetic.close [[18446744073709551616,-2,0,0,0,0,0],[-9223372036854775807,0,1,0,0,0,0],
    [1,1,-1,0,0,0,0],[0,-1,0,0,0,0,0], [18446744073709551615 * (-1),1,0,0,0,0,0],
    [0,0,-1,0,0,0,0],[-18446744073709551615,0,1,0,0,0,0]] = true
  unfold GraphArithmetic.close
  exposeSearch
  simp only [rangeReduction]
  decide +kernel
end CRust.ResourceCFG.L0Link
