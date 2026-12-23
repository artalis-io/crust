import L0Link
namespace CRust.ResourceCFG.L0Link
open GraphArithmetic L0Loop
set_option maxHeartbeats 1500000
set_option maxRecDepth 4096
def atPC (h : AllocationHistory) (i v pc : Nat) (s : Store) : ExecutionPoint :=
  ⟨pc,v,s,h,[],i⟩
def head := store [bound]
def out := store [bound,leave]
def productRows : Context := [[0,-2,0,0,0,0,1],[0,2,0,0,0,0,-1]]
def back : Store :=
  [.range 0 maxU, .range 0 maxU, .value 5, .value 1, .facts ([bound,taken] ++ productRows), .range 0 maxU]

theorem branches (h i v) :
    allNextPoints cfg (atPC h i v 0 head) =
      some [atPC h i (v+1) 1 body, atPC h i (v+1) 2 out] := by rfl

theorem apply_ok : apply cfg body op = some back := by
  have ok : pathEntails (pathContext cfg body [bound,taken])
      (scaleGoal cfg 64 2 (rowUnit cfg 0)) = true := search
  simp only [op, apply]
  change (do
    guard (!true || pathEntails (pathContext cfg body [bound,taken]) (scaleGoal cfg 64 2 (rowUnit cfg 0)))
    guard true
    pure back : Option Store) = some back
  rw [ok]
  rfl

theorem instruction (h i v) :
    executeInstruction cfg ⟨body,h,[],0,v,1,i⟩ op =
      some ⟨back,h,[],1,v,1,i⟩ := by
  unfold executeInstruction resourceTransition
  rw [apply_ok]
  rfl

theorem multiply (h i v) :
    allNextPoints cfg (atPC h i v 1 body) = some [atPC h i (v+1) 0 back] := by
  have eff : evaluateEffects cfg (atPC h i v 1 body) [op] =
      some ⟨back,h,[],1,v,1,i⟩ := by
    change (executeInstruction cfg ⟨body,h,[],0,v,1,i⟩ op >>= fun x => some x) = _
    rw [instruction]
    rfl
  change (evaluateEffects cfg (atPC h i v 1 body) [op] >>= frameSuccessors cfg
    (atPC h i v 1 body) (.edges [0])) = _
  rw [eff]
  rfl

theorem terminal (h i v) :
    allNextPoints cfg (atPC h i v 2 out) = none ∧
    evaluateOutcomeAt .scalar cfg (atPC h i v 2 out) [] =
      some (⟨out,h,[],1,v,2,i⟩, (⟨.literal ty 0,[],⟨ty,0⟩⟩ : ReturnEvidence)) := by
  exact ⟨rfl,rfl⟩
end CRust.ResourceCFG.L0Link
