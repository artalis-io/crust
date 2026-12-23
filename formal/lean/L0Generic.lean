import L0Simulation
namespace CRust.ResourceCFG.L0Link
set_option maxRecDepth 8192
theorem evaluate_literal (p : Program) (s : Store) {x y bits : Nat} (a : (x : Int) < 2^bits) (b : (y : Int) < 2^bits)
    (lhs : operandRow p s (.const x) = some [(x : Int),0,0,0,0,0,0])
    (rhs : operandRow p s (.const y) = some [(y : Int),0,0,0,0,0,0])
    (fs : p.factsSlot = some 4) (facts : s[4]? = some (.facts [bound])) (size : p.sizeBits = some bits) :
    providerCompare p s .lt (.const x) (.const y) = some [(decide (x < y),s)] := by
  simp only [providerCompare,fs,facts,size,lhs,rhs,Option.bind_eq_bind,Option.some_bind]
  rw [if_pos (by decide), decide_eq_true a, decide_eq_true b,
    decide_eq_true (Int.ofNat_nonneg x),decide_eq_true (Int.ofNat_nonneg y)]
  rfl

theorem evaluate_block (p : Program) (q : ExecutionPoint) (f : BlockValues) (x y dest : Nat)
    (block : p.blocks[q.pc]? = some ⟨[],.compare .lt (.const x) (.const y) 1 2⟩)
    (eff : evaluateEffects p q [] = some f)
    (target : successors p f.store (.compare .lt (.const x) (.const y) 1 2) = some [⟨dest,f.store⟩]) :
    allNextPoints p q = some [⟨dest,q.visit+1,f.store,f.history,f.definitions,q.invocation⟩] := by
  simp [allNextPoints,block,eff,frameSuccessors,target]
  <;> rfl
end CRust.ResourceCFG.L0Link
