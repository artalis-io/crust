import Arithmetic
import Exits
namespace CRust.ResourceCFG.First
open AllocationHistory GrowthReview
set_option maxHeartbeats 6000000
set_option maxRecDepth 8192

-- The raw creation primitive alone is insufficient. Check the descriptor
-- before branching. The first path is fused only through the two stores.
def guarded (n : Nat) := {pg n with blocks :=
  [⟨[.allocatorRequire 3 3],create⟩,⟨[capWrite],.edges [2]⟩,⟨[],.edges []⟩]}
def made (n : Nat) : ExecutionPoint := ⟨1,1,st liveB,newH n,[],0⟩
def refused : ExecutionPoint := ⟨2,1,st .null,emptyH,[],0⟩

theorem concreteFork (n : Nat) (pos : 0 < n) :
    allNextPoints (guarded n) start = some [made n, refused] := by
  change frameSuccessors (guarded n) start create
    ⟨st .null,emptyH,[],1,0,0,0⟩ = _
  have ok : ((guarded n).literals.lookup 6).any (· > 0) = true := by
    change decide (n > 0) = true
    exact decide_eq_true pos
  simp only [frameSuccessors,create,frameTargets,successors,ok]
  rfl

theorem boundCapacity (n : Nat) :
    evaluateEffects (guarded n) (made n) [capWrite] =
    some ⟨st liveB,post n,[],2,1,1,0⟩ := by rfl

theorem descriptorMismatch (n : Nat) :
    allNextPoints (guarded n) {start with store := start.store.set 3 (.designates 42)} = none := by rfl

theorem noOverwrite (n : Nat) : allNextPoints (guarded n) first = none ∧
    allNextPoints (guarded n) liveZero = none := by exact ⟨rfl,rfl⟩

-- A relational theorem, not an accepted graph. The mathematical parameter
-- n indexes a separate projection for each evaluated concrete request.
theorem firstComplete {a m n : Nat} (go : plan 0 a 0 m = .allocate n) :
    0 < n ∧ a ≤ n ∧ n ≤ L1.maxSize / 2 ∧
    allNextPoints (guarded n) start = some [made n,refused] ∧
    refused.history = start.history ∧ refused.store = start.store ∧
    evaluateEffects (guarded n) (made n) [capWrite] =
      some ⟨st liveB,post n,[],2,1,1,0⟩ ∧
    (post n).live 1 = some ⟨.created 0,none,some ⟨3,n,some 8⟩⟩ ∧
    (post n).installed 1 = some (.incoming 0,⟨0,0⟩,.created 0) ∧
    (post n).related 1 = some (.incoming 0,2) ∧ (post n).fieldEnv 0 = some (cells 6) ∧
    (post n).Unique ∧ (post n).Bounded ∧
    (∀ i x, (post n).live i = some x → x.identity = .created 0 → i = 1) ∧
    borrowHoldsReplacing (guarded n) (frame (st liveB) (post n)) = true := by
  obtain ⟨_,_,amount,pos,high,_⟩ := connects (by decide) go
  obtain ⟨mem,rel,inst,ch,_⟩ := current n
  obtain ⟨u,b,unique⟩ := soleOwner n
  exact ⟨pos,by omega,high,concreteFork n pos,rfl,rfl,boundCapacity n,
    ch,inst,rel,mem,u,b,unique,rfl⟩

theorem firstWitness : allNextPoints (guarded 16) start = some [made 16,refused] :=
  (firstComplete zeroPlan.1).2.2.2.1

theorem unrelatedNotExit : borrowHoldsReplacing nextPg (ready 16) = false := by rfl
theorem noUncheckedAdmission : entryComposes (guarded 16) = false ∧
    exportComposes (guarded 16) = false ∧ borrowedExit (guarded 16) (pointFrame first) = false := by
  decide +kernel

-- Current closure's incoming shortcut is valid only in its original
-- positive-entry domain. This is a countermodel to applying it to E5-zero.
theorem positiveShortcut :
    childPositive nextPg (pointFrame liveZero) 1 false = true ∧
    liveZero.store[5]? = some (.range 0 0) ∧
    childOutcomeAt nextPg (pointFrame liveZero) = some .preserve ∧
    childOutcomeAt nextPg (pointFrame start) = some .null := by
  exact ⟨rfl,rfl,rfl,rfl⟩
end CRust.ResourceCFG.First
