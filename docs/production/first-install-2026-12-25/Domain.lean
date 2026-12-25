import Content
namespace CRust.ResourceCFG.First
open AllocationHistory L1
set_option maxHeartbeats 8000000
set_option maxRecDepth 8192

-- Fragment of the entry relation, indexed by captured allocator and
-- requested K. No inference of physical validity from a store tag.
def incoming (q : ExecutionPoint) (a k : Nat) : Prop :=
  q.store[1]? = some (.owner (some a)) ∧
  q.store[5]? = some (.range k k) ∧
  q.history.live 1 = some ⟨.incoming 1,none,none⟩ ∧
  q.history.installed 1 = some (.incoming 0,⟨0,0⟩,.incoming 1) ∧
  q.history.related 1 = some (.incoming 0,2)

def legacyInput (q : ExecutionPoint) (a k : Nat) : Prop := incoming q a k ∧ 0 < k
theorem zeroDomain : incoming liveZero 3 0 ∧ ¬ legacyInput liveZero 3 0 ∧
    ¬ incoming start 3 0 ∧ ¬ incoming liveZero 2 0 ∧ ¬ incoming liveZero 3 1 := by
  refine ⟨⟨rfl,rfl,rfl,rfl,rfl⟩,fun h => Nat.lt_irrefl _ h.2,?_,?_,?_⟩
  · intro h; cases h.1
  · intro h; cases h.1
  · intro h; cases h.2.1

theorem exportGuard {q a k} (h : incoming q a k) :
    legacyInput q a k ↔ 1 ≤ k := ⟨fun e => e.2,fun pos => ⟨h,pos⟩⟩
theorem positiveDomain : legacyInput {liveZero with store := liveZero.store.set 5 (.range 16 16)} 3 16 :=
  ⟨⟨rfl,rfl,rfl,rfl,rfl⟩,by decide⟩

def fromZero := (success liveZero).get (by decide +kernel)
theorem zeroRetires : fromZero.history.Retired (.incoming 1) ∧
    (fromZero.history.live 1).map LiveAllocation.identity = some (.created 0) ∧
    (step liveZero 1).any (fun u => decide (u.store[1]? = some (.owner (some 3)))) = true := by
  refine ⟨⟨?_,by intro n h; contradiction⟩,rfl,rfl⟩
  intro i a h eq
  have x := congrArg (Option.map LiveAllocation.identity) h
  change _ = some a.identity at x
  rw [eq] at x
  have e : (fromZero.history.live i).map LiveAllocation.identity =
      if i = 0 then some (.incoming 0) else if i = 1 then some (.created 0) else none := by
    cases i with
    | zero => rfl
    | succ i => cases i with
      | zero => rfl
      | succ i => cases i <;> rfl
  rw [e] at x
  split at x
  · contradiction
  · split at x <;> contradiction

theorem wrongExtent : (post 16).live 1 ≠ some ⟨.created 0,none,some ⟨3,32,some 8⟩⟩ ∧
    (post 16).live 1 ≠ some ⟨.created 0,none,some ⟨3,16,some 16⟩⟩ := by constructor <;> intro h <;> rw [(current 16).2.2.2.1] at h <;> cases h

theorem growthContents {l a k m d : Nat} {old new : Bytes}
    (init : l ≤ k) (width : k ≤ maxSize) (growth : plan l a k m = .allocate d)
    (r5 : transfer k d old new) :
    l+a ≤ d ∧ k < d ∧ 0 < d ∧ d ≤ maxSize/2 ∧ new.take l = old.take l := by
  obtain ⟨_,_,amount,more,hi,_⟩ := connects (Nat.le_trans init width) growth
  exact ⟨amount,more,by omega,hi,logical r5 init (Nat.le_of_lt more)⟩
end CRust.ResourceCFG.First
