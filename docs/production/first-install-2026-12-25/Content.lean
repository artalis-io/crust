import Composition
namespace CRust.ResourceCFG.First
open AllocationHistory L1
set_option maxHeartbeats 12000000
set_option maxRecDepth 8192

-- Conditional external R5 on a successful call, including an old
-- extent of zero. Tail entries are arbitrary completions, never reads.
def transfer (k d : Nat) (old new : Bytes) : Prop :=
  old.length = k ∧ new.length = d ∧ new.take (min k d) = old.take (min k d)

theorem logical {k d l : Nat} {old new : Bytes} (law : transfer k d old new)
    (init : l ≤ k) (g : k ≤ d) : new.take l = old.take l := by
  have h := congrArg (List.take l) law.2.2
  rw [List.take_take,List.take_take,Nat.min_eq_left g,Nat.min_eq_left init] at h
  exact h

theorem badCopy : ([7] : Bytes).length = 1 ∧ ([9,0] : Bytes).length = 2 ∧
    ¬ transfer 1 2 [7] [9,0] ∧ ([9,0] : Bytes).take 1 ≠ [7] := by
  unfold transfer
  decide +kernel

theorem goodCopy : transfer 1 2 [7] [7,9] ∧ transfer 0 2 [] [8,9] := by
  unfold transfer
  decide +kernel

def second := (success first).get (by decide +kernel)
theorem secondSlots (i : Nat) : (second.history.live i).map LiveAllocation.identity =
    if i = 0 then some (.incoming 0) else if i = 1 then some (.created 1) else none := by
  cases i with
  | zero => rfl
  | succ i => cases i with
    | zero => rfl
    | succ i => cases i <;> rfl

theorem retired : second.history.Retired (.created 0) := by
  constructor
  · intro i a h eq
    have e := secondSlots i
    rw [h] at e
    change some a.identity = _ at e
    rw [eq] at e
    split at e
    · contradiction
    · split at e <;> contradiction
  · intro n h
    cases h
    change 0 < 2
    decide

-- Addresses are external observations. The CFG indexes lifetimes,
-- not numerical addresses. Even equal aligned observations cannot
-- revive a retired ticket.
def located (h : AllocationHistory) (addr : Nat) :=
  (h.live 1).map (fun a => (addr,a.identity))
theorem reuse : 4096 % 8 = 0 ∧
    located first.history 4096 = some (4096,.created 0) ∧
    located second.history 4096 = some (4096,.created 1) ∧
    second.history.Retired (.created 0) := by exact ⟨rfl,rfl,rfl,retired⟩

theorem failureHistory : (step first 1).map (·.history) = some first.history ∧
    (step liveZero 1).map (·.history) = some liveZero.history := by exact ⟨rfl,rfl⟩
end CRust.ResourceCFG.First
