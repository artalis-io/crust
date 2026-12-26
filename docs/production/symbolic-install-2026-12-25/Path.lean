import Window
namespace CRust.ResourceCFG.Symbolic
open First AllocationHistory L1 GrowthReview
set_option maxHeartbeats 8000000
set_option maxRecDepth 8192

-- Range projection on the fresh request register. With a facts slot,
-- compareTargets records rows instead. No assertion of interchangeability
-- on arbitrary states or of current whole-program admission.
def ranges := {p with factsSlot := none}
def evaluated := narrowed 0 maxSize
def pos := narrowed 1 maxSize
def high := narrowed (maxSize/2+1) maxSize
theorem refinePositive : compareTargets ranges evaluated.store .gt (.value 7) (.const 0) 3 4 =
    some [⟨3,pos.store⟩,⟨4,(narrowed 0 0).store⟩] := by rfl
theorem refineLimit : compareTargets ranges pos.store .gt (.value 7) (.const (maxSize/2)) 4 0 =
    some [⟨4,high.store⟩,⟨0,before.store⟩] := by rfl
def contains (s : Store) (k n : Nat) := ∃ lo hi, s[k]? = some (.range lo hi) ∧ lo ≤ n ∧ n ≤ hi
theorem fit (lo hi n : Nat) : contains (narrowed lo hi).store 6 n ↔ lo ≤ n ∧ n ≤ hi := by
  change (∃ a b, some (Binding.range lo hi) = some (.range a b) ∧ a ≤ n ∧ n ≤ b) ↔ _
  simp
  constructor
  · rintro ⟨_,_,⟨rfl,rfl⟩,h⟩; exact h
  · exact fun h => ⟨lo,hi,⟨rfl,rfl⟩,h⟩

def Reach (l a c m d : Nat) :=
  a ≤ maxSize - l ∧ l+a ≤ m ∧ c < l+a ∧ d = request c (l+a) m ∧
  ∃ fs, compareTargets ranges pos.store .gt (.value 7) (.const (maxSize/2)) 4 0 = some fs ∧
    ∃ f ∈ fs, f.pc = 0 ∧ contains f.store 6 d
theorem reachIff (l a c m d : Nat) : Reach l a c m d ↔ plan l a c m = .allocate d := by
  rw [allocateIff]
  unfold Reach
  rw [refineLimit]
  simp [before,fit]
  intro x y z
  have b := (bounds z y).1
  omega

theorem wrapExit {l a c m : Nat} (branch : c < l+a) (wrap : 2^64 ≤ c*2)
    (allowed : l+a ≤ m) (width : m ≤ maxSize) :
    plan l a c m = .refuse ∧ (∀ d, ¬ Reach l a c m d) ∧
    contains high.store 6 (request c (l+a) m) ∧
    ¬ contains before.store 6 (request c (l+a) m) := by
  have stop := wrapRefused (m:=m) branch wrap
  have big := wrapFails wrap branch allowed
  have le := (bounds branch allowed).2.2.2
  refine ⟨stop,?_,(fit ..).mpr ⟨big,Nat.le_trans le width⟩,?_⟩
  · intro d h
    have e := (reachIff ..).mp h
    rw [stop] at e
    contradiction
  · exact fun h => Nat.not_le.mpr big ((fit ..).mp h).2

-- Interpretation of a symbolic extent. The concrete evidence record
-- comes from the earlier concrete transition, never a literal in p.
def denotes (f : BlockValues) (d : Nat) :=
  f.store[1]? = some (.bytes (some 3) 6 0) ∧ localSymbol p f.store 7 = some 6 ∧
  contains f.store 6 d ∧ p.allocatorAlignments.lookup 3 = some 8 ∧
  f.history.fieldEnv 0 = some (cells 6) ∧
  f.history.related 1 = some (.incoming 0,2) ∧
  f.history.installed 1 = some (.incoming 0,⟨0,0⟩,.created 0) ∧
  (∀ i, (f.history.live i).map LiveAllocation.identity =
    ((post d).live i).map LiveAllocation.identity) ∧
  (post d).live 1 = some ⟨.created 0,none,some ⟨3,d,some 8⟩⟩

theorem interpreted {d} (ok : 1 ≤ d ∧ d ≤ maxSize/2) : denotes finished d := by
  refine ⟨rfl,rfl,?_,rfl,rfl,rfl,rfl,?_,(current d).2.2.2.1⟩
  · exact (fit ..).mpr ok
  · intro i
    change (sealedH.live i).map LiveAllocation.identity = _
    rw [linear.2.2.2.2.2.1 i,inventory]
    split <;> (try split) <;> rfl

theorem failureFrame : denied.history = absent.history ∧ denied.store[1]? = some .null ∧
    (∀ i, i ≠ 2 → denied.store[i]? = before.store[i]?) ∧
    borrowHoldsReplacing p (pointFrame denied) = true := by
  refine ⟨rfl,rfl,?_,rfl⟩
  intro i ne
  exact List.getElem?_set_ne (Ne.symm ne)

theorem integrated {a m d} (h : Reach 0 a 0 m d) :
    a ≤ d ∧ d ≤ maxSize/2 ∧ allNextPoints p before = some [hold,denied] ∧
    sole hold.history 2 ∧ Completes hold [put,cap] finished ∧
    denotes finished d ∧ sole finished.history 1 ∧
    allNextPoints (guarded d) start = some [made d,First.refused] ∧
    denied.history = First.refused.history := by
  have go := (reachIff ..).mp h
  obtain ⟨x,y,z,b,_⟩ := firstComplete go
  exact ⟨y,z,fork,linear.1,complete,interpreted ⟨x,z⟩,linear.2.2.2,b,rfl⟩
theorem positiveExample : Reach 0 1 0 16 16 ∧ denotes finished 16 :=
  ⟨(reachIff ..).mpr zeroPlan.1,interpreted (by decide)⟩
theorem wrongSymbol : ¬ denotes {finished with store := movedS.set 7 (.value 5)} 16 := by
  intro h; cases h.2.1
theorem impossibleSize : ¬ Reach 0 1 0 16 15 := by rw [reachIff,zeroPlan.1]; decide
end CRust.ResourceCFG.Symbolic
