import Install
namespace CRust.ResourceCFG.First
open AllocationHistory
set_option maxHeartbeats 6000000
set_option maxRecDepth 8192

-- Frame theorem over arbitrary histories and destinations. No old live
-- allocation may be hidden by overwriting the destination slot.
theorem freshFrame {h : AllocationHistory} {r c : Slot} {root : LiveAllocation}
    (vac : h.live c = none) (hr : h.live r = some root)
    (u : h.Unique) (b : h.Bounded) (proj : OwnedProjection) (ev : AllocationEvidence) :
    let a := h.fresh c (some ev) (some (r,proj))
    a.Unique ∧ a.Bounded ∧ a.live c = some ⟨.created h.next,none,some ev⟩ ∧
    a.installed c = some (root.identity,proj,.created h.next) ∧
    (∀ i x, h.live i = some x → a.live i = some x ∧ x.identity ≠ .created h.next) ∧
    (∀ name, h.Retired name → a.Retired name) ∧
    (∀ i, i ≠ c → a.installed i = h.installed i ∧ a.related i = h.related i) := by
  refine ⟨unique_fresh u b,fresh_bounded b,?_,?_,?_,fun _ expired => retired_fresh expired,?_⟩
  · change (if c = c then some ⟨.created h.next,none,some ev⟩ else h.live c) = _
    rw [if_pos rfl]
  · simp [fresh,hr]
  · intro j x hx
    have ne : j ≠ c := by rintro rfl; rw [vac] at hx; contradiction
    exact ⟨(fresh_other ne).1.trans hx, fresh_distinct b hx⟩
  · exact fun _ ne => (fresh_other ne).2

def start : ExecutionPoint := ⟨0,0,st .null,emptyH,[],0⟩
theorem completeFork (n : Nat) (pos : 0 < n) :
    allNextPoints (pg n) start =
    some [⟨1,1,st liveB,newH n,[],0⟩,⟨2,1,st .null,emptyH,[],0⟩] := by
  change frameSuccessors (pg n) start create (frame (st .null) emptyH) = _
  unfold frameSuccessors
  rw [firstBranches n pos]
  rfl

theorem positiveOnly : frameTargets (pg 0) (frame (st .null) emptyH) create = none := by decide +kernel

-- Logical inventory after the checked write. A complete case split over
-- slots also excludes owners hidden past the fixed footprint.
theorem inventory (n : Nat) (i : Slot) :
    (post n).live i =
    if i = 0 then some ⟨.incoming 0,some (.record (cells 6)),some ⟨3,576,some 8⟩⟩
    else if i = 1 then some ⟨.created 0,none,some ⟨3,n,some 8⟩⟩ else none := by
  cases i with
  | zero => rfl
  | succ i => cases i <;> rfl

theorem soleOwner (n : Nat) : (post n).Unique ∧ (post n).Bounded ∧
    (∀ i a, (post n).live i = some a → a.identity = .created 0 → i = 1) := by
  refine ⟨?_,?_,?_⟩
  · intro i j a b hi hj eq
    rw [inventory] at hi hj
    split at hi <;> (try split at hi) <;> split at hj <;> (try split at hj) <;> cases hi <;> cases hj <;> simp_all
  · intro i a k hi h
    rw [inventory] at hi
    change k < 1
    split at hi
    · cases hi; contradiction
    · split at hi
      · cases hi; cases h; decide
      · contradiction
  · intro i a hi h
    rw [inventory] at hi
    split at hi
    · cases hi; contradiction
    · split at hi
      · assumption
      · contradiction

theorem unchanged (n : Nat) : (post n).pending = none ∧ (post n).next = 1 ∧
    (∀ i, i ≠ 0 → i ≠ 1 → (post n).live i = emptyH.live i ∧
      (post n).installed i = emptyH.installed i ∧ (post n).related i = emptyH.related i) ∧
    (∀ j, j ≠ 2 → (cells 6).cells[j]? = (cells 5).cells[j]?) := by
  refine ⟨rfl,rfl,?_,?_⟩
  · intro i x y
    cases i with
    | zero => contradiction
    | succ i => cases i with
      | zero => contradiction
      | succ i => exact ⟨rfl,rfl,rfl⟩
  · intro j ne
    cases j with
    | zero => rfl
    | succ j => cases j with
      | zero => rfl
      | succ j => cases j with
        | zero => contradiction
        | succ j => rfl

-- No nonempty byte evidence follows from an allocation. This annotation
-- adds only a zero lower bound, justified by symbol 4's singleton range.
def seed (n : Nat) : AllocationHistory :=
  (post n).withPrefix (fun id => if id = .created 0 then some [4] else (post n).prefixBounds id)

theorem zeroOnly (n : Nat) : (post n).prefixBounds (.created 0) = none ∧
    (st liveB)[4]? = some (.range 0 0) ∧
    (seed n).prefixBounds (.created 0) = some [4] ∧
    (seed n).live = (post n).live ∧ (seed n).related = (post n).related ∧
    (seed n).installed = (post n).installed := by exact ⟨rfl,rfl,rfl,rfl,rfl,rfl⟩

theorem finalFrame (n : Nat) : borrowHoldsReplacing (pg n) (frame (st liveB) (seed n)) = true ∧
    borrowHoldsReplacing (pg n) (frame (st .null) emptyH) = true := by exact ⟨rfl,rfl⟩
end CRust.ResourceCFG.First
