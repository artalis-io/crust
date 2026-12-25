import Inventory
namespace CRust.ResourceCFG.First
open L1 GrowthReview Components

-- The actual W2 projection. No assumed equality of independent results.
def reader : Graph := ⟨.shared,some word,64,8,2,40,1048576⟩
def limit (x : Nat) := if x = 0 then 1048576 else x
theorem pinnedReader : wire reader =
    "loan1 shared u64 64 8 2 40 1048576\nborrow 0 1 read nz reread else checked_int finish 1 frame 0\n" ∧
    valid reader = true := by decide
theorem query {h : InitializedFields} {x : Nat}
    (init : initializedField h 0 ⟨0,2,word⟩ = some ⟨word,x⟩) (width : x ≤ maxSize) :
    Components.run reader none h = some (base none,some ⟨word,limit x⟩) := by
  have fits : CInt.fits word x = true := by
    apply decide_eq_true
    change 0 ≤ (x : Int) ∧ (x : Int) ≤ 18446744073709551615
    unfold maxSize at width
    omega
  have u := selected reader none h word pinnedReader.2 rfl (input word none h 2 init fits)
  by_cases z : x = 0
  · subst x; exact u
  · have nz : (x : Int) ≠ 0 := by omega
    simpa [limit,z,nz] using u

inductive Plan where
  | refuse
  | unchanged
  | allocate (amount : Nat)
  deriving DecidableEq, Repr

-- A proposition-level path partition. No CFG term exists for this plan.
def plan (l a c m : Nat) : Plan :=
  if a > maxSize - l then .refuse
  else if l+a > m then .refuse
  else if l+a ≤ c then .unchanged
  else if request c (l+a) m > maxSize/2 then .refuse
  else .allocate (request c (l+a) m)

theorem unsignedDouble (c : Nat) :
    CInt.convert word ((c : Int)*2) = some (↑((c*2) % (2^64 : Nat)) : Int) := by
  rw [CInt.unsigned_residue (by rfl)]
  simp [CInt.modulus,word]
theorem typedRaw (c : Nat) :
    (if c = 0 then CInt.convert word 4096 else CInt.convert word ((c : Int)*2)) =
      some (↑(raw c) : Int) := by
  by_cases z : c = 0
  · subst c; rfl
  · simp [raw,z,unsignedDouble]

theorem clamp (c n m : Nat) :
    let raised := if raw c < n then n else raw c
    (if raised > m then m else raised) = request c n m := by
  unfold request
  dsimp
  split <;> (try split) <;> (try split) <;> omega

theorem wrapRefused {l a c m : Nat} (branch : c < l+a) (wrap : 2^64 ≤ c*2) :
    plan l a c m = .refuse := by
  unfold plan
  split
  · rfl
  split
  · rfl
  next ok =>
    rw [if_neg (by omega),if_pos (wrapFails wrap branch (by omega))]

theorem allocateIff (l a c m d : Nat) :
    plan l a c m = .allocate d ↔
    a ≤ maxSize - l ∧ l+a ≤ m ∧ c < l+a ∧
    request c (l+a) m ≤ maxSize/2 ∧ request c (l+a) m = d := by
  unfold plan
  by_cases a1 : a > maxSize - l
  · simp [a1, Nat.not_le.mpr a1]
  by_cases a2 : l+a > m
  · simp [a1,a2,Nat.not_le.mpr a2]
  by_cases a3 : l+a ≤ c
  · simp [a1,a2,a3,Nat.not_lt.mpr a3]
  by_cases a4 : request c (l+a) m > maxSize/2
  · simp [a1,a2,a3,a4,Nat.not_le.mpr a4]
  simp [a1,a2,a3,a4,Nat.le_of_not_gt a1,Nat.le_of_not_gt a2,Nat.lt_of_not_ge a3,Nat.le_of_not_gt a4]

theorem connects {l a c m d : Nat} (width : l ≤ maxSize)
    (go : plan l a c m = .allocate d) :
    l+a ≤ maxSize ∧ c*2 < 2^64 ∧ l+a ≤ d ∧ c < d ∧ d ≤ maxSize/2 ∧
    frameTargets (First.pg d) (frame (st .null) emptyH) create =
      some [⟨1,st liveB⟩,⟨2,st .null⟩] := by
  obtain ⟨ha,hm,hc,hd,rfl⟩ := (allocateIff ..).mp go
  obtain ⟨h,pos,le⟩ := reachesAllocator hc hm hd
  exact ⟨addition ha width,h,le,Nat.lt_of_lt_of_le hc le,hd,firstBranches _ pos⟩

theorem concreteWrap :
    CInt.convert word (2^63 * 2) = some 0 ∧
    CInt.binary .mul word ⟨word,2^63⟩ ⟨word,2⟩ = none ∧
    plan 0 (2^63+1) (2^63) maxSize = .refuse := by decide
theorem skipHigh : plan 0 0 (2^63) maxSize = .unchanged := by decide
theorem zeroPlan : plan 0 1 0 16 = .allocate 16 ∧ plan 0 17 16 32 = .allocate 32 := by decide
end CRust.ResourceCFG.First
