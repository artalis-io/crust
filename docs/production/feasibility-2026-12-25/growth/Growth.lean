import L1
namespace CRust.ResourceCFG.GrowthReview
open L1

-- The raw C multiplication is unsigned. The fallback has size_t after conversion.
def raw (c : Nat) := if c = 0 then 4096 else (c * 2) % (2^64)
def request (c n limit : Nat) := min (max (raw c) n) limit

theorem addition {l extra : Nat} (ok : extra ≤ maxSize - l) (width : l ≤ maxSize) :
    l + extra ≤ maxSize := by omega

theorem noGrowth {l extra c : Nat} (skip : l + extra ≤ c) :
    l ≤ c ∧ l + extra ≤ c := by omega

theorem bounds {c n limit : Nat} (growArm : c < n) (allowed : n ≤ limit) :
    0 < request c n limit ∧ c < request c n limit ∧
    n ≤ request c n limit ∧ request c n limit ≤ limit := by
  unfold request
  omega

theorem wrapFails {c n limit : Nat} (wrap : 2^64 ≤ c*2) (growArm : c < n)
    (allowed : n ≤ limit) : maxSize / 2 < request c n limit := by
  have := (bounds growArm allowed).2.1
  unfold maxSize
  omega

theorem reachesAllocator {c n limit : Nat} (growArm : c < n) (allowed : n ≤ limit)
    (last : request c n limit ≤ maxSize / 2) :
    c * 2 < 2^64 ∧ 0 < request c n limit ∧ n ≤ request c n limit := by
  obtain ⟨pos,inc,need,_⟩ := bounds growArm allowed
  unfold maxSize at last
  exact ⟨by omega,pos,need⟩

theorem liveTransfer {s : State} {extra limit addr bytes} {alloc : Success}
    (law : R5 alloc) (v : L1.Valid s) (more : s.cap < s.len + extra)
    (ok : s.len + extra ≤ limit)
    (call : alloc s (request s.cap (s.len + extra) limit) addr bytes) :
    bytes.take s.len = s.content ∧
    s.len ≤ min s.init (request s.cap (s.len + extra) limit) := by
  have inc := (bounds more ok).2.1
  exact ⟨r5_transfer law v call (Nat.le_of_lt inc),
    Nat.le_min.mpr ⟨v.size, Nat.le_trans v.size (Nat.le_trans v.bound (Nat.le_of_lt inc))⟩⟩

theorem nullRefusal {p : Program} {s : Store} {c : Slot} (h : s[c]? = some .null)
    (t a old new : Slot) : resizeChildStores p s c t a old new = none := by
  simp [resizeChildStores,h,ownerInstance]

theorem absentHistory {p : Program} {f : BlockValues} {c : Slot} (h : f.history.live c = none)
    (old : Slot) : resizeChildAdmitted p f c old = false := by
  unfold resizeChildAdmitted resizeChildConditions
  cases p.entryRecord with
  | none => rfl
  | some e =>
    cases hc : e.child with
    | none => simp [hc]
    | some ch => cases hr : f.history.live e.root <;> simp [hc,hr,h]

theorem wrapWitness : raw (2^63) = 0 ∧ request (2^63) (2^63+1) maxSize = 2^63+1 := by decide
theorem emptyClamp : request 0 1 32 = 32 := by decide
theorem nonDoubling : request 8 19 24 = 19 := by decide
end CRust.ResourceCFG.GrowthReview
