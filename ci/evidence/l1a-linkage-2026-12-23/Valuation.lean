import Contexts
namespace CRust.ResourceCFG.L1a
open GraphArithmetic L1
set_option maxHeartbeats 15000000
set_option maxRecDepth 8192
-- Simultaneous valuation of the symbolic head and the fresh checked results.
def valuation (s : State) : Nat → Int
  | 4 => s.len
  | 5 => s.cap
  | 8 => s.frame.src.length
  | 14 => ↑maxSize - ↑s.len
  | 16 => ↑s.len + ↑s.frame.src.length
  | 17 => 2 * ↑s.cap
  | _ => 0

theorem holds0 {s : State} (v : L1.Valid s) (a : maxSize - s.len < s.frame.src.length) :
    Holds c0 (valuation s) := by
  have p := v.positive
  have u := v.width
  have w := v.sourceWidth
  have l := Nat.le_trans v.size v.bound
  simp only [State.need,maxSize] at *
  intro r hr
  simp only [c0,List.mem_cons,List.mem_nil_iff,or_false] at hr
  rcases hr with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;>
    simp [value,CInt.Affine.dot,valuation,maxSize,r0,r1,r2,r3,r4,r5,r6,r7,r8,r9,r10,r11,r12] <;> omega

theorem holds1 {s : State} (v : L1.Valid s) (a : s.need ≤ maxSize) :
    Holds c1 (valuation s) := by
  have p := v.positive
  have u := v.width
  have w := v.sourceWidth
  have l := Nat.le_trans v.size v.bound
  simp only [State.need,maxSize] at *
  intro r hr
  simp only [c1,List.mem_cons,List.mem_nil_iff,or_false] at hr
  rcases hr with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;>
    simp [value,CInt.Affine.dot,valuation,maxSize,r0,r1,r2,r13,r4,r5,r6,r7,r8,r9,r10,r11,r12] <;> omega

theorem holds2 {s : State} (v : L1.Valid s) (a : s.need ≤ maxSize ∧ s.cap < s.need) :
    Holds c2 (valuation s) := by
  have p := v.positive
  have u := v.width
  have w := v.sourceWidth
  have l := Nat.le_trans v.size v.bound
  simp only [State.need,maxSize] at *
  intro r hr
  simp only [c2,List.mem_cons,List.mem_nil_iff,or_false] at hr
  rcases hr with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;>
    simp [value,CInt.Affine.dot,valuation,maxSize,r0,r1,r2,r13,r14,r15,r16,r4,r5,r6,r7,r8,r9,r10,r11,r17,r18,r12] <;> omega

theorem holds3 {s : State} (v : L1.Valid s) (a : s.need ≤ s.cap) :
    Holds c3 (valuation s) := by
  have p := v.positive
  have u := v.width
  have w := v.sourceWidth
  have l := Nat.le_trans v.size v.bound
  simp only [State.need,maxSize] at *
  intro r hr
  simp only [c3,List.mem_cons,List.mem_nil_iff,or_false] at hr
  rcases hr with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;>
    simp [value,CInt.Affine.dot,valuation,maxSize,r0,r1,r2,r13,r14,r15,r19,r4,r5,r6,r7,r8,r9,r10,r11,r17,r18,r12] <;> omega

theorem holds4 {s : State} (v : L1.Valid s) (a : s.need ≤ maxSize ∧ s.cap < s.need ∧ maxSize / 2 < s.cap) :
    Holds c4 (valuation s) := by
  have p := v.positive
  have u := v.width
  have w := v.sourceWidth
  have l := Nat.le_trans v.size v.bound
  simp only [State.need,maxSize] at *
  intro r hr
  simp only [c4,List.mem_cons,List.mem_nil_iff,or_false] at hr
  rcases hr with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;>
    simp [value,CInt.Affine.dot,valuation,maxSize,r0,r1,r2,r13,r14,r15,r16,r20,r4,r5,r6,r7,r8,r9,r10,r11,r17,r18,r12] <;> omega

theorem holds5 {s : State} (v : L1.Valid s) (a : s.need ≤ maxSize ∧ s.cap < s.need ∧ s.cap ≤ maxSize / 2) :
    Holds c5 (valuation s) := by
  have p := v.positive
  have u := v.width
  have w := v.sourceWidth
  have l := Nat.le_trans v.size v.bound
  simp only [State.need,maxSize] at *
  intro r hr
  simp only [c5,List.mem_cons,List.mem_nil_iff,or_false] at hr
  rcases hr with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;>
    simp [value,CInt.Affine.dot,valuation,maxSize,r0,r1,r2,r13,r14,r15,r16,r21,r4,r5,r6,r7,r8,r9,r10,r11,r17,r18,r12] <;> omega

theorem holds6 {s : State} (v : L1.Valid s) (a : s.need ≤ maxSize ∧ s.cap < s.need ∧ s.cap ≤ maxSize / 2) :
    Holds c6 (valuation s) := by
  have p := v.positive
  have u := v.width
  have w := v.sourceWidth
  have l := Nat.le_trans v.size v.bound
  simp only [State.need,maxSize] at *
  intro r hr
  simp only [c6,List.mem_cons,List.mem_nil_iff,or_false] at hr
  rcases hr with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;>
    simp [value,CInt.Affine.dot,valuation,maxSize,r0,r1,r2,r13,r14,r15,r16,r21,r22,r23,r4,r5,r6,r7,r8,r9,r10,r11,r17,r18,r24,r25,r12] <;> omega

theorem holds7 {s : State} (v : L1.Valid s) (a : s.need ≤ maxSize ∧ s.cap < s.need ∧ s.cap ≤ maxSize / 2) :
    Holds c7 (valuation s) := by
  have p := v.positive
  have u := v.width
  have w := v.sourceWidth
  have l := Nat.le_trans v.size v.bound
  simp only [State.need,maxSize] at *
  intro r hr
  simp only [c7,List.mem_cons,List.mem_nil_iff,or_false] at hr
  rcases hr with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;>
    simp [value,CInt.Affine.dot,valuation,maxSize,r0,r1,r2,r13,r14,r15,r16,r21,r22,r23,r4,r5,r6,r7,r8,r9,r10,r11,r17,r18,r24,r25,r12] <;> omega

theorem holds8 {s : State} (v : L1.Valid s) (a : s.need ≤ maxSize ∧ s.cap < s.need ∧ s.cap ≤ maxSize / 2) :
    Holds c8 (valuation s) := by
  have p := v.positive
  have u := v.width
  have w := v.sourceWidth
  have l := Nat.le_trans v.size v.bound
  simp only [State.need,maxSize] at *
  intro r hr
  simp only [c8,List.mem_cons,List.mem_nil_iff,or_false] at hr
  rcases hr with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;>
    simp [value,CInt.Affine.dot,valuation,maxSize,r0,r1,r2,r13,r14,r15,r16,r21,r22,r23,r4,r5,r6,r7,r8,r9,r10,r11,r17,r18,r24,r25,r12] <;> omega
