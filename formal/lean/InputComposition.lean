import Std

namespace CRust.InputComposition

/-- The current allocation lifetime is absent exactly for the empty null slot.
Logical byte sequences and C pointer provenance are external to these scalar laws. -/
structure Window where
  allocation : Option Nat
  capacity : Nat
  offset : Nat
  used : Nat
  deferred : Nat
  deriving DecidableEq

def Valid (max : Nat) (w : Window) : Prop :=
  w.offset + w.used ≤ w.capacity ∧ w.capacity ≤ max ∧ w.deferred ≤ w.used ∧
  (w.allocation = none ↔ w.capacity = 0)

def Room (w : Window) (count : Nat) := w.offset + w.used + count ≤ w.capacity

def compact (w : Window) : Window := {w with offset := 0}

def append (w : Window) (count : Nat) : Window := {w with used := w.used + count}

variable {max n cap : Nat} {w : Window}

theorem fast_room (h : Valid max w) (fit : n ≤ w.capacity - w.offset - w.used) :
    Room w n := by
  have hb := h.1
  unfold Room
  omega

theorem compact_preserves (h : Valid max w) : Valid max (compact w) := by
  rcases h with ⟨hb,hmax,hd,hslot⟩
  exact ⟨by simp [compact]; omega,hmax,hd,hslot⟩

theorem compacted_fit (h : Valid max w) (fit : n ≤ w.capacity - w.used) :
    Room (compact w) n := by
  have hb := h.1
  simp [Room, compact]
  omega

/-- A helper success can reuse the original lifetime or install a fresh one.
Its caller always rebinds to the returned owner's base. The helper separately
establishes prefix preservation and the allocator/extent obligations. -/
theorem growth_to_room (h : Valid max w) (extent : w.offset + w.used + n ≤ cap)
    (positive : 0 < cap) (bounded : cap ≤ max) (id : Nat) :
    let out := {w with allocation := some id, capacity := cap}
    Valid max out ∧ Room out n := by
  have hd := h.2.2.1
  exact ⟨⟨by change w.offset + w.used ≤ cap; omega,bounded,hd,by simp; omega⟩,extent⟩

theorem append_to_consume (h : Valid max w) (fit : Room w n) :
    Valid max (append w n) ∧ (append w n).deferred ≤ (append w n).used := by
  rcases h with ⟨hb,hmax,hd,hslot⟩
  unfold Room at fit
  simp only [append, Valid]
  exact ⟨⟨by omega,hmax,by omega,hslot⟩,by omega⟩

theorem positive_copy_has_owner (h : Valid max w) (fit : Room w n) (positive : 0 < n) :
    w.allocation ≠ none := by
  intro gone
  have hz := h.2.2.2.mp gone
  unfold Room at fit
  omega

end CRust.InputComposition
