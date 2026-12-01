import Std

namespace CRust.View

-- Positions are mathematical byte offsets; the source layer must prove
-- size_t representability. Each token names its parent, slot and loan epoch.
structure Window where
  owner : Nat
  generation : Nat
  epoch : Nat
  offset : Nat
  length : Nat
  capacity : Nat
  borrowed : Bool
  deriving DecidableEq

structure Slice where
  owner : Nat
  generation : Nat
  epoch : Nat
  start : Nat
  count : Nat
  deriving DecidableEq

def Bounded (w : Window) : Prop := w.offset + w.length ≤ w.capacity

def Valid (w : Window) (v : Slice) : Prop :=
  w.borrowed = true ∧ v.owner = w.owner ∧ v.generation = w.generation ∧
  v.epoch = w.epoch ∧ w.offset ≤ v.start ∧ v.start + v.count ≤ w.offset + w.length

def lendPrefix (w : Window) (n : Nat) : Option (Window × Slice) :=
  if !w.borrowed && decide (w.offset + w.length ≤ w.capacity ∧ n ≤ w.length) then
    some ({w with borrowed := true}, ⟨w.owner,w.generation,w.epoch,w.offset,n⟩)
  else none

def endView (w : Window) : Window := {w with borrowed := false, epoch := w.epoch + 1}

def consumePrefix (w : Window) (n : Nat) : Option Window :=
  if w.borrowed || decide (n > w.length) then none
  else if n = w.length then some {w with offset := 0, length := 0}
  else some {w with offset := w.offset + n, length := w.length - n}

def replaceStorage (w : Window) (capacity : Nat) : Option Window :=
  if w.borrowed || decide (capacity < w.offset + w.length) then none
  else some {w with generation := w.generation + 1, capacity := capacity}

theorem lend_valid (h : lendPrefix w n = some (t,v)) : Valid t v := by
  unfold lendPrefix at h
  split at h
  next hp =>
    simp at hp
    cases h
    simp [Valid, hp]
  next => contradiction

theorem live_view_excludes_change (h : Valid w v) :
    consumePrefix w n = none ∧ replaceStorage w cap = none := by
  simp [consumePrefix, replaceStorage, h.1]

theorem stale_after_reborrow (h : Valid w v)
    (loan : lendPrefix (endView w) n = some (t,fresh)) : ¬ Valid t v := by
  unfold lendPrefix at loan
  split at loan
  next =>
    cases loan
    intro bad
    have a := h.2.2.2.1
    have b := bad.2.2.2.1
    simp [endView] at b
    omega
  next => contradiction

theorem consume_bounded (h : Bounded w) (op : consumePrefix w n = some t) : Bounded t := by
  unfold consumePrefix at op
  split at op
  · contradiction
  · split at op
    · cases op; simp [Bounded]
    · cases op; unfold Bounded at *; simp_all; omega

theorem replacement_retires_generation {v : Slice} {w : Window} (old : v.generation = w.generation)
    (op : replaceStorage w cap = some t) : v.generation ≠ t.generation := by
  unfold replaceStorage at op
  split at op
  · contradiction
  · cases op; simp [old]

example : replaceStorage ⟨1,0,1,0,2,8,false⟩ 8 =
    some ⟨1,1,1,0,2,8,false⟩ := by decide

example : consumePrefix ⟨1,0,1,1,3,8,false⟩ 1 =
    some ⟨1,0,1,2,2,8,false⟩ := by decide

end CRust.View
