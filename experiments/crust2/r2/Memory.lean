import Meaning
namespace Crust2.Link
open CRust.ResourceCFG

-- Typed valuations used by obligations, with no executable heap transition.
-- A stack cell has an activation identity, never an allocator slot.
inductive Datum
  | scalar (value : CInt.Val)
  | null
  | address (view : View)
  | function (declaration : Nat)
  deriving DecidableEq, Repr
inductive Base
  | automatic (activation declaration : Nat)
  | heap (identity : AllocationName)
  deriving DecidableEq, Repr
structure Place where
  base : Base
  offset : Nat
  bytes : Nat
  deriving DecidableEq, Repr
structure Cell where
  value : Option Datum
  mode : CRust.Mode
  typeId : Nat
  deriving DecidableEq, Repr

-- A finite-footprint valuation indexed by distinct, nonoverlapping cells.
-- Absence, uninitialized storage and an initialized null pointer differ.
abbrev Cells := Place → Option Cell
def apart (a b : Place) : Prop :=
  a.base ≠ b.base ∨ a.offset + a.bytes ≤ b.offset ∨ b.offset + b.bytes ≤ a.offset

structure Access where
  place : Place
  before : Cells
  after : Cells
  activation : Nat
  extent : Nat
  fieldType : Nat
  alignBytes : Nat
  input : Datum
  output : Datum

def accessVC (w : World) (v : View) (r : Region) (a : Access) (write : Bool) : Prop :=
  0 < a.place.bytes ∧ a.place.offset + a.place.bytes ≤ a.extent ∧
  0 < a.alignBytes ∧ v.address % a.alignBytes = 0 ∧
  (∀ p c, a.before p = some c → p ≠ a.place → apart p a.place) ∧
  (match a.place.base with
   | .automatic activation _ => activation = a.activation
   | .heap name => v.lifetime = name ∧ a.place.offset = v.offset ∧ a.extent = r.extent ∧
       designates w v r a.place.bytes ∧ permitted w.store v.slot (!write) = true) ∧
  ∃ c, a.before a.place = some c ∧ c.typeId = a.fieldType ∧
    if write then
      c.mode = .exclusive ∧ a.after a.place = some {c with value := some a.input} ∧
      a.output = a.input ∧ ∀ p, p ≠ a.place → a.after p = a.before p
    else c.value = some a.output ∧ a.after = a.before

theorem readInitialized {w v r a} (ok : accessVC w v r a false) :
    ∃ c, a.before a.place = some c ∧ c.value = some a.output := by
  obtain ⟨_,_,_,_,_,_,c,h,_,done⟩ := ok
  exact ⟨c,h,done.1⟩

theorem writeExclusive {w v r a} (ok : accessVC w v r a true) :
    (∃ c, a.before a.place = some c ∧ c.mode = .exclusive) ∧
      ∀ p, p ≠ a.place → a.after p = a.before p := by
  obtain ⟨_,_,_,_,_,_,c,h,_,done⟩ := ok
  exact ⟨⟨c,h,done.1⟩,done.2.2.2⟩

-- A layout projection obligation does not assert initialization or authority.
def projectVC (parent : Place) (a : Access) (offset width : Nat) : Prop :=
  a.place.base = parent.base ∧ a.place.offset = parent.offset + offset ∧
  a.place.bytes = width ∧ 0 < width ∧ offset + width ≤ parent.bytes

-- Only address-preserving pointer casts with a separately bound designation
-- can use this local rule. No authorization to dereference is produced.
def pointerVC (w : World) (a : Access) (r : Region) : Prop :=
  match a.input, a.output with
  | .null, .null => True
  | .scalar z, .null => z.z = 0 ∧ CInt.fits z.ty z.z = true
  | .address src, .address dst => src = dst ∧ designates w src r 0 ∧
      0 < a.alignBytes ∧ src.address % a.alignBytes = 0
  | .function x, .function y => x = y
  | _, _ => False

theorem pointerKeepsLifetime {w a r src dst} (ok : pointerVC w a r)
    (i : a.input = .address src) (o : a.output = .address dst) :
    src.lifetime = dst.lifetime := by
  unfold pointerVC at ok
  rw [i,o] at ok
  exact congrArg View.lifetime ok.1
end Crust2.Link
