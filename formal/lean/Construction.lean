import Std

namespace CRust.Construction

-- Logical allocation names are fresh within an execution. A capability for an
-- allocator instance stays stable for the entire allocation lifetime.
structure Allocation where
  identity : Nat
  allocator : Nat
  deriving DecidableEq, Repr

inductive Field
  | uninitialized | null | moved | destroyed | owned (allocation : Allocation)
  deriving DecidableEq, Repr

structure Object where
  parent : Allocation
  child : Field
  deriving DecidableEq, Repr

def vacant : Field → Bool
  | .owned _ => false
  | _ => true

def install (o : Object) (child : Allocation) : Option Object := do
  guard (vacant o.child && o.parent.identity != child.identity)
  return {o with child := .owned child}

def extract (o : Object) : Option (Object × Allocation) :=
  match o.child with
  | .owned child => some ({o with child := .moved}, child)
  | _ => none

-- Return consumed logical allocations in destruction order. The parameter
-- denotes an allocator instance, independent of the spelling of a C function.
def shallow (o : Object) (via : Nat) : Option (List Allocation) := do
  guard (vacant o.child && o.parent.allocator == via)
  return [o.parent]

def deep (o : Object) (parentVia childVia : Nat) : Option (List Allocation) :=
  match o.child with
  | .owned child =>
    if child.allocator == childVia && o.parent.allocator == parentVia then
      some [child, o.parent] else none
  | _ => none

theorem shallow_excludes_installed (p c : Allocation) (via : Nat) :
    shallow ⟨p, .owned c⟩ via = none := by rfl

theorem extract_preserves_identity (p c : Allocation) :
    extract ⟨p, .owned c⟩ = some (⟨p, .moved⟩, c) := rfl

theorem deep_exact (p c : Allocation) :
    deep ⟨p, .owned c⟩ p.allocator c.allocator = some [c, p] := by simp [deep]

theorem deep_excludes_wrong_child (p c : Allocation) (pv cv : Nat)
    (h : c.allocator ≠ cv) : deep ⟨p, .owned c⟩ pv cv = none := by simp [deep, h]

-- One object and one local child owner. Installation transfers the permission
-- out of the source place. Resource identities remain unchanged.
structure Locals where
  object : Object
  localChild : Option Allocation
  deriving DecidableEq, Repr

def active (s : Locals) : List Allocation :=
  s.object.parent :: (match s.object.child with
      | .owned c => [c]
      | _ => []) ++ s.localChild.toList

def moveIn (s : Locals) : Option Locals := do
  let child ← s.localChild
  let object ← install s.object child
  return ⟨object, none⟩

theorem installation_conserves (s : Locals) (t : Locals)
    (ok : moveIn s = some t) : active t = active s ∧ t.localChild = none := by
  obtain ⟨⟨p,f⟩,localChild⟩ := s
  cases localChild with
  | none => simp [moveIn] at ok
  | some c =>
    by_cases same : p.identity = c.identity
    all_goals cases f <;> simp [moveIn, install, vacant, same, guard, bind, Option.bind, pure] at ok
    all_goals subst t; simp [active]

end CRust.Construction
