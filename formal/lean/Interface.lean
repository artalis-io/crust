namespace CRust.Interface

-- One verified object. The layout witness and callback contract binding are
-- established externally. Nat identifiers stand for validated declarations.
structure Layout where
  enclosing : Nat
  member : Nat
  destructor : Nat
  deriving DecidableEq

structure Tree where
  allocation : Nat
  children : List Nat
  deriving DecidableEq

inductive Permission
  | base
  | borrowed (view : Layout)
  | projected (view : Layout)
  | consumed
  deriving DecidableEq

structure State where
  tree : Tree
  layout : Layout
  installed : Option Nat
  owner : Permission

def install (s : State) (fn : Nat) : Option State :=
  if s.owner = .base ∧ fn = s.layout.destructor then
    some {s with installed := some fn} else none

def project (s : State) (requested : Layout) (consume : Bool) : Option State :=
  if s.owner = .base ∧ s.layout = requested then
    some {s with owner := if consume then .projected requested else .borrowed requested}
  else none

def recover (s : State) (layout : Layout) : Option State :=
  if s.owner = .projected layout ∧ s.layout = layout then some {s with owner := .base}
  else none

def dispatch (s : State) : Option (State × List Nat) :=
  if s.owner = .projected s.layout ∧ s.installed = some s.layout.destructor then
    some ({s with owner := .consumed}, s.tree.children ++ [s.tree.allocation])
  else none

theorem project_preserves_tree (h : project s l mode = some t) : t.tree = s.tree := by
  unfold project at h
  split at h <;> simp_all

  subst t
  rfl

theorem second_projection_denied (h : project s l mode = some t) :
    project t next mode' = none := by
  unfold project at *
  split at h <;> simp_all
  subst t
  cases mode <;> simp

theorem borrow_disables_dispatch (h : project s l false = some t) :
    dispatch t = none := by
  unfold project at h
  split at h <;> simp_all [dispatch]

  subst t
  simp

theorem successful_dispatch_consumes (h : dispatch s = some (t, released)) :
    t.owner = .consumed ∧ released = s.tree.children ++ [s.tree.allocation] := by
  unfold dispatch at h
  split at h <;> simp_all

  obtain ⟨rfl, _⟩ := h
  rfl

end CRust.Interface
