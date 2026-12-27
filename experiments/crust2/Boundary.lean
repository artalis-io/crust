-- R0 interface only. No decoder, VC generator, proof of translation or accepting path.
namespace Crust2
structure ObjectId where index : Nat deriving DecidableEq
structure AllocationId where index : Nat deriving DecidableEq
structure Lifetime where generation : Nat deriving DecidableEq
structure Address where bits : Nat deriving DecidableEq
structure Owner where
  allocation : AllocationId
  life : Lifetime
  allocator : ObjectId
  extent : Nat
  alignment : Nat
  initializedPrefix : Nat
structure Location where
  root : ObjectId
  offset : Nat
  bytes : Nat
inductive Designation
  | null
  | view (location : Location) (generation : Lifetime) (address : Address)
  | unknown
-- Distinct generations can have the same address.
theorem distinctViews (l : Location) (a : Address) {x y : Lifetime} (h : x ≠ y) :
    Designation.view l x a ≠ Designation.view l y a := by
  intro eq
  cases eq
  exact h rfl

abbrev TypeId := Nat
abbrev NodeId := Nat
inductive Binding
  | parameter (index : Nat)
  | result
  | member (base : Binding) (layout field : Nat)
  | temporary (node : NodeId)
  | old (subject : Binding)
  | constant (ty : TypeId) (value : Int)
inductive Access | shared | exclusive
inductive Predicate
  | typed (subject : Binding) (ty : TypeId)
  | live (subject : Binding) (mode : Access)
  | owns (subject allocator extent : Binding)
  | isNull (subject : Binding)
  | nonNull (subject : Binding)
  | sameObject (before after : Binding)
  | fresh (owner : Binding)
  | retired (entryOwner : Binding)
  | initialized (subject length : Binding)
  | separated (left right : Binding)
  | equal (lhs rhs : Binding)
  | literal (lhs : Binding) (value : Int)
  | atMost (lhs rhs : Binding)
  | unchanged (subject : Binding)
inductive Effect
  | read (place : Binding)
  | write (place : Binding)
  | acquire (allocator size destination : Binding)
  | release (allocator size owner : Binding)
  | transfer (owner destination : Binding)
  | call (declaration : Nat) (args : List Binding)
  | unknown (node : NodeId)
inductive Origin
  | caller (source clause : String)
  | external (declaration contract evidence : String)
  | verified (receipt subject : String)
structure Arm where
  guard : List Predicate
  effects : List Effect
  ensures : List Predicate
structure Contract where
  parameters : List TypeId
  result : TypeId
  borrows : List (Binding × Access)
  owners : List Binding
  requires : List (Predicate × Origin)
  exits : List Arm

-- Interface predicates only. A future adapter must instantiate these relations
-- using exact admitted definitions and prove coverage for that instantiation.
structure Bridge (Source Engine : Type) where
  related : Source → Engine → Prop
  entry : Source → Prop
  start : Engine → Prop
  step : Source → Source → Prop
  simulation : Engine → Engine → Prop
  defined : Source → Prop
  returns : Source → Prop
  closed : Engine → Prop
  post : Source → Prop
def Obligations {S E : Type} (b : Bridge S E) : Prop :=
  (∀ s, b.entry s → ∃ e, b.start e ∧ b.related s e) ∧
  (∀ s e, b.related s e → b.defined s) ∧
  (∀ s e t, b.related s e → b.step s t → ∃ f, b.simulation e f ∧ b.related t f) ∧
  (∀ s e, b.related s e → b.returns s → b.closed e ∧ b.post s)

#print axioms distinctViews
end Crust2
