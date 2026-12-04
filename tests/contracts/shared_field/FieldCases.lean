import ResourceCFG
open CRust.ResourceCFG

private def program : Program := { slots := [.owner, .loan], shape := none, blocks := [] }
private def ty : CInt.Ty := ⟨true, 32, 3⟩
private def left : ScalarPlace := ⟨4, 0, ty⟩
private def right : ScalarPlace := ⟨4, 1, ty⟩
private def live : Store := [.owner none, .loan .shared 0]
private def initialized : InitializedFields :=
  fun backing => if backing == 0 then some ⟨4, [some (.int ⟨ty,19⟩), some (.int ⟨ty,19⟩)]⟩ else none

example : returnSharedField program live initialized 1 left left 0 = some ⟨ty,19⟩ := by decide
example : returnSharedField program live initialized 1 left right 0 = none := by decide
example : returnSharedField program [.empty,.null] (fun _ => none) 1 left left 0 =
    some ⟨ty,0⟩ := by decide
example : loadSharedField program live (fun _ => none) 1 left = none := by decide
example : loadSharedField program [.empty,.loan .shared 0] initialized 1 left = none := by decide
example : loadSharedField program [.owner none,.loan .shared 0,.loan .exclusive 0]
    initialized 1 left = none := by decide
example : apply program live (.access 0 true) = none := by decide
example : loadSharedField program [.owner none,.loan .shared 0,.loan .shared 0]
    initialized 1 left = some ⟨ty,19⟩ := by decide

example : loadSharedField program live (fun _ => some ⟨4, [none, some (.int ⟨ty,19⟩)]⟩) 1 left =
    none := by decide
example : loadSharedField program live (fun _ => some ⟨5, [some (.int ⟨ty,19⟩)]⟩) 1 left =
    none := by decide

-- Concrete caller store. Neither return consumes either reader's permission.
private def repeatedReads : Option Store := do
  let p : Program := { program with slots := [.owner, .loan, .loan] }
  let s ← apply p [.owner none, .empty, .empty] (.borrow .shared 0 1)
  let s ← apply p s (.borrow .shared 0 2)
  let a ← returnSharedField p s initialized 1 left left 0
  let b ← returnSharedField p s initialized 2 left left 0
  guard (a.z == 19 && b.z == a.z)
  let s ← apply p s (.finish 1)
  guard ((apply p s (.access 0 true)).isNone)
  let s ← apply p s (.finish 2)
  apply p s (.access 0 true)

example : repeatedReads = some [.owner none, .empty, .empty] := by decide

-- The argument ordinal, live backing binding and initialized-cell lookup
-- must agree even if another live owner is present.
example : loadSharedField program [.owner none, .owner none, .loan .shared 1]
    initialized 2 left = none := by decide
example : loadSharedField program [.owner none, .empty] initialized 1 left = none := by decide
example : loadSharedField program live initialized 0 left = none := by decide
example : returnSharedField program live initialized 1 left left 0 ≠ some ⟨ty,0⟩ := by decide

private def pre : IncomingField := ⟨1, left, 0⟩
example : (bindFieldArgument program live initialized [0,1] pre).isSome := by decide
example : (bindFieldArgument program live initialized [1,0] pre).isNone := by decide
example : (bindFieldArgument program live initialized [1] pre).isNone := by decide
example : (bindFieldArgument program [.empty,.null] (fun _ => none) [0,1] pre).isSome := by decide
example : (bindFieldArgument program [.empty,.loan .shared 0] initialized [0,1] pre).isNone := by decide

-- Slot reuse can produce the same ownership store with a different allocation
-- and no initializing write. Thus an initialized-field environment cannot be
-- carried across arbitrary caller effects on the strength of Store equality.
private def reallocate : Option Store := do
  let s ← apply program live (.finish 1)
  let s ← apply program s (.destroy 0 none)
  let s ← apply program s (.alloc 0)
  apply program s (.borrow .shared 0 1)

example : reallocate = some live := by decide
example : (reallocate >>= fun s => bindFieldArgument program s (fun _ => none) [0,1] pre).isNone := by decide


private def readBody (arg : CRust.Slot) (slots : List Kind) : Program :=
  { slots, shape := none, blocks := [⟨[.access arg false], .ret .plain⟩] }

-- Infer access from the resource premises of the caller, including permission
-- and backing. The preserved frame can contain arbitrarily many other owners.
private def framedRead (arg : CRust.Slot) (slots : List Kind) (fields : InitializedFields)
    (pre : IncomingField) (backing : CRust.Slot) (value : CInt.Val) :
    ContractProof (readBody arg slots)
      (fun s => SatisfiesField (readBody arg slots) s fields arg pre (.present backing value))
      (fun incoming outgoing e => outgoing = incoming ∧ e = .plain)
      (fun incoming outgoing e => decide (outgoing = incoming ∧ e = .plain)) where
  invariant incoming f := f = ⟨0,incoming⟩ ∧
    SatisfiesField (readBody arg slots) incoming fields arg pre (.present backing value)
  start _ entry := ⟨rfl,entry⟩
  block := by
    intro incoming f h
    obtain ⟨rfl, entry⟩ := h
    cases entry with
    | present _ _ _ readable _ _ _ =>
      simp [execute, readBody, List.foldlM] at readable ⊢
      rw [readable]
      simp [blockPost, readBody, List.foldlM, readable, guard]
