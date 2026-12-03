import ResourceCFG
open CRust.ResourceCFG

private def ty : CInt.Ty := ⟨true,32,3⟩
private def first : OwnedProjection := ⟨4,2⟩
private def other : OwnedProjection := ⟨4,7⟩
private def childFormal : ChildFormal := ⟨0,first,6,3⟩
private def caller : Program := {
  slots := [.owner,.owner,.owner,.allocator,.loan,.symbol,.owner,.loan],
  shape := some ⟨0,some 3,[1,2]⟩, blocks := [], sizeBits := some 64,
  ownedProjections := [(other,1),(first,2)], literals := [(5,16)] }
private def callee : Program := { caller with
  shape := none, ownedProjections := [],
  localEntries := [(0,[some (.exclusive,4)])], voidEntries := [0],
  consumedChildren := [(0,childFormal)], literals := [], scalarSignature := some ⟨[],ty⟩,
  blocks := [⟨[.destroy 6 (some 3)],.ret .plain⟩] }

private def allocate (p : Program) (slot : Nat) (f : BlockValues) (field : Option OwnedProjection := none) : Option BlockValues := do
  let (next,h) ← successorWithHistory p f.store f.history (.createSized slot 3 5 0 0 (field.map (0, ·))) 0
  return {f with store := next.store, history := h}
private def owned (bytes : Nat) : Option BlockValues := do
  let s := List.replicate caller.slots.length Binding.empty
  let p := {caller with literals := [(5,bytes)]}
  let f ← allocate p 0 ⟨s,AllocationHistory.entry s (fun _ => none),[],0,0,0,0⟩
  let f ← allocate p 1 f (some other)
  let f ← allocate p 2 f (some first)
  executeInstruction p f (.borrow .exclusive 0 4)
private def bindLocal (provider : Program) (entry : Nat) (args : List CallArgument) (f : BlockValues) (c : Program) :=
  let program := { provider with shape := c.shape, ownedProjections := c.ownedProjections }
  prepareProvider program entry args f
private def release (bytes : Nat) : Bool := Id.run do
  let some f := owned bytes | return false
  let some p := bindLocal callee 0 [.place 4] f caller | return false
  let some b := p.boundChild | return false
  let some code := p.blocks[0]? | return false
  let some out := evaluateEffects p ⟨0,0,f.store,f.history,[],1⟩ code.ops | return false
  return b.child == 2 && b.allocation.extent == bytes && out.store == f.store.set 2 .empty &&
    (out.history.live 2).isNone && (out.history.live 1).map (·.identity) == (f.history.live 1).map (·.identity) &&
    (out.history.live 0).map (·.identity) == (f.history.live 0).map (·.identity) &&
    (executeInstruction p out (.destroy 2 (some 3))).isNone
#guard release 16
#guard release 32

private def rejects (test : Program → BlockValues → Bool) : Bool := (owned 16).any (test caller)
#guard rejects fun c f => (bindLocal callee 0 [.place 7] f c).isNone
#guard rejects fun c f => (bindLocal callee 0 [.place 4] f {c with ownedProjections := [(other,1)]}).isNone
#guard rejects fun c f => (bindLocal callee 0 [.place 4] f {c with ownedProjections := [(other,2),(first,2)]}).isNone
#guard rejects fun c f => (bindLocal callee 0 [.place 4] {f with store := f.store.set 7 (.loan .shared 2)} c).isNone
#guard rejects fun c f => (bindLocal callee 0 [.place 4] {f with store := f.store.set 2 (.loan .shared 1)} c).isNone
#guard rejects fun c f => (bindLocal callee 0 [.place 4] {f with history := f.history.retire 2} c).isNone
#guard rejects fun c f => (bindLocal {callee with blocks := [⟨[.destroy 1 (some 3)],.ret .plain⟩]} 0 [.place 4] f c).isNone
#guard rejects fun c f => (bindLocal {callee with consumedChildren := []} 0 [.place 4] f c).isNone
#guard rejects fun c f => (bindLocal callee 0 [.place 4] f c).any fun p =>
  let recycled := (f.history.retire 2).fresh 2 (some ⟨3,16,none⟩)
  (executeInstruction p {f with history := recycled} (.destroy 2 (some 3))).isNone &&
  (executeInstruction p f (.destroy 1 (some 3))).isNone &&
  (executeInstruction p f (.destroy 0 (some 3))).isNone &&
  (executeInstruction p f (.destroy 2 none)).isNone

#guard rejects fun c f => (prepareProvider callee 0 [.place 4] f c).isNone
#guard rejects fun c f => (bindLocal {callee with blocks := [⟨[],.ret .plain⟩]} 0 [.place 4] f c).isNone
#guard rejects fun c f => (bindLocal callee 0 [.place 4] f c).any fun p =>
  let recycled := (f.history.retire 2).fresh 2 (some ⟨3,16,none⟩)
  (executeInstruction p f (.defineScalar (.literal ty 16))).any fun g =>
    (executeInstruction p g (.destroySized 2 3 f.cursor)).isSome &&
    (executeInstruction p {g with history := recycled} (.destroySized 2 3 f.cursor)).isNone

-- The coordinated declaration table permutation preserves type, extent, family,
-- and bijectivity. The executed allocation destinations remain unchanged.
#guard rejects fun c f => (bindLocal callee 0 [.place 4] f
    {c with ownedProjections := [(first,1),(other,2)]}).isNone
#guard rejects fun c f => (bindLocal callee 0 [.place 4]
    {f with history := f.history.forgetContents} c).isNone
#guard rejects fun c f => (bindLocal callee 0 [.place 4]
    {f with history := (f.history.move 2 6).move 6 2} c).isNone
private def installationOutcomes : Bool := Id.run do
  let s := List.replicate caller.slots.length Binding.empty
  let some f := allocate caller 0 ⟨s,AllocationHistory.entry s (fun _ => none),[],0,0,0,0⟩ | return false
  let term := Term.createSized 2 3 5 0 0 (some (0,first))
  let some (success,h) := successorWithHistory caller f.store f.history term 0 | return false
  let some (failure,k) := successorWithHistory caller f.store f.history term 1 | return false
  return h.installed 2 == some (.created 0,first,.created 1) &&
    k.installed 2 == none && (k.live 2).isNone && failure.store[2]? == some .null &&
    (successorWithHistory caller success.store h term 0).isNone &&
    (successorWithHistory caller f.store f.history (.createSized 2 3 5 0 0 (some (0,other))) 0).isNone
#guard installationOutcomes
