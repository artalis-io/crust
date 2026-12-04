import ResourceCFG
open CRust.ResourceCFG

private def ty : CInt.Ty := ⟨true,32,3⟩
private def place : ScalarPlace := ⟨2,0,ty⟩
private def s : Store := [.owner none, .loan .shared 0]
private def cells : InitializedFields :=
  fun i => if i = 0 then some ⟨2,[some (.int ⟨ty,13⟩),some (.int ⟨ty,13⟩)]⟩ else none
private def h := AllocationHistory.entry s cells
private def stamp : FieldStamp := ⟨.incoming 0,0,place⟩
private def base : Program := {slots := [.owner,.loan],shape := none,blocks := []}

example : readStampedField base s h 1 place stamp = some ⟨ty,13⟩ := by decide
example : readStampedField base s h 1 {place with member := 1} stamp = none := by decide
example : readStampedField base s h 1 place {stamp with allocation := .created 0} = none := by decide

private def reused := do
  let (s,h) ← applyWithHistory base s h (.finish 1)
  let (s,h) ← applyWithHistory base s h (.destroy 0 none)
  let (s,h) ← applyWithHistory base s h (.alloc 0)
  applyWithHistory base s h (.borrow .shared 0 1)

example : reused.map Prod.fst = some s := by decide
example : (reused >>= fun (s,h) => readStampedField base s h 1 place stamp) = none := by decide
example : (reused >>= fun (s,h) =>
    readStampedField base s h 1 place {stamp with allocation := .created 0}) = none := by decide

private def mutated := do
  let (s,h) ← applyWithHistory base s h (.finish 1)
  let (s,h) ← applyWithHistory base s h (.borrow .exclusive 0 1)
  let (s,h) ← applyWithHistory base s h (.access 1 true)
  let (s,h) ← applyWithHistory base s h (.finish 1)
  applyWithHistory base s h (.borrow .shared 0 1)

example : mutated.map Prod.fst = some s := by decide
example : (mutated >>= fun (s,h) => readStampedField base s h 1 place stamp) = none := by decide

private def resize : Program :=
  { base with
    slots := [.owner,.owner,.allocator,.symbol]
    sizeBits := some 32
    literals := [(3,8)] }
private def bytes : Store := [.bytes (some 2) 3 2,.empty,.empty,.empty]
private def resized (policy : FailureEffect) (i : Nat) :=
  successorWithHistory resize bytes (AllocationHistory.entry bytes cells) (.resize 0 1 2 3 policy 4 4) i

example : (resized .preserve 0 >>= fun (_,h) => (h.live 1).map (·.identity)) =
    some (.created 0) := by decide
example : (resized .preserve 0 >>= fun (f,_) => f.store[1]?) = some (.bytes (some 2) 3 2) := by decide
example : (resized .preserve 0 >>= fun (_,h) => h.fieldEnv 1).isNone := by decide
example : (resized .preserve 1 >>= fun (_,h) => (h.live 0).map (·.identity)) =
    some (.incoming 0) := by decide
example : (resized .preserve 1 >>= fun (_,h) => h.fieldEnv 0).isSome := by decide
example : (resized .consume 1 >>= fun (_,h) => h.live 0).isNone := by decide

private def point : ExecutionPoint := ⟨0,9,s,h,[],0⟩
private def graph (expr : CInt.Expr) : Program :=
  { base with
    blocks := [⟨[.readField 1 place],.ret (.scalar expr)⟩]
    scalarSignature := some ⟨[],ty⟩
    }

private def observed := evaluateReturnAt (graph (.input ty 0)) point []
example : observed.map (fun (_,r) => r.value) = some ⟨ty,13⟩ := by decide
example : (observed >>= fun (_,r) =>
    match r.origins with
    | [.instruction load] => match load.origin with
      | .field _ info => some (load.visit,load.pc,load.instruction,info.place.member)
      | _ => none
    | _ => none) = some (9,0,0,0) := by decide
example : (evaluateReturnAt (graph (.input ty 0)) point [⟨ty,13⟩]).isNone := by decide
example : (evaluateReturnAt (graph (.input ty 1)) point []).isNone := by decide
example : (evaluateReturnAt (graph (.cast ⟨false,16,2⟩ (.input ty 0))) point []).isNone := by decide
example : (evaluateReturnAt {(graph (.input ty 0)) with blocks := [⟨[.access 1 false],.ret (.scalar (.input ty 0))⟩]} point []).isNone := by decide

private def scalar := {(graph (.two .add ty (.input ty 0) (.literal ty 1))) with
  scalarSignature := some ⟨[(3,ty)],ty⟩}
example : (evaluateReturnAt scalar point [⟨ty,13⟩]).map (fun (_,r) => r.value) =
    some ⟨ty,14⟩ := by decide
example : (evaluateReturnAt scalar point [⟨ty,2147483647⟩]).isNone := by decide

private def formal : SharedFormal := ⟨0,0,place,32,0⟩
private def two : Store := [.owner none,.loan .shared 0,.loan .shared 0,.owner none]
private def localCall (args : List CRust.Slot) :=
  bindSharedCall base formal two (AllocationHistory.entry two cells) args

-- Both readers can supply formal 0, even when caller slot 0 holds the owner.
-- The other reader and the unrelated owner stay in the renamed frame.
example : (localCall [2]).map (·.localStore) =
    some [.loan .shared 2,.loan .shared 2,.owner none,.owner none] := by decide
example : (localCall [1] >>= fun b => (b.localHistory.live 1).map (·.identity)) =
    some (.incoming 0) := by decide
example : (localCall [0]).isNone := by decide
example : (localCall [3]).isNone := by decide
example : (localCall []).isNone := by decide
example : (reused >>= fun (store,history) => bindSharedCall base formal store history [1]).isNone := by decide

-- The executed definition retains its producer occurrence across the edge.
private def across := { (graph (.input ty 0)) with
  blocks := [⟨[.readField 1 place],.edges [1]⟩,⟨[],.ret (.scalar (.input ty 0))⟩] }
example : (nextPoint across point 0 >>= fun next => evaluateReturnAt across next []).map
    (fun (_,r) => r.value) = some ⟨ty,13⟩ := by decide
example : (evaluateReturnAt (graph (.input ty 0)) {point with visit := 10} [] >>= fun (_,r) =>
    match r.origins with
    | [.instruction load] => some load.visit
    | _ => none) = some 10 := by decide

-- A scalar type and byte prefix are different premises. Generic byte storage
-- cannot supply a typed int member through the abstract-record entry rule.
example : (loadSharedField base [.bytes none 3 8,.loan .shared 0] cells 1 place).isNone := by decide

-- Even a well-typed external observation cannot turn fresh byte storage into
-- an opaque record. A checked subobject operation must establish access.
private def byteReaders : Store :=
  [.bytes (some 2) 3 8, .loan .shared 0, .empty, .empty, .loan .shared 0]
private def byteReaderGraph : Program :=
  { resize with slots := [.owner,.loan,.allocator,.symbol,.loan] }

example : initializedField cells 0 place = some ⟨ty,13⟩ := by decide
example : loadSharedField byteReaderGraph byteReaders cells 1 place = none := by decide
example : permitted byteReaders 0 false = false := by decide
example : (apply byteReaderGraph byteReaders (.finish 1)).map
    (fun s => permitted s 0 false) = some false := by decide
example : (do
    let s ← apply byteReaderGraph byteReaders (.finish 1)
    let s ← apply byteReaderGraph s (.finish 4)
    return permitted s 0 false) = some true := by decide

-- Both original successors retain their own environment. The two definitions
-- have identical type, value and field but different static and dynamic sites.
private def diamond (use : Nat) : Program := {base with
  scalarSignature := some ⟨[],ty⟩
  blocks := [⟨[],.edges [1,2]⟩,⟨[.readField 1 place],.edges [3]⟩,
             ⟨[.readField 1 place],.edges [3]⟩,⟨[],.ret (.scalar (.input ty use))⟩]}
private def branchResult (branch use : Nat) := do
  let p := diamond use
  let selected ← nextPoint p point branch
  let joined ← nextPoint p selected 0
  let (_,r) ← evaluateReturnAt p joined []
  let [.instruction load] := r.origins | none
  return (load.visit,load.pc,load.instruction,r.value.z)

example : branchResult 0 0 = some (10,1,0,13) := by decide
example : branchResult 1 1 = some (10,2,1,13) := by decide
example : branchResult 1 0 = none := by decide
example : branchResult 0 1 = none := by decide

private def copyAfterReuse := {across with blocks := [
  ⟨[.readField 1 place],.edges [1]⟩,
  ⟨[.finish 1,.access 0 true,.destroy 0 none,.alloc 0,.borrow .shared 0 1],
    .ret (.scalar (.input ty 0))⟩]}
private def copyResult := do
  let q ← nextPoint copyAfterReuse point 0
  evaluateReturnAt copyAfterReuse q []
example : copyResult.map (fun (_,r) => r.value.z) = some 13 := by decide
example : (copyResult >>= fun (f,_) => readStampedField copyAfterReuse f.store f.history 1 place stamp) =
    none := by decide
example : (nextPoint across point 0 >>= fun q => evaluateReturnAt across
    {q with invocation := q.invocation + 1} []).isNone := by decide

-- A real allocator outcome creates the target. Its release consumes a prior
-- scalar observation as its size, even though the load is in a predecessor.
private def sizedWire (capacity : String) := String.intercalate "\n" [
  "crust-ir 1","nullable_shared 0 1 2 0 int 32 0 0","size_bits 64",
  "extent_literal 4 " ++ capacity,"slot 0 owner","slot 1 loan","slot 2 owner",
  "slot 3 allocator","slot 4 symbol","block 0","read_field 1 2 0 int 32 0 @1",
  "try_alloc_sized 2 3 4 @2 1 2","block 1","destroy_sized_value 2 3 0 0 @3",
  "return_value 0 0","block 2","return_int 0"]
private def sizedOutcome (capacity : String) (outcome : Nat) := do
  let p ← decodeFunctionGraph (sizedWire capacity)
  let entry : Store := s ++ ([.empty,.empty,.empty] : Store)
  let start : ExecutionPoint := ⟨0,0,entry,AllocationHistory.entry entry cells,[],0⟩
  let targets ← allNextPoints p start
  let q ← targets[outcome]?
  let (f,result) ← evaluateReturnAt p q []
  return (targets.length,f.store,result.value.z,(f.history.live 2).isNone)

#guard sizedOutcome "13" 0 = some (2,s ++ ([.empty,.empty,.empty] : Store),13,true)
#guard sizedOutcome "13" 1 = some (2,s ++ ([.null,.empty,.empty] : Store),0,true)
#guard sizedOutcome "12" 0 = none
#guard (decodeFunctionGraph ((sizedWire "13").replace
    "destroy_sized_value 2 3 0 0" "destroy_sized_value 2 3 1 0")).isNone

-- Both same-valued definitions dominate this exit. A changed operand
-- describes another safe graph but returns a different dynamic origin.
private def repeated (id : Nat) := {base with
  scalarSignature := some ⟨[],ty⟩
  blocks := [⟨[.readField 1 place],.edges [1]⟩,⟨[.readField 1 place],.edges [2]⟩,
             ⟨[],.ret (.scalar (.input ty id))⟩]}
private def producedAt (id : Nat) := do
  let p := repeated id
  let q ← nextPoint p point 0
  let q ← nextPoint p q 0
  let (_,r) ← evaluateReturnAt p q []
  let [.instruction load] := r.origins | none
  return (load.visit,load.pc,r.value.z)
example : producedAt 0 = some (9,0,13) := by decide
example : producedAt 1 = some (10,1,13) := by decide
example : producedAt 2 = none := by decide

-- A repeated block cannot pick up a definition from its previous visit
-- before this visit executes that definition.
private def reentry := {across with blocks := [
  ⟨[.readField 1 place],.edges [0]⟩]}
example : (nextPoint reentry point 0 >>= fun q => do
    let frame ← evaluateEffects reentry q []
    executedOperand frame 0).isNone := by decide

-- Closed single-program layout and allocator-family premises. The initializer
-- is an actual scalar definition executed after successful nullable allocation.
private def memory : Program := {base with
  slots := [.owner,.allocator,.symbol,.loan,.loan], literals := [(2,8)],
  integerRecord := some (IntegerRecordLayout.uniform 2 8 4 4 ty [0,4]), allocatorAlignments := [(1,4)]}

private def allocateFrame (p : Program) (outcome := 0) : Option BlockValues := do
  let empty := List.replicate 5 Binding.empty
  let (f,h) ← successorWithHistory p empty (AllocationHistory.entry empty (fun _ => none))
    (.createSized 0 1 2 0 0) outcome
  return ⟨f.store,h,[],0,0,0,1⟩

private def writeCell (p : Program) (f : BlockValues) (member : Nat) (z : Int) := do
  let g ← executeInstruction p f (.defineScalar (.literal ty z))
  executeInstruction p g (.storeMember 0 {place with member} f.cursor)

private def stored (z : Int) : Option (Store × AllocationName × Int) := do
  let f ← allocateFrame memory
  let g ← writeCell memory f 0 z
  let a ← g.history.live 0
  let v ← initializedField g.history.fieldEnv 0 place
  return (g.store,a.identity,v.z)

example : stored 19 = some ([.bytes (some 1) 2 0,.empty,.empty,.empty,.empty],.created 0,19) := by decide
example : stored 23 = some ([.bytes (some 1) 2 0,.empty,.empty,.empty,.empty],.created 0,23) := by decide

private def siblings : Option (Int × Int × Bool) := do
  let f ← allocateFrame memory
  let ops : List Effect := [
    .defineScalar (.literal ty 19), .storeMember 0 place 0,
    .defineScalar (.literal ty 11), .storeMember 0 {place with member := 1} 2,
    .defineScalar (.literal ty 23), .storeMember 0 place 4,
    .borrow .shared 0 3, .loadMember 3 place, .loadMember 3 {place with member := 1},
    .finish 3, .destroy 0 (some 1)]
  let f ← ops.foldlM (executeInstruction memory) f
  let a ← executedOperand f 7
  let b ← executedOperand f 8
  return (a.value.z,b.value.z,(f.history.live 0).isNone)
example : siblings = some (23,11,true) := by decide

private def writeSucceeds (p : Program) := (allocateFrame p >>= fun f => writeCell p f 0 19).isSome
example : writeSucceeds {memory with allocatorAlignments := []} = false := by decide
example : writeSucceeds {memory with allocatorAlignments := [(1,2)]} = false := by decide
example : writeSucceeds {memory with literals := [(2,4)]} = false := by decide
example : writeSucceeds {memory with integerRecord := some (IntegerRecordLayout.uniform 2 8 4 4 ty [0,0])} = false := by decide
example : (allocateFrame memory 1 >>= fun f => writeCell memory f 0 19).isNone := by decide
example : (allocateFrame memory >>= fun f => executeInstruction memory f (.storeMember 0 place 99)).isNone := by decide
example : (allocateFrame memory >>= fun f => do
  let f ← executeInstruction memory f (.borrow .shared 0 3)
  let f ← executeInstruction memory f (.borrow .shared 0 4)
  let f ← executeInstruction memory f (.finish 3)
  writeCell memory f 0 19).isNone := by decide

-- Typed accesses consume the evidence of the allocation that actually
-- succeeded. These execution graphs share one record declaration environment.
private def receiverMemory := {memory with allocatorAlignments := [], literals := []}

private def transport (extent alignment : Nat) (z : Int) := do
  let allocating := {memory with literals := [(2,extent)], allocatorAlignments := [(1,alignment)]}
  let f ← allocateFrame allocating
  let f ← executeInstruction allocating f (.borrow .exclusive 0 3)
  let f ← executeInstruction receiverMemory f (.defineScalar (.literal ty z))
  let f ← executeInstruction receiverMemory f (.storeMember 3 place 1)
  let a ← f.history.live 0
  let v ← initializedField f.history.fieldEnv 0 place
  return (a.identity,a.evidence,v.z)

example : transport 8 4 23 = some (.created 0,some ⟨1,8,some 4⟩,23) := by decide
example : transport 16 8 (-7) = some (.created 0,some ⟨1,16,some 8⟩,-7) := by decide
example : (transport 4 8 23).isNone := by decide
example : (transport 16 2 23).isNone := by decide
example : (allocateFrame {memory with allocatorAlignments := []} >>= fun f =>
    writeCell memory f 0 23).isNone := by decide
example : (allocateFrame memory >>= fun f => do
    let f ← executeInstruction memory f (.destroy 0 (some 1))
    let poorer := {memory with allocatorAlignments := []}
    let (next,h) ← successorWithHistory poorer f.store f.history (.createSized 0 1 2 0 0) 0
    writeCell memory {f with store := next.store, history := h} 0 23).isNone := by decide

private def memoryGraph : Program := {memory with
  scalarSignature := some ⟨[],ty⟩, blocks := [
    ⟨[],.createSized 0 1 2 1 2⟩,
    ⟨[.defineScalar (.literal ty 19), .storeMember 0 place 0,
      .defineScalar (.literal ty 11), .storeMember 0 {place with member := 1} 2,
      .defineScalar (.literal ty 23), .storeMember 0 place 4,
      .borrow .shared 0 3, .loadMember 3 place, .finish 3, .destroy 0 (some 1)],
      .ret (.scalar (.input ty 7))⟩,
    ⟨[],.ret (.scalar (.literal ty 0))⟩]}
private def startMemory : ExecutionPoint :=
  let empty := List.replicate 5 Binding.empty
  ⟨0,0,empty,AllocationHistory.entry empty (fun _ => none),[],0⟩
example : safeInvocation memoryGraph 4 startMemory = true := by decide
example : safeInvocation {memoryGraph with allocatorAlignments := []} 4 startMemory = false := by decide

private def loadAfterReuse : Option BlockValues := do
  let f ← allocateFrame memory
  let f ← writeCell memory f 0 19
  let f ← executeInstruction memory f (.destroy 0 (some 1))
  let (next,hist) ← successorWithHistory memory f.store f.history (.createSized 0 1 2 0 0) 0
  let f ← executeInstruction memory {f with store := next.store, history := hist} (.borrow .shared 0 3)
  executeInstruction memory f (.loadMember 3 place)
example : loadAfterReuse.isNone := by decide

-- The callee can return a fresh owner with result 1, or null with result 0.
-- Both returns carry an unrelated incoming owner. Skipping cleanup only on
-- failure would satisfy an existential call rule.
private def creatingCallee : Program := {memory with
  scalarSignature := some ⟨[],ty⟩, blocks := [⟨[],.createSized 0 1 2 1 2⟩,
             ⟨[],.ret (.scalar (.literal ty 1))⟩,⟨[],.ret (.scalar (.literal ty 0))⟩]}
private def callStart : ExecutionPoint :=
  let store : Store := [.empty,.empty,.empty,.empty,.empty,.owner none]
  ⟨0,0,store,AllocationHistory.entry store (fun _ => none),[],1⟩

private def cleanupContinuation (skipFailure : Bool) (outgoing : BlockValues) (result : ReturnEvidence) : Bool :=
  let releases : List Effect := if result.value.z == 1 then [.destroy 0 (some 1),.destroy 5 none]
    else if skipFailure then [] else [.destroy 5 none]
  let caller : Program := {creatingCallee with
    slots := memory.slots ++ [Kind.owner], blocks := [⟨releases,.ret (.scalar (.literal ty 0))⟩]}
  safeInvocation caller 1 ⟨0,0,outgoing.store,outgoing.history,[],0⟩

private def framedCallee : Program := {creatingCallee with slots := memory.slots ++ [Kind.owner]}
example : checkContinuations framedCallee [] (cleanupContinuation false) 2 callStart = true := by decide
example : checkContinuations framedCallee [] (cleanupContinuation true) 2 callStart = false := by decide
example : (nextPoint framedCallee callStart 0).any
    (checkContinuations framedCallee [] (cleanupContinuation true) 1) = true := by decide

private def replacementCall (policy expected : FailureEffect) : Bool :=
  let ret (z : Int) := Term.ret (.scalar (.literal ty z))
  let p := {resize with
    scalarSignature := some ⟨[],ty⟩, blocks := [⟨[],.resize 0 1 2 3 policy 1 2⟩,⟨[],ret 1⟩,⟨[],ret 0⟩]}
  let resume := fun (f : BlockValues) (r : ReturnEvidence) =>
    let ops : List Effect := if r.value.z == 1 then [.destroy 1 (some 2)]
      else if expected == .preserve then [.destroy 0 (some 2)] else []
    safeInvocation {p with blocks := [⟨ops,ret 0⟩]} 1 ⟨0,0,f.store,f.history,[],0⟩
  checkContinuations p [] resume 2 ⟨0,0,bytes,AllocationHistory.entry bytes cells,[],1⟩

example : replacementCall .preserve .preserve = true := by decide
example : replacementCall .consume .consume = true := by decide
example : replacementCall .consume .preserve = false := by decide
example : replacementCall .preserve .consume = false := by decide
