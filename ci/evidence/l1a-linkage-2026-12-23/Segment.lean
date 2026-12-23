import Review
namespace CRust.ResourceCFG.L1a
open L1
set_option maxRecDepth 8192
set_option maxHeartbeats 6000000
def entry : EntryRecord := {
  root := 0, inst := 3, key := 18, alignment := 8, descriptor := some (3,3)
  child := some ⟨1,2,false⟩, scalars := [(1,4),(2,5)]
  relations := [.le 1 2], exitRelations := [.le 1 2], initialized := some 1
  prefixPreserved := true }
def record : IntegerRecordLayout :=
  ⟨0,32,8,64,[⟨0,8,.owned⟩,⟨8,8,.int L0Link.ty⟩,⟨16,8,.int L0Link.ty⟩,⟨24,8,.descriptor⟩]⟩
def ret (z : Int) := Term.ret (.scalar (.literal ⟨true,32,3⟩ z))
def blocks : List Block := [
  ⟨[.borrow .shared 0 10,.loadValue 11 10 0 1 4,.loadValue 6 10 0 2 5,.finish 10,
     .valueArith false 13 (.const maxSize) (.value 11) 14],
   .compare .gt (.value 9) (.value 13) 6 1⟩,
  ⟨[.valueArith true 15 (.value 11) (.value 9) 16],.compare .gt (.value 15) (.value 6) 2 5⟩,
  ⟨[],.compare .gt (.value 6) (.const (maxSize/2)) 6 3⟩,
  ⟨[.valueScale true 7 (.value 6) 2 17],.resizeChild 1 2 3 6 7 4 6⟩,
  ⟨[.move 2 1,.storeValue 0 0 2 7],.edges [1]⟩,
  ⟨[.copyBytes 1 11 9 15 1,.storeValue 0 0 1 15],ret 0⟩,
  ⟨[],ret (-1)⟩]
def graph : Program := {
  slots := [.owner,.owner,.owner,.allocator,.symbol,.symbol,.extent,.extent,.symbol,
            .extent,.loan,.extent,.facts,.extent,.symbol,.extent,.symbol,.symbol,.symbol]
  shape := some ⟨0,some 3,[1]⟩, blocks, intent := .mutate, sizeBits := some 64
  ownedProjections := [(⟨0,0⟩,1)], integerRecord := some record
  allocatorInstances := [3], literals := [(18,32)]
  entryRecord := some entry, borrowShape := true, receiver := some .exclusive
  providerInputs := [(1,"byte_source"),(2,"size")], factsSlot := some 12
  inputValues := [(2,9,8)], sourceRegions := [(1,2)], sourceDisjoint := [1], sourceUnshared := [1] }
def positive := rowSub (rowConst graph 1) (rowUnit graph 5)
def start := (entryStarts graph).head?.map fun q => {q with store := q.store.set 12 (.facts [positive])}
def advance (q : Option ExecutionPoint) (i : Nat) : Option ExecutionPoint := do
  let ns ← allNextPoints graph (← q)
  ns[i]?
def path (is : List Nat) := is.foldl advance start

def cut := path [1]
def successful := path [1,0,1,0,0]
def forks (is : List Nat) (pcs : List Nat) :=
  (path is).any fun q => (allNextPoints graph q).any fun ns => ns.map (·.pc) == pcs

-- Observe the complete borrower predicate plus the independent
-- generation, cell and initialized-prefix bindings for this cut.
def bound (f : BlockValues) (generation len cap : Nat) (bs : List Nat) : Bool :=
  borrowedExit graph f && f.history.next == generation &&
  decide ((f.history.live 1).map (·.identity) = some (ticket generation)) &&
  f.history.prefixBounds (ticket generation) == some bs &&
  (f.history.live 0).any fun x => x.fields.any fun fields =>
    decide (fields.cells[1]? = some (some (.symbol len))) &&
    decide (fields.cells[2]? = some (some (.symbol cap)))

def atCut (q : Option ExecutionPoint) (n k : Nat) (bs : List Nat) : Bool :=
  q.any fun x => x.pc == 1 && x.definitions.isEmpty && x.invocation == 0 &&
    decide (x.store[2]? = some .empty) &&
    bound ⟨x.store,x.history,x.definitions,0,x.visit,x.pc,x.invocation⟩ n 4 k bs

def checkedReturn (is : List Nat) (z : Int) (len : Nat) : Bool :=
  ((do
    let x ← path is
    let b ← graph.blocks[x.pc]?
    guard (decide (b.term = ret z))
    evaluateEffects graph x b.ops) : Option BlockValues).any fun f => bound f 0 len 5 [len]

def backReady : Bool := atCut successful 1 17 [4,17] &&
  successful.any fun q => decide (q.store[1]? = some (.bytes (some 3) 17 0)) &&
    decide (q.store[7]? = some (.value 17)) && decide (q.store[17]? = some (.range 0 maxSize))

def headReady : Bool := atCut cut 0 5 [4] && cut.any fun q =>
  decide (q.store[1]? = some (.owner (some 3))) && decide (q.store[6]? = some (.value 5)) &&
  [7,15,16,17].all fun k => decide (q.store[k]? = some .empty)

def segment : Bool :=
  forks [] [6,1] && forks [1] [2,5] && forks [1,0] [6,3] &&
  forks [1,0,1] [4,6] && forks [1,0,1,0] [1] &&
  headReady && backReady &&
  checkedReturn [0] (-1) 4 && checkedReturn [1,0,0] (-1) 4 &&
  checkedReturn [1,0,1,1] (-1) 4 && checkedReturn [1,1] 0 16

def context (is : List Nat) : Option GraphArithmetic.Context := do
  let q ← path is
  let some (Binding.facts rs) := q.store[12]? | none
  return pathContext graph q.store rs
