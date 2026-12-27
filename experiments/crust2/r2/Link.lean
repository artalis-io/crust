import ResourceCFG
namespace Crust2.Link
open CRust.ResourceCFG
set_option maxRecDepth 8192
set_option maxHeartbeats 6000000

-- A projection of a checked R1 occurrence. Full types, operands, source span,
-- layout and edges stay in the immutable unit and tree referenced by this key.
structure Site where
  node : Nat
  kind : String
  op : String
  effect : String
  inputs : List Nat
  edges : List Int
  domain : String
  decl : String
  literal : String
  deriving DecidableEq, BEq, Repr

-- A label never discharges its own predicate. Unknown calls have no adapter.
def localGoals (x : Site) : List String :=
  if x.kind == "CallExpr" then
    match x.effect with
    | "acquire" => ["instance","size","alignment","success-fresh","failure-frame","exclusive-owner"]
    | "release" => ["instance","base","current-owner","exact-size","no-loan","retirement","null-arm"]
    | _ => ["unresolved-effect"]
  else if x.effect == "loop" || x.effect == "unknown" then ["unresolved-effect"]
  else if x.kind == "FunctionDecl" then ["domain","parameter-binding","nonvacuity"]
  else if x.kind == "ParmVarDecl" then ["adjusted-type"]
  else if x.kind == "VarDecl" then ["local-lifetime","initializer"]
  else if x.kind == "ReturnStmt" then ["result","ownership-balance","frame","postcondition"]
  else if x.kind == "IfStmt" then ["truth","branch-coverage"]
  else if x.kind == "MemberExpr" then ["designation","live","layout","footprint"]
  else if x.kind == "DeclRefExpr" then ["declaration"]
  else if x.kind == "IntegerLiteral" then ["representable"]
  else if x.kind == "UnaryExprOrTypeTraitExpr" && x.effect == "sizeof" then ["static-size","unevaluated"]
  else if x.kind == "ImplicitCastExpr" || x.kind == "CStyleCastExpr" then
    if x.effect == "read" then ["live","permission","initialized","read-type","noninterference"]
    else ["conversion","provenance"]
  else if x.kind == "CompoundAssignOperator" then ["load","promotion","defined-operation","conversion","store","frame"]
  else if x.kind == "BinaryOperator" then
    if x.op == "=" then ["destination","exclusive","conversion","store","frame"]
    else if x.op == "&&" || x.op == "||" then ["truth","lazy-coverage"]
    else ["promotion","defined-operation","result-type"]
  else if x.kind == "UnaryOperator" then
    if x.op == "&" || x.op == "*" then ["designation","bounds","lifetime"]
    else ["promotion","defined-operation"]
  else if ["CompoundStmt","DeclStmt","ParenExpr","BreakStmt","ContinueStmt"].contains x.kind then ["sequencing"]
  else ["unresolved-effect"]

def generate (x : Site) : List String :=
  ["origin","typed-operands","evaluation-context"] ++
    (if x.edges.isEmpty then [] else ["successors"]) ++ localGoals x

def recorded (actual submitted : Site) (goals : List String) : Bool :=
  decide (actual = submitted ∧ goals = generate actual)

theorem exactRecord {a b gs} (ok : recorded a b gs = true) :
    a = b ∧ gs = generate a := of_decide_eq_true ok

theorem unknownBlocks (x : Site) (call : x.kind = "CallExpr")
    (unknown : x.effect ≠ "acquire") (other : x.effect ≠ "release") :
    "unresolved-effect" ∈ generate x := by
  have h : localGoals x = ["unresolved-effect"] := by
    unfold localGoals
    rw [if_pos (by simp [call])]
    split <;> simp_all
  simp [generate,h]

-- Provider references are requests for evidence, never authority.
inductive Provider | unresolved | external (identity : String) | verified (receipt : String)
def prerequisites (p : Provider) (required supplied : List String) : Bool :=
  match p with
  | .unresolved => false
  | .external key | .verified key =>
    !key.isEmpty && !required.isEmpty && required.all fun r => !r.isEmpty && supplied.contains r

-- Checked relation for the post-promotion signed int fragment.
def i32 : CInt.Ty := ⟨true,32,3⟩
def u64 : CInt.Ty := ⟨false,64,4⟩
def signed (op : CInt.Op) (x y : Int) : Option Int := do
  let a ← CInt.checked i32 x
  let b ← CInt.checked i32 y
  CInt.binary op i32 ⟨i32,a⟩ ⟨i32,b⟩

def guardedAssign (op : CInt.Op) (x limit assigned : Int) : Option Int := do
  let c ← signed op x limit
  CInt.checked i32 (if c == 0 then x else assigned)

theorem checkedResult {op x y z v} (h : guardedAssign op x y z = some v) :
    CInt.lower i32 ≤ v ∧ v ≤ CInt.upper i32 := by
  unfold guardedAssign at h
  obtain ⟨_,_,h⟩ := Option.bind_eq_some.mp h
  exact (CInt.checked_exact h).2

-- No record layout, fictitious parent, child or object contents.
-- Local coordinates are owner, destination, descriptor, extent key and frame.
def pool (bytes : Nat) : Program :=
  {slots := [.owner,.owner,.allocator,.symbol,.loan], shape := none, blocks := [],
   sizeBits := some 64, allocatorInstances := [2], allocatorAlignments := [(2,8)],
   literals := [(3,bytes)]}
def empty : Store := [.empty,.empty,.empty,.empty,.empty]
def vacantHistory (serial : Nat) : AllocationHistory :=
  {next := serial, contentEpoch := 0, live := fun _ => none}
def acquire : Term := .createSized 0 2 3 1 2 none
def owned : Store := [.bytes (some 2) 3 0,.empty,.empty,.empty,.empty]
def allocated (n j : Nat) := (vacantHistory j).afterEdge (pool n) 0 acquire
def failed : Store := [.null,.empty,.empty,.empty,.empty]
def fork (x : Site) (n j branch : Nat) := do
  guard ("success-fresh" ∈ generate x && "failure-frame" ∈ generate x)
  guard (0 < n && n < 2^64 && designated (pool n) empty 2 == some 2)
  successorWithHistory (pool n) empty (vacantHistory j) acquire branch

theorem choices (n : Nat) (pos : 0 < n) :
    successors (pool n) empty acquire = some [⟨1,owned⟩,⟨2,failed⟩] := by
  have ok : ((pool n).literals.lookup 3).any (· > 0) = true := by
    change decide (n > 0) = true
    exact decide_eq_true pos
  simp only [acquire,successors,ok]
  rfl

theorem fresh (n j : Nat) :
    (allocated n j).live 0 = some ⟨.created j,none,some ⟨2,n,some 8⟩⟩ ∧
    (allocated n j).next = j+1 := ⟨rfl,rfl⟩
theorem failure (n j : Nat) :
    (vacantHistory j).afterEdge (pool n) 1 acquire = vacantHistory j := rfl
theorem frameFresh (h : AllocationHistory) (slot other : Nat) (ev : AllocationEvidence)
    (diff : other ≠ slot) : (h.fresh slot (some ev)).live other = h.live other := by
  change (if other = slot then some ⟨.created h.next,none,some ev⟩ else h.live other) = h.live other
  exact if_neg diff

structure View where
  slot : Nat
  lifetime : AllocationName
  address : Nat
  offset : Nat
  deriving DecidableEq, Repr

def current (s : Store) (h : AllocationHistory) (v : View) : Bool :=
  (s[v.slot]?).any owner && (h.live v.slot).any (fun a => a.identity == v.lifetime) &&
  permitted s v.slot false

theorem needsOwner {s h v} (ok : current s h v = true) : (s[v.slot]?).any owner = true := by
  simp only [current,Bool.and_eq_true] at ok
  exact ok.1.1

def operand (id n : Nat) : ScalarDefinition :=
  ⟨⟨u64,n⟩,.expression (.literal u64 n),id,0,0,0⟩
def frame (s : Store) (h : AllocationHistory) (amount offset : Nat) : BlockValues :=
  ⟨s,h,[(0,operand 0 amount),(1,operand 1 offset)],0,0,0,0⟩
def release (x : Site) (p : Program) (s : Store) (h : AllocationHistory)
    (v : View) (descriptor amount : Nat) := do
  guard ("retirement" ∈ generate x && current s h v)
  resourceTransition p (frame s h amount v.offset) (.releaseSized v.slot descriptor 0 1)

theorem releaseExact {x p s h v d n out} (ok : release x p s h v d n = some out) :
    ∃ i live allocation, designated p s d = some i ∧ h.live v.slot = some live ∧
      live.evidence = some allocation ∧ allocation.allocator = i ∧
      allocation.extent = n ∧ v.offset = 0 := by
  unfold release at ok
  obtain ⟨_,_,ran⟩ := Option.bind_eq_some.mp ok
  obtain ⟨i,val,live,a,w,b,di,size,hl,ev,inst,_,_,amount,base,off⟩ :=
    releaseSized_uses_captured_instance ran
  change some (operand 0 n) = some val at size
  change some (operand 1 v.offset) = some b at base
  cases size
  cases base
  change (n : Int) = a.extent at amount
  change (v.offset : Int) = 0 at off
  exact ⟨i,live,a,di,hl,ev,inst,by omega,by omega⟩

def transfer (p : Program) (s : Store) (h : AllocationHistory) (v : View) (dst : Nat) := do
  guard (current s h v)
  resourceTransition p (frame s h 0 0) (.move v.slot dst)
end Crust2.Link
