import Components
namespace CRust.ResourceCFG.GuardedReview
open Components

-- Logical object identity includes the lifetime. The configured type tags are
-- local to this projection. An address alone does not establish designation.
structure Key where
  addr : Nat
  epoch : Nat
  deriving DecidableEq, Repr

structure Object where
  key : Key
  decl : Nat
  extent : Nat
  live : Bool
  readable : Bool
  stable : Bool
  deriving DecidableEq

def access (o : Object) (k : Key) (decl bytes : Nat) : Prop :=
  o.key = k ∧ o.decl = decl ∧ o.extent ≥ bytes ∧ k.addr > 0 ∧
  k.addr % 8 = 0 ∧ o.live = true ∧ o.readable = true ∧ o.stable = true

instance (o : Object) (k : Key) (d b : Nat) : Decidable (access o k d b) := by
  unfold access; infer_instance

-- Outer none denotes no initialized pointer value. Inner none denotes a
-- valid null value. Key values denote complete objects at offset zero.
structure View where
  root : Object
  child : Object
  ptr : Option (Option Key)
  cells : InitializedFields

def clockTy : CInt.Ty := ⟨false,64,5⟩
structure Layout where
  connBytes : Nat
  targetBytes : Nat
  ptrMember : Nat
  ptrOff : Nat
  sentMember : Nat
  sentOff : Nat
  recvMember : Nat
  recvOff : Nat
  deadlineMember : Nat
  deadlineOff : Nat
  deriving DecidableEq
def pinned : Layout := ⟨4840,576,85,4632,9,248,10,252,11,256⟩

theorem footprint :
    pinned.ptrOff % 8 = 0 ∧ pinned.ptrOff + 8 ≤ pinned.connBytes ∧
    pinned.sentOff % 4 = 0 ∧ pinned.sentOff + 4 ≤ pinned.recvOff ∧
    pinned.recvOff % 4 = 0 ∧ pinned.recvOff + 4 ≤ pinned.deadlineOff ∧
    pinned.deadlineOff % 8 = 0 ∧ pinned.deadlineOff + 8 ≤ pinned.targetBytes := by decide

def rootRead (l : Layout) (v : View) (c : Key) : Option (Option Key) :=
  if l = pinned ∧ access v.root c 1 l.connBytes then v.ptr else none

def fetch (v : View) (k : Key) (i : Nat) (t : CInt.Ty) : Option Int := do
  guard (access v.child k 0 pinned.targetBytes)
  let x ← loadSharedField pg (lent none .shared) v.cells 1 ⟨0,i,t⟩
  return x.z

theorem designated {l v c p} (ok : rootRead l v c = some p) :
    l = pinned ∧ access v.root c 1 pinned.connBytes ∧ v.ptr = some p := by
  unfold rootRead at ok
  split at ok
  · rename_i h; obtain ⟨rfl,a⟩ := h; exact ⟨rfl,a,ok⟩
  · contradiction

theorem fetched {v k i t z} (ok : fetch v k i t = some z) :
    access v.child k 0 pinned.targetBytes ∧
    initializedField v.cells 0 ⟨0,i,t⟩ = some ⟨t,z⟩ ∧ CInt.fits t z = true := by
  by_cases a : access v.child k 0 pinned.targetBytes
  · cases e : loadSharedField pg (lent none .shared) v.cells 1 ⟨0,i,t⟩ with
    | none => simp [fetch,a,guard,e] at ok
    | some x =>
      obtain ⟨b,hb,_,_,_,cell,ty,fit⟩ := sharedField_exact e
      have beq : b = 0 := by simpa [lent] using hb.symm
      have zx : x.z = z := by simpa [fetch,a,guard,e] using ok
      change x.ty = t at ty
      subst b
      cases x
      simp_all
  · simp [fetch,a,guard,failure] at ok

-- Evaluation order is recorded by the ordered list of target member reads.
-- Repeated pointer loads share the stable root cell.
abbrev Result := Int × List Nat
def body (v : View) (k : Key) (now : Int) : Option Result := do
  let s ← fetch v k 9 sint
  if s = 0 then return (0,[9])
  let r ← fetch v k 10 sint
  if r ≠ 0 then return (0,[9,10])
  let d ← fetch v k 11 clockTy
  let b ← CInt.binary .ge sint ⟨clockTy,now⟩ ⟨clockTy,d⟩
  return (b,[9,10,11])

def eval (l : Layout) (v : View) (c : Key) (now : Int) : Option Result := do
  guard (CInt.fits clockTy now)
  match ← rootRead l v c with
  | none => return (0,[])
  | some k => body v k now

def LiveCases (v : View) (k : Key) (now : Int) (out : Result) : Prop :=
  (fetch v k 9 sint = some 0 ∧ out = (0,[9])) ∨
  ∃ s r, fetch v k 9 sint = some s ∧ s ≠ 0 ∧ fetch v k 10 sint = some r ∧
    ((r ≠ 0 ∧ out = (0,[9,10])) ∨ (r = 0 ∧ ∃ d, fetch v k 11 clockTy = some d ∧
      out = (if d ≤ now then 1 else 0,[9,10,11])))

theorem compareExact (n d : Int) :
    CInt.binary .ge sint ⟨clockTy,n⟩ ⟨clockTy,d⟩ = some (if d ≤ n then 1 else 0) := by
  change some (if decide (d ≤ n) then (1 : Int) else 0) = _
  simp

theorem liveIff (v k now out) : body v k now = some out ↔ LiveCases v k now out := by
  cases hs : fetch v k 9 sint with
  | none => simp [body,LiveCases,hs]
  | some s =>
    by_cases h : s = 0
    · simp [body,LiveCases,hs,h,eq_comm]
    cases hr : fetch v k 10 sint with
    | none => simp [body,LiveCases,hs,h,hr]
    | some r =>
      by_cases a : r = 0
      · cases hd : fetch v k 11 clockTy <;> simp [body,LiveCases,hs,h,hr,a,hd,compareExact,eq_comm]
      · simp [body,LiveCases,hs,h,hr,a,eq_comm]

theorem exactCases (l v c now out) : eval l v c now = some out ↔
    CInt.fits clockTy now = true ∧
    ((rootRead l v c = some none ∧ out = (0,[])) ∨
      ∃ k, rootRead l v c = some (some k) ∧ LiveCases v k now out) := by
  cases hn : CInt.fits clockTy now
  · simp [eval,guard,hn,failure]
  cases hp : rootRead l v c with
  | none => simp [eval,guard,hn,hp]
  | some p => cases p <;> simp [eval,guard,hn,hp,liveIff] <;> exact eq_comm

-- Both stores are projections of incoming permissions. The child projection
-- is opened only on the present branch. The untouched environment is arbitrary.
def framed {α : Type} (l : Layout) (v : View) (c : Key) (n : Int) (outside : α) :
    Option (Result × Store × Store × View × α) := do
  let root ← apply pg (base none) (.borrow .shared 0 1)
  let root ← apply pg root (.access 1 false)
  let ptr ← rootRead l v c
  let loan ← if ptr.isSome then apply pg (base none) (.borrow .shared 0 1) else some (base none)
  let out ← eval l v c n
  let sub ← if ptr.isSome then apply pg loan (.finish 1) else some loan
  let done ← apply pg root (.finish 1)
  return (out,done,sub,v,outside)

theorem frameExact {α : Type} (l v c n) (outside : α) :
    framed l v c n outside =
    (eval l v c n).map (fun r => (r,base none,base none,v,outside)) := by
  have rd : apply pg (lent none .shared) (.access 1 false) = some (lent none .shared) := rfl
  cases h : rootRead l v c with
  | none =>
    have fail : eval l v c n = none := by
      cases hn : CInt.fits clockTy n <;> simp [eval,guard,hn,failure,h]
    simp [framed,enter,rd,h,fail]
  | some p =>
    cases p <;> cases he : eval l v c n <;> simp [framed,enter,rd,h,he,leave]

theorem fetchIff (v k i t z) : fetch v k i t = some z ↔
    access v.child k 0 pinned.targetBytes ∧
    initializedField v.cells 0 ⟨0,i,t⟩ = some ⟨t,z⟩ ∧ CInt.fits t z = true := by
  refine ⟨fetched, ?_⟩
  rintro ⟨a,cell,fit⟩
  have read : loadSharedField pg (lent none .shared) v.cells 1 ⟨0,i,t⟩ = some ⟨t,z⟩ := by
    have e := fieldReturn_of_entry (Components.input t none v.cells i cell fit)
    simpa [returnSharedField,lent,guard] using e
  simp [fetch,a,guard,read]

theorem pointerIff (l v c p) : rootRead l v c = some p ↔
    l = pinned ∧ access v.root c 1 pinned.connBytes ∧ v.ptr = some p := by
  refine ⟨designated, ?_⟩
  rintro ⟨rfl,a,h⟩
  simp [rootRead,a,h]

-- Predicate reuse only. No provider binding or call summary is assumed.
theorem pendingTest (n : Int) :
    CInt.binary .gt sint ⟨word,n⟩ ⟨word,0⟩ = some (if 0 < n then 1 else 0) := by
  change some (if decide (0 < n) then (1 : Int) else 0) = _
  simp

theorem pendingOr (flag n : Int) :
    (if flag ≠ 0 then some (1 : Int) else CInt.binary .gt sint ⟨word,n⟩ ⟨word,0⟩) =
      some (if flag ≠ 0 ∨ 0 < n then 1 else 0) := by
  by_cases h : flag = 0 <;> simp [pendingTest,h]

-- Interference outside the actual read set may change unrelated cells.
theorem readFrame {l v w c n out} (run : eval l v c n = some out)
    (ptr : rootRead l v c = rootRead l w c)
    (same : ∀ k i t, i ∈ out.2 → fetch v k i t = fetch w k i t) :
    eval l w c n = some out := by
  obtain ⟨width,h⟩ := (exactCases ..).mp run
  refine (exactCases ..).mpr ⟨width, ?_⟩
  rw [← ptr]
  rcases h with absent | ⟨k,p,b⟩
  · exact Or.inl absent
  refine Or.inr ⟨k,p,?_⟩
  rcases b with ⟨s,rfl⟩ | ⟨s,r,hs,nz,hr,b⟩
  · exact Or.inl ⟨(same k 9 sint (by simp)).symm.trans s,rfl⟩
  rcases b with ⟨ne,rfl⟩ | ⟨z,d,hd,rfl⟩
  · exact Or.inr ⟨s,r,(same k 9 sint (by simp)).symm.trans hs,nz,
      (same k 10 sint (by simp)).symm.trans hr,Or.inl ⟨ne,rfl⟩⟩
  · exact Or.inr ⟨s,r,(same k 9 sint (by simp)).symm.trans hs,nz,
      (same k 10 sint (by simp)).symm.trans hr,
      Or.inr ⟨z,d,(same k 11 clockTy (by simp)).symm.trans hd,rfl⟩⟩

-- Specification in terms of actual initialized cells, independent of fetch.
def cell (v : View) (i : Nat) (t : CInt.Ty) (z : Int) : Prop :=
  initializedField v.cells 0 ⟨0,i,t⟩ = some ⟨t,z⟩ ∧ CInt.fits t z = true

def spec (v : View) (c : Key) (n : Int) (o : Result) : Prop :=
  CInt.fits clockTy n = true ∧ access v.root c 1 pinned.connBytes ∧
  ((v.ptr = some none ∧ o = (0,[])) ∨
   ∃ k, v.ptr = some (some k) ∧ access v.child k 0 pinned.targetBytes ∧
    ((cell v 9 sint 0 ∧ o = (0,[9])) ∨
     ∃ s r, cell v 9 sint s ∧ s ≠ 0 ∧ cell v 10 sint r ∧
      ((r ≠ 0 ∧ o = (0,[9,10])) ∨ (r = 0 ∧ ∃ d, cell v 11 clockTy d ∧
        o = (if d ≤ n then 1 else 0,[9,10,11])))))

theorem fullSpec (l v c n o) : eval l v c n = some o ↔ l = pinned ∧ spec v c n o := by
  rw [exactCases]
  simp only [pointerIff,LiveCases,fetchIff,spec,cell]
  constructor
  · rintro ⟨w,⟨⟨a,b,ptr⟩,h⟩ | ⟨k,⟨a,b,p⟩,q⟩⟩
    · exact ⟨a,w,b,Or.inl ⟨ptr,h⟩⟩
    refine ⟨a,w,b,Or.inr ⟨k,p,?_⟩⟩
    rcases q with ⟨⟨acc,t⟩,o⟩ | ⟨s,r,⟨acc,u⟩,ne,⟨_,x⟩,z⟩
    · exact ⟨acc,Or.inl ⟨t,o⟩⟩
    refine ⟨acc,Or.inr ⟨s,r,u,ne,x,?_⟩⟩
    rcases z with y | ⟨zr,d,⟨_,cd⟩,y⟩
    · exact Or.inl y
    · exact Or.inr ⟨zr,d,cd,y⟩
  · rintro ⟨a,w,b,h | ⟨k,p,acc,q⟩⟩
    · exact ⟨w,Or.inl ⟨⟨a,b,h.1⟩,h.2⟩⟩
    refine ⟨w,Or.inr ⟨k,⟨a,b,p⟩,?_⟩⟩
    rcases q with ⟨t,o⟩ | ⟨s,r,u,ne,x,z⟩
    · exact Or.inl ⟨⟨acc,t⟩,o⟩
    refine Or.inr ⟨s,r,⟨acc,u⟩,ne,⟨acc,x⟩,?_⟩
    rcases z with y | ⟨zr,d,cd,y⟩
    · exact Or.inl y
    · exact Or.inr ⟨zr,d,⟨acc,cd⟩,y⟩

def rootKey : Key := ⟨8192,1⟩
def childKey : Key := ⟨16384,3⟩
def fixture (s r d : Option Int) : View :=
  ⟨⟨rootKey,1,4840,true,true,true⟩,⟨childKey,0,576,true,true,true⟩,some (some childKey),
    fun j => if j = 0 then some ⟨0,List.replicate 9 none ++
      [s.map (fun x => .int ⟨sint,x⟩),r.map (fun x => .int ⟨sint,x⟩),
       d.map (fun x => .int ⟨clockTy,x⟩)]⟩ else none⟩
def ready := fixture (some (-3)) (some 0) (some 7)
def trial (v : View) := eval pinned v rootKey 7
theorem nullOnly : trial {ready with ptr := some none, child := {ready.child with live := false}} =
    some (0,[]) := by decide
theorem lazySent : trial (fixture (some 0) none none) = some (0,[9]) := by decide
theorem lazyReceived : trial (fixture (some 1) (some (-1)) none) = some (0,[9,10]) := by decide
theorem equality : trial ready = some (1,[9,10,11]) := by decide
theorem before : eval pinned ready rootKey 6 = some (0,[9,10,11]) := by decide
theorem afterDeadline : eval pinned ready rootKey 8 = some (1,[9,10,11]) := by decide
theorem uninitializedPointer : trial {ready with ptr := none} = none := by decide
theorem wrongLifetime : trial {ready with ptr := some (some ⟨16384,2⟩)} = none := by decide
theorem expired : trial {ready with child := {ready.child with live := false}} = none := by decide
theorem denied : trial {ready with child := {ready.child with readable := false}} = none := by decide
theorem unstable : trial {ready with root := {ready.root with stable := false}} = none := by decide
theorem missingDeadline : trial (fixture (some 1) (some 0) none) = none := by decide
theorem badRepresentation : trial (fixture (some 1) (some 0) (some (-1))) = none := by decide
theorem wrongLayout : eval {pinned with deadlineOff := 248} ready rootKey 7 = none := by decide
end CRust.ResourceCFG.GuardedReview
