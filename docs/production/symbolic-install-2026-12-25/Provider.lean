import Policy
namespace CRust.ResourceCFG.Symbolic
open Components L1
set_option maxHeartbeats 8000000
set_option maxRecDepth 8192

-- Equality with an independently pinned identity. File hashing and
-- authentication of the reviewed artifacts remain external to Lean.
structure Provenance where
  definition : String
  source : String
  configured : String
  contract : String
  graph : String
  nativeReceipt : String
  referenceReceipt : String
  deriving DecidableEq

def w2 : Provenance := ⟨"internal:ws_max_message",
  "4440e960f14c3c92083bbca5c5fa2f847fb5fc7e16f9c73bb8ca9ad130f5b994",
  "305c09363f97fe35aedaff7e7ce9f76724302e1d7061ce76d462f4f05dc98d22",
  "124f60dc91c8aa3424fcba8961a530c1e6e1bf6a0712839fa8eb5ba8ef7d86e9",
  "65cba29259426c647729d5e564fded9a43f545e94f74a237643ee84721544027",
  "2bffd93bf47e9babe21151fa2fdeab26a8efa908552dee0eeb5aae02d8f815ce",
  "280f7a0ed4091edb37dc88275814e8efe5816ca991618533769f0cadb0c24180"⟩

-- Evidence predicates are external obligations on the *actual* referent.
-- Initialization additionally requires a successful typed field lookup.
structure Context where
  pointer : Nat → Nat → Option Nat
  live : Nat → Prop
  aligned : Nat → Nat → Prop
  stable : Nat → Nat → Prop
  compatible : Nat → Nat → Nat → Prop
  shared : Nat → Prop
  fields : InitializedFields

def projectFields (c : Context) (obj : Nat) : InitializedFields :=
  fun i => if i = 0 then c.fields obj else none
theorem substCell (c : Context) (obj : Nat) (place : ScalarPlace) :
    initializedField (projectFields c obj) 0 place = initializedField c.fields obj place := rfl

structure Obligations (c : Context) (obj : Nat) (g : Components.Graph) (ty : CInt.Ty) (z : Int) : Prop where
  live : c.live obj
  aligned : c.aligned obj g.alignment
  stable : c.stable obj g.member
  compatible : c.compatible obj g.bytes g.offset
  shared : c.shared obj
  initialized : initializedField c.fields obj (field g ty) = some ⟨ty,z⟩ ∧ CInt.fits ty z = true

-- A projected read borrows only the supplied view. The whole caller
-- resource frame is threaded without effects or fresh ownership.
def liftRead (g : Components.Graph) (c : Context) (obj : Nat) (f : BlockValues) :=
  (Components.run g none (projectFields c obj)).map (fun r => (f,r))

structure Application (expected supplied : Provenance) (packet : String)
    (g : Components.Graph) (c : Context) (root member obj : Nat)
    (ty : CInt.Ty) (z : Int) (f after : BlockValues) (result : CInt.Val) : Prop where
  identity : supplied = expected
  decoded : decode packet = some g
  bound : wire g = packet
  validGraph : valid g = true
  arg : c.pointer root member = some obj
  resultType : g.ty = some ty
  caller : Obligations c obj g ty z
  run : liftRead g c obj f = some (after,base none,some result)

theorem projection {g : Components.Graph} {c obj ty z}
    (ok : valid g = true) (t : g.ty = some ty) (caller : Obligations c obj g ty z)
    (f : BlockValues) : liftRead g c obj f =
      some (f,base none,some (if z = 0 then ⟨ty,g.fallback⟩ else ⟨ty,z⟩)) := by
  have cell := caller.initialized.1
  rw [← substCell] at cell
  unfold liftRead
  rw [selected g none _ ty ok t (input ty none _ g.member cell caller.initialized.2)]
  rfl

theorem applicationSound {e s packet g c r i o t z f y v}
    (h : Application e s packet g c r i o t z f y v) :
    s = e ∧ c.pointer r i = some o ∧ Obligations c o g t z ∧
    y = f ∧ v = (if z = 0 then ⟨t,g.fallback⟩ else ⟨t,z⟩) := by
  have eq := h.run.symm.trans (projection h.validGraph h.resultType h.caller f)
  simp only [Option.some.injEq,Prod.mk.injEq] at eq
  exact ⟨h.identity,h.arg,h.caller,eq.1,eq.2.2⟩

abbrev W2 (s : Provenance) (c : Context) (o x : Nat) :=
  Application w2 s (wire First.reader) First.reader c 0 0 o word x
theorem readerDecode : decode (wire First.reader) = some First.reader := by rfl
theorem readerApplies {c o x} (arg : Context.pointer c 0 0 = some o)
    (caller : Obligations c o First.reader word (x : Nat)) (f : BlockValues) :
    W2 w2 c o x f f ⟨word,First.limit x⟩ := by
  refine ⟨rfl,readerDecode,rfl,First.pinnedReader.2,arg,rfl,caller,?_⟩
  unfold liftRead
  have width : x ≤ maxSize := by
    have h := caller.initialized.2
    change decide (0 ≤ (x : Int) ∧ (x : Int) ≤ 18446744073709551615) = true at h
    have e := of_decide_eq_true h
    unfold maxSize
    omega
  rw [First.query ((substCell ..).trans caller.initialized.1) width]
  rfl

theorem repeatRead {c o x o' x' f f' f'' u v}
    (a : W2 w2 c o x f f' u) (b : W2 w2 c o' x' f' f'' v) :
    o = o' ∧ x = x' ∧ u = v ∧ f'' = f := by
  have eq := Option.some.inj (a.arg.symm.trans b.arg)
  subst o'
  have e := a.caller.initialized.1.symm.trans b.caller.initialized.1
  simp at e
  have hx : x = x' := by omega
  subst x'
  have y := applicationSound a
  have z := applicationSound b
  exact ⟨rfl,rfl,y.2.2.2.2.trans z.2.2.2.2.symm,z.2.2.2.1.trans y.2.2.2.1⟩

-- Synthetic witness for the obligation interface only.
def exampleCtx (x : Nat) : Context :=
  ⟨fun r i => if r = 0 ∧ i = 0 then some 9 else none,
   (· = 9),fun o a => o = 9 ∧ a = 8,fun o m => o = 9 ∧ m = 2,
   fun o n off => o = 9 ∧ n = 64 ∧ off = 40,(· = 9),
   fun i => if i = 9 then some ⟨0,[none,none,some (.int ⟨word,x⟩)]⟩ else none⟩
theorem defaults : W2 w2 (exampleCtx 0) 9 0 finished finished ⟨word,1048576⟩ :=
  readerApplies (c:=exampleCtx 0) (o:=9) (x:=0) rfl ⟨rfl,⟨rfl,rfl⟩,⟨rfl,rfl⟩,⟨rfl,rfl,rfl⟩,rfl,rfl,by decide⟩ _
theorem configured : W2 w2 (exampleCtx 16) 9 16 finished finished ⟨word,16⟩ :=
  readerApplies (c:=exampleCtx 16) (o:=9) (x:=16) rfl ⟨rfl,⟨rfl,rfl⟩,⟨rfl,rfl⟩,⟨rfl,rfl,rfl⟩,rfl,rfl,by decide⟩ _
theorem missingPremise {c o x f y v} (h : ¬ Obligations c o First.reader word (x : Nat)) :
    ¬ W2 w2 c o x f y v := fun a => h a.caller
theorem unstable {f y v} : ¬ W2 w2 {exampleCtx 16 with stable := fun _ _ => False} 9 16 f y v :=
  fun a => a.caller.stable
theorem wrongReturn : ¬ W2 w2 (exampleCtx 0) 9 0 finished finished ⟨word,0⟩ := by
  intro h; have bad := (applicationSound h).2.2.2.2; cases bad
theorem wrongSource {c o x f y v} : ¬ W2 {w2 with source := ""} c o x f y v := by
  exact fun h => (by decide : {w2 with source := ""} ≠ w2) h.identity
end CRust.ResourceCFG.Symbolic
