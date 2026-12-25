import ResourceCFG

namespace CRust.ResourceCFG.Components

-- Only the caller's ownership permission and a fresh loan slot are in scope.
-- No allocation history, instance, owned projection or acquisition is created.
def pg : Program := {slots := [.owner, .loan], shape := none, blocks := []}
def base (a : Family) : Store := [.owner a, .empty]
def lent (a : Family) (m : Mode) : Store := [.owner a, .loan m 0]

theorem enter (a : Family) (m : Mode) :
    apply pg (base a) (.borrow m 0 1) = some (lent a m) := by cases m <;> rfl

theorem leave (a : Family) (m : Mode) :
    apply pg (lent a m) (.finish 1) = some (base a) := by cases m <;> rfl

theorem noEscalation (a : Family) :
    apply pg (lent a .shared) (.access 1 true) = none ∧
    apply pg (lent a .shared) (.access 0 true) = none ∧
    apply pg (lent a .exclusive) (.access 0 false) = none := by exact ⟨rfl,rfl,rfl⟩

def frame (m : Mode) : Bool :=
  apply pg (base none) (.borrow m 0 1) == some (lent none m) &&
  apply pg (lent none m) (.finish 1) == some (base none)

structure Graph where
  mode : Mode
  ty : Option CInt.Ty
  bytes : Nat
  alignment : Nat
  member : Nat
  offset : Nat
  fallback : Nat
  deriving Repr

def word : CInt.Ty := ⟨false,64,4⟩
def sint : CInt.Ty := ⟨true,32,3⟩

def valid (g : Graph) : Bool :=
  frame g.mode && g.bytes > 0 && g.bytes ≤ 65536 && [1,2,4,8,16].contains g.alignment &&
  g.bytes % g.alignment == 0 &&
  match g.ty with
  | none => g.member == 0 && g.offset == 0 && g.fallback == 0
  | some t =>
    let width := t.bits / 8
    g.mode == .shared && (t == word || t == sint) && g.member ≤ g.offset &&
    g.alignment ≥ width && g.offset % width == 0 && g.offset + width ≤ g.bytes &&
    CInt.fits sint g.fallback && CInt.fits t g.fallback

def wire (g : Graph) : String :=
  let m := if g.mode == .shared then "shared" else "exclusive"
  let ty := match g.ty with
    | none => "void"
    | some t => if t == word then "u64" else "i32"
  let op := if g.ty.isSome then "read nz reread else checked_int" else "skip"
  s!"loan1 {m} {ty} {g.bytes} {g.alignment} {g.member} {g.offset} {g.fallback}\nborrow 0 1 {op} finish 1 frame 0\n"

-- Parse the header structurally so full packets also reduce in the kernel.
-- The exact round trip below rejects non-digits, noncanonical numbers,
-- unknown tokens, different instructions and trailing bytes.
private def words : List Char → List (List Char)
  | [] => [[]]
  | c :: cs =>
    if c == '\n' then [[]] else
    let tail := words cs
    if c == ' ' then [] :: tail else (c :: tail.headD []) :: tail.tail

private def number (xs : List Char) : Nat :=
  xs.foldl (fun n c => n * 10 + (c.toNat - 48)) 0

private def parse (s : String) : Option Graph := do
  let [_,m,t,b,a,i,o,d] := words s.toList | none
  let g : Graph := ⟨if m == "shared".toList then .shared else .exclusive,
    if t == "void".toList then none else some (if t == "u64".toList then word else sint),
    number b, number a, number i, number o, number d⟩
  return g

def decode (s : String) : Option Graph := do
  let g ← parse s
  guard (wire g == s && valid g)
  return g

def accept (s : String) := (decode s).isSome

theorem checked (s : String) (ok : accept s = true) :
    ∃ g, decode s = some g ∧ wire g = s ∧ valid g = true := by
  obtain ⟨g,hg⟩ := Option.isSome_iff_exists.mp ok
  refine ⟨g,hg,?_⟩
  unfold decode at hg
  cases h : parse s with
  | none => simp [h] at hg
  | some x =>
    by_cases okx : wire x = s ∧ valid x = true
    · simp [h,okx.1,okx.2,guard] at hg
      exact hg ▸ okx
    · simp [h,guard,okx,failure,Option.bind] at hg

theorem sharedWitness : valid ⟨.shared,none,4,4,0,0,0⟩ = true := by decide
theorem exclusiveWitness : valid ⟨.exclusive,none,4,4,0,0,0⟩ = true := by decide

def field (g : Graph) (t : CInt.Ty) : ScalarPlace := ⟨0,g.member,t⟩

def run (g : Graph) (a : Family) (h : InitializedFields) : Option (Store × Option CInt.Val) := do
  let st ← apply pg (base a) (.borrow g.mode 0 1)
  let result : Option CInt.Val ← match g.ty with
    | none => pure none
    | some t => do
      let test ← loadSharedField pg st h 1 (field g t)
      if test.z = 0 then
        let z ← CInt.checked sint g.fallback
        pure (some (CInt.Val.mk t (← CInt.convert t z)))
      else pure (some (← loadSharedField pg st h 1 (field g t)))
  return (← apply pg st (.finish 1), result)

theorem noEffect (g : Graph) (a : Family) (h : InitializedFields) (ht : g.ty = none) :
    run g a h = some (base a, none) := by
  simp [run, ht, enter, leave]

theorem selected (g : Graph) (a : Family) (h : InitializedFields) (t : CInt.Ty)
    (ok : valid g = true) (ht : g.ty = some t)
    (pre : SatisfiesField pg (lent a .shared) h 1 ⟨0,field g t,0⟩ (.present 0 v)) :
    run g a h = some (base a, some (if v.z = 0 then ⟨t,g.fallback⟩ else v)) := by
  simp only [valid,ht,Bool.and_eq_true] at ok
  have mode : g.mode = .shared := by
    cases hm : g.mode <;> simp [hm] at ok ⊢
  have live := fieldReturn_of_entry pre
  change returnSharedField pg (lent a .shared) h 1 (field g t) (field g t) 0 = some v at live
  have read : loadSharedField pg (lent a .shared) h 1 (field g t) = some v := by
    simpa [returnSharedField,lent,guard] using live
  have cast := CInt.representable_cast ok.2.2
  split <;> simp_all [run, enter, leave, CInt.checked]

theorem integrated (s : String) (ok : accept s = true) :
    ∃ g, wire g = s ∧ valid g = true ∧
      (∀ a h, g.ty = none → run g a h = some (base a,none)) ∧
      (∀ a h t v, g.ty = some t →
        SatisfiesField pg (lent a .shared) h 1 ⟨0,field g t,0⟩ (.present 0 v) →
        run g a h = some (base a,some (if v.z = 0 then ⟨t,g.fallback⟩ else v))) := by
  obtain ⟨g,_,w,good⟩ := checked s ok
  exact ⟨g,w,good,noEffect g,fun a h t _ => selected g a h t good⟩

def incoming (v : CInt.Val) : InitializedFields :=
  fun i => if i = 0 then some ⟨0,[some (.int v)]⟩ else none

def sample (t : CInt.Ty) (d : Nat) : Graph := ⟨.shared,some t,8,8,0,0,d⟩

theorem presentWitness (t : CInt.Ty) (z : Int) (fits : CInt.fits t z = true) :
    SatisfiesField pg (lent none .shared) (incoming ⟨t,z⟩) 1 ⟨0,⟨0,0,t⟩,0⟩ (.present 0 ⟨t,z⟩) :=
  .present rfl rfl rfl rfl rfl rfl fits

theorem negative :
    run (sample sint 5000) none (incoming ⟨sint,-7⟩) = some (base none,some ⟨sint,-7⟩) :=
  selected (sample sint 5000) none _ sint (by decide) rfl (presentWitness sint (-7) (by decide))

theorem fallback :
    run (sample word 1048576) none (incoming ⟨word,0⟩) = some (base none,some ⟨word,1048576⟩) :=
  selected (sample word 1048576) none _ word (by decide) rfl (presentWitness word 0 (by decide))

theorem high :
    run (sample word 65536) none (incoming ⟨word,18446744073709551615⟩) =
      some (base none,some ⟨word,18446744073709551615⟩) :=
  selected (sample word 65536) none _ word (by decide) rfl (presentWitness word 18446744073709551615 (by decide))

theorem badConversion : valid (sample word 2147483648) = false := by decide
theorem incompatible : valid {sample sint 3 with mode := .exclusive} = false := by decide

theorem input (t : CInt.Ty) (a : Family) (h : InitializedFields) (i : Nat)
    (cell : initializedField h 0 ⟨0,i,t⟩ = some ⟨t,z⟩) (fits : CInt.fits t z = true) :
    SatisfiesField pg (lent a .shared) h 1 ⟨0,⟨0,i,t⟩,0⟩ (.present 0 ⟨t,z⟩) :=
  .present rfl rfl rfl rfl cell rfl fits

theorem product (x y : Nat) (ok : CInt.fits sint (x*y : Nat) = true) :
    CInt.checked sint ((x : Int) * y) = some (Int.ofNat (x*y)) := by
  rw [← Int.natCast_mul]
  simp only [CInt.checked,ok,if_true] <;> rfl

theorem sharedPacket : accept "loan1 shared void 4 4 0 0 0\nborrow 0 1 skip finish 1 frame 0\n" = true := by decide
theorem exclusivePacket : accept "loan1 exclusive void 4 4 0 0 0\nborrow 0 1 skip finish 1 frame 0\n" = true := by decide
theorem sizePacket : accept "loan1 shared u64 64 8 2 40 1048576\nborrow 0 1 read nz reread else checked_int finish 1 frame 0\n" = true := by decide
theorem signedPacket : accept "loan1 shared i32 64 8 4 56 5000\nborrow 0 1 read nz reread else checked_int finish 1 frame 0\n" = true := by decide

end CRust.ResourceCFG.Components
