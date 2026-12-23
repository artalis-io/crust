import Project
namespace CRust.ResourceCFG.Fields

theorem onNull {p s r read} (root : s[r]? = some Binding.null) (access : fieldAccess p s r = true) :
    Admits p s r ⟨false,read⟩ := by
  intro y n
  simp [successors,root,access,guard]

theorem onLive {p s r read inst key} (root : s[r]? = some (Binding.bytes inst key 0)) (access : fieldAccess p s r = true) :
    Admits p s r ⟨true,read⟩ := by
  intro y n
  simp [successors,root,access,guard]

def Initialized (v : View) (p : ScalarPlace) :=
  ∃ x, v.read p = some ⟨p.ty,x⟩ ∧ CInt.fits p.ty x = true

theorem int_zero (z : Int) :
    CInt.binary .eq signedInt ⟨signedInt,z⟩ ⟨signedInt,0⟩ = some (if z == 0 then 1 else 0) ∧
    CInt.binary .ne signedInt ⟨signedInt,z⟩ ⟨signedInt,0⟩ = some (if z != 0 then 1 else 0) :=
  ⟨rfl,rfl⟩

theorem flag_total {v p} (live : v.live = true) (init : Initialized v p) (ty : p.ty = signedInt) :
    ∃ b, inspect v (.flag p) = some b := by
  obtain ⟨x,read,fit⟩ := init
  exact ⟨x != 0, by simp [inspect,read,live,fit,ty] at *; simp [fit]; rfl⟩

theorem enum_total {v p} {n : Nat} (live : v.live = true) (init : Initialized v p)
    (ty : p.ty = unsignedInt) (lit : CInt.fits signedInt n = true) :
    ∃ b, inspect v (.tagEq p n) = some b := by
  obtain ⟨x,read,fit⟩ := init
  refine ⟨(if x == (n:Int) % CInt.modulus unsignedInt then (1:Int) else 0) != 0,?_⟩
  simp only [inspect,read,live,fit,ty,lit,Option.bind_eq_bind,Option.some_bind]
  rw [ty] at fit
  simp only [fit]
  rfl

def Total (v : View) : Predicate → Prop
  | .test a => ∃ b, inspect v a = some b
  | .neg e => Total v e
  | .both l r | .either l r => Total v l ∧ Total v r

theorem succeeds {v e} (ok : Total v e) : ∃ l b, source v e = (l,some b) := by
  induction e with
  | test a =>
    obtain ⟨b,h⟩ := ok
    exact ⟨[a],b,by simp [source,h]⟩
  | neg a ih =>
    obtain ⟨l,b,h⟩ := ih ok
    exact ⟨l,!b,by simp [source,thenDo,h]⟩
  | both a b ih jh | either a b ih jh =>
    obtain ⟨l,x,h⟩ := ih ok.1
    obtain ⟨m,y,g⟩ := jh ok.2
    cases x <;> simp [source,thenDo,h,g]

theorem readers {v : View} (live : v.live = true) (mode : Initialized v tag)
    (sentOK : Initialized v sent) :
    Total v begun ∧ (Initialized v ended → Total v isOpen ∧ Total v canBegin) := by
  have t := enum_total (n := 3) live mode rfl rfl
  have s := flag_total live sentOK rfl
  refine ⟨⟨t,s⟩,fun endOK => ?_⟩
  have f := flag_total live endOK rfl
  exact ⟨⟨⟨_,rfl⟩,⟨t,s⟩,f⟩,⟨⟨_,rfl⟩,s,f,t⟩⟩
end CRust.ResourceCFG.Fields
