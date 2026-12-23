import Fields
namespace CRust.ResourceCFG.Fields

def signedInt : CInt.Ty := ⟨true,32,3⟩
def unsignedInt : CInt.Ty := ⟨false,32,3⟩
inductive Atom where
  | present
  | flag (p : ScalarPlace)
  | tagEq (p : ScalarPlace) (named : Nat)
inductive Predicate where
  | test (a : Atom)
  | neg (a : Predicate)
  | both (a b : Predicate)
  | either (a b : Predicate)

-- A mathematical interface to already validated, stable, authoritative cells.
-- Absence, a type mismatch or an invalid representation is a failure.
structure View where
  live : Bool
  read : ScalarPlace → Option CInt.Val

def inspect (v : View) : Atom → Option Bool
  | .present => some v.live
  | .flag p => do
    guard v.live
    let x ← v.read p
    guard (p.ty == signedInt && x.ty == p.ty && CInt.fits p.ty x.z)
    return x.z != 0
  | .tagEq p n => do
    guard v.live
    let x ← v.read p
    guard (p.ty == unsignedInt && x.ty == p.ty && CInt.fits p.ty x.z && CInt.fits signedInt n)
    let k ← CInt.convert unsignedInt n
    let z ← CInt.binary .eq signedInt x ⟨unsignedInt,k⟩
    return z != 0

def tag : ScalarPlace := ⟨0,0,unsignedInt⟩
def sent : ScalarPlace := ⟨0,1,signedInt⟩
def ended : ScalarPlace := ⟨0,2,signedInt⟩
def stream : Predicate := .test (.tagEq tag 3)
def started : Predicate := .test (.flag sent)
def finished : Predicate := .test (.flag ended)
def begun : Predicate := .both stream started
def isOpen : Predicate := .both (.test .present) (.both begun (.neg finished))
def canBegin : Predicate :=
  .both (.test .present) (.both (.neg started) (.both (.neg finished) (.neg stream)))

-- Trace includes the attempted read on a failure. Only successful traces
-- can be admitted. Presence is a receiver test, never a member read.
abbrev Trace := List Atom × Option Bool
def thenDo (a : Trace) (k : Bool → Trace) : Trace :=
  match a.2 with
  | none => a
  | some b => (a.1 ++ (k b).1,(k b).2)

def source (v : View) : Predicate → Trace
  | .test a => ([a],inspect v a)
  | .neg a => thenDo (source v a) (fun b => ([],some (!b)))
  | .both a b => thenDo (source v a) (fun x => if x then source v b else ([],some false))
  | .either a b => thenDo (source v a) (fun x => if x then ([],some true) else source v b)

inductive Branch where
  | leaf (bit : Bool)
  | split (a : Atom) (yes no : Branch)

def plan : Predicate → Branch → Branch → Branch
  | .test a, yes, no => .split a yes no
  | .neg a, yes, no => plan a no yes
  | .both a b, yes, no => plan a (plan b yes no) no
  | .either a b, yes, no => plan a yes (plan b yes no)

def trace (v : View) : Branch → Trace
  | .leaf b => ([],some b)
  | .split a t f => thenDo ([a],inspect v a) (fun b => if b then trace v t else trace v f)

theorem assoc (a : Trace) (f g : Bool → Trace) :
    thenDo (thenDo a f) g = thenDo a (fun x => thenDo (f x) g) := by
  obtain ⟨l,_|x⟩ := a
  · rfl
  · obtain ⟨l',y⟩ := f x
    cases h : (f x).2 <;> simp [thenDo,h,List.append_assoc]

theorem continuation (v : View) (e : Predicate) (t f : Branch) :
    trace v (plan e t f) = thenDo (source v e) (fun b => if b then trace v t else trace v f) := by
  induction e generalizing t f with
  | test a => rfl
  | neg a ih =>
    rw [plan,ih,source,assoc]
    congr 1
    funext b
    cases b <;> simp [thenDo]
  | both a b ia ib =>
    rw [plan,ia,ib,source,assoc]
    congr 1
    funext x
    cases x <;> simp [thenDo]
  | either a b ia ib =>
    rw [plan,ia,ib,source,assoc]
    congr 1
    funext x
    cases x <;> simp [thenDo]

theorem exact_trace (v : View) (e : Predicate) :
    trace v (plan e (.leaf true) (.leaf false)) = source v e := by
  rw [continuation]
  cases h : source v e with
  | mk l r => cases r with
    | none => rfl
    | some b => cases b <;> simp [thenDo,trace]

theorem null_short (read) :
    source ⟨false,read⟩ isOpen = ([.present],some false) ∧
    source ⟨false,read⟩ canBegin = ([.present],some false) := ⟨rfl,rfl⟩

def sample (m x y : Int) : View :=
  ⟨true,fun p => if p.member = 0 then some ⟨unsignedInt,m⟩ else
    some ⟨signedInt,if p.member = 1 then x else y⟩⟩

theorem checks :
    (source (sample 3 (-7) 0) isOpen).2 = some true ∧
    (source (sample 3 2 0) begun).2 = some true ∧
    (source (sample 4294967295 0 0) canBegin).2 = some true ∧
    (source ⟨true,fun _ => none⟩ begun).2 = none ∧
    (source (sample 3 0 1) (.either finished started)).1 = [.flag ended] := by
  exact ⟨rfl,rfl,rfl,rfl,rfl⟩
end CRust.ResourceCFG.Fields
