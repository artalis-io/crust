import Emit
namespace Crust2.Flow
open Crust2.Link CRust.ResourceCFG
set_option maxRecDepth 8192
set_option maxHeartbeats 6000000

-- A closed interval describes any one signed input, retained symbolically.
structure Band where
  lo : Int
  hi : Int
  deriving BEq, Repr, DecidableEq
def Band.has (b : Band) (z : Int) := b.lo ≤ z ∧ z ≤ b.hi

inductive V where
  | void | nil | instanceRef | root (gen : Nat) | num (z : Int) | input
  | localRef (id : Nat) | field (gen offset width : Nat) | bytes (n : Nat)
  | provider (decl : Nat)
  deriving BEq, Repr, DecidableEq

inductive Op where
  | nop | ref (id : Nat) | val (v : V) | read | bind (id : Nat)
  | project (offset width : Nat) | put | invert | nullCast | cmp (lt : Bool)
  | test (skip : Nat) | obtainBytes (decl : Nat) | dropBytes (decl : Nat)
  | exit (value : Bool) | unknown
  deriving BEq, Repr
structure Inst where
  id : Nat
  op : Op
  deriving BEq, Repr

structure State where
  band : Band
  locals : List (Nat × V)
  extent : Nat
  gen : Nat
  fields : List (Nat × Nat × V)
  events : List Nat := []
  stack : List V := []
  ret : Option V := none
  skip : Nat := 0
  trace : List Nat := []
  deriving Repr

def endpoints (b : Band) : V → Option Band
  | .input => some b
  | .num x => some ⟨x,x⟩
  | _ => none

def compareAt (lt : Bool) (x y : Int) := signed (if lt then .lt else .gt) x y
def uniform (b : Band) (lt : Bool) (y : Int) : Option Int := do
  let a ← compareAt lt b.lo y
  let c ← compareAt lt b.hi y
  guard (a == c)
  pure a

theorem uniform_exact (b : Band) (lt : Bool) (y z a : Int) (inside : b.has z)
    (ok : uniform b lt y = some a) :
    a = (if lt then (if z < y then 1 else 0) else (if y < z then 1 else 0)) := by
  unfold uniform at ok
  obtain ⟨l,hl,h⟩ := Option.bind_eq_some.mp ok
  obtain ⟨u,hu,h⟩ := Option.bind_eq_some.mp h
  have eq : l = u := by
    by_cases yes : l = u
    · exact yes
    simp [yes,guard] at h
    contradiction
  subst u
  simp [guard] at h
  subst a
  have cmp (x : Int) (hx : compareAt lt x y = some l) :
      l = (if lt then (if x < y then 1 else 0) else (if y < x then 1 else 0)) := by
    unfold compareAt signed at hx
    obtain ⟨_,h1,hx⟩ := Option.bind_eq_some.mp hx
    obtain ⟨_,h2,hx⟩ := Option.bind_eq_some.mp hx
    rw [(CInt.checked_exact h1).1, (CInt.checked_exact h2).1] at hx
    cases lt
    · change some (if decide (y < x) then (1:Int) else 0) = some l at hx
      simpa using (Option.some.inj hx).symm
    · change some (if decide (x < y) then (1:Int) else 0) = some l at hx
      simpa using (Option.some.inj hx).symm
  have low := cmp _ hl
  have high := cmp _ hu
  unfold Band.has at inside
  cases lt <;> simp only [Bool.false_eq_true, if_false, if_true] at low high ⊢ <;> split at low <;> split at high <;> split <;> omega

def live (s : State) (g : Nat) : Bool :=
  s.extent > 0 && g == s.gen && current owned (allocated s.extent g) ⟨0,.created g,0,0⟩

def api (id : Nat) (k : String) : Site := ⟨id,"CallExpr","",k,[],[],"other","",""⟩

def allocOK (id n g : Nat) : Bool :=
  match fork (api id "acquire") n g 0, fork (api id "acquire") n g 1 with
  | some (a,h), some (b,f) =>
    a.store == owned && b.store == failed && h.next == g+1 && f.next == g &&
    (f.live 0).isNone && (h.live 0).any fun l => l.identity == .created g &&
      decide (l.evidence = some ⟨2,n,some 8⟩)
  | _,_ => false

def dropOK (id n g : Nat) : Bool :=
  (release (api id "release") (pool n) owned (allocated n g) ⟨0,.created g,0,0⟩ 2 n).any
    fun (s,h) => s == empty && (h.live 0).isNone

def exportOK (n g : Nat) : Bool :=
  (transfer (pool n) owned (allocated n g) ⟨0,.created g,0,0⟩ 1).any fun (s,h) =>
    s[0]? == some .empty && s[1]? == owned[0]? && (h.live 0).isNone &&
    (h.live 1).any fun l => l.identity == .created g

-- Commands are in operand order. Only pure, non-conflicting siblings
-- are admitted at the projection boundary. A skipped command has no effects.
def compute (i : Inst) (s : State) : Option (List State) := do
  if s.ret.isSome then return [s]
  if s.skip > 0 then return [{s with skip := s.skip-1}]
  let s := {s with trace := s.trace ++ [i.id]}
  let push := fun v => some [{s with stack := v :: s.stack}]
  match i.op, s.stack with
  | .nop, _ => return [s]
  | .ref d, _ => push (.localRef d)
  | .val v, _ => push v
  | .read, .localRef d :: vs =>
    let v ← s.locals.lookup d
    return [{s with stack := v :: vs}]
  | .bind d, v :: vs =>
    guard ((s.locals.lookup d).isNone)
    return [{s with stack := vs, locals := (d,v)::s.locals}]
  | .project o w, .root g :: vs =>
    guard (live s g && (w == 4 || w == 8) && o % w == 0 && o+w ≤ s.extent)
    return [{s with stack := .field g o w :: vs}]
  | .read, .field g o w :: vs =>
    guard (live s g && permitted owned 0 false)
    let (width,v) ← s.fields.lookup o
    guard (width == w)
    return [{s with stack := v :: vs}]
  | .put, v :: .localRef d :: vs =>
    guard ((s.locals.lookup d).isSome)
    return [{s with stack := vs, locals := (d,v)::s.locals}]
  | .put, v :: .field g o w :: vs =>
    guard (live s g && permitted owned 0 false &&
      s.fields.all (fun (p,k,_) => p+k ≤ o || o+w ≤ p))
    return [{s with stack := vs, fields := (o,w,v)::s.fields}]
  | .invert, v :: vs =>
    guard (v == .nil || v == .instanceRef || v == .root s.gen && live s s.gen)
    return [{s with stack := .num (if v == .nil then 1 else 0) :: vs}]
  | .nullCast, v :: vs =>
    guard (v == .nil || v == .num 0)
    return [{s with stack := .nil :: vs}]
  | .cmp lt, .num y :: v :: vs =>
    let b ← endpoints s.band v
    let a ← uniform b lt y
    return [{s with stack := .num a :: vs}]
  | .test n, [.num x] =>
    return [{s with stack := [], skip := if x == 0 then n else 0}]
  | .obtainBytes d, [.bytes n,.instanceRef,.provider f] =>
    guard (f == d && s.extent == 0 && allocOK i.id n s.gen)
    return [{s with stack := [.root s.gen], extent := n, events := s.events ++ [1]},
            {s with stack := [.nil], events := s.events ++ [0]}]
  | .dropBytes d, [.bytes n,.root g,.instanceRef,.provider f] =>
    guard (f == d && live s g && n == s.extent && dropOK i.id n g)
    return [{s with stack := [], extent := 0, gen := g+1, fields := [], events := s.events ++ [2]}]
  | .exit false, [] => return [{s with ret := some .void}]
  | .exit true, [v] => return [{s with ret := some v, stack := []}]
  | _,_ => none

def step (i : Inst) (s : State) : Option (List State) :=
  (compute i s).filter fun ts => ts.all fun t => decide (t.band = s.band)

theorem step_checked {i s ts} (ok : step i s = some ts) :
    compute i s = some ts ∧ ∀ t ∈ ts, t.band = s.band := by
  simpa [step] using ok

-- Demonic choice. No induction on a sampling bound, and no union of stores.
def vc (q : State → Bool) : List Inst → State → Bool
  | [], s => q s
  | i::p, s => (step i s).any fun next => !next.isEmpty && next.all (vc q p)

inductive Runs : List Inst → State → State → Prop
  | done (s) : Runs [] s s
  | cons {i p s next t u} : step i s = some next → t ∈ next → Runs p t u → Runs (i::p) s u

theorem sufficient {q p s u} (ok : vc q p s = true) (path : Runs p s u) : q u = true := by
  induction path with
  | done => exact ok
  | cons h mem _ ih =>
    simp [vc,h] at ok
    exact ih (ok.2 _ mem)

theorem productive {q p s} (ok : vc q p s = true) : ∃ t, Runs p s t := by
  induction p generalizing s with
  | nil => exact ⟨_,.done _⟩
  | cons i p ih =>
    cases h : step i s with
    | none => simp [vc,h] at ok
    | some next =>
      cases next with
      | nil => simp [vc,h] at ok
      | cons t ts =>
        simp [vc,h] at ok
        obtain ⟨u,path⟩ := ih ok.1
        exact ⟨u,.cons h (by simp) path⟩

theorem join {q i p s next} (h : step i s = some next)
    (ok : vc q (i::p) s = true) : next ≠ [] ∧ ∀ t ∈ next, vc q p t = true := by
  simp [vc,h] at ok
  exact ⟨by intro e; simp [e] at ok,ok.2⟩

-- A disjoint frame travels unchanged through every admitted instruction.
inductive Framed {α : Type} : List Inst → State → α → State → α → Prop
  | done (s f) : Framed [] s f s f
  | cons {i p s next t u f g} : step i s = some next → t ∈ next →
      Framed p t f u g → Framed (i::p) s f u g

theorem frameAndPost {α : Type} {q p s u} {f g : α} (ok : vc q p s = true)
    (path : Framed p s f u g) : f = g ∧ q u = true := by
  induction path with
  | done => exact ⟨rfl,ok⟩
  | cons h mem _ ih => exact ih ((join h ok).2 _ mem)

def balanced (s : State) : Bool :=
  s.skip == 0 && s.stack.isEmpty && match s.ret with
  | some (.root g) => live s g && exportOK s.extent g
  | some .void | some .nil => s.extent == 0 && s.fields.isEmpty
  | _ => false

structure Outcome where
  events : List Nat
  result : V
  extent : Nat
  fields : List (Nat × Nat × V)
  deriving Repr

def matchesOut (a : Outcome) (s : State) :=
  decide (s.events = a.events ∧ s.ret = some a.result ∧ s.extent = a.extent ∧
          s.fields = a.fields)

def post (outs : List Outcome) (s : State) :=
  balanced s && outs.any (fun o => matchesOut o s)

def accepts (p : List Inst) (s : State) (outs : List Outcome) :=
  decide (s.band.lo ≤ s.band.hi) && CInt.fits i32 s.band.lo && CInt.fits i32 s.band.hi &&
  vc (post outs) p s

theorem allReturns {p s outs} (ok : accepts p s outs = true) :
    (∃ z, s.band.has z) ∧ (∃ t, Runs p s t) ∧
    ∀ t, Runs p s t → balanced t = true ∧ ∃ a ∈ outs, matchesOut a t = true := by
  simp [accepts] at ok
  refine ⟨⟨s.band.lo,Int.le_refl _,ok.1.1.1⟩,productive ok.2,?_⟩
  intro t path
  simpa [post] using sufficient ok.2 path

theorem unknownRefused (q p i) (s : State) (active : s.ret.isSome = false) (here : s.skip = 0) :
    vc q (⟨i,.unknown⟩::p) s = false := by
  simp [vc,step,compute,active,here]
end Crust2.Flow
