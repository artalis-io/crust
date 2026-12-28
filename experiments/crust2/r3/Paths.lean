import Cases
namespace Crust2.Flow
open Crust2.Link CRust.ResourceCFG
set_option maxHeartbeats 6000000
set_option maxRecDepth 8192

-- Interpret input leaves under an arbitrary represented integer.
def evalLeaf (z : Int) : V → V
  | .input => .num z
  | v => v

def signedResult (z y : Int) (lt : Bool) :=
  if lt then (if z < y then (1:Int) else 0) else (if y < z then 1 else 0)

def branchMeaning (i : Inst) (s : State) (z : Int) (ts : List State) : Prop :=
  match i.op, s.stack with
  | .cmp lt, .num y :: v :: vs =>
    ∃ x, evalLeaf z v = .num x ∧ ∀ t ∈ ts,
      t.stack = V.num (signedResult x y lt) :: vs
  | _,_ => True

theorem comparison_correct (i : Inst) (s : State) (z : Int) (ts : List State)
    (inside : s.band.has z) (active : s.ret.isSome = false) (here : s.skip = 0)
    (ok : step i s = some ts) : branchMeaning i s z ts := by
  unfold branchMeaning
  split
  next lt y v vs hop hstack =>
    replace ok := (step_checked ok).1
    simp only [compute,active,here, Bool.false_eq_true,if_false,Nat.lt_irrefl,hop,hstack,pure_bind] at ok
    obtain ⟨b,hb,rest⟩ := Option.bind_eq_some.mp ok
    obtain ⟨a,ha,rest⟩ := Option.bind_eq_some.mp rest
    have eq := Option.some.inj rest
    rw [← eq]
    cases v <;> simp [endpoints] at hb
    · subst b
      exact ⟨_,rfl,by simp [uniform_exact _ _ _ _ _ (by constructor <;> exact Int.le_refl _) ha,signedResult]⟩
    · subst b
      exact ⟨_,rfl,by simp [uniform_exact _ _ _ _ _ inside ha,signedResult]⟩
  next => trivial

theorem band_constant {i s ts t} (ok : step i s = some ts) (mem : t ∈ ts) :
    t.band = s.band := by
  exact (step_checked ok).2 t mem

-- Each step on a reachable prefix retains the input range and its continuation VC.
inductive Prefix : List Inst → State → List Inst → State → Prop
  | start (p s) : Prefix p s p s
  | advance {p s i rest u ts t} : Prefix p s (i::rest) u →
      step i u = some ts → t ∈ ts → Prefix p s rest t

theorem continuation {q p s r u} (ok : vc q p s = true) (path : Prefix p s r u) :
    u.band = s.band ∧ vc q r u = true := by
  induction path with
  | start => exact ⟨rfl,ok⟩
  | advance _ h mem ih => exact ⟨(band_constant h mem).trans ih.1,(join h ih.2).2 _ mem⟩

theorem everyVisit {q p s i r u z} (ok : vc q p s = true) (inside : s.band.has z)
    (path : Prefix p s (i::r) u) (active : u.ret.isSome = false) (here : u.skip = 0) :
    ∃ ts, step i u = some ts ∧ ts ≠ [] ∧ branchMeaning i u z ts ∧
      ∀ t ∈ ts, vc q r t = true := by
  obtain ⟨same,good⟩ := continuation ok path
  cases h : step i u with
  | none => simp [vc,h] at good
  | some ts =>
    have a := join h good
    exact ⟨ts,rfl,a.1,comparison_correct i u z ts (same.symm ▸ inside) active here h,a.2⟩

-- Concrete statement of the constructor property. Truth of the two tests
-- uses comparison_correct. There is no enumeration of int inhabitants.
def inputCase (present : Bool) (z : Int) :=
  if !present then s3_0 else if z < 1 then s3_1 else if 9 < z then s3_3 else s3_2

def clamp (z : Int) := if z < 1 then 1 else if 9 < z then 9 else z

theorem coversInput (present : Bool) (z : Int) (lo : -2147483648 ≤ z) (hi : z ≤ 2147483647) :
    (inputCase present z).band.has z ∧ ∃ t, Runs p3 (inputCase present z) t := by
  cases present
  · exact ⟨⟨lo,hi⟩,sound3_0.2.1⟩
  change _root_.And (Band.has (if z < 1 then s3_1 else if 9 < z then s3_3 else s3_2).band z)
    (∃ t, Runs p3 (if z < 1 then s3_1 else if 9 < z then s3_3 else s3_2) t)
  by_cases a : z < 1
  · rw [if_pos a]
    exact ⟨⟨lo,show z ≤ 0 by omega⟩,sound3_1.2.1⟩
  rw [if_neg a]
  by_cases b : 9 < z
  · rw [if_pos b]
    exact ⟨⟨show 10 ≤ z by omega,hi⟩,sound3_3.2.1⟩
  rw [if_neg b]
  exact ⟨⟨show 1 ≤ z by omega,show z ≤ 9 by omega⟩,sound3_2.2.1⟩

def creationPost (present : Bool) (z : Int) (t : State) : Prop :=
  balanced t = true ∧
  ((t.ret = some .nil ∧ t.extent = 0 ∧ t.fields = [] ∧
    t.events = (if present then [0] else [])) ∨
   (present = true ∧ t.events = [1] ∧ t.ret = some (.root 0) ∧ t.extent = 16 ∧
    ∃ v, t.fields = [(8,8,.instanceRef),(0,4,v)] ∧ evalLeaf z v = .num (clamp z)))

theorem creation (present : Bool) (z : Int) (t : State)
    (path : Runs p3 (inputCase present z) t) : creationPost present z t := by
  cases present
  · obtain ⟨safe,h⟩ := sound3_0.2.2 t path
    simp [q3_0,matchesOut] at h
    exact ⟨safe,.inl ⟨h.2.1,h.2.2.1,h.2.2.2,h.1⟩⟩
  simp only [inputCase,Bool.not_true,Bool.false_eq_true,if_false] at path
  split at path
  · obtain ⟨safe,h⟩ := sound3_1.2.2 t path
    simp [q3_1,matchesOut] at h
    rcases h with a|b
    · exact ⟨safe,.inr ⟨rfl,a.1,a.2.1,a.2.2.1,_,a.2.2.2,by simp_all [evalLeaf,clamp] <;> (repeat split) <;> omega⟩⟩
    exact ⟨safe,.inl ⟨b.2.1,b.2.2.1,b.2.2.2,b.1⟩⟩
  split at path
  · obtain ⟨safe,h⟩ := sound3_3.2.2 t path
    simp [q3_3,matchesOut] at h
    rcases h with a|b
    · exact ⟨safe,.inr ⟨rfl,a.1,a.2.1,a.2.2.1,_,a.2.2.2,by simp_all [evalLeaf,clamp] <;> (repeat split) <;> omega⟩⟩
    exact ⟨safe,.inl ⟨b.2.1,b.2.2.1,b.2.2.2,b.1⟩⟩
  obtain ⟨safe,h⟩ := sound3_2.2.2 t path
  simp [q3_2,matchesOut] at h
  rcases h with a|b
  · exact ⟨safe,.inr ⟨rfl,a.1,a.2.1,a.2.2.1,_,a.2.2.2,by simp_all [evalLeaf,clamp] <;> (repeat split) <;> omega⟩⟩
  exact ⟨safe,.inl ⟨b.2.1,b.2.2.1,b.2.2.2,b.1⟩⟩

def retiredPost (events : List Nat) (t : State) :=
  balanced t = true ∧ t.events = events ∧ t.ret = some .void ∧ t.extent = 0 ∧ t.fields = []

theorem consume (t : State) (path : Runs p2 s2_0 t) : retiredPost [2] t := by
  simpa [retiredPost,q2_0,matchesOut] using sound2_0.2.2 t path

theorem nullableConsume (present : Bool) (t : State)
    (path : Runs p4 (if present then s4_1 else s4_0) t) :
    retiredPost (if present then [2] else []) t := by
  cases present
  · simpa [retiredPost,q4_0,matchesOut] using sound4_0.2.2 t path
  · simpa [retiredPost,q4_1,matchesOut] using sound4_1.2.2 t path

def possible (q : State → Bool) : List Inst → State → Bool
  | [], s => q s
  | i::p, s => (step i s).any (List.any · (possible q p))

theorem reachable {q p s} (ok : possible q p s = true) : ∃ t, Runs p s t ∧ q t = true := by
  induction p generalizing s with
  | nil => exact ⟨_,.done _,ok⟩
  | cons i p ih =>
    cases h : step i s with
    | none => simp [possible,h] at ok
    | some next =>
      simp [possible,h] at ok
      obtain ⟨t,mem,good⟩ := ok
      obtain ⟨u,path,done⟩ := ih good
      exact ⟨u,.cons h mem path,done⟩

theorem allocationBoth :
    ∀ s ∈ [s3_1,s3_2,s3_3], (∃ t, Runs p3 s t ∧ (t.events == [1]) = true) ∧
                           (∃ t, Runs p3 s t ∧ (t.events == [0]) = true) := by
  intro s mem
  simp at mem
  rcases mem with e|e|e <;> subst s <;>
    exact ⟨reachable (q := fun t => t.events == [1]) (by decide +kernel),
           reachable (q := fun t => t.events == [0]) (by decide +kernel)⟩

theorem missingFailure : accepts p3 s3_2 (q3_2.take 1) = false := by decide +kernel
theorem missingSuccess : accepts p3 s3_2 (q3_2.drop 1) = false := by decide +kernel
theorem missingDestruction : accepts (p2.filter (·.id != 14)) s2_0 q2_0 = false := by decide +kernel
theorem omittedReturn : accepts (p4.filter (·.id != 7)) s4_0 q4_0 = false := by decide +kernel
theorem badTest : accepts (p3.map fun i => if i.id == 14 then ⟨14,.cmp false⟩ else i)
    s3_1 q3_1 = false := by decide +kernel
theorem badJoin : accepts p3 s3_1 q3_3 = false := by decide +kernel
theorem lost : balanced {s2_0 with ret := some .void} = false := by decide +kernel
theorem stale : balanced {s2_0 with gen := 1, ret := some (.root 0)} = false := by decide +kernel
theorem doubleDrop : accepts (p2.dropLast ++ p2) s2_0 q2_0 = false := by decide +kernel
theorem duplicateOwner :
    step ⟨1,.obtainBytes 1⟩ {s2_0 with stack := [.bytes 16,.instanceRef,.provider 1]} = none := by rfl
theorem wrongProvider : accepts (p2.map fun i =>
    if i.id == 14 then ⟨14,.dropBytes 0⟩ else i) s2_0 q2_0 = false := by decide +kernel
theorem contrary : accepts p3 {s3_0 with band := ⟨3,2⟩} q3_0 = false := by decide +kernel
end Crust2.Flow
