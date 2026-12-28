import Coverage

namespace DependencyStudy
open Crust2.Flow Crust2.Link

-- Logical observations only. An absent key never supplies a successful match.
variable {K A : Type}
structure Fact (K A : Type) where
  value : A
  needs : List K

abbrev Env (K A : Type) := K → Option (Fact K A)

inductive Needed (e : Env K A) (root : K → Prop) : K → Prop
  | start {k} : root k → Needed e root k
  | follow {k j f} : Needed e root k → e k = some f → j ∈ f.needs → Needed e root j

def Closed (e : Env K A) (root scope : K → Prop) : Prop :=
  (∀ k, root k → scope k) ∧
  ∀ k f, scope k → e k = some f → ∀ j ∈ f.needs, scope j

theorem least {e : Env K A} {r s : K → Prop} (ok : Closed e r s) :
    ∀ k, Needed e r k → s k := by
  intro k h
  induction h with
  | start a => exact ok.1 _ a
  | follow _ get hit ih => exact ok.2 _ _ ih get _ hit

def Match (e d : Env K A) (r : K → Prop) : Prop :=
  ∀ k, Needed e r k → ∃ f, e k = some f ∧ d k = some f

theorem reach {e d : Env K A} {r : K → Prop} (ok : Match e d r) (k) :
    Needed e r k ↔ Needed d r k := by
  constructor
  · intro h
    induction h with
    | start a => exact .start a
    | follow prior get hit ih =>
      obtain ⟨_,m,n⟩ := ok _ prior
      rw [get] at m
      cases m
      exact .follow ih n hit
  · intro h
    induction h with
    | start a => exact .start a
    | follow _ get hit ih =>
      obtain ⟨_,m,n⟩ := ok _ ih
      rw [get] at n
      cases n
      exact .follow ih m hit

theorem symmetric {e d : Env K A} {r : K → Prop} (ok : Match e d r) : Match d e r := by
  intro k h
  obtain ⟨f,a,b⟩ := ok k ((reach ok k).mpr h)
  exact ⟨f,b,a⟩

-- A derivation may select new dependencies based on an observed answer.
-- There is no rule for an unknown effect or a missing query.
inductive Reads (e : Env K A) (r : K → Prop) {B : Type} : (Env K A → B) → Prop
  | constant (b : B) : Reads e r (fun _ => b)
  | ask (k : K) (f : Option (Fact K A) → Env K A → B) :
      Needed e r k → Reads e r (f (e k)) → Reads e r (fun w => f (w k) w)

theorem agree {e d : Env K A} {r : K → Prop} {B : Type} {q : Env K A → B}
    (ok : Match e d r) (proof : Reads e r q) : q e = q d := by
  induction proof with
  | constant => rfl
  | ask k f used _ ih =>
    obtain ⟨v,h,g⟩ := ok k used
    change f (e k) e = f (d k) d
    rw [← h.trans g.symm]
    exact ih

structure Bundle where
  rows : List Row
  code : List Inst
  excluded : List Nat
  initial : State
  outcomes : List Outcome

theorem scopedResult {e d : Env K A} {r : K → Prop} {q : Env K A → Bundle}
    (ok : Match e d r) (deps : Reads e r q)
    (accepted : discharge (q d).rows (q d).code (q d).excluded (q d).initial (q d).outcomes = true) :
    (∀ row ∈ (q e).rows, row.labels = generate row.site ∧ select row.site ≠ .blocked) ∧
    (∃ t, Runs (q e).code (q e).initial t) ∧
    (∀ t, Runs (q e).code (q e).initial t →
      balanced t = true ∧ ∃ a ∈ (q e).outcomes, matchesOut a t = true) := by
  rw [agree ok deps]
  have result := packetSound accepted
  exact ⟨result.1,result.2.2.2⟩

theorem missing {e d : Env K A} {r : K → Prop} {k} (used : Needed e r k)
    (absent : d k = none) : ¬ Match e d r := by
  intro ok
  obtain ⟨_,_,a⟩ := ok _ used
  rw [absent] at a
  contradiction

theorem changed {e d : Env K A} {r : K → Prop} {k} (used : Needed e r k)
    (mismatch : e k ≠ d k) : ¬ Match e d r := by
  intro ok
  obtain ⟨_,a,b⟩ := ok _ used
  exact mismatch (a.trans b.symm)

-- Two reachable keys and one unrelated key. Equality includes dependency lists.
inductive Key | call | lifetime | spare
open Key
def exampleEnv (spareValue : Nat) : Env Key Nat
  | call => some ⟨1,[lifetime]⟩
  | lifetime => some ⟨42,[]⟩
  | spare => some ⟨spareValue,[]⟩
def root (k : Key) := k = call

theorem lifetimeNeeded : Needed (exampleEnv 0) root lifetime :=
  .follow (.start (k := call) rfl) (f := ⟨1,[lifetime]⟩) rfl (by simp)

theorem irrelevant : Match (exampleEnv 0) (exampleEnv 1) root := by
  intro k h
  have cover : Closed (exampleEnv 0) root (fun j => j ≠ spare) := by
    constructor
    · intro j hj
      change j = call at hj
      subst j
      intro h; cases h
    · intro j f ne g x hx
      cases j <;> simp [exampleEnv] at g ne <;> subst f <;> simp at hx
      subst x; intro eq; cases eq
  have ne := least cover k h
  cases k
  · exact ⟨_,rfl,rfl⟩
  · exact ⟨_,rfl,rfl⟩
  · exact False.elim (ne rfl)

theorem nonconstant : Reads (exampleEnv 0) root (fun e => e lifetime) :=
  .ask lifetime (fun v _ => v) lifetimeNeeded (.constant _)

theorem omittedLifetime : ¬ Match (exampleEnv 0)
    (fun k => match k with | lifetime => none | _ => exampleEnv 0 k) root :=
  missing lifetimeNeeded rfl

theorem hiddenDependency : ¬ Match (exampleEnv 0)
    (fun k => match k with | call => some ⟨1,[]⟩ | _ => exampleEnv 0 k) root :=
  changed (.start (k := call) rfl) (by intro h; cases h)

-- A synthetic empty return, with an active unknown effect on a missing fact.
-- This demonstrates applicability only, with no production decoder claim.
def witness (v : Option (Fact Key Nat)) : Bundle :=
  let site : Site := ⟨0,"FunctionDecl","","",[],[],"other","",""⟩
  let op : Op := if v.isSome then .exit false else .unknown
  ⟨[⟨site,generate site⟩],[⟨0,.nop⟩,⟨0,op⟩],[],
    {band := ⟨0,0⟩, locals := [], extent := 0, gen := 0, fields := []},
    [⟨[],.void,0,[]⟩]⟩

theorem observed : Reads (exampleEnv 0) root (fun e => witness (e lifetime)) :=
  .ask lifetime (fun v _ => witness v) lifetimeNeeded (.constant _)

theorem enabled : let b := witness (exampleEnv 1 lifetime)
    discharge b.rows b.code b.excluded b.initial b.outcomes = true := by decide +kernel

theorem refused : let b := witness none
    discharge b.rows b.code b.excluded b.initial b.outcomes = false := by decide +kernel

theorem transferred : let b := witness (exampleEnv 0 lifetime)
    (∃ t, Runs b.code b.initial t) ∧
    ∀ t, Runs b.code b.initial t → balanced t = true ∧ ∃ a ∈ b.outcomes, matchesOut a t = true :=
  (scopedResult irrelevant observed enabled).2

end DependencyStudy
