import L0FullRows
namespace CRust.ResourceCFG.Cut
open L0Loop GraphArithmetic
set_option maxHeartbeats 3000000
set_option maxRecDepth 8192

/-- Single carried unsigned scalar, one dedicated scratch symbol. The
    specialization is fixed for the duration of a segment. -/
structure Plan where
  graph : Program
  instanceAt : Env → Program
  pc : Nat
  localSlot : Slot
  column : Slot
  scratch : Slot
  facts : Slot
  resultId : Nat
  resultPC : Nat
  ty : CInt.Ty
  head : Store
  invariant : Context
  frame : Context
  goals : Nat → Context

def point (p : Plan) (h : AllocationHistory) (i v : Nat) : ExecutionPoint :=
  ⟨p.pc,v,p.head,h,[],i⟩

def Active (p : Plan) (e : Env) :=
  Holds (pathContext p.graph p.head p.frame) e ∧ Holds p.invariant e

def Checked (p : Plan) (s : Store) (rs : Context) (e : Env) (goals : Context) :=
  s[p.facts]? = some (.facts rs) ∧ Holds (pathContext p.graph s rs) e ∧
  ∀ r ∈ goals, pathEntails (pathContext p.graph s rs) r = true

theorem checked_sound {p s rs e goals} (cert : Checked p s rs e goals) : Holds goals e :=
  fun _ m => pathEntails_sound (cert.2.2 _ m) cert.2.1

/-- Only the result of the designated instruction in the current invocation
    and immediately preceding visit can cross the seam. -/
def Result (p : Plan) (q : ExecutionPoint) (z : Int) :=
  ∃ d : ScalarDefinition, q.definitions = [(p.resultId,d)] ∧
    d.instruction = p.resultId ∧ d.invocation = q.invocation ∧ d.pc = p.resultPC ∧
    d.visit + 1 = q.visit ∧ d.value = ⟨p.ty,z⟩ ∧ CInt.checked p.ty z = some z

theorem result_unique {p q a b} (ha : Result p q a) (hb : Result p q b) : a = b := by
  obtain ⟨d,h,_,_,_,_,dv,_⟩ := ha
  obtain ⟨d',h',_,_,_,_,dv',_⟩ := hb
  rw [h] at h'
  simp at h'
  subst d'
  rw [dv] at dv'
  exact (CInt.Val.mk.inj dv').2

def Rebind (p : Plan) (s : Store) (rs : Context) :=
  s[p.localSlot]? = some (.value p.scratch) ∧
  s[p.scratch]? = some (.range 0 (2^p.ty.bits-1)) ∧
  keep [p.column,p.scratch] rs = p.frame ∧
  (((s.set p.localSlot (.value p.column)).set p.scratch .empty).set p.facts (.facts p.frame)) = p.head

def obligations (p : Plan) := pathContext p.graph p.head p.frame ++ p.invariant
def liftRow (p : Plan) (row : Row) :=
  (row.set (p.column+1) 0).set (p.scratch+1) (row.getD (p.column+1) 0)

structure Shape (p : Plan) : Prop where
  transfer : ∀ row ∈ obligations p, ∀ e z,
    value (liftRow p row) (put e p.scratch z) = value row (put e p.column z)
  types : p.graph.slots[p.localSlot]? = some .extent ∧
    p.graph.slots[p.column]? = some .symbol ∧ p.graph.slots[p.scratch]? = some .symbol ∧
    p.graph.slots[p.facts]? = some .facts
  disjoint : [p.localSlot,p.column,p.scratch,p.facts].Nodup
  vacant : p.head[p.scratch]? = some .empty
  carried : p.head[p.localSlot]? = some (.value p.column)
  ranged : p.head[p.column]? = some (.range 0 (2^p.ty.bits - 1))
  facts : p.graph.factsSlot = some p.facts ∧ p.head[p.facts]? = some (.facts p.frame)
  unaliased : ∀ j : Nat, p.head[j]? ≠ some (.value p.scratch)
  stable : ∀ r ∈ p.frame, ∀ k ∈ [p.column,p.scratch], mentions r k = false
  noScratch : ∀ r ∈ p.invariant, mentions r p.scratch = false

theorem unchanged {p s rs} (h : Rebind p s rs) (j : Nat)
    (a : j ≠ p.localSlot) (b : j ≠ p.scratch) (c : j ≠ p.facts) :
    s[j]? = p.head[j]? := by
  rw [← h.2.2.2]
  simp [List.getElem?_set,Ne.symm a,Ne.symm b,Ne.symm c]

theorem retained {p : Plan} {s rs e z} (h : Rebind p s rs)
    (ctx : Holds rs e) : Holds p.frame (put e p.column z) := by
  rw [← h.2.2.1]
  apply keep_preserved (fresh := []) ctx
  · intro j hj _
    have ne : j ≠ p.column := by intro eq; exact hj (by simp [eq])
    simp [put,ne]
  · simp

/-- A raw segment visits actual model successors. The first return to
    the declared header ends it. No proof of the invariant is assumed. -/
inductive Segment (p : Plan) (e : Env) :
    Bool → ExecutionPoint → ExecutionPoint → Prop where
  | stop : Segment p e b q q
  | step : (b = true ∨ q.pc ≠ p.pc) →
      L0Link.edge (p.instanceAt e) q t → Segment p e false t u → Segment p e b q u

/-- Every finite run uses only pinned concrete edges, model returns, and
    the checked instruction value at a back edge. No correctness test in Runs. -/
inductive Runs (p : Plan) (h : AllocationHistory) (i : Nat) :
    Nat → Nat → Env → BlockValues → ReturnEvidence → Prop where
  | last : Segment p e true (point p h i v) q →
      evaluateOutcomeAt .scalar (p.instanceAt e) q [] = some (f,r) →
      Runs p h i v 0 e f r
  | more : Segment p e true (point p h i v) q → q.pc = p.pc → v < q.visit →
      Result p q z → Runs p h i q.visit n (put e p.column z) f r →
      Runs p h i v (n+1) e f r

/-- Paired induction over finite acyclic segments. Every concrete successor
    must match a symbolic one, including successors from literal tests. -/
inductive Cert (p : Plan) (h : AllocationHistory) (i : Nat) (e : Env) :
    Bool → ExecutionPoint → ExecutionPoint → Prop where
  | node {b q a cs ss} (choose : ExecutionPoint → ExecutionPoint) :
      (b = true ∨ q.pc ≠ p.pc) → q.pc = a.pc →
      evaluateOutcomeAt .scalar (p.instanceAt e) q [] = none →
      allNextPoints (p.instanceAt e) q = some cs → cs ≠ [] →
      allNextPoints p.graph a = some ss →
      (∀ t ∈ cs, choose t ∈ ss) → (∀ t ∈ cs, Cert p h i e false t (choose t)) → Cert p h i e b q a
  | restart {q a z rs} :
      q.pc = p.pc → a.pc = p.pc → q.visit = a.visit →
      q.history = h → a.history = h → q.invocation = i → a.invocation = i →
      q.store = p.head → a.definitions = [] →
      evaluateOutcomeAt .scalar (p.instanceAt e) q [] = none →
      Result p q z → Rebind p a.store rs →
      Checked p a.store rs (put e p.scratch z) ((obligations p).map (liftRow p)) →
      Cert p h i e false q a
  | finish {b q a f r rs sf sr} :
      q.pc ≠ p.pc → q.pc = a.pc → f.pc = q.pc →
      allNextPoints (p.instanceAt e) q = none → allNextPoints p.graph a = none →
      evaluateOutcomeAt .scalar (p.instanceAt e) q [] = some (f,r) →
      f.history = h → f.invocation = i → f.store = p.head →
      a.store[p.localSlot]? = some (.value p.column) → r.value = ⟨p.ty,e p.column⟩ →
      evaluateOutcomeAt .scalar p.graph a [⟨p.ty,e p.column⟩] = some (sf,sr) →
      sf.store = a.store → sf.history = h → sf.invocation = i → sf.pc = f.pc →
      sr.value = r.value →
      Checked p a.store rs e (p.goals f.pc) → Cert p h i e b q a
end CRust.ResourceCFG.Cut
