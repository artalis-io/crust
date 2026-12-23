import ResourceCFG
namespace CRust.ResourceCFG
namespace L0Loop

/-! # L0 formal gate: scalar loop invariants by the cut rule (loop-formal-design.md §1–§2)

Two layers.

1. `Cut`: the cut rule's soundness for any loop system. Paths go from a loop head, through the body, back to the
   head or out to a return. Acceptance checks establishment on entry, preservation from every head state
   satisfying the invariant, and the return obligation on every return reachable from such a state without passing
   the head. Then every execution, with any finite number of iterations, satisfies the return obligation.
2. `Rows`: the model-level freshening of loop-modified symbols and the establishment check over the pinned model's
   affine rows (`GraphArithmetic.Row`). Both are proved sound for **any sound entailment checker**, monotone or not,
   and instantiated with the model's `pathEntails` through `pathEntails_sound` alone. No theorem assumes that the
   checker accepts a stronger context. -/

/-! ## 1. Cut soundness over a loop system -/

/-- A loop system. `body s t`: one step that does not leave the loop body. `back s t`: the back edge into the head.
`exit s t`: a step leaving the loop (towards returns). `ret s`: a normal return. -/
structure System (S : Type) where
  body : S → S → Prop
  back : S → S → Prop
  exit : S → S → Prop
  ret : S → Prop

/-- Within-iteration reachability from a head state: body steps, possibly followed by an exit and further
(non-loop) steps, without taking the back edge. -/
inductive Within {S} (sys : System S) : S → S → Prop
  | refl s : Within sys s s
  | body {s t u} : sys.body s t → Within sys t u → Within sys s u
  | exit {s t u} : sys.exit s t → Within sys t u → Within sys s u

/-- An execution from a head state: a sequence of iterations (each Within, then the back edge into the head),
ending Within the last iteration at some state. `n` counts the back edges taken. -/
inductive Runs {S} (sys : System S) : Nat → S → S → Prop
  | last {s u} : Within sys s u → Runs sys 0 s u
  | iterate {n s t h u} : Within sys s t → sys.back t h → Runs sys n h u → Runs sys (n + 1) s u

/-- What acceptance by the cut rule guarantees, semantically. `Inv` is the invariant's meaning (the
concretization of the havoc'd head state), `Post` the return obligation. -/
structure Accepted {S} (sys : System S) (entry : S) (Inv Post : S → Prop) : Prop where
  establish : Inv entry
  preserve : ∀ s t h, Inv s → Within sys s t → sys.back t h → Inv h
  returns : ∀ s u, Inv s → Within sys s u → sys.ret u → Post u

/-- T3/T4 (abstract): with acceptance, every execution from the entry state, with any finite number of
iterations, satisfies the return obligation at every normal return it reaches. -/
theorem cut_sound {S} {sys : System S} {entry : S} {Inv Post : S → Prop} (acc : Accepted sys entry Inv Post) :
    ∀ n u, Runs sys n entry u → sys.ret u → Post u := by
  have key : ∀ n s u, Inv s → Runs sys n s u → sys.ret u → Post u := by
    intro n
    induction n with
    | zero => intro s u hi hr hu; cases hr with | last hw => exact acc.returns s u hi hw hu
    | succ n ih =>
      intro s u hi hr hu
      cases hr with
      | iterate hw hb hrest => exact ih _ u (acc.preserve _ _ _ hi hw hb) hrest hu
  exact fun n u hr hu => key n entry u acc.establish hr hu

/-- The invariant holds at every head state an execution reaches (arbitrary finite iteration preservation). -/
theorem invariant_at_heads {S} {sys : System S} {entry : S} {Inv Post : S → Prop} (acc : Accepted sys entry Inv Post) :
    ∀ s t h, Inv s → Within sys s t → sys.back t h → Inv h := acc.preserve

/-- Early returns: a return reached inside the body of some iteration (before its back edge) satisfies the
obligation, because it is a `Within` path from a head state satisfying the invariant. -/
theorem early_return_sound {S} {sys : System S} {entry : S} {Inv Post : S → Prop} (acc : Accepted sys entry Inv Post)
    {s u : S} (hi : Inv s) (hw : Within sys s u) (hu : sys.ret u) : Post u := acc.returns s u hi hw hu

/-! ## 2. Freshening and establishment over the model's affine rows -/

open GraphArithmetic

/-- A sound entailment checker: every accepted goal holds under every valuation of the context. Monotonicity is
neither required nor assumed. -/
def SoundChecker (ent : Context → Row → Bool) : Prop :=
  ∀ ctx r env, ent ctx r = true → Holds ctx env → value r env ≤ 0

/-- The model's checker is sound (its only property used here). -/
theorem pathEntails_soundChecker : SoundChecker pathEntails := fun _ _ _ h v => pathEntails_sound h v

/-- The dot product depends only on the valuation at the row's nonzero coefficients. -/
theorem dot_congr (r : List Int) (e e' : Nat → Int) (h : ∀ i, r.getD i 0 ≠ 0 → e i = e' i) :
    CInt.Affine.dot r e = CInt.Affine.dot r e' := by
  induction r generalizing e e' with
  | nil => rfl
  | cons c rest ih =>
    simp only [CInt.Affine.dot]
    have h0 : c * e 0 = c * e' 0 := by
      by_cases hc : c = 0
      · simp [hc]
      · rw [h 0 (by simpa using hc)]
    rw [h0, ih (fun i => e (i + 1)) (fun i => e' (i + 1)) (fun i hi => h (i + 1) (by simpa using hi))]

/-- A row's support: the slots with a nonzero coefficient. -/
def mentions (r : Row) (k : Nat) : Bool := r.getD (k + 1) 0 != 0

/-- Frame preservation: the kept facts are exactly the rows mentioning no carried symbol. -/
def keep (carried : List Nat) (rows : Context) : Context := rows.filter fun r => carried.all fun k => !mentions r k

/-- Preservation of unmodified facts: every kept row holds under any valuation that agrees with the old one except
at carried and fresh symbols, provided the rows mention no fresh symbol. -/
theorem keep_preserved {carried fresh : List Nat} {rows : Context} {env env' : Nat → Int}
    (valid : Holds rows env) (agree : ∀ k, k ∉ carried → k ∉ fresh → env' k = env k)
    (freshUnused : ∀ r ∈ rows, ∀ k ∈ fresh, mentions r k = false) :
    Holds (keep carried rows) env' := by
  intro r hr
  obtain ⟨mem, notCarried⟩ := List.mem_filter.mp hr
  have hv := valid r mem
  have same : value r env' = value r env := by
    unfold value
    apply dot_congr
    intro i hi
    cases i with
    | zero => rfl
    | succ k =>
    show env' k = env k
    have hk : mentions r k = true := by simpa [mentions] using hi
    by_cases hc : k ∈ carried
    · have := (List.all_eq_true.mp notCarried) k hc
      simp [hk] at this
    · by_cases hf : k ∈ fresh
      · have := freshUnused r mem k hf
        simp [hk] at this
      · exact agree k hc hf
  rw [same]; exact hv

/-- The loop specification: the carried symbols (every symbol the body redefines) and the invariant's rows, over
the current symbols. Freshening is forgetting: at the head, the carried symbols may take any values satisfying
the invariant (the meaning of fresh symbols); every fact mentioning one of them is dropped. -/
structure Spec where
  carried : List Nat
  inv : Context

/-- Establishment (conservative): the checker accepts every invariant row in the current context. A checker that
cannot establish one row refuses. -/
def establish (ent : Context → Row → Bool) (sp : Spec) (ctx : Context) : Bool := sp.inv.all fun r => ent ctx r

/-- Preservation at a back edge: the same check in the back edge's context. -/
def preserve := establish

/-- The head's facts after freshening: the kept rows, then the invariant. -/
def havoc (sp : Spec) (rows : Context) : Context := keep sp.carried rows ++ sp.inv

/-- Two valuations agree off the carried symbols. -/
def AgreeOff (carried : List Nat) (env env' : Nat → Int) : Prop := ∀ k, k ∉ carried → env' k = env k

/-- Conservative refusal: establishment accepts only if the checker accepted every invariant row. -/
theorem establish_refuses {ent sp ctx} (h : establish ent sp ctx = true) : ∀ r ∈ sp.inv, ent ctx r = true := by
  intro r hr; exact (List.all_eq_true.mp h) r hr

/-- Invariant establishment (semantic): with a sound checker, every invariant row holds under every valuation of
the current context. Only soundness is used: the checker need not be monotone. -/
theorem establish_sound {ent sp ctx env} (sound : SoundChecker ent) (h : establish ent sp ctx = true)
    (valid : Holds ctx env) : Holds sp.inv env :=
  fun r hr => sound _ r env (establish_refuses h r hr) valid

/-- Sound abstraction of loop-head states (freshening and preservation of unmodified facts): if the current
context holds under `env` and establishment accepted, then the head's facts hold under `env`, and under every
re-valuation `env'` of the carried symbols that satisfies the invariant. -/
theorem havoc_sound {ent sp rows ctx env env'} (sound : SoundChecker ent) (sub : ∀ r ∈ rows, r ∈ ctx)
    (h : establish ent sp ctx = true) (valid : Holds ctx env) (agree : AgreeOff sp.carried env env')
    (inv' : Holds sp.inv env') : Holds (havoc sp rows) env ∧ Holds (havoc sp rows) env' := by
  have rowsValid : Holds rows env := fun r hr => valid r (sub r hr)
  have keptSelf : Holds (keep sp.carried rows) env :=
    keep_preserved (fresh := []) rowsValid (fun _ _ _ => rfl) (fun _ _ _ hk => absurd hk (by simp))
  have kept' : Holds (keep sp.carried rows) env' :=
    keep_preserved (fresh := []) rowsValid (fun k hc _ => agree k hc) (fun _ _ _ hk => absurd hk (by simp))
  have invSelf := establish_sound sound h valid
  refine ⟨fun r hr => ?_, fun r hr => ?_⟩
  · rcases List.mem_append.mp hr with a | b
    · exact keptSelf r a
    · exact invSelf r b
  · rcases List.mem_append.mp hr with a | b
    · exact kept' r a
    · exact inv' r b

/-- Stale facts are excluded: no kept row mentions a carried symbol. -/
theorem keep_no_stale (carried : List Nat) (rows : Context) : ∀ r ∈ keep carried rows, ∀ k ∈ carried, mentions r k = false := by
  intro r hr k hk
  have := (List.all_eq_true.mp (List.mem_filter.mp hr).2) k hk
  simpa using this

/-- Exit guarantees: on the exit edge the path facts are the head's facts and the negated loop condition; a sound
checker's acceptance of an exit obligation there makes it hold for every valuation reaching the exit. -/
theorem exit_sound {ent : Context → Row → Bool} {sp : Spec} {rows : Context} {negCond goal : Row} {env : Nat → Int}
    (sound : SoundChecker ent) (h : ent (havoc sp rows ++ [negCond]) goal = true)
    (head : Holds (havoc sp rows) env) (exited : value negCond env ≤ 0) : value goal env ≤ 0 := by
  apply sound _ goal env h
  intro r hr
  rcases List.mem_append.mp hr with a | b
  · exact head r a
  · simp at b; subst b; exact exited

/-- The model's checker instantiates every theorem above (by soundness alone). -/
theorem model_establish_sound {sp ctx env} (h : establish pathEntails sp ctx = true) (valid : Holds ctx env) :
    Holds sp.inv env := establish_sound pathEntails_soundChecker h valid

/-! ## 3. Non-vacuity and adversarial witnesses (kernel-checked; `decide` and explicit derivations) -/

/-- The scalar loop of `comp_tlsq_grow_cap`, as a loop system over (pc, ncap, need): pc 0 is the head, 1 the body,
2 the return. `while (ncap < need) ncap *= 2; return ncap;` -/
def grow : System (Nat × Nat × Nat) where
  body s t := s.1 = 0 ∧ s.2.1 < s.2.2 ∧ t = (1, s.2.1 * 2, s.2.2)
  back s t := s.1 = 1 ∧ t = (0, s.2.1, s.2.2)
  exit s t := s.1 = 0 ∧ ¬ s.2.1 < s.2.2 ∧ t = (2, s.2.1, s.2.2)
  ret s := s.1 = 2

/-- The obligation: the result is at least `need` (`ensures result >= need`). -/
def growPost (s : Nat × Nat × Nat) : Prop := s.2.2 ≤ s.2.1
/-- The invariant (`true` in the design; here it also records that pc is the head). -/
def growInv (s : Nat × Nat × Nat) : Prop := s.1 = 0

theorem grow_accepted (entry : Nat × Nat × Nat) (h0 : entry.1 = 0) : Accepted grow entry growInv growPost := by
  refine ⟨h0, ?_, ?_⟩
  · intro s t h _ _ hb
    obtain ⟨_, he⟩ := hb
    rw [he]; rfl
  · intro s u hi hw hu
    cases hw with
    | refl => exact absurd (hi.symm.trans hu) (by decide)
    | body hb hw =>
      obtain ⟨_, _, ht⟩ := hb
      subst ht
      cases hw with
      | refl => exact absurd (show (1 : Nat) = 2 from hu) (by decide)
      | body hb' _ => exact absurd (show (1 : Nat) = 0 from hb'.1) (by decide)
      | exit hb' _ => exact absurd (show (1 : Nat) = 0 from hb'.1) (by decide)
    | exit he hw =>
      obtain ⟨_, hn, ht⟩ := he
      subst ht
      cases hw with
      | refl => exact Nat.not_lt.mp hn
      | body hb' _ => exact absurd (show (2 : Nat) = 0 from hb'.1) (by decide)
      | exit hb' _ => exact absurd (show (2 : Nat) = 0 from hb'.1) (by decide)

/-- Zero iterations: ncap = 8 already covers need = 5. -/
theorem grow_zero : Runs grow 0 (0, 8, 5) (2, 8, 5) :=
  .last (.exit ⟨rfl, by decide, rfl⟩ (.refl _))

/-- One iteration: 3 → 6 ≥ 5. -/
theorem grow_one : Runs grow 1 (0, 3, 5) (2, 6, 5) :=
  .iterate (.body ⟨rfl, by decide, rfl⟩ (.refl _)) ⟨rfl, rfl⟩ (.last (.exit ⟨rfl, by decide, rfl⟩ (.refl _)))

/-- Multiple iterations: 1 → 2 → 4 → 8 ≥ 5. -/
theorem grow_three : Runs grow 3 (0, 1, 5) (2, 8, 5) :=
  .iterate (.body ⟨rfl, by decide, rfl⟩ (.refl _)) ⟨rfl, rfl⟩
    (.iterate (.body ⟨rfl, by decide, rfl⟩ (.refl _)) ⟨rfl, rfl⟩
      (.iterate (.body ⟨rfl, by decide, rfl⟩ (.refl _)) ⟨rfl, rfl⟩
        (.last (.exit ⟨rfl, by decide, rfl⟩ (.refl _)))))

/-- The soundness theorem applied to each witness (all hypotheses discharged). -/
theorem grow_witnesses : growPost (2, 8, 5) ∧ growPost (2, 6, 5) :=
  ⟨cut_sound (grow_accepted _ rfl) 3 _ grow_three rfl, cut_sound (grow_accepted _ rfl) 1 _ grow_one rfl⟩

/-- An early return: the loop with a guard (`if (ncap > LIMIT) return ncap;`), pc 3 the early return. -/
def guarded : System (Nat × Nat × Nat) where
  body s t := (s.1 = 0 ∧ s.2.1 < s.2.2 ∧ t = (1, s.2.1, s.2.2)) ∨
              (s.1 = 1 ∧ s.2.1 ≤ 100 ∧ t = (4, s.2.1 * 2, s.2.2))
  back s t := s.1 = 4 ∧ t = (0, s.2.1, s.2.2)
  exit s t := (s.1 = 0 ∧ ¬ s.2.1 < s.2.2 ∧ t = (2, s.2.1, s.2.2)) ∨ (s.1 = 1 ∧ 100 < s.2.1 ∧ t = (3, s.2.1, s.2.2))
  ret s := s.1 = 2 ∨ s.1 = 3

theorem guarded_early : Runs guarded 1 (0, 60, 500) (3, 120, 500) :=
  .iterate (.body (Or.inl ⟨rfl, by decide, rfl⟩) (.body (Or.inr ⟨rfl, by decide, rfl⟩) (.refl _))) ⟨rfl, rfl⟩
    (.last (.body (Or.inl ⟨rfl, by decide, rfl⟩) (.exit (Or.inr ⟨rfl, by decide, rfl⟩) (.refl _))))

/-- Adversarial: a false invariant is not established at entry (acceptance is impossible). -/
theorem false_invariant_refused : ¬ (fun s : Nat × Nat × Nat => 5 ≤ s.2.1) (0, 1, 8) := by decide

/-- Adversarial: an invariant established at entry but not preserved (`ncap ≤ need`: 3 ≤ 5, then 6 > 5), so the
preservation obligation fails and the loop is refused. -/
theorem failed_preservation :
    ¬ (∀ s t h, (fun s : Nat × Nat × Nat => s.2.1 ≤ s.2.2) s → Within grow s t → grow.back t h →
        (fun s : Nat × Nat × Nat => s.2.1 ≤ s.2.2) h) := by
  intro hp
  have := hp (0, 3, 5) (1, 6, 5) (0, 6, 5) (by decide) (.body ⟨rfl, by decide, rfl⟩ (.refl _)) ⟨rfl, rfl⟩
  exact absurd this (by decide)

/-- Adversarial: a stale fact. The entry fact `ncap ≤ 1` (row [-1, 1], slot 0 = ncap) holds at entry (ncap = 1)
but not after one iteration (ncap = 2); freshening drops it, because it mentions the carried symbol. -/
theorem stale_fact_dropped :
    keep [0] [[-1, 1]] = [] ∧ value [-1, 1] (fun _ => 1) ≤ 0 ∧ ¬ value [-1, 1] (fun _ => 2) ≤ 0 := by
  refine ⟨by decide, by decide, by decide⟩

/-- A fact not mentioning the carried symbol is kept (`need ≤ 8`, slot 1). -/
theorem unmodified_fact_kept : keep [0] [[-8, 0, 1]] = [[-8, 0, 1]] := by decide

end L0Loop
end CRust.ResourceCFG
namespace CRust.ResourceCFG.L0Loop
open GraphArithmetic

/- Proof-only scalar paths. A branch partitions integer valuations. A back edge is a
   leaf, so a derivation cannot unroll the loop or omit a successor. -/
abbrev Env := Nat → Int
def put (e : Env) (k : Nat) (z : Int) : Env := fun j => if j = k then z else e j

inductive Tree where
  | back
  | done (early : Bool)
  | test (guard : Row) (yes no : Tree)
  | assign (slot : Nat) (ty : CInt.Ty) (rhs : Row) (rest : Tree)

/-- Mathematical paths include out-of-range results. Safety must rule those out,
    rather than losing all paths at the first overflowing assignment. -/
inductive Path : Tree → Env → Option Bool → Env → Prop where
  | back : Path .back e none e
  | done : Path (.done b) e (some b) e
  | yes : value g e ≤ 0 → Path y e b u → Path (.test g y n) e b u
  | no : 0 < value g e → Path n e b u → Path (.test g y n) e b u
  | write : Path t (put e k (value r e)) b u → Path (.assign k ty r t) e b u

def Safe : Tree → Env → Prop
  | .back, _ | .done _, _ => True
  | .test g y n, e => (value g e ≤ 0 → Safe y e) ∧ (0 < value g e → Safe n e)
  | .assign k ty r t, e =>
    CInt.checked ty (value r e) = some (value r e) ∧ Safe t (put e k (value r e))

/-- The arithmetic checker must discharge every bound and every postcondition.
    Row identities below are universal algebraic equalities proved in Lean, independent
    of path feasibility. The continuation may use only justified rows. -/
inductive Derives (ent : Context → Row → Bool) (sp : Spec) (post : Bool → Context) :
    Context → Tree → Prop where
  | back : preserve ent sp c = true → Derives ent sp post c .back
  | done : (∀ r ∈ post b, ent c r = true) → Derives ent sp post c (.done b)
  | test : Derives ent sp post (g :: c) y → Derives ent sp post (negatedGoal g :: c) n →
      Derives ent sp post c (.test g y n)
  | assign {k ty r c t d lo hi} :
      k ∈ sp.carried →
      (∀ e, value lo e = CInt.lower ty - value r e) →
      (∀ e, value hi e = value r e - CInt.upper ty) →
      ent c lo = true → ent c hi = true →
      (∀ a ∈ d, ∃ q, (∀ e, value a (put e k (value r e)) = value q e) ∧ ent c q = true) →
      Derives ent sp post d t → Derives ent sp post c (.assign k ty r t)

theorem dotOpposite (r : Row) (e : Env) :
    CInt.Affine.dot (r.map Neg.neg) e = -CInt.Affine.dot r e := by
  induction r generalizing e with
  | nil => simp [CInt.Affine.dot]
  | cons c cs ih => simp [CInt.Affine.dot, ih, Int.neg_mul]; omega

theorem step_substitution {ent sp post c t} (sound : SoundChecker ent)
    (cert : Derives ent sp post c t) :
    ∀ e, Holds c e → Safe t e ∧ ∀ b u, Path t e b u →
      AgreeOff sp.carried e u ∧ Holds (b.elim sp.inv post) u := by
  induction cert with
  | back h =>
    intro e he
    refine ⟨trivial, ?_⟩
    intro b u p
    cases p
    exact ⟨fun _ _ => rfl, establish_sound sound h he⟩
  | done h =>
    intro e he
    refine ⟨trivial, ?_⟩
    intro b u p
    cases p
    exact ⟨fun _ _ => rfl, fun r hr => sound _ _ _ (h r hr) he⟩
  | @test g c y n _ _ iy ino =>
    intro e he
    have left (h : value g e ≤ 0) : Holds (g :: c) e := by
      intro r hr
      rcases List.mem_cons.mp hr with rfl | m
      · exact h
      · exact he _ m
    have right (h : 0 < value g e) : Holds (negatedGoal g :: c) e := by
      intro r hr
      rcases List.mem_cons.mp hr with rfl | m
      · cases g <;> simp [negatedGoal, value, CInt.Affine.dot, dotOpposite] at h ⊢ <;> omega
      · exact he _ m
    refine ⟨⟨fun h => (iy e (left h)).1, fun h => (ino e (right h)).1⟩, ?_⟩
    intro b u p
    cases p with
    | yes h p => exact (iy e (left h)).2 b u p
    | no h p => exact (ino e (right h)).2 b u p
  | @assign k ty r c t d lo hi mem low high hl hh sub _ ih =>
    intro e he
    have l := sound _ _ _ hl he
    have h := sound _ _ _ hh he
    rw [low] at l
    rw [high] at h
    have fit : CInt.fits ty (value r e) = true := decide_eq_true ⟨by omega, by omega⟩
    have next : Holds d (put e k (value r e)) := by
      intro a ha
      obtain ⟨q, eq, ok⟩ := sub _ ha
      rw [eq]
      exact sound _ _ _ ok he
    refine ⟨⟨by simp [CInt.checked, fit], (ih _ next).1⟩, ?_⟩
    intro b u p
    cases p with
    | write w =>
      obtain ⟨off, valid⟩ := (ih _ next).2 _ _ w
      refine ⟨?_, valid⟩
      intro j hj
      rw [off j hj, put, if_neg (show j ≠ k from fun eq => hj (eq ▸ mem))]

inductive Finite (t : Tree) : Nat → Env → Bool → Env → Prop where
  | last : Path t e (some b) u → Finite t 0 e b u
  | more : Path t e none h → Finite t n h b u → Finite t (n+1) e b u

/-- Covers all visited heads, including prefixes of nonterminating executions. -/
inductive Head (t : Tree) (e : Env) : Env → Prop where
  | entry : Head t e e
  | next : Head t e h → Path t h none u → Head t e u

theorem cut_covers {ent sp post c t e} (sound : SoundChecker ent)
    (init : establish ent sp c = true) (cert : Derives ent sp post (havoc sp c) t)
    (input : Holds c e) : ∀ h, Head t e h → Holds (havoc sp c) h ∧ Safe t h := by
  intro h run
  have inv : Holds (havoc sp c) h := by
    induction run with
    | entry =>
      exact (havoc_sound sound (fun _ m => m) init input (fun _ _ => rfl : AgreeOff sp.carried e e)
        (establish_sound sound init input)).1
    | next _ step ih =>
      obtain ⟨off, back⟩ := (step_substitution sound cert _ ih).2 _ _ step
      have kept : Holds (keep sp.carried c) _ := fun r hr => ih r (List.mem_append_left _ hr)
      have same := keep_preserved (fresh := []) kept (fun i hi _ => off i hi)
        (by simp)
      intro r hr
      rcases List.mem_append.mp hr with a | b
      · exact same r (List.mem_filter.mpr ⟨a, (List.mem_filter.mp a).2⟩)
      · exact back r b
  exact ⟨inv, (step_substitution sound cert h inv).1⟩

theorem scalar_cut_sound {ent sp post c t e} (sound : SoundChecker ent)
    (init : establish ent sp c = true) (cert : Derives ent sp post (havoc sp c) t)
    (input : Holds c e) {n b u} (run : Finite t n e b u) : Holds (post b) u := by
  have aux : ∀ m h, Head t e h → Finite t m h b u → Holds (post b) u := by
    intro m
    induction m with
    | zero =>
      intro h head path
      cases path with
      | last p => exact ((step_substitution sound cert _ (cut_covers sound init cert input h head).1).2 _ _ p).2
    | succ m ih =>
      intro h head path
      cases path with
      | more p rest => exact ih _ (.next head p) rest
  exact aux n e .entry run
end CRust.ResourceCFG.L0Loop
namespace CRust.ResourceCFG.L0Loop
open GraphArithmetic

/-- Instantiation for the pinned arithmetic checker, including machine safety. -/
theorem model_scalar_cut {sp post c t e} (init : establish pathEntails sp c = true)
    (cert : Derives pathEntails sp post (havoc sp c) t) (input : Holds c e) :
    (∀ h, Head t e h → Holds (havoc sp c) h ∧ Safe t h) ∧
    ∀ n b u, Finite t n e b u → Holds (post b) u :=
  ⟨cut_covers pathEntails_soundChecker init cert input,
   fun _ _ _ run => scalar_cut_sound pathEntails_soundChecker init cert input run⟩

namespace Double
def guardRow : Row := [1,1,-1]
def nonneg : Row := [0,-1]
def limit : Row := [-9223372036854775807,0,1]
def low : Row := [0,-2]
def high : Row := [-18446744073709551615,2]
def spec : Spec := ⟨[0], [nonneg]⟩
def entry : Context := [limit, nonneg]
def post (_ : Bool) : Context := [negatedGoal guardRow]
def loop : Tree := .test guardRow (.assign 0 ⟨false,64,5⟩ [0,2] .back) (.done false)

/-- Small witness checker with an explicit, kernel-proved arithmetic certificate.
    Used only for non-vacuity, never as a replacement for pathEntails in CRust. -/
def witness (c : Context) (r : Row) : Bool :=
  decide (r ∈ c ∨ (c = [guardRow, limit, nonneg] ∧ (r = low ∨ r = high)))

theorem witness_sound : SoundChecker witness := by
  intro c r e ok hc
  rcases of_decide_eq_true ok with m | ⟨rfl, h⟩
  · exact hc _ m
  have g := hc guardRow (by simp)
  have l := hc limit (by simp)
  have n := hc nonneg (by simp)
  rcases h with rfl | rfl <;>
    simp [value, CInt.Affine.dot, guardRow, limit, nonneg, low, high] at g l n ⊢ <;> omega

theorem certificate : Derives witness spec post (havoc spec entry) loop := by
  apply Derives.test
  · refine Derives.assign (lo := low) (hi := high) (d := [nonneg]) (by decide) ?_ ?_ (by decide) (by decide)
      ?_ (.back (by decide))
    · intro e
      simp [value, CInt.Affine.dot, low, CInt.lower]
      omega
    · intro e
      simp [value, CInt.Affine.dot, high, CInt.upper, CInt.modulus]
      omega
    · intro a ha
      obtain rfl := List.mem_singleton.mp ha
      refine ⟨low, ?_, by decide⟩
      intro e
      simp [value, CInt.Affine.dot, low, nonneg, put]
      omega
  · apply Derives.done
    intro r hr
    obtain rfl := List.mem_singleton.mp hr
    decide

theorem no_wrap {e h} (input : Holds entry e) (head : Head loop e h)
    (guard : h 0 < h 1) :
    CInt.checked ⟨false,64,5⟩ (2 * h 0) = some (2 * h 0) := by
  have safe := (cut_covers witness_sound (by decide : establish witness spec entry = true)
    certificate input h head).2
  simp [loop, Safe, guardRow, value, CInt.Affine.dot] at safe
  exact safe (by omega)

theorem result {e n b u} (input : Holds entry e) (run : Finite loop n e b u) : u 1 ≤ u 0 := by
  have h := scalar_cut_sound witness_sound (by decide : establish witness spec entry = true)
    certificate input run (negatedGoal guardRow) (by simp [post])
  simp [guardRow, negatedGoal, value, CInt.Affine.dot] at h
  omega

def start (x : Int) : Env := fun j => if j = 0 then x else 5
theorem double_step (x : Int) (small : x < 5) : Path loop (start x) none (start (2*x)) := by
  have eq : put (start x) 0 (value [0,2] (start x)) = start (2*x) := by
    funext j
    by_cases hj : j = 0 <;> simp [put, start, hj, value, CInt.Affine.dot]
  apply Path.yes
  · simp [value, guardRow, CInt.Affine.dot, start]
    omega
  · apply Path.write
    rw [eq]
    exact .back

theorem steps : Finite loop 0 (start 8) false (start 8) ∧
    Finite loop 1 (start 4) false (start 8) ∧ Finite loop 3 (start 1) false (start 8) := by
  have stop : Finite loop 0 (start 8) false (start 8) := .last (.no (by decide) .done)
  have one : Finite loop 1 (start 4) false (start 8) := .more (double_step 4 (by decide)) stop
  have two : Finite loop 2 (start 2) false (start 8) := .more (double_step 2 (by decide)) one
  exact ⟨stop, one, .more (double_step 1 (by decide)) two⟩

theorem input_ok (x : Int) (hx : 0 ≤ x) : Holds entry (start x) := by
  intro r hr
  simp [entry] at hr
  rcases hr with rfl | rfl <;> simp [limit, nonneg, value, CInt.Affine.dot, start] <;> omega

theorem witnessed :
    (start 8 1 ≤ start 8 0) ∧ Safe loop (start 1) ∧ Safe loop (start 2) := by
  have safe := cut_covers witness_sound (by decide : establish witness spec entry = true)
    certificate (input_ok 1 (by decide))
  exact ⟨result (input_ok 1 (by decide)) steps.2.2, (safe _ .entry).2,
         (safe _ (.next .entry (double_step 1 (by decide)))).2⟩

/-- A false row is refused by every sound checker, even at a back edge. -/
theorem refused {ent c e} {sp : Spec} {r} (sound : SoundChecker ent) (valid : Holds c e)
    (member : r ∈ sp.inv) (bad : 0 < value r e) : establish ent sp c = false := by
  cases h : establish ent sp c with
  | false => rfl
  | true => exact absurd (establish_sound sound h valid r member) (Int.not_le.mpr bad)

theorem false_entry : establish pathEntails ⟨[0], [[5,-1]]⟩ entry = false :=
  refused pathEntails_soundChecker (input_ok 1 (by decide)) (r := [5,-1]) (by decide) (by decide)

theorem bad_back : preserve pathEntails ⟨[0], [[0,1,-1]]⟩ entry = false ∧
    value [0,1,-1] (start 4) ≤ 0 ∧ Path loop (start 4) none (start 8) :=
  ⟨refused pathEntails_soundChecker (input_ok 8 (by decide)) (r := [0,1,-1]) (by decide) (by decide),
   by decide, double_step 4 (by decide)⟩

/-- A body return has a distinct contract from the normal exit. -/
def short : Tree := .test guardRow (.done true) (.done false)
def shortPost (b : Bool) : Context := if b then [guardRow] else post false

theorem early_cert : Derives witness spec shortPost (havoc spec entry) short := by
  apply Derives.test <;> apply Derives.done <;> intro r hr <;>
    obtain rfl := List.mem_singleton.mp hr <;> decide

theorem early_checked : Holds (shortPost true) (start 1) :=
  scalar_cut_sound witness_sound (by decide : establish witness spec entry = true)
    early_cert (input_ok 1 (by decide)) (n := 0) (.last (.yes (by decide) .done))

end Double
end CRust.ResourceCFG.L0Loop

namespace CRust.ResourceCFG.L0Loop.Double
open GraphArithmetic

/-- A model fragment for the two scalar locals, path facts and one fresh result.
    No well-formed production CFG or contract is asserted. -/
def fragment : Program :=
  { slots := [.symbol, .symbol, .extent, .extent, .facts, .symbol], shape := none,
    blocks := [], sizeBits := some 64, factsSlot := some 4 }
def frame : Store :=
  [.range 0 (2^64-1), .range 0 (2^64-1), .value 0, .value 1, .facts [], .empty]

/-- Substitution of literal operands can shrink the explored successor list.
    Equality of successor lists under arbitrary instantiation is too strong. -/
theorem branch_specialization :
    (providerCompare fragment frame .lt (.value 2) (.value 3)).map (List.map Prod.fst) =
      some [true, false] ∧
    (providerCompare fragment frame .lt (.const 1) (.const 5)).map (List.map Prod.fst) =
      some [true] := ⟨rfl, rfl⟩

/-- The witness's guard, exit, upper bound and result equations agree with the
    pinned model's actual row constructors under every valuation. -/
theorem fragment_rows (e : Env) :
    (compareRows fragment .lt (rowUnit fragment 0) (rowUnit fragment 1)).map
      (fun r => value r e) = [value guardRow e] ∧
    (compareRows fragment .ge (rowUnit fragment 0) (rowUnit fragment 1)).map
      (fun r => value r e) = [value (negatedGoal guardRow) e] ∧
    value (scaleGoal fragment 64 2 (rowUnit fragment 0)) e = value high e ∧
    (Holds (scaleRows fragment true 2 (rowUnit fragment 0) 5) e ↔ e 5 = 2 * e 0) := by
  change [value [1,1,-1,0,0,0,0] e] = [value guardRow e] ∧
    [value [0,-1,1,0,0,0,0] e] = [value (negatedGoal guardRow) e] ∧
    value [-18446744073709551615,2,0,0,0,0,0] e = value high e ∧
    (Holds [[0,-2,0,0,0,0,1],[0,2,0,0,0,0,-1]] e ↔ e 5 = 2 * e 0)
  simp [guardRow, high, negatedGoal, Holds, value, CInt.Affine.dot]
  constructor
  · intro h
    obtain ⟨a,b⟩ := h
    omega
  · intro h
    constructor <;> omega

end CRust.ResourceCFG.L0Loop.Double
