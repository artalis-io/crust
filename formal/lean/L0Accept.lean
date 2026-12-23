import L0Frame
namespace CRust.ResourceCFG.L0
open GraphArithmetic L0Loop L0Link Cut
set_option maxHeartbeats 6000000
set_option maxRecDepth 8192
set_option exponentiation.threshold 1024

-- Closed instruction language. Each line is a checked operand of the
-- only admitted specialization. Unknown clauses, trailing bytes and
-- alternative placements have no decoding.
def contract := "l0 1 size_t u64 rank4 cur need\n" ++
  "requires need <= 9223372036854775807\n" ++
  "invariant 0 ncap >= 0\nensures result >= need nowrap\n"

def packet := contract ++
  "init 2 select 0 0 16384\n" ++
  "head 0 local 2 symbol 0 frame 3 symbol 1 facts 4 fresh 5\n" ++
  "0 ult 2 3 then 1 else 2\n" ++
  "1 checked_mul 2 2 to 5 definition 0\n" ++
  "cut 1 0 carry 5 to 0 forget 0 5 preserve 1\n" ++
  "2 return local 2\n"

def search : Bool :=
  let p := Grow.grow
  let pre := pathContext p.graph p.head p.frame
  let post := pathContext p.graph back ([bound,taken] ++ productRows)
  p.invariant.all (pathEntails pre) &&
  pathEntails (pathContext p.graph body [bound,taken]) (scaleGoal p.graph 64 2 (rowUnit p.graph 0)) &&
  ((obligations p).map (liftRow p)).all (pathEntails post) &&
  (p.goals 2).all (pathEntails (pathContext p.graph out [bound,leave]))

def accept (wire : String) : Bool := wire == packet && search

theorem accepts : accept packet = true := by
  have a : Grow.grow.invariant.all (pathEntails (pathContext Grow.graph head [bound])) = true :=
    List.all_eq_true.mpr Grow.admitted.establish
  have b : ((obligations Grow.grow).map (liftRow Grow.grow)).all
      (pathEntails (pathContext cfg back ([bound,taken] ++ productRows))) = true :=
    List.all_eq_true.mpr Grow.reset_search
  have c : (Grow.grow.goals 2).all (pathEntails (pathContext cfg out [bound,leave])) = true := by
    apply List.all_eq_true.mpr
    intro r hr
    obtain rfl := List.mem_singleton.mp hr
    exact full_exit
  exact Bool.and_eq_true_iff.mpr ⟨by simp, Bool.and_eq_true_iff.mpr
    ⟨Bool.and_eq_true_iff.mpr ⟨Bool.and_eq_true_iff.mpr ⟨a,L0Link.search⟩,b⟩,c⟩⟩

def entryEnv (cur need : Int) : Env :=
  fun i => if i = 0 then (if cur = 0 then 16384 else cur) else if i = 1 then need else 0

def Pre (cur need : Int) := 0 ≤ cur ∧ cur < 2^64 ∧ 0 ≤ need ∧ need ≤ 9223372036854775807

theorem initialized {cur need} (pre : Pre cur need) : L0Link.Valid (entryEnv cur need) := by
  unfold Pre at pre
  simp [L0Link.Valid,entryEnv]
  split <;> exact ⟨by omega,by omega,by omega,by omega⟩

-- C unsigned multiplication wraps. The source relation never presumes
-- the absence of overflow, or a particular maximum number of visits.
def next (e : Env) := put e 0 ((2 * e 0) % (2^64))
inductive Returns : Nat → Env → Env → Prop where
  | exit : e 1 ≤ e 0 → Returns 0 e e
  | step : e 0 < e 1 → Returns n (next e) u → Returns (n+1) e u

inductive Reach (e : Env) : Env → Prop where
  | start : Reach e e
  | step : Reach e s → s 0 < s 1 → Reach e (next s)

theorem advance {e} (ok : L0Link.Valid e) (lt : e 0 < e 1) :
    next e = update e ∧ L0Link.Valid (next e) ∧
    CInt.checked ty (2 * e 0) = some (2 * e 0) := by
  obtain ⟨_,valid,checked⟩ := fresh_ok ok lt
  have eq : next e = update e := by
    unfold L0Link.Valid at ok
    unfold next update
    rw [Int.emod_eq_of_lt (by omega) (by omega)]
  exact ⟨eq,eq.symm ▸ valid,checked⟩

theorem nowrap {e s} (ok : L0Link.Valid e) (path : Reach e s) (lt : s 0 < s 1) :
    CInt.checked ty (2 * s 0) = some (2 * s 0) := by
  suffices v : L0Link.Valid s from (advance v lt).2.2
  clear lt
  induction path with
  | start => exact ok
  | step _ guard ih => exact (advance ih guard).2.1

theorem refineSource {n e u} (ok : L0Link.Valid e) (path : Returns n e u) :
    Finite Double.loop n e false u := by
  induction path with
  | exit ge =>
    apply Finite.last
    apply Path.no
    · simp [Double.guardRow,value,CInt.Affine.dot]; omega
    · exact .done
  | @step e n u lt _ ih =>
    obtain ⟨eq,valid,_⟩ := advance ok lt
    refine .more ?_ (ih valid)
    apply Path.yes
    · simp [Double.guardRow,value,CInt.Affine.dot]; omega
    · apply Path.write
      have calcEq : value [0,2] e = 2 * e 0 := by simp [value,CInt.Affine.dot]
      rw [calcEq,eq]
      exact .back

theorem sound {wire cur need} (accepted : accept wire = true) (pre : Pre cur need) :
    wire = packet ∧ Admitted Grow.grow ∧ Isolated Grow.grow ∧
    (∀ s, Reach (entryEnv cur need) s → s 0 < s 1 →
      CInt.checked ty (2 * s 0) = some (2 * s 0)) ∧
    ∀ n u, Returns n (entryEnv cur need) u → ∀ h i v,
      ∃ f r, Runs Grow.grow h i v n (entryEnv cur need) f r ∧
        Linked Grow.grow h i v n (entryEnv cur need) f r ∧
        Guarantees Grow.grow h i (entryEnv cur need) f r ∧
        r.value.z = u 0 ∧ need ≤ r.value.z := by
  have ok := initialized pre
  exact ⟨eq_of_beq (Bool.and_eq_true_iff.mp accepted).1,Grow.admitted,grow_isolated,
    fun _ reach lt => nowrap ok reach lt,fun _ _ path => closed ok (refineSource ok path)⟩

end CRust.ResourceCFG.L0
