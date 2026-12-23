import L0LinkProof
import L0Production
namespace CRust.ResourceCFG.L0Link
open L0Loop GraphArithmetic
set_option maxHeartbeats 3000000
set_option maxRecDepth 8192

/-- Input bounds include the unsigned type range. The only extra caller bound
    is the proposed upper bound for need. -/
def Valid (e : Env) := 0 ≤ e 0 ∧ e 0 ≤ 18446744073709551615 ∧
  0 ≤ e 1 ∧ e 1 ≤ 9223372036854775807

def Realizes (s : Store) (e : Env) := ∃ rs, s[4]? = some (.facts rs) ∧ Holds (pathContext cfg s rs) e

theorem context {rs : Context} {e : Env} (ok : Valid e) (h : Holds rs e) : Realizes (store rs) e := by
  refine ⟨rs,rfl,?_⟩
  change Holds (rs ++ [[0,-1,0,0,0,0,0],[-18446744073709551615,1,0,0,0,0,0],
    [0,0,-1,0,0,0,0],[-18446744073709551615,0,1,0,0,0,0]] ++ [] ++ []) e
  intro r hr
  simp only [List.append_nil, List.mem_append] at hr
  rcases hr with a | b
  · exact h _ a
  · simp only [List.mem_cons, List.not_mem_nil, or_false] at b
    unfold Valid at ok
    rcases b with rfl | rfl | rfl | rfl <;> simp [value,CInt.Affine.dot] <;> omega

theorem entry_ok {e : Env} (ok : Valid e) : Holds entry e ∧ Realizes head e := by
  unfold Valid at ok
  constructor
  · intro r hr
    simp [entry] at hr
    rcases hr with rfl | rfl <;> simp [Double.limit,nonneg,value,CInt.Affine.dot] <;> omega
  · apply context ok
    intro r hr
    obtain rfl := List.mem_singleton.mp hr
    simp [bound,value,CInt.Affine.dot]
    omega

def edge (p : Program) (a b : ExecutionPoint) :=
  ∃ ns, allNextPoints p a = some ns ∧ b ∈ ns

theorem refine_branches {e : Env} (ok : Valid e) (h i v) :
    (e 0 < e 1 → edge cfg (atPC h i v 0 head) (atPC h i (v+1) 1 body) ∧ Realizes body e) ∧
    (e 1 ≤ e 0 → edge cfg (atPC h i v 0 head) (atPC h i (v+1) 2 out) ∧ Realizes out e) := by
  have es := branches h i v
  constructor
  · intro lt
    refine ⟨⟨_,es,by simp⟩,context ok ?_⟩
    intro r hr
    unfold Valid at ok
    simp only [List.mem_cons,List.not_mem_nil,or_false] at hr
    rcases hr with rfl | rfl <;> simp [bound,taken,value,CInt.Affine.dot] <;> omega
  · intro ge
    refine ⟨⟨_,es,by simp⟩,context ok ?_⟩
    intro r hr
    unfold Valid at ok
    simp only [List.mem_cons,List.not_mem_nil,or_false] at hr
    rcases hr with rfl | rfl <;> simp [bound,leave,value,CInt.Affine.dot] <;> omega

def fresh (e : Env) := put e 5 (2 * e 0)
def update (e : Env) := put e 0 (2 * e 0)

theorem fresh_ok {e : Env} (ok : Valid e) (lt : e 0 < e 1) :
    Realizes back (fresh e) ∧ Valid (update e) ∧
    CInt.checked ty (2 * e 0) = some (2 * e 0) := by
  unfold Valid at ok
  refine ⟨⟨[bound,taken] ++ productRows,rfl,?_⟩,?_,?_⟩
  · change Holds [bound,taken,[0,-2,0,0,0,0,1],[0,2,0,0,0,0,-1],
      [0,-1,0,0,0,0,0],[-18446744073709551615,1,0,0,0,0,0],
      [0,0,-1,0,0,0,0],[-18446744073709551615,0,1,0,0,0,0],
      [0,0,0,0,0,0,-1],[-18446744073709551615,0,0,0,0,0,1]] (fresh e)
    intro r hr
    simp only [List.mem_cons,List.not_mem_nil,or_false] at hr
    rcases hr with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;>
      simp [bound,taken,value,CInt.Affine.dot,fresh,put] <;> omega
  · simp [Valid,update,put]
    exact ⟨by omega,by omega,by omega,by omega⟩
  · have fit : CInt.fits ty (2 * e 0) = true := by
      simp [CInt.fits,CInt.lower,CInt.upper,CInt.modulus,ty]
      constructor <;> omega
    simp [CInt.checked,fit]

/-- Every realization of the actual completed frame admits projection to
    the abstract head. Slot 5 is dead there, so no value for it is retained. -/
theorem project {e : Env} (good : Realizes back e) :
    Valid (put e 0 (e 5)) ∧ Realizes head (put e 0 (e 5)) ∧
    keep [0,5] ([bound,taken] ++ productRows) = [bound] := by
  obtain ⟨rs,h,hr⟩ := good
  change some (Binding.facts ([bound,taken] ++ productRows)) = some (.facts rs) at h
  cases h
  have a := hr bound (by decide)
  have b := hr [0,0,-1,0,0,0,0] (by decide)
  have c := hr [0,0,0,0,0,0,-1] (by decide)
  have d := hr [-18446744073709551615,0,0,0,0,0,1] (by decide)
  have ok : Valid (put e 0 (e 5)) := by
    simp [Valid,put,bound,value,CInt.Affine.dot] at a b c d ⊢
    exact ⟨by omega,by omega,by omega,by omega⟩
  exact ⟨ok,(entry_ok ok).2,by decide⟩
end CRust.ResourceCFG.L0Link
