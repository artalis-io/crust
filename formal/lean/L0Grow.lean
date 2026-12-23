import L0Sound
namespace CRust.ResourceCFG.Cut.Grow
open L0Loop GraphArithmetic L0Link
set_option maxHeartbeats 6000000
set_option maxRecDepth 8192
set_option exponentiation.threshold 1024
def graph := {cfg with
  scalarSignature := some ⟨[(0,ty)],ty⟩
  blocks := [⟨[],cmp⟩,⟨[op],.edges [0]⟩,⟨[],.ret (.scalar (.input ty 0))⟩]}
def grow : Plan := ⟨graph,fun e => specialized (e 0).toNat (e 1).toNat,0,2,0,5,4,0,1,ty,
  head,[rowScale (-1) (rowUnit cfg 0)],[bound],fun _ => [leave]⟩

def rows6 : Context := [bound,[0,-1,0,0,0,0,0],[-18446744073709551615,1,0,0,0,0,0],
  [0,0,-1,0,0,0,0],[-18446744073709551615,0,1,0,0,0,0],[0,-1,0,0,0,0,0]]
theorem six : obligations grow = rows6 := rfl
theorem shape : Shape grow := by
  refine ⟨?_,⟨rfl,rfl,rfl,rfl⟩,by decide,rfl,rfl,rfl,⟨rfl,rfl⟩,?_,?_,?_⟩
  · intro r hr e z
    rw [six] at hr
    simp only [rows6,List.mem_cons,List.not_mem_nil,or_false] at hr
    rcases hr with rfl|rfl|rfl|rfl|rfl|rfl <;>
      simp [liftRow,grow,put,value,CInt.Affine.dot,bound,List.getD]
  · intro j h
    have m := List.mem_of_getElem? h
    simp [grow,head,store] at m
  · intro r hr k hk
    obtain rfl := List.mem_singleton.mp hr
    simp only [List.mem_cons,List.not_mem_nil,or_false] at hk
    rcases hk with rfl|rfl <;> rfl
  · intro r hr
    obtain rfl := List.mem_singleton.mp hr
    rfl

theorem valid {e} (a : Active grow e) : L0Link.Valid e := by
  have v : Holds rows6 e := six ▸ (show Holds (obligations grow) e from by
    intro r hr
    rcases List.mem_append.mp hr with l|r'
    · exact a.1 _ l
    · exact a.2 _ r')
  have b := v bound (by simp [rows6])
  have x := v [0,-1,0,0,0,0,0] (by simp [rows6])
  have u := v [-18446744073709551615,1,0,0,0,0,0] (by simp [rows6])
  have y := v [0,0,-1,0,0,0,0] (by simp [rows6])
  simp [bound,value,CInt.Affine.dot] at b x u y
  exact ⟨by omega,by omega,by omega,by omega⟩

theorem reset_search : ∀ r ∈ (obligations grow).map (liftRow grow),
    pathEntails (pathContext cfg back ([bound,taken] ++ productRows)) r = true := by
  rw [six]
  change ∀ r ∈ [bound,[0,0,0,0,0,0,-1],[-18446744073709551615,0,0,0,0,0,1],
    [0,0,-1,0,0,0,0],[-18446744073709551615,0,1,0,0,0,0],[0,0,0,0,0,0,-1]], _
  intro r hr
  simp only [List.mem_cons,List.not_mem_nil,or_false] at hr
  rcases hr with rfl|rfl|rfl|rfl|rfl|rfl
  · exact full_frame
  · exact full_preserve
  · production_search
  · production_search
  · production_search
  · exact full_preserve
theorem branches (h i v) :
    allNextPoints graph (atPC h i v 0 head) =
      some [atPC h i (v+1) 1 body, atPC h i (v+1) 2 out] := by rfl

theorem apply_ok : apply graph body op = some back := by
  have ok : pathEntails (pathContext graph body [bound,taken])
      (scaleGoal graph 64 2 (rowUnit graph 0)) = true := L0Link.search
  simp only [op, apply]
  change (do
    guard (!true || pathEntails (pathContext graph body [bound,taken]) (scaleGoal graph 64 2 (rowUnit graph 0)))
    guard true
    pure back : Option Store) = some back
  rw [ok]
  rfl

theorem instruction (h i v) :
    executeInstruction graph ⟨body,h,[],0,v,1,i⟩ op =
      some ⟨back,h,[],1,v,1,i⟩ := by
  unfold executeInstruction resourceTransition
  rw [apply_ok]
  rfl

theorem multiply (h i v) :
    allNextPoints graph (atPC h i v 1 body) = some [atPC h i (v+1) 0 back] := by
  have eff : evaluateEffects graph (atPC h i v 1 body) [op] =
      some ⟨back,h,[],1,v,1,i⟩ := by
    change (executeInstruction graph ⟨body,h,[],0,v,1,i⟩ op >>= fun x => some x) = _
    rw [instruction]
    rfl
  change (evaluateEffects graph (atPC h i v 1 body) [op] >>= frameSuccessors graph
    (atPC h i v 1 body) (.edges [0])) = _
  rw [eff]
  rfl

theorem exit_value (x : Int) (hx : CInt.fits ty x = true) (h i v) :
    evaluateOutcomeAt .scalar graph (atPC h i v 2 out) [⟨ty,x⟩] =
      some (⟨out,h,[],1,v,2,i⟩,(⟨.input ty 0,[.parameter 0],⟨ty,x⟩⟩ : ReturnEvidence)) := by
  have block : graph.blocks[(atPC h i v 2 out).pc]? =
      some ⟨[],.ret (.scalar (.input ty 0))⟩ := rfl
  have sig : graph.scalarSignature = some ⟨[(0,ty)],ty⟩ := rfl
  have eff : evaluateEffects graph (atPC h i v 2 out) [] =
      some ⟨out,h,[],1,v,2,i⟩ := rfl
  simp [evaluateOutcomeAt,evaluateReturnAt,block,sig,eff,returnFromFrame,CInt.eval,
    returnEnvironment,hx,CInt.checked]
  <;> rfl

theorem admitted : Admitted grow := by
  refine ⟨shape,?_,?_⟩
  · intro r hr
    obtain rfl := List.mem_singleton.mp hr
    exact full_init
  intro h i v e active
  have ok := valid active
  have bounds := ok
  unfold L0Link.Valid at bounds
  have hx : (e 0).toNat < 2^64 := by omega
  have hy : (e 1).toNat < 2^64 := by omega
  have eq : ((e 0).toNat : Int) = e 0 := by omega
  have lit := literal hx hy h i v
  rcases Nat.lt_or_ge (e 0).toNat (e 1).toNat with lt | ge
  · rw [if_pos lt] at lit
    refine Cert.node (fun _ => atPC h i (v+1) 1 body) (.inl rfl) rfl rfl lit
      (by simp) (branches h i v) (by simp) ?_
    intro t ht
    obtain rfl := List.mem_singleton.mp ht
    obtain ⟨⟨rs,slot,real⟩,_,checked⟩ := fresh_ok ok (by omega)
    have mul := concrete_product _ (e 1).toNat hx (by rw [eq]; exact checked) h i (v+1)
    refine Cert.node (fun _ => atPC h i (v+2) 0 back) (.inr (by change 1 ≠ 0; decide)) rfl rfl mul
      (by simp) (multiply h i (v+1)) (by simp) ?_
    intro u hu
    obtain rfl := List.mem_singleton.mp hu
    change some (Binding.facts ([bound,taken] ++ productRows)) = some (.facts rs) at slot
    cases slot
    refine Cert.restart (z := 2 * e 0) (rs := [bound,taken] ++ productRows)
      rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl ?_ ⟨rfl,rfl,rfl,rfl⟩ ⟨rfl,real,reset_search⟩
    refine ⟨⟨⟨ty,2*((e 0).toNat : Int)⟩,.expression (expr (e 0).toNat),0,v+1,1,i⟩,
      rfl,rfl,rfl,rfl,rfl,?_,checked⟩
    change CInt.Val.mk ty (2*((e 0).toNat : Int)) = CInt.Val.mk ty (2*e 0)
    rw [eq]
  · rw [if_neg (Nat.not_lt.mpr ge)] at lit
    refine Cert.node (fun _ => atPC h i (v+1) 2 out) (.inl rfl) rfl rfl lit
      (by simp) (branches h i v) (by simp) ?_
    intro t ht
    obtain rfl := List.mem_singleton.mp ht
    obtain ⟨rs,slot,real⟩ := ((refine_branches ok h i v).2 (by omega)).2
    change some (Binding.facts [bound,leave]) = some (.facts rs) at slot
    cases slot
    have fit : CInt.fits ty (e 0) = true := by
      simp [CInt.fits,ty,CInt.upper,CInt.lower,CInt.modulus]
      exact ⟨by omega,by omega⟩
    refine Cert.finish (rs := [bound,leave]) (by change 2 ≠ 0; decide) rfl rfl rfl rfl
      (concrete_exit _ (e 1).toNat hx h i (v+1)) rfl rfl rfl rfl ?_
      (exit_value _ fit h i (v+1)) rfl rfl rfl rfl ?_ ⟨rfl,real,?_⟩
    · exact congrArg (CInt.Val.mk ty) eq
    · exact congrArg (CInt.Val.mk ty) eq.symm
    · intro r hr
      obtain rfl := List.mem_singleton.mp hr
      exact full_exit

theorem linked {h i v n e f r} (ok : L0Link.Valid e) (run : Runs grow h i v n e f r) :
    Matched grow h i v n e f r ∧ Guarantees grow h i e f r ∧ e 1 ≤ r.value.z := by
  obtain ⟨rs,slot,real⟩ := (entry_ok ok).2
  change some (Binding.facts [bound]) = some (.facts rs) at slot
  cases slot
  have link := cut_sound admitted real run
  refine ⟨link.1,link.2,?_⟩
  obtain ⟨_,_,_,last,off,_,val,post,_⟩ := link.2
  have post' := post leave (by exact List.mem_singleton.mpr rfl)
  have frame := off 1 (by change 1 ∉ [0]; decide)
  rw [val]
  change e 1 ≤ last 0
  simp [leave,value,CInt.Affine.dot] at post'
  rw [← frame]; exact Int.le_of_sub_nonpos (by simpa [Int.sub_eq_add_neg,Int.add_comm] using post')

theorem realize {n e b u} (ok : L0Link.Valid e) (path : Finite Double.loop n e b u)
    (h i v) : ∃ f r, Runs grow h i v n e f r ∧ r.value.z = u 0 := by
  induction n generalizing e v with
  | zero =>
    cases path with
    | last p =>
      cases p with
      | yes _ rest => cases rest with | write last => cases last
      | no cond rest =>
        cases rest
        simp [Double.guardRow,value,CInt.Affine.dot] at cond
        unfold L0Link.Valid at ok
        have hx : (u 0).toNat < 2^64 := by omega
        have hy : (u 1).toNat < 2^64 := by omega
        have lit := literal hx hy h i v
        rw [if_neg (by omega)] at lit
        refine ⟨_,_,.last (.step (.inl rfl) ⟨_,lit,List.mem_singleton.mpr rfl⟩ .stop)
          (concrete_exit _ _ hx h i (v+1)),?_⟩
        change ((u 0).toNat : Int) = u 0
        omega
  | succ n ih =>
    cases path with
    | more p tail =>
      cases p with
      | no _ rest => cases rest
      | yes cond rest =>
        cases rest with
        | write last =>
          cases last
          simp [Double.guardRow,value,CInt.Affine.dot] at cond
          obtain ⟨_,updated,check⟩ := fresh_ok ok (by omega)
          have eq : value [0,2] e = 2 * e 0 := by simp [value,CInt.Affine.dot]
          rw [eq] at tail
          obtain ⟨f,r,more,val⟩ := ih updated tail (v+2)
          unfold L0Link.Valid at ok
          have hx : (e 0).toNat < 2^64 := by omega
          have hy : (e 1).toNat < 2^64 := by omega
          have cast : ((e 0).toNat : Int) = e 0 := by omega
          have lit := literal hx hy h i v
          rw [if_pos (by omega)] at lit
          have mul := concrete_product _ (e 1).toNat hx (by rw [cast]; exact check) h i (v+1)
          refine ⟨_,_,Runs.more (z := 2 * e 0) (.step (.inl rfl) ⟨_,lit,List.mem_singleton.mpr rfl⟩
            (.step (.inr (by change 1 ≠ 0; decide)) ⟨_,mul,List.mem_singleton.mpr rfl⟩ .stop))
            rfl (by change v < v+2; omega) ?_ more,val⟩
          refine ⟨⟨⟨ty,2*((e 0).toNat : Int)⟩,.expression (expr (e 0).toNat),0,v+1,1,i⟩,
            rfl,rfl,rfl,rfl,rfl,?_,check⟩
          exact congrArg (CInt.Val.mk ty) (by change 2*((e 0).toNat : Int) = 2*e 0; rw [cast])

def Witness (h i v n x) := ∃ f r, Runs grow h i v n (Double.start x) f r ∧ r.value.z = 8
theorem witnesses (h i v) : Witness h i v 0 8 ∧ Witness h i v 1 4 ∧ Witness h i v 3 1 :=
  ⟨realize (by unfold L0Link.Valid; decide) Double.steps.1 h i v,
   realize (by unfold L0Link.Valid; decide) Double.steps.2.1 h i v,
   realize (by unfold L0Link.Valid; decide) Double.steps.2.2 h i v⟩
end CRust.ResourceCFG.Cut.Grow
