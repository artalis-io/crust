import GrowthInstall
namespace CRust.ResourceCFG.GrowthAccept
open First Symbolic L1 GrowthReview GrowthInstall
set_option maxHeartbeats 15000000
set_option maxRecDepth 8192

-- The layout is the dense projection validated against a complete
-- configured record. Provider identity is bound by the caller route.
def preamble := "loan2 exclusive u64 rank4 i32 root576 align8 config0 child216 len224 cap232 allocator456\nrequires live aligned exclusive stable separate descriptor ops ctx unique optional empty-zero live-nonnegative initialized-prefix R5\nproject initialized-pointer live aligned stable compatible shared initialized u64\n"
def body := "checked remaining MAX-len additional>remaining fail\nchecked needed len+additional needed>query fail needed<=cap unchanged\ncap? unsigned-double-mod64 :4096 raise needed clamp query reread request>MAX/2 fail\nnull? acquire 2 3 7 :resize 1 2 3 11 7 failure unchanged -1\nsuccess exclusive 2 put 0 0 2 1 store 0 2 6 finish\nreturn 0 current monotone enough length same prefix R5 frame no-export\n"
def packet (provider : String) := preamble ++ provider ++ body
def accepts (graph provider : String) : Bool :=
  graph == packet provider && Components.accept provider &&
  (Components.decode provider).any (fun g => decide (g.ty = some Components.word)) &&
  installation [put,cap]

theorem decode {graph provider} (ok : accepts graph provider = true) :
    graph = packet provider ∧
    (∃ g, Components.decode provider = some g ∧ Components.wire g = provider ∧
      Components.valid g = true ∧ g.ty = some Components.word) ∧
    Completes hold [put,cap] finished ∧ sole issued 2 ∧ sole movedH 1 ∧ sole sealedH 1 := by
  simp only [accepts,Bool.and_eq_true,beq_iff_eq] at ok
  obtain ⟨g,found,w,v⟩ := Components.checked provider ok.1.1.2
  have typ := ok.1.2
  rw [found] at typ
  exact ⟨ok.1.1.1,⟨g,found,w,v,by simpa using typ⟩,sequence ok.2⟩

theorem acceptsReader :
    accepts (packet (Components.wire reader)) (Components.wire reader) = true := by
  rw [accepts,GrowthInstall.witness]
  decide +kernel

-- One stable projected cell for all reached calls. Do not evaluate a
-- query on the length-overflow arm.
def dispatch (l a k : Nat) (query : Unit → Nat) : Plan :=
  if a > maxSize-l then .refuse else
  let n := l+a
  if n > query () then .refuse else
  if n ≤ k then .unchanged else
  let r := if k = 0 then 4096 else (k*2) % (2^64)
  let raised := if r < n then n else r
  let d := if raised > query () then query () else raised
  if d > maxSize/2 then .refuse else .allocate d

theorem branches (l a k : Nat) (q : Unit → Nat) :
    dispatch l a k q = plan l a k (q ()) := by
  unfold dispatch plan
  rw [← clamp k (l+a) (q ())]
  <;> rfl

theorem overflow (l a k : Nat) (q : Unit → Nat) (grow : k < l+a)
    (wrap : 2^64 ≤ k*2) : dispatch l a k q = .refuse := by
  rw [branches]; exact wrapRefused grow wrap

theorem providerCall {graph provider c r m o z e s g f after v}
    (ok : accepts graph provider = true)
    (call : Application e s provider g c r m o Components.word z f after v) :
    s = e ∧ c.pointer r m = some o ∧ Obligations c o g Components.word z ∧
    after = f ∧ v = (if z = 0 then ⟨Components.word,g.fallback⟩ else ⟨Components.word,z⟩) ∧
    graph = packet (Components.wire g) := by
  obtain ⟨id,arg,pre,frame,ret⟩ := applicationSound call
  exact ⟨id,arg,pre,frame,ret,by rw [call.bound]; exact (decode ok).1⟩

theorem firstGrowth {graph provider a d q}
    (ok : accepts graph provider = true) (h : dispatch 0 a 0 q = .allocate d) :
    a ≤ d ∧ d ≤ maxSize/2 ∧
    allNextPoints p before = some [hold,denied] ∧
    sole issued 2 ∧ Completes hold [put,cap] finished ∧
    denotes finished d ∧ sole sealedH 1 ∧ denied.history = absent.history ∧
    finished.history.prefixBounds (.created 0) = some [4] := by
  rw [branches] at h
  obtain ⟨amount,hi,fork,_,_,den,_,_⟩ := integrated ((reachIff ..).mpr h)
  obtain ⟨_,_,win,temp,_,final⟩ := decode ok
  exact ⟨amount,hi,fork,temp,win,den,final,failureFrame.1,zeroSeed.2.2.2.1⟩

theorem liveGrowth {graph provider l a k d q old new}
    (ok : accepts graph provider = true)
    (h : dispatch l a k q = .allocate d) (len : l ≤ k) (width : k ≤ maxSize)
    (r5 : transfer k d old new) :
    l+a ≤ d ∧ k < d ∧ 0 < d ∧ d ≤ maxSize/2 ∧ new.take l = old.take l ∧
    checkLive = true ∧ current.history.live 1 = some ⟨.incoming 1,none,none⟩ ∧
    (∀ env : Nat → Int, env 4 = l → env 6 = d → GraphArithmetic.Holds [lenBound] env) := by
  rw [branches] at h
  have go := (reachIff ..).mpr h
  obtain ⟨amount,grow,pos,hi,eq⟩ := growthContents len width h r5
  simp only [accepts,installation,Bool.and_eq_true] at ok
  exact ⟨amount,grow,pos,hi,eq,ok.2.1.1.2,rfl,fun _ x y => (reachableFact len width go x y).2.2⟩

-- Caller evidence is supplied only on a reached projection. No premise
-- about the result of running the provider is required.
theorem projectedRead {graph provider e s c o z g}
    (ok : accepts graph provider = true) (identity : s = e)
    (bound : Components.decode provider = some g)
    (arg : Context.pointer c 0 0 = some o)
    (caller : Obligations c o g Components.word z) (f : BlockValues) :
    Application e s provider g c 0 0 o Components.word z f f
      (if z = 0 then ⟨Components.word,g.fallback⟩ else ⟨Components.word,z⟩) := by
  obtain ⟨g',found,w,v,t⟩ := (decode ok).2.1
  obtain rfl := Option.some.inj (found.symm.trans bound)
  exact ⟨identity,bound,w,v,arg,t,caller,projection v t caller f⟩

theorem untouched {l a k q} (width : l ≤ maxSize)
    (same : dispatch l a k q = .unchanged) :
    l+a ≤ maxSize ∧ l+a ≤ q () ∧ l+a ≤ k := by
  rw [branches] at same
  unfold plan at same
  split at same
  · contradiction
  split at same
  · contradiction
  split at same
  · omega
  split at same <;> contradiction

theorem refusedAddition {l a k q} (over : maxSize-l < a) :
    dispatch l a k q = .refuse := if_pos over

theorem liveEdges {graph provider l a k d q}
    (ok : accepts graph provider = true)
    (h : dispatch l a k q = .allocate d) (len : l ≤ k) (width : k ≤ maxSize) :
    let prior := GrowthInstall.current.history
    let issued := prior.afterEdge liveProgram 0 replace
    l+a ≤ maxSize ∧ k*2 < 2^64 ∧
    prior.afterEdge liveProgram 1 replace = prior ∧ issued.live 1 = none ∧
    issued.live 2 = some ⟨.created 0,none,none⟩ ∧
    issued.pending = some ⟨.incoming 0,1,.incoming 1,.created 0,3⟩ ∧
    (∀ i y, prior.live i = some y → y.identity ≠ .created 0) ∧ checkLive = true := by
  rw [branches] at h
  obtain ⟨sum,nowrap,_⟩ := connects (Nat.le_trans len width) h
  simp only [accepts,installation,Bool.and_eq_true] at ok
  refine ⟨sum,nowrap,AllocationHistory.resizeChild_failure_history ..,rfl,rfl,rfl,?_,ok.2.1.1.2⟩
  intro i y hy
  change zeroH.live i = some y at hy
  by_cases one : i = 1
  · subst i; cases hy; decide
  by_cases zero : i = 0
  · subst i; cases hy; decide
  simp [zeroH,emptyH,one,zero] at hy

theorem witnesses :
    accepts (packet (Components.wire reader)) (Components.wire reader) = true ∧
    dispatch 0 0 0 (fun _ => 16) = .unchanged ∧
    dispatch 0 1 0 (fun _ => 16) = .allocate 16 ∧
    dispatch 1 1 1 (fun _ => 16) = .allocate 2 ∧
    dispatch 0 (2^63+1) (2^63) (fun _ => maxSize) = .refuse ∧
    installation [cap,put] = false ∧ installation [put] = false ∧
    installation [put,put,cap] = false := by
  refine ⟨acceptsReader, rfl,rfl,rfl,rfl,?_,?_,?_⟩ <;> rfl
end CRust.ResourceCFG.GrowthAccept
