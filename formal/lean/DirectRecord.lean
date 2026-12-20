import ResourceCFG
namespace CRust.ResourceCFG
namespace DirectRecord

/-! DC1 formal gate: the borrowed receiver's modeled root allocation evidence.
`rebase r a` replaces the allocator of the root slot `r` (its store binding and its live evidence)
by `a`; nothing else changes. -/

def rebaseBinding (a : Slot) : Binding → Binding
  | .bytes (some _) k n => .bytes (some a) k n
  | b => b

@[simp] theorem rebaseBinding_bytes (a x k : Slot) (n : Nat) :
    rebaseBinding a (.bytes (some x) k n) = .bytes (some a) k n := rfl

def rebaseStore (r a : Slot) (s : Store) : Store :=
  match s[r]? with
  | some b => s.set r (rebaseBinding a b)
  | none => s

theorem rebaseStore_get (r a : Slot) (s : Store) (i : Nat) :
    (rebaseStore r a s)[i]? = if i = r then (s[i]?).map (rebaseBinding a) else s[i]? := by
  unfold rebaseStore
  split
  · rename_i b hb
    by_cases h : i = r
    · subst h; simp [List.getElem?_set, hb]
      exact (List.getElem?_eq_some_iff.mp hb).1
    · simp [List.getElem?_set, h, Ne.symm h]
  · rename_i hb
    by_cases h : i = r
    · subst h; simp [hb]
    · simp [h]

theorem rebaseStore_length (r a : Slot) (s : Store) : (rebaseStore r a s).length = s.length := by
  unfold rebaseStore; split <;> simp

theorem rebaseBinding_owner (a : Slot) (b : Binding) : owner (rebaseBinding a b) = owner b := by
  cases b <;> try rfl
  rename_i f k n; cases f <;> rfl

theorem rebaseBinding_vacant (a : Slot) (b : Binding) : vacant (rebaseBinding a b) = vacant b := by
  cases b <;> try rfl
  rename_i f k n; cases f <;> rfl

/-- Every store predicate that cannot see a binding's allocator is invariant. -/
theorem rebaseStore_all {P : Binding → Bool} (hP : ∀ b, P (rebaseBinding a b) = P b) (r : Slot) (s : Store) :
    (rebaseStore r a s).all P = s.all P := by
  unfold rebaseStore
  split
  · rename_i b hb
    obtain ⟨hr, hv⟩ := List.getElem?_eq_some_iff.mp hb
    apply Bool.eq_iff_iff.mpr
    simp only [List.all_eq_true, List.mem_iff_getElem, List.getElem_set, List.length_set]
    constructor
    · intro h x ⟨j, hj, hx⟩
      have := h (if r = j then rebaseBinding a b else x) ⟨j, hj, by split <;> simp_all⟩
      by_cases e : r = j
      · subst e; simp at this; rw [← hx, hv]; rwa [hP] at this
      · simpa [e] using this
    · intro h x ⟨j, hj, hx⟩
      by_cases e : r = j
      · subst e; simp at hx; rw [← hx, hP, ← hv]; exact h _ ⟨r, hj, rfl⟩
      · simp [e] at hx; exact h x ⟨j, hj, hx⟩
  · rfl

def rebaseLive (a : Slot) (l : LiveAllocation) : LiveAllocation :=
  {l with evidence := l.evidence.map fun ev => {ev with allocator := a}}

def rebaseHistory (r a : Slot) (h : AllocationHistory) : AllocationHistory :=
  {h with live := fun i => if i = r then (h.live i).map (rebaseLive a) else h.live i}

def rebaseFrame (r a : Slot) (f : BlockValues) : BlockValues :=
  {f with store := rebaseStore r a f.store, history := rebaseHistory r a f.history}

@[simp] theorem rebaseLive_identity (l : LiveAllocation) : (rebaseLive a l).identity = l.identity := rfl
@[simp] theorem rebaseLive_object (l : LiveAllocation) : (rebaseLive a l).object = l.object := rfl
@[simp] theorem rebaseLive_fields (l : LiveAllocation) : (rebaseLive a l).fields = l.fields := rfl

/-- The root is consistent when its store binding's allocator is its live evidence's allocator. -/
def RootConsistent (r : Slot) (f : BlockValues) : Prop :=
  ∀ x k n live ev, f.store[r]? = some (.bytes (some x) k n) → f.history.live r = some live →
    live.evidence = some ev → ev.allocator = x

theorem checkedMember_rebase {p : Program} {f : BlockValues} {r a slot record member : Nat}
    (cons : RootConsistent r f) :
    checkedMember p (rebaseFrame r a f) slot record member =
      (checkedMember p f slot record member).map
        (fun t => (if slot = r then rebaseLive a t.1 else t.1, t.2.1, t.2.2)) := by
  unfold checkedMember
  simp only [rebaseFrame, rebaseHistory, rebaseStore_get]
  by_cases hs : slot = r
  · subst hs
    simp only [if_true]
    cases hI : p.integerRecord <;> (try simp only [Option.bind_none, Option.map_none, Option.bind_some, bind, Option.bind]) <;> try rfl
    cases hb : f.store[slot]? with
    | none => rfl
    | some b =>
      cases b <;> try rfl
      rename_i fam k n
      cases fam with
      | none => rfl
      | some x =>
        cases hl : f.history.live slot with
        | none => rfl
        | some live =>
          cases he : live.evidence with
          | none =>
            simp [rebaseLive, he, guard]
            split <;> simp_all
          | some ev =>
            have hx := cons x k n live ev hb hl he
            subst hx
            simp [rebaseLive, he, guard]
            repeat' (first | split | simp_all)
  · simp only [hs, if_false]
    cases hI : p.integerRecord <;> (try simp only [Option.bind_none, Option.map_none, Option.bind_some, bind, Option.bind]) <;> try rfl
    rename_i layout
    simp only [Option.map]
    repeat' (first | split | simp_all)

/-! ### History-level commutation -/

@[simp] theorem rebaseHistory_live (h : AllocationHistory) (i : Slot) :
    (rebaseHistory r a h).live i = if i = r then (h.live i).map (rebaseLive a) else h.live i := rfl
@[simp] theorem rebaseHistory_next (h : AllocationHistory) : (rebaseHistory r a h).next = h.next := rfl
@[simp] theorem rebaseHistory_epoch (h : AllocationHistory) : (rebaseHistory r a h).contentEpoch = h.contentEpoch := rfl
@[simp] theorem rebaseHistory_installed (h : AllocationHistory) : (rebaseHistory r a h).installed = h.installed := rfl
@[simp] theorem rebaseHistory_related (h : AllocationHistory) : (rebaseHistory r a h).related = h.related := rfl
@[simp] theorem rebaseHistory_pending (h : AllocationHistory) : (rebaseHistory r a h).pending = h.pending := rfl
@[simp] theorem rebaseHistory_prefix (h : AllocationHistory) : (rebaseHistory r a h).prefixBounds = h.prefixBounds := rfl

theorem rebaseHistory_ext {h h' : AllocationHistory} (hn : h.next = h'.next) (he : h.contentEpoch = h'.contentEpoch)
    (hl : ∀ i, h.live i = h'.live i) (hi : h.installed = h'.installed) (hr : h.related = h'.related)
    (hp : h.pending = h'.pending) (hb : h.prefixBounds = h'.prefixBounds) : h = h' := by
  cases h; cases h'; simp_all; funext i; exact hl i

theorem live_fieldEnv_rebase (h : AllocationHistory) : (rebaseHistory r a h).fieldEnv = h.fieldEnv := by
  funext i; simp only [AllocationHistory.fieldEnv, rebaseHistory_live]
  by_cases e : i = r <;> simp only [e, if_true, if_false] <;> cases h.live _ <;> rfl

theorem installObject_rebase (h : AllocationHistory) (slot : Slot) (o : TypedObject) :
    installObject (rebaseHistory r a h) slot o = rebaseHistory r a (installObject h slot o) := by
  apply rebaseHistory_ext <;> try rfl
  intro i
  simp only [installObject, rebaseHistory_live]
  by_cases e : i = r <;> simp only [e, if_true, if_false] <;> cases h.live _ <;> simp [rebaseLive] <;> split <;> rfl

theorem storeHistory_rebase (h : AllocationHistory) (slot member : Nat) (rec : ScalarRecord) :
    storeHistory (rebaseHistory r a h) slot member rec = rebaseHistory r a (storeHistory h slot member rec) := by
  apply rebaseHistory_ext <;> try rfl
  · intro i
    simp only [storeHistory, installRecord, installObject, rebaseHistory_live]
    by_cases e : i = r <;> simp only [e, if_true, if_false] <;> cases h.live _ <;> simp [rebaseLive] <;> split <;> rfl
  · funext i
    simp only [storeHistory, installRecord, installObject, rebaseHistory_live, rebaseHistory_related]
    by_cases e : slot = r
    · subst e; simp only [if_true]; cases h.live slot <;> simp only [Option.map] <;> cases h.related i <;> simp [rebaseLive]
    · simp only [e, if_false]

theorem retire_rebase (h : AllocationHistory) (src : Slot) (hs : src ≠ r) :
    (rebaseHistory r a h).retire src = rebaseHistory r a (h.retire src) := by
  apply rebaseHistory_ext <;> try rfl
  intro i
  show (if i = src then none else (rebaseHistory r a h).live i) = (rebaseHistory r a (h.retire src)).live i
  show _ = (if i = r then ((h.retire src).live i).map (rebaseLive a) else (h.retire src).live i)
  show _ = (if i = r then ((if i = src then none else h.live i)).map (rebaseLive a) else (if i = src then none else h.live i))
  by_cases e : i = src <;> by_cases e' : i = r <;> simp_all

theorem move_rebase (h : AllocationHistory) (src dst : Slot) (hs : src ≠ r) (hd : dst ≠ r) :
    (rebaseHistory r a h).move src dst = rebaseHistory r a (h.move src dst) := by
  apply rebaseHistory_ext <;> try rfl
  intro i
  show (if i = dst then (rebaseHistory r a h).live src else (if i = src then none else (rebaseHistory r a h).live i)) =
    (if i = r then ((if i = dst then h.live src else (if i = src then none else h.live i))).map (rebaseLive a)
     else (if i = dst then h.live src else (if i = src then none else h.live i)))
  by_cases e : i = dst <;> by_cases e' : i = src <;> by_cases e'' : i = r <;> simp_all

/-! ### Store-level invariance -/

theorem rebaseStore_getElem (r a : Slot) (s : Store) (j : Nat) (h1 : j < (rebaseStore r a s).length) (h2 : j < s.length) :
    (rebaseStore r a s)[j] = if j = r then rebaseBinding a s[j] else s[j] := by
  have := rebaseStore_get r a s j
  rw [List.getElem?_eq_getElem h1, List.getElem?_eq_getElem h2] at this
  by_cases e : j = r <;> simp_all

theorem rebaseStore_zipIdx_map {β} {g : Binding × Nat → β} (hg : ∀ b k, g (rebaseBinding a b, k) = g (b, k))
    (r : Slot) (s : Store) : (rebaseStore r a s).zipIdx.map g = s.zipIdx.map g := by
  apply List.ext_getElem
  · simp [rebaseStore_length]
  · intro j h1 h2
    simp only [List.getElem_map, List.getElem_zipIdx]
    rw [rebaseStore_getElem r a s j (by simpa [rebaseStore_length] using h1) (by simpa using h2)]
    split <;> simp [hg]

theorem flatMap_flatten {α β} (f : α → List β) (l : List α) : l.flatMap f = (l.map f).flatten := by
  induction l <;> simp_all [List.flatMap]

theorem rangeRows_rebase (p : Program) (r a : Slot) (s : Store) : rangeRows p (rebaseStore r a s) = rangeRows p s := by
  unfold rangeRows
  rw [flatMap_flatten, flatMap_flatten, rebaseStore_zipIdx_map]
  intro b k; cases b <;> try rfl
  rename_i f _ _; cases f <;> rfl

theorem pathContext_rebase (p : Program) (r a : Slot) (s : Store) rows :
    pathContext p (rebaseStore r a s) rows = pathContext p s rows := by
  simp [pathContext, rangeRows_rebase]

theorem blind_get {β} {g : Option Binding → β} (hg : ∀ b, g (some (rebaseBinding a b)) = g (some b))
    (r : Slot) (s : Store) (i : Nat) : g ((rebaseStore r a s)[i]?) = g (s[i]?) := by
  rw [rebaseStore_get]; split
  · cases s[i]? <;> simp [hg]
  · rfl

theorem permitted_rebase (r a : Slot) (s : Store) (x : Slot) (m : Bool) :
    permitted (rebaseStore r a s) x m = permitted s x m := by
  unfold permitted; apply rebaseStore_all; intro b; cases b <;> try rfl
  rename_i f _ _; cases f <;> rfl

theorem localSymbol_rebase (p : Program) (r a : Slot) (s : Store) (i : Slot) :
    localSymbol p (rebaseStore r a s) i = localSymbol p s i := by
  unfold localSymbol
  cases p.slots[i]? with
  | none => rfl
  | some k =>
    cases k <;> try rfl
    simp only [bind, Option.bind, rebaseStore_get]
    by_cases e : i = r
    · subst e; simp only [if_true]
      cases s[i]? with
      | none => rfl
      | some b => cases b with | bytes f k n => cases f <;> rfl | _ => rfl
    · simp only [e, if_false]

theorem operandRow_rebase (p : Program) (r a : Slot) (s : Store) (o : Operand) :
    operandRow p (rebaseStore r a s) o = operandRow p s o := by
  cases o with
  | const n => rfl
  | value v =>
    simp only [operandRow, localSymbol_rebase]
    cases localSymbol p s v <;> try rfl
    rename_i k
    simp only [bind, Option.bind, rebaseStore_get]
    by_cases e : k = r
    · subst e; simp only [if_true]
      cases s[k]? with
      | none => rfl
      | some b => cases b with | bytes f k n => cases f <;> rfl | _ => rfl
    · simp only [e, if_false]

theorem rebaseStore_set (r a : Slot) (s : Store) (d : Slot) (b : Binding) (hd : d ≠ r) :
    rebaseStore r a (s.set d b) = (rebaseStore r a s).set d b := by
  apply List.ext_getElem?
  intro i
  rw [rebaseStore_get, List.getElem?_set, List.getElem?_set, rebaseStore_get, rebaseStore_length]
  by_cases e : i = r <;> by_cases e' : d = i <;> simp_all

theorem rebaseStore_map {g : Binding → Binding} (hg : ∀ b, g (rebaseBinding a b) = rebaseBinding a (g b))
    (r : Slot) (s : Store) : rebaseStore r a (s.map g) = (rebaseStore r a s).map g := by
  apply List.ext_getElem?
  intro i
  rw [rebaseStore_get, List.getElem?_map, List.getElem?_map, rebaseStore_get]
  by_cases e : i = r
  · simp only [e, if_true]; cases s[r]? <;> simp [hg]
  · simp only [e, if_false]

theorem getElem?_rebase_blind {β} {g : Option Binding → β} (hg : ∀ b, g (some (rebaseBinding a b)) = g (some b))
    (r : Slot) (s : Store) (i : Nat) : g ((rebaseStore r a s)[i]?) = g (s[i]?) := by
  rw [rebaseStore_get]; split
  · cases s[i]? <;> simp [hg]
  · rfl

theorem owner_get_rebase (r a : Slot) (s : Store) (i : Nat) :
    (rebaseStore r a s)[i]?.any owner = (s[i]?).any owner :=
  getElem?_rebase_blind (g := fun o => o.any owner) (fun b => by simp [rebaseBinding_owner]) r s i

theorem vacant_get_rebase (r a : Slot) (s : Store) (i : Nat) :
    (rebaseStore r a s)[i]?.any vacant = (s[i]?).any vacant :=
  getElem?_rebase_blind (g := fun o => o.any vacant) (fun b => by simp [rebaseBinding_vacant]) r s i

theorem fieldAccess_rebase (p : Program) (r a : Slot) (s : Store) (x : Slot) :
    fieldAccess p (rebaseStore r a s) x = fieldAccess p s x := by
  simp [fieldAccess, owner_get_rebase, permitted_rebase]

theorem childrenVacant_rebase (p : Program) (r a : Slot) (s : Store) (x : Slot) :
    childrenVacant p (rebaseStore r a s) x = childrenVacant p s x := by
  simp [childrenVacant, vacant_get_rebase]

theorem mayLendChildren_rebase (p : Program) (r a : Slot) (s : Store) (x : Slot) :
    mayLendChildren p (rebaseStore r a s) x = mayLendChildren p s x := by
  simp only [mayLendChildren, childrenVacant_rebase, permitted_rebase]
  congr 2
  exact getElem?_rebase_blind (g := fun o => o.any (fun b => match b with | .bytes .. => true | _ => false))
    (fun b => by cases b with | bytes f k n => cases f <;> rfl | _ => rfl) r s x

theorem rooted_rebase (r a : Slot) (s : Store) (n : Nat) (i : Slot) (m : Mode) :
    rooted (rebaseStore r a s) n i m = rooted s n i m := by
  induction n generalizing i m with
  | zero => rfl
  | succ n ih =>
    simp only [rooted]
    rw [rebaseStore_get]
    by_cases e : i = r
    · subst e; simp only [if_true]
      cases s[i]? with
      | none => rfl
      | some b => cases b with
        | bytes f k n => cases f <;> rfl
        | loan m' parent => simp [rebaseBinding, ih]
        | _ => rfl
    · simp only [e, if_false]; cases s[i]? with
      | none => rfl
      | some b => cases b <;> simp [ih]

theorem allowsOpaqueAccess_rebase (r a : Slot) (s : Store) (n : Nat) (i : Slot) :
    allowsOpaqueAccess (rebaseStore r a s) n i = allowsOpaqueAccess s n i := by
  induction n generalizing i with
  | zero => rfl
  | succ n ih =>
    simp only [allowsOpaqueAccess]
    rw [rebaseStore_get]
    by_cases e : i = r
    · subst e; simp only [if_true]
      cases s[i]? with
      | none => rfl
      | some b => cases b with
        | bytes f k n => cases f <;> rfl
        | loan m' parent => simp [rebaseBinding, ih]
        | _ => rfl
    · simp only [e, if_false]; cases s[i]? with
      | none => rfl
      | some b => cases b <;> simp [ih]

theorem canStore_rebase (r a : Slot) (s : Store) (x : Slot) (hx : x ≠ r) :
    canStore (rebaseStore r a s) x = canStore s x := by
  simp only [canStore, rebaseStore_get, hx, if_false]
  cases hb : s[x]? with
  | none => rfl
  | some b =>
    cases b <;> simp [permitted_rebase]
    rename_i m backing; cases m <;> simp [permitted_rebase]
    rw [← rebaseStore_set r a s x .empty hx, permitted_rebase]

theorem writeBacking_rebase (r a : Slot) (s : Store) (x : Slot) (hx : x ≠ r) :
    writeBacking (rebaseStore r a s) x = writeBacking s x := by
  simp [writeBacking, rebaseStore_get, hx]

theorem relocate_rebase (r a : Slot) (s : Store) (old : Slot) (dest : Option Slot) :
    relocate (rebaseStore r a s) old dest = rebaseStore r a (relocate s old dest) := by
  unfold relocate
  rw [rebaseStore_map]
  intro b; cases b with
  | bytes f k n => cases f <;> rfl
  | view bk w act =>
    cases act
    · by_cases e : old = bk
      · cases dest <;> simp [e, rebaseBinding]
      · simp [e, rebaseBinding]
    · rfl
  | _ => rfl

/-! ### The DC1 operation set and store transitions -/

theorem map_bind {α β γ} (f : β → γ) (o : Option α) (g : α → Option β) :
    Option.map f (o >>= g) = o >>= fun x => Option.map f (g x) := by cases o <;> rfl

/-- The operations a DC1 (direct, borrowed) program may contain (the exclusive and shared borrowed
operation lists of `entryComposes`, without dispatch, calls and child release by member), each with
the side condition that the slots it writes are not the root. -/
def DC1Op (p : Program) (r : Slot) : Effect → Prop
  | .borrow _ _ dst => dst ≠ r
  | .finish src => src ≠ r
  | .loadMember .. | .testPointer .. | .loadDescriptor .. | .defineScalar _ => True
  | .storeMember slot _ _ => slot ≠ r
  | .storeValue slot .. => slot ≠ r
  | .loadValue v .. => v ≠ r
  | .valueArith _ v _ _ d | .valueScale _ v _ _ d => v ≠ r ∧ d ≠ r ∧ ∀ f, p.factsSlot = some f → f ≠ r
  | .valueSet v _ => v ≠ r
  | .copyBytes c .. => c ≠ r
  | .move src dst => src ≠ r ∧ dst ≠ r ∧ p.intent ≠ .construct ∧ ∀ g, p.shape = some g → g.parent ≠ src
  | .setNull d => d ≠ r
  | _ => False

theorem clearFields_rebase (p : Program) (r a : Slot) (s : Store) (src : Slot)
    (hc : p.intent ≠ .construct) (hg : ∀ g, p.shape = some g → g.parent ≠ src) :
    clearFields p (rebaseStore r a s) src = rebaseStore r a (clearFields p s src) := by
  unfold clearFields
  cases hs : p.shape with
  | none => rfl
  | some g => have := hg g hs; simp [this]

theorem clearMetadata_rebase (p : Program) (r a : Slot) (s : Store) (src : Slot) (hc : p.intent ≠ .construct) :
    clearMetadata p (rebaseStore r a s) src = rebaseStore r a (clearMetadata p s src) := by
  unfold clearMetadata; simp [hc]

theorem apply_rebase {p : Program} {r a : Slot} {s : Store} {op : Effect} (hop : DC1Op p r op) :
    apply p (rebaseStore r a s) op = (apply p s op).map (rebaseStore r a) := by
  cases op <;> simp only [DC1Op] at hop <;> try exact absurd hop id
  all_goals try rfl
  case borrow mode src dst =>
    simp only [apply, rooted_rebase, vacant_get_rebase, fieldAccess_rebase, mayLendChildren_rebase,
      permitted_rebase, rebaseStore_length, guard]
    split <;> simp_all [rebaseStore_set, failure]
  case finish src =>
    simp only [apply, permitted_rebase, rebaseStore_get, hop, if_false, guard]
    split <;> try rfl
    cases s[src]? with
    | none => rfl
    | some b => cases b <;> simp [rebaseStore_set _ _ _ _ _ hop]
  case loadValue v loan rec mem k =>
    simp only [apply, guard]; split <;> simp_all [rebaseStore_set, failure]
  case valueArith add v x y d =>
    obtain ⟨hv, hd, hf⟩ := hop
    simp only [apply]
    cases hF : p.factsSlot with
    | none => rfl
    | some f =>
      have hfr := hf f hF
      simp only [Option.bind_some, bind, Option.bind, rebaseStore_get, hfr, if_false, operandRow_rebase,
        pathContext_rebase, guard]
      repeat' (first | split | simp_all [rebaseStore_set, failure])
  case valueScale mul v x k d =>
    obtain ⟨hv, hd, hf⟩ := hop
    simp only [apply]
    cases hF : p.factsSlot with
    | none => rfl
    | some f =>
      have hfr := hf f hF
      simp only [Option.bind_some, bind, Option.bind, rebaseStore_get, hfr, if_false, operandRow_rebase,
        pathContext_rebase, guard]
      repeat' (first | split | simp_all [rebaseStore_set, failure])
  case valueSet v src =>
    simp only [apply, localSymbol_rebase, guard]; split <;> simp_all [failure]
    cases localSymbol p s src <;> simp [rebaseStore_set _ _ _ _ _ hop]
  case copyBytes c o n d x =>
    simp only [apply, rebaseStore_get, hop, if_false, permitted_rebase, map_bind]
    rfl
  case move src dst =>
    obtain ⟨hs, hd, hc, hg⟩ := hop
    have hsrc : (rebaseStore r a s)[src]? = s[src]? := by rw [rebaseStore_get]; simp [hs]
    simp only [apply, hsrc, fieldAccess_rebase, vacant_get_rebase, childrenVacant_rebase, permitted_rebase, map_bind]
    cases hb : s[src]? with
    | none => rfl
    | some b =>
      simp only [bind, Option.bind]
      congr 1; funext u
      simp only [Option.map, pure, clearFields_rebase p r a s src hc hg, clearMetadata_rebase p r a _ dst hc,
        relocate_rebase, rebaseStore_set _ _ _ _ _ hs, rebaseStore_set _ _ _ _ _ hd]
  case setNull d =>
    simp only [apply, vacant_get_rebase, fieldAccess_rebase, permitted_rebase, guard]
    split <;> simp_all [rebaseStore_set, failure]

/-! ### Frame-level readers -/

@[simp] theorem rebaseFrame_store (f : BlockValues) : (rebaseFrame r a f).store = rebaseStore r a f.store := rfl
@[simp] theorem rebaseFrame_history (f : BlockValues) : (rebaseFrame r a f).history = rebaseHistory r a f.history := rfl
@[simp] theorem rebaseFrame_definitions (f : BlockValues) : (rebaseFrame r a f).definitions = f.definitions := rfl
@[simp] theorem rebaseFrame_cursor (f : BlockValues) : (rebaseFrame r a f).cursor = f.cursor := rfl
@[simp] theorem rebaseFrame_visit (f : BlockValues) : (rebaseFrame r a f).visit = f.visit := rfl
@[simp] theorem rebaseFrame_pc (f : BlockValues) : (rebaseFrame r a f).pc = f.pc := rfl
@[simp] theorem rebaseFrame_invocation (f : BlockValues) : (rebaseFrame r a f).invocation = f.invocation := rfl

theorem executedOperand_rebase (f : BlockValues) (id : Nat) :
    executedOperand (rebaseFrame r a f) id = executedOperand f id := rfl

theorem updatedCells_rebase (live : LiveAllocation) layout record member value :
    updatedCells (rebaseLive a live) layout record member value = updatedCells live layout record member value := rfl

theorem checkedRecord_rebase {p : Program} {f : BlockValues} {r a slot : Nat} {place : ScalarPlace}
    (cons : RootConsistent r f) :
    checkedRecord p (rebaseFrame r a f) slot place =
      (checkedRecord p f slot place).map (fun t => (if slot = r then rebaseLive a t.1 else t.1, t.2)) := by
  unfold checkedRecord
  rw [checkedMember_rebase cons]
  cases checkedMember p f slot place.record place.member with
  | none => rfl
  | some t =>
    obtain ⟨l, ly, m⟩ := t
    by_cases hk : (m.kind == MemberKind.int place.ty) = true <;> simp [hk, guard, failure]

theorem shared_loan_rebase {r a : Slot} {s : Store} {i : Nat} :
    ((rebaseStore r a s)[i]? = some (.loan .shared b)) ↔ (s[i]? = some (.loan .shared b)) := by
  rw [rebaseStore_get]
  by_cases e : i = r
  · simp only [e, if_true]
    cases s[r]? with
    | none => simp
    | some x => cases x with | bytes f k n => cases f <;> simp [rebaseBinding] | _ => simp [rebaseBinding]
  · simp only [e, if_false]

theorem rebaseStore_get' (r a : Slot) (s : Store) (i : Nat) :
    (rebaseStore r a s)[i]? = (s[i]?).map (fun b => if i = r then rebaseBinding a b else b) := by
  rw [rebaseStore_get]; by_cases e : i = r <;> simp [e]

theorem scalarResult_rebase {p : Program} {f : BlockValues} {r a : Slot} {op : Effect}
    (cons : RootConsistent r f) (hop : DC1Op p r op) :
    scalarResult p (rebaseFrame r a f) op = scalarResult p f op := by
  cases op <;> simp only [DC1Op] at hop <;> try exact absurd hop id
  all_goals try rfl
  case loadMember arg place =>
    simp only [scalarResult, rebaseFrame_store, rebaseStore_get', permitted_rebase, rebaseFrame_history,
      live_fieldEnv_rebase]
    cases hs : f.store[arg]? with
    | none => rfl
    | some b =>
      cases b with
      | loan m backing =>
        cases m with
        | exclusive => by_cases e : arg = r <;> simp [e, rebaseBinding]
        | shared =>
          have hb : (if arg = r then rebaseBinding a (Binding.loan Mode.shared backing) else Binding.loan Mode.shared backing)
              = Binding.loan Mode.shared backing := by split <;> rfl
          simp only [Option.map_some', hb, checkedRecord_rebase cons]
          cases checkedRecord p f backing place with
          | none => rfl
          | some t => by_cases e : backing = r <;> simp [e]
      | bytes fam k n => by_cases e : arg = r <;> cases fam <;> simp [e, rebaseBinding]
      | _ => by_cases e : arg = r <;> simp [e, rebaseBinding]
  case testPointer arg record member =>
    simp only [scalarResult, rebaseFrame_store, rebaseStore_get', permitted_rebase]
    cases hs : f.store[arg]? with
    | none => rfl
    | some b =>
      cases b with
      | loan m backing =>
        cases m with
        | exclusive => by_cases e : arg = r <;> simp [e, rebaseBinding]
        | shared =>
          have hb : (if arg = r then rebaseBinding a (Binding.loan Mode.shared backing) else Binding.loan Mode.shared backing)
              = Binding.loan Mode.shared backing := by split <;> rfl
          simp only [Option.map_some', hb, checkedMember_rebase cons]
          cases checkedMember p f backing record member with
          | none => rfl
          | some t =>
            obtain ⟨l, ly, mm⟩ := t
            by_cases e : backing = r <;> simp [e]
      | bytes fam k n => by_cases e : arg = r <;> cases fam <;> simp [e, rebaseBinding]
      | _ => by_cases e : arg = r <;> simp [e, rebaseBinding]

/-! ### History transitions -/

theorem storeRecord_rebase {p : Program} {f : BlockValues} {r a slot : Slot} {place : ScalarPlace} {id : Nat}
    (cons : RootConsistent r f) (hs : slot ≠ r) :
    storeRecord p (rebaseFrame r a f) slot place id = storeRecord p f slot place id := by
  simp only [storeRecord, rebaseFrame_store, canStore_rebase _ _ _ _ hs, writeBacking_rebase _ _ _ _ hs,
    checkedRecord_rebase cons, executedOperand_rebase]
  cases checkedRecord p f (writeBacking f.store slot) place with
  | none => rfl
  | some t => by_cases e : writeBacking f.store slot = r <;> simp [e, updatedCells_rebase]

theorem checkDescriptorLoad_rebase {p : Program} {f : BlockValues} {r a arg : Slot} {record member storage : Nat}
    (cons : RootConsistent r f) :
    checkDescriptorLoad p (rebaseFrame r a f) arg record member storage = checkDescriptorLoad p f arg record member storage := by
  simp only [checkDescriptorLoad, rebaseFrame_store, rebaseStore_get', permitted_rebase]
  cases hs : f.store[arg]? with
  | none => rfl
  | some b =>
    cases b with
    | loan m backing =>
      cases m with
      | exclusive => by_cases e : arg = r <;> simp [e, rebaseBinding]
      | shared =>
        have hb : (if arg = r then rebaseBinding a (Binding.loan Mode.shared backing) else Binding.loan Mode.shared backing)
            = Binding.loan Mode.shared backing := by split <;> rfl
        simp only [Option.map_some', hb, checkedMember_rebase cons]
        cases checkedMember p f backing record member with
        | none => rfl
        | some t => by_cases e : backing = r <;> simp [e]
    | bytes fam k n => by_cases e : arg = r <;> cases fam <;> simp [e, rebaseBinding]
    | _ => by_cases e : arg = r <;> simp [e, rebaseBinding]

theorem checkValueLoad_rebase {p : Program} {f : BlockValues} {r a arg : Slot} {record member symbol : Nat}
    (cons : RootConsistent r f) :
    checkValueLoad p (rebaseFrame r a f) arg record member symbol = checkValueLoad p f arg record member symbol := by
  simp only [checkValueLoad, rebaseFrame_store, rebaseStore_get', permitted_rebase]
  cases hs : f.store[arg]? with
  | none => rfl
  | some b =>
    cases b with
    | loan m backing =>
      cases m with
      | exclusive => by_cases e : arg = r <;> simp [e, rebaseBinding]
      | shared =>
        have hb : (if arg = r then rebaseBinding a (Binding.loan Mode.shared backing) else Binding.loan Mode.shared backing)
            = Binding.loan Mode.shared backing := by split <;> rfl
        simp only [Option.map_some', hb, checkedMember_rebase cons]
        cases checkedMember p f backing record member with
        | none => rfl
        | some t => by_cases e : backing = r <;> simp [e]
    | bytes fam k n => by_cases e : arg = r <;> cases fam <;> simp [e, rebaseBinding]
    | _ => by_cases e : arg = r <;> simp [e, rebaseBinding]

theorem storeValueRecord_rebase {p : Program} {f : BlockValues} {r a slot : Slot} {record member v : Nat}
    (cons : RootConsistent r f) (hs : slot ≠ r) :
    storeValueRecord p (rebaseFrame r a f) slot record member v = storeValueRecord p f slot record member v := by
  simp only [storeValueRecord, rebaseFrame_store, canStore_rebase _ _ _ _ hs, writeBacking_rebase _ _ _ _ hs,
    localSymbol_rebase, checkedMember_rebase cons]
  cases checkedMember p f (writeBacking f.store slot) record member with
  | none => simp
  | some t => by_cases e : writeBacking f.store slot = r <;> simp [e, updatedCells_rebase]

theorem relatesTo_rebase (p : Program) (r a : Slot) (s : Store) (h : AllocationHistory) parent record member k i :
    relatesTo p (rebaseStore r a s) (rebaseHistory r a h) parent record member k i = relatesTo p s h parent record member k i := by
  simp only [relatesTo, rebaseHistory_installed, rebaseHistory_live]
  congr 1
  · congr 1
    rw [rebaseStore_get]
    by_cases e : i = r
    · simp only [e, if_true]; cases s[r]? with
      | none => rfl
      | some b => cases b with | bytes fam k n => cases fam <;> rfl | _ => rfl
    · simp [e]
  · by_cases e : i = r
    · subst e; simp only [if_true]; cases h.installed i <;> cases h.live i <;> rfl
    · simp [e]

theorem relateExtent_rebase (p : Program) (r a : Slot) (s : Store) (h : AllocationHistory) backing record member k :
    relateExtent p (rebaseStore r a s) (rebaseHistory r a h) backing record member k =
      rebaseHistory r a (relateExtent p s h backing record member k) := by
  unfold relateExtent
  simp only [rebaseHistory_live]
  by_cases e : backing = r
  · subst e; simp only [if_true]
    cases hb : h.live backing with
    | none => rfl
    | some parent =>
      simp only [Option.map_some']
      apply rebaseHistory_ext
      · rfl
      · rfl
      · intro i; rfl
      · rfl
      · funext i
        show (if relatesTo p (rebaseStore backing a s) (rebaseHistory backing a h) parent record member k i = true
              then some (parent.identity, member) else h.related i) = _
        rw [relatesTo_rebase]; rfl
      · rfl
      · rfl
  · simp only [e, if_false]
    cases hb : h.live backing with
    | none => rfl
    | some parent =>
      apply rebaseHistory_ext
      · rfl
      · rfl
      · intro i; rfl
      · rfl
      · funext i
        show (if relatesTo p (rebaseStore r a s) (rebaseHistory r a h) parent record member k i = true
              then some (parent.identity, member) else h.related i) = _
        rw [relatesTo_rebase]; rfl
      · rfl
      · rfl

/-- The frame invariant: the root is consistent and a pending child replacement never names the root. -/
def Inv (r : Slot) (f : BlockValues) : Prop :=
  RootConsistent r f ∧ ∀ pr, f.history.pending = some pr → pr.child ≠ r

theorem storeValueBookkeeping_rebase {p : Program} {f : BlockValues} {r a : Slot} {h : AllocationHistory}
    {backing member k : Slot} (inv : Inv r f) :
    storeValueBookkeeping p (rebaseFrame r a f) (rebaseHistory r a h) backing member k =
      storeValueBookkeeping p f h backing member k := by
  unfold storeValueBookkeeping
  simp only [rebaseFrame_history, rebaseHistory_pending, rebaseFrame_store]
  cases hp : f.history.pending with
  | none => rfl
  | some pr =>
    have hc := inv.2 pr hp
    simp only [rebaseHistory_live, hc, if_false, rebaseStore_get, rebaseHistory_related, rebaseHistory_installed]

theorem dischargePrefix_rebase (f : BlockValues) (h : AllocationHistory) (k : Slot) :
    dischargePrefix (rebaseFrame r a f) (rebaseHistory r a h) k = dischargePrefix f h k := rfl

theorem executionHistory_rebase {p : Program} {f : BlockValues} {r a : Slot} {op : Effect}
    (inv : Inv r f) (hop : DC1Op p r op) :
    executionHistory p (rebaseFrame r a f) op = (executionHistory p f op).map (rebaseHistory r a) := by
  have cons := inv.1
  cases op <;> simp only [DC1Op] at hop <;> try exact absurd hop id
  all_goals try rfl
  case storeMember slot place rhs =>
    simp only [executionHistory, storeRecord_rebase cons hop, rebaseFrame_store, writeBacking_rebase _ _ _ _ hop,
      rebaseFrame_history]
    cases storeRecord p f slot place rhs <;> simp [storeHistory_rebase]
  case loadDescriptor arg record member storage =>
    simp only [executionHistory, checkDescriptorLoad_rebase cons]
    cases checkDescriptorLoad p f arg record member storage <;> rfl
  case loadValue v loan record member k =>
    simp only [executionHistory, checkValueLoad_rebase cons]
    cases checkValueLoad p f loan record member k <;> rfl
  case storeValue slot record member v =>
    simp only [executionHistory, storeValueRecord_rebase cons hop, rebaseFrame_store, writeBacking_rebase _ _ _ _ hop,
      rebaseFrame_history]
    cases storeValueRecord p f slot record member v with
    | none => rfl
    | some t =>
      obtain ⟨rc, k⟩ := t
      simp only [Option.bind_some, bind, Option.bind]
      rw [storeHistory_rebase, relateExtent_rebase, storeValueBookkeeping_rebase inv, dischargePrefix_rebase]
      cases storeValueBookkeeping p f _ (writeBacking f.store slot) member k with
      | none => rfl
      | some t => rfl
  case move src dst =>
    obtain ⟨hs, hd, _, _⟩ := hop
    simp only [executionHistory, AllocationHistory.afterEffect, rebaseFrame_history, Option.map_some',
      move_rebase _ _ _ hs hd]

/-! ### The copy transition (M5) -/

theorem exitFacts_rebase (p : Program) (f : BlockValues) : exitFacts p (rebaseFrame r a f) = exitFacts p f := by
  simp only [exitFacts, rebaseFrame_store, rebaseStore_get']
  cases p.factsSlot with
  | none => rfl
  | some fs =>
    simp only [Option.bind_some, bind, Option.bind]
    cases f.store[fs]? with
    | none => rfl
    | some b => by_cases e : fs = r <;> cases b <;> simp [e, rebaseBinding] <;> (rename_i fam _ _; cases fam <;> rfl)

theorem memberRow_rebase (p : Program) (f : BlockValues) (e : EntryRecord) (m : Nat) :
    memberRow p (rebaseFrame r a f) e m = memberRow p f e m := by
  simp only [memberRow, rebaseFrame_history, rebaseHistory_live]
  by_cases h : e.root = r
  · rw [if_pos h]; cases f.history.live e.root <;> rfl
  · rw [if_neg h]

theorem copyCapacity_rebase (p : Program) (f : BlockValues) (e : EntryRecord) (ch : EntryChild) (c : Slot) (hc : c ≠ r) :
    copyCapacity p (rebaseFrame r a f) e ch c = copyCapacity p f e ch c := by
  simp only [copyCapacity, rebaseFrame_store, rebaseStore_get, hc, if_false, memberRow_rebase, rebaseFrame_history,
    rebaseHistory_live, rebaseHistory_related]
  cases f.store[c]? with
  | none => rfl
  | some b =>
    cases b with
    | bytes fam k n => cases fam <;> rfl
    | owner fam =>
      cases fam with
      | none => rfl
      | some x =>
        simp only [bind, Option.bind]
        by_cases h : e.root = r
        · rw [if_pos h]; cases f.history.live e.root <;> rfl
        · rw [if_neg h]
    | _ => rfl

theorem copyObligations_rebase {p : Program} {f : BlockValues} {c off n endv : Slot} {src : Nat} (hc : c ≠ r) :
    copyObligations p (rebaseFrame r a f) c off n endv src = copyObligations p f c off n endv src := by
  simp only [copyObligations, exitFacts_rebase, rebaseFrame_store, operandRow_rebase, localSymbol_rebase,
    rebaseFrame_history, rebaseHistory_live, hc, if_false, rebaseHistory_prefix, rebaseHistory_pending,
    pathContext_rebase, copyCapacity_rebase _ _ _ _ _ hc]

theorem copyTransition_rebase {p : Program} {f : BlockValues} {r a : Slot} {op : Effect} {h : AllocationHistory}
    (hop : DC1Op p r op) :
    copyTransition p (rebaseFrame r a f) op (rebaseHistory r a h) = (copyTransition p f op h).map (rebaseHistory r a) := by
  cases op <;> try rfl
  case copyBytes c off n endv src =>
    simp only [DC1Op] at hop
    simp only [copyTransition, copyObligations_rebase hop]
    cases copyObligations p f c off n endv src <;> rfl

/-! ### Theorem 1: one instruction commutes with the root rebase -/

theorem executeInstruction_rebase {p : Program} {f : BlockValues} {r a : Slot} {op : Effect}
    (inv : Inv r f) (hop : DC1Op p r op) :
    executeInstruction p (rebaseFrame r a f) op = (executeInstruction p f op).map (rebaseFrame r a) := by
  simp only [executeInstruction, resourceTransition, scalarResult_rebase inv.1 hop, rebaseFrame_store,
    apply_rebase hop, executionHistory_rebase inv hop]
  cases scalarResult p f op with
  | none => rfl
  | some d =>
    cases apply p f.store op with
    | none => rfl
    | some s' =>
      cases executionHistory p f op with
      | none => rfl
      | some h' =>
        simp only [Option.map_some', Option.bind_some, bind, Option.bind]
        rw [copyTransition_rebase hop]
        cases copyTransition p f op h' <;> rfl

/-! ### Theorem 2: the invariant is preserved -/

theorem bind_guard_some {α} {c : Prop} [Decidable c] {x : Option α} {y : α} (h : (guard c >>= fun _ => x) = some y) :
    c ∧ x = some y := by
  by_cases hc : c <;> simp_all [guard, failure]

theorem bind_guard_some' {α} {c : Prop} [Decidable c] {x : Option α} {y : α} (h : (guard c : Option Unit).bind (fun _ => x) = some y) :
    c ∧ x = some y := by
  by_cases hc : c <;> simp_all [guard, failure]

theorem get_set_ne_bytes {s : Store} {d r : Slot} {b : Binding} (hd : d ≠ r) :
    (s.set d b)[r]? = s[r]? := by
  simp [List.getElem?_set, hd]

/-- The root's bytes binding after a DC1 store transition was already there. -/
theorem apply_root_bytes {p : Program} {r : Slot} {s s' : Store} {op : Effect} (hop : DC1Op p r op)
    (ok : apply p s op = some s') {x k n} (hr : s'[r]? = some (.bytes (some x) k n)) :
    s[r]? = some (.bytes (some x) k n) := by
  cases op <;> simp only [DC1Op] at hop <;> try exact absurd hop id
  case borrow mode src dst =>
    obtain ⟨_, e⟩ := bind_guard_some ok; cases e; rwa [get_set_ne_bytes hop] at hr
  case finish src =>
    obtain ⟨_, e⟩ := bind_guard_some ok
    cases hb : s[src]? <;> simp [hb] at e
    rename_i b; cases b <;> simp at e <;> (cases e; rwa [get_set_ne_bytes hop] at hr)
  case loadMember => simp [apply] at ok; cases ok; exact hr
  case testPointer => simp [apply] at ok; cases ok; exact hr
  case loadDescriptor => simp [apply] at ok; cases ok; exact hr
  case defineScalar => simp [apply] at ok; cases ok; exact hr
  case storeMember => simp [apply] at ok; cases ok; exact hr
  case storeValue => simp [apply] at ok; cases ok; exact hr
  case loadValue v loan rec mem kk =>
    obtain ⟨_, e⟩ := bind_guard_some ok; cases e; rwa [get_set_ne_bytes hop] at hr
  case valueArith add v x' y' d =>
    obtain ⟨hv, hd, hf⟩ := hop
    simp only [apply, bind, Option.bind] at ok
    cases hF : p.factsSlot with
    | none => simp only [hF] at ok; cases ok
    | some fs =>
      have hfs := hf fs hF
      simp only [hF] at ok
      split at ok
      · cases h2 : p.sizeBits with
        | none => simp only [h2] at ok; cases ok
        | some bits =>
        simp only [h2] at ok
        cases h3 : operandRow p s x' with
        | none => simp only [h3] at ok; cases ok
        | some ra =>
        simp only [h3] at ok
        cases h4 : operandRow p s y' with
        | none => simp only [h4] at ok; cases ok
        | some rb =>
        simp only [h4] at ok
        obtain ⟨_, ok⟩ := bind_guard_some' ok
        obtain ⟨_, ok⟩ := bind_guard_some' ok
        simp only [pure, Option.some.injEq] at ok; subst ok
        rwa [get_set_ne_bytes hfs, get_set_ne_bytes hv, get_set_ne_bytes hd] at hr
      · cases ok
  case valueScale mul v x' kk d =>
    obtain ⟨hv, hd, hf⟩ := hop
    simp only [apply, bind, Option.bind] at ok
    cases hF : p.factsSlot with
    | none => simp only [hF] at ok; cases ok
    | some fs =>
      have hfs := hf fs hF
      simp only [hF] at ok
      split at ok
      · cases h2 : p.sizeBits with
        | none => simp only [h2] at ok; cases ok
        | some bits =>
        simp only [h2] at ok
        cases h3 : operandRow p s x' with
        | none => simp only [h3] at ok; cases ok
        | some ra =>
        simp only [h3] at ok
        obtain ⟨_, ok⟩ := bind_guard_some' ok
        obtain ⟨_, ok⟩ := bind_guard_some' ok
        obtain ⟨_, ok⟩ := bind_guard_some' ok
        simp only [pure, Option.some.injEq] at ok; subst ok
        rwa [get_set_ne_bytes hfs, get_set_ne_bytes hv, get_set_ne_bytes hd] at hr
      · cases ok
  case valueSet v src =>
    obtain ⟨_, e⟩ := bind_guard_some ok
    cases hl : localSymbol p s src <;> simp [hl] at e
    cases e; rwa [get_set_ne_bytes hop] at hr
  case copyBytes c o nn d xx =>
    simp only [apply, bind, Option.bind] at ok
    cases he : p.entryRecord with
    | none => simp only [he] at ok; cases ok
    | some e =>
      simp only [he] at ok
      cases hc : e.child with
      | none => simp only [hc] at ok; cases ok
      | some ch =>
        simp only [hc] at ok
        obtain ⟨_, ok⟩ := bind_guard_some' ok
        simp only [pure, Option.some.injEq] at ok; subst ok; exact hr
  case move src dst =>
    obtain ⟨hs, hd, hc, hg⟩ := hop
    simp only [apply, bind, Option.bind] at ok
    cases hb : s[src]? with
    | none => simp only [hb] at ok; cases ok
    | some b =>
      simp only [hb] at ok
      obtain ⟨_, ok⟩ := bind_guard_some' ok
      simp only [pure, Option.some.injEq] at ok; subst ok
      rw [get_set_ne_bytes hd, get_set_ne_bytes hs] at hr
      have hcf : clearFields p s src = s := by
        unfold clearFields; cases hsh : p.shape with
        | none => rfl
        | some g => simp [hg g hsh]
      have hcm : clearMetadata p s dst = s := by unfold clearMetadata; simp [hc]
      rw [hcf, hcm] at hr
      simp only [relocate, List.getElem?_map] at hr
      cases h0 : s[r]? with
      | none => simp [h0] at hr
      | some b0 =>
        simp only [h0, Option.map_some', Option.some.injEq] at hr
        cases b0 <;> simp_all
        split at hr <;> simp_all
        split at hr <;> simp_all
  case setNull d =>
    obtain ⟨_, e⟩ := bind_guard_some ok; cases e; rwa [get_set_ne_bytes hop] at hr

theorem bookkeeping_pending {p : Program} {f : BlockValues} {h : AllocationHistory} {b m k : Slot}
    {rel ins pend} {pr : PendingReplacement} (hp : f.history.pending = some pr)
    (ok : storeValueBookkeeping p f h b m k = some (rel, ins, pend)) : pend = none := by
  unfold storeValueBookkeeping at ok
  simp only [hp, bind, Option.bind] at ok
  cases h1 : p.entryRecord with
  | none => simp [h1] at ok
  | some e =>
    simp only [h1] at ok
    cases h2 : e.child with
    | none => simp [h2] at ok
    | some c =>
      simp only [h2] at ok
      cases h3 : f.history.live pr.child with
      | none => simp [h3] at ok
      | some live =>
        simp only [h3] at ok
        cases h4 : p.ownedProjections.find? (·.2 == pr.child) with
        | none => simp [h4] at ok
        | some pj =>
          simp only [h4] at ok
          cases h5 : f.store[pr.child]? with
          | none => simp [h5] at ok
          | some bb =>
            simp only [h5] at ok
            cases bb with
            | bytes fam kk nn =>
              cases fam with
              | none => simp at ok
              | some i =>
                simp only [guard] at ok
                split at ok
                · cases ok
                · simp only [pure, Option.some.injEq, Prod.mk.injEq] at ok; exact ok.2.2.symm
            | _ => simp at ok

/-- What the invariant needs of a history transition: the root's live evidence comes from before,
and a pending replacement is kept or cleared. -/
def RootKept (r : Slot) (h h' : AllocationHistory) : Prop :=
  (∀ l', h'.live r = some l' → ∃ l, h.live r = some l ∧ l.evidence = l'.evidence) ∧
  (h'.pending = h.pending ∨ h'.pending = none)

theorem rootKept_refl (h : AllocationHistory) : RootKept r h h :=
  ⟨fun l' e => ⟨l', e, rfl⟩, Or.inl rfl⟩

theorem rootKept_storeHistory (h : AllocationHistory) slot member rec :
    RootKept r h (storeHistory h slot member rec) := by
  refine ⟨fun l' e => ?_, Or.inl rfl⟩
  simp only [storeHistory, installRecord, installObject] at e
  cases hl : h.live r with
  | none => simp [hl] at e
  | some l =>
    simp only [hl, Option.map_some', Option.some.injEq] at e
    refine ⟨l, rfl, ?_⟩
    split at e <;> (subst e; rfl)

theorem rootKept_trans {h1 h2 h3 : AllocationHistory} (a : RootKept r h1 h2) (b : RootKept r h2 h3) : RootKept r h1 h3 := by
  refine ⟨fun l3 e3 => ?_, ?_⟩
  · obtain ⟨l2, e2, v2⟩ := b.1 l3 e3
    obtain ⟨l1, e1, v1⟩ := a.1 l2 e2
    exact ⟨l1, e1, v1.trans v2⟩
  · rcases b.2 with h | h
    · rw [h]; exact a.2
    · exact Or.inr h

theorem executionHistory_rootKept {p : Program} {f : BlockValues} {r : Slot} {op : Effect} {h' : AllocationHistory}
    (inv : Inv r f) (hop : DC1Op p r op) (ok : executionHistory p f op = some h') : RootKept r f.history h' := by
  cases op <;> simp only [DC1Op] at hop <;> try exact absurd hop id
  all_goals (try (simp only [executionHistory, AllocationHistory.afterEffect, Option.some.injEq] at ok; subst ok; exact rootKept_refl _))
  case storeMember slot place rhs =>
    simp only [executionHistory] at ok
    cases hs : storeRecord p f slot place rhs with
    | none => simp [hs] at ok
    | some rec => simp only [hs, Option.map_some', Option.some.injEq] at ok; subst ok; exact rootKept_storeHistory _ _ _ _
  case loadDescriptor arg record member storage =>
    simp only [executionHistory, bind, Option.bind] at ok
    cases hc : checkDescriptorLoad p f arg record member storage with
    | none => simp only [hc] at ok; cases ok
    | some u => simp only [hc, pure, Option.some.injEq] at ok; subst ok; exact rootKept_refl _
  case loadValue v loan record member k =>
    simp only [executionHistory, bind, Option.bind] at ok
    cases hc : checkValueLoad p f loan record member k with
    | none => simp only [hc] at ok; cases ok
    | some u => simp only [hc, pure, Option.some.injEq] at ok; subst ok; exact rootKept_refl _
  case storeValue slot record member v =>
    simp only [executionHistory, bind, Option.bind] at ok
    cases hs : storeValueRecord p f slot record member v with
    | none => simp only [hs] at ok; cases ok
    | some t =>
      obtain ⟨rc, k⟩ := t
      simp only [hs] at ok
      cases hb : storeValueBookkeeping p f (relateExtent p f.store (storeHistory f.history (writeBacking f.store slot) member rc)
          (writeBacking f.store slot) record member k) (writeBacking f.store slot) member k with
      | none => simp only [hb] at ok; cases ok
      | some t =>
        obtain ⟨rel, ins, pend⟩ := t
        simp only [hb, pure, Option.some.injEq] at ok
        subst ok
        refine ⟨fun l' e => ?_, ?_⟩
        · have k1 := rootKept_storeHistory (r := r) f.history (writeBacking f.store slot) member rc
          simp only [relateExtent] at e
          split at e <;> exact k1.1 l' e
        · unfold storeValueBookkeeping at hb
          cases hp : f.history.pending with
          | none =>
            simp only [hp] at hb; simp only [Option.some.injEq, Prod.mk.injEq] at hb
            obtain ⟨_, _, rfl⟩ := hb
            left; simp only [relateExtent]; split <;> simp [storeHistory, installRecord, installObject, hp]
          | some pr =>
            right; exact bookkeeping_pending hp hb
  case move src dst =>
    obtain ⟨hs, hd, _, _⟩ := hop
    simp only [executionHistory, AllocationHistory.afterEffect, Option.some.injEq] at ok
    subst ok
    refine ⟨fun l' e => ?_, Or.inl rfl⟩
    have : (f.history.move src dst).live r = f.history.live r := by
      show (if r = dst then f.history.live src else (if r = src then none else f.history.live r)) = _
      simp [Ne.symm hs, Ne.symm hd, hs, hd]
    rw [this] at e; exact ⟨l', e, rfl⟩

theorem copyTransition_rootKept {p : Program} {f : BlockValues} {op : Effect} {h h' : AllocationHistory}
    (ok : copyTransition p f op h = some h') : RootKept r h h' := by
  cases op <;> simp only [copyTransition, Option.some.injEq] at ok <;> try (subst ok; exact rootKept_refl _)
  case copyBytes c off n endv src =>
    simp only [bind, Option.bind] at ok
    cases hc : copyObligations p f c off n endv src with
    | none => simp only [hc] at ok; cases ok
    | some u => simp only [hc, pure, Option.some.injEq] at ok; subst ok; exact ⟨fun l' e => ⟨l', e, rfl⟩, Or.inl rfl⟩

/-- Theorem 2: every DC1 instruction preserves the invariant. -/
theorem executeInstruction_inv {p : Program} {f f' : BlockValues} {r : Slot} {op : Effect}
    (inv : Inv r f) (hop : DC1Op p r op) (ok : executeInstruction p f op = some f') : Inv r f' := by
  simp only [executeInstruction, resourceTransition, bind, Option.bind] at ok
  cases hs : scalarResult p f op with
  | none => simp [hs] at ok
  | some d =>
    simp only [hs] at ok
    cases ha : apply p f.store op with
    | none => simp [ha] at ok
    | some s' =>
      simp only [ha] at ok
      cases he : executionHistory p f op with
      | none => simp [he] at ok
      | some h1 =>
        simp only [he] at ok
        cases hc : copyTransition p f op h1 with
        | none => simp [hc] at ok
        | some h2 =>
          simp only [hc, pure, Option.some.injEq] at ok
          subst ok
          have kept := rootKept_trans (executionHistory_rootKept inv hop he) (copyTransition_rootKept hc)
          refine ⟨fun x k n l' ev hb hl hev => ?_, fun pr hp => ?_⟩
          · have hb0 := apply_root_bytes hop ha hb
            obtain ⟨l, hl0, hev0⟩ := kept.1 l' hl
            exact inv.1 x k n l ev hb0 hl0 (hev0.trans hev)
          · rcases kept.2 with e | e
            · exact inv.2 pr (e ▸ hp)
            · simp_all

/-! ### Theorem 3: terminators commute -/

/-- The terminators of a DC1 program (no dispatch, no calls, no creation), with their side conditions. -/
def DC1Term (p : Program) (r : Slot) : Term → Prop
  | .branchValue .. | .edges _ | .ret _ | .impossible | .present .. => True
  | .compare .. => ∃ fs, p.factsSlot = some fs ∧ fs ≠ r
  | .resizeChild c t _ _ _ _ _ => c ≠ r ∧ t ≠ r ∧ ∃ fs, p.factsSlot = some fs ∧ fs ≠ r
  | _ => False

def rebaseFact (r a : Slot) (n : Fact) : Fact := ⟨n.pc, rebaseStore r a n.store⟩

theorem designated_rebase (p : Program) (r a : Slot) (s : Store) (d : Slot) :
    designated p (rebaseStore r a s) d = designated p s d := by
  unfold designated
  rw [rebaseStore_get]
  by_cases e : d = r
  · simp only [e, if_true]; cases s[r]? with
    | none => rfl
    | some b => cases b with | bytes fam k n => cases fam <;> rfl | _ => rfl
  · simp only [e, if_false]

theorem facts_get_rebase (r a : Slot) (s : Store) (i : Nat) :
    (match (rebaseStore r a s)[i]? with | some (.facts rows) => some rows | _ => none) =
    (match s[i]? with | some (.facts rows) => some rows | _ => none) := by
  rw [rebaseStore_get]
  by_cases e : i = r
  · simp only [e, if_true]; cases s[r]? with
    | none => rfl
    | some b => cases b with | bytes fam k n => cases fam <;> rfl | _ => rfl
  · simp only [e, if_false]

theorem providerCompare_rebase (p : Program) (r a : Slot) (s : Store) op l rr fs (hF : p.factsSlot = some fs) (hfs : fs ≠ r) :
    providerCompare p (rebaseStore r a s) op l rr =
      (providerCompare p s op l rr).map (List.map fun (b, s') => (b, rebaseStore r a s')) := by
  have hget : (rebaseStore r a s)[fs]? = s[fs]? := by rw [rebaseStore_get]; simp [hfs]
  simp only [providerCompare, hF, Option.bind_some, bind, Option.bind, hget, operandRow_rebase]
  cases s[fs]? with
  | none => rfl
  | some b =>
    cases b <;> try rfl
    cases p.sizeBits <;> try rfl
    simp only [Option.bind_some]
    cases operandRow p s l <;> try rfl
    cases operandRow p s rr <;> try rfl
    simp only [Option.bind_some]
    split <;> try rfl
    split
    · split <;> (rename_i heq; rw [heq]) <;> simp
    · simp [rebaseStore_set _ _ _ _ _ hfs]

theorem compareTargets_rebase (p : Program) (r a : Slot) (s : Store) op l rr yes no fs
    (hF : p.factsSlot = some fs) (hfs : fs ≠ r) :
    compareTargets p (rebaseStore r a s) op l rr yes no = (compareTargets p s op l rr yes no).map (List.map (rebaseFact r a)) := by
  simp only [compareTargets, compareOutcomes, hF, Option.isSome_some, if_true, providerCompare_rebase p r a s op l rr fs hF hfs]
  cases providerCompare p s op l rr with
  | none => rfl
  | some outs => simp [rebaseFact]

theorem resizeChildStores_rebase (p : Program) (r a : Slot) (s : Store) (c t al old new : Slot) (hc : c ≠ r) (ht : t ≠ r)
    fs (hF : p.factsSlot = some fs) (hfs : fs ≠ r) :
    resizeChildStores p (rebaseStore r a s) c t al old new =
      (resizeChildStores p s c t al old new).map (fun (x, y) => (rebaseStore r a x, rebaseStore r a y)) := by
  have hgc : (rebaseStore r a s)[c]? = s[c]? := by rw [rebaseStore_get]; simp [hc]
  have hgf : (rebaseStore r a s)[fs]? = s[fs]? := by rw [rebaseStore_get]; simp [hfs]
  simp only [resizeChildStores, hgc, hF, Option.bind_some, bind, Option.bind, hgf, localSymbol_rebase, operandRow_rebase,
    designated_rebase, vacant_get_rebase, permitted_rebase, pathContext_rebase]
  cases ownerInstance s[c]? <;> try rfl
  simp only [Option.bind_some]
  cases s[fs]? with
  | none => rfl
  | some b =>
    cases b <;> try rfl
    cases localSymbol p s new <;> try rfl
    simp only [Option.bind_some]
    cases operandRow p s (.value new) <;> try rfl
    simp only [Option.bind_some]
    split <;> (rename_i heq; rw [heq]) <;> simp [pure, relocate_rebase, rebaseStore_set _ _ _ _ _ hc, rebaseStore_set _ _ _ _ _ ht]

theorem resizeChildConditions_rebase (p : Program) (f : BlockValues) (c old : Slot) (hc : c ≠ r) :
    resizeChildConditions p (rebaseFrame r a f) c old = resizeChildConditions p f c old := by
  simp only [resizeChildConditions, rebaseFrame_history, rebaseHistory_live, hc, if_false, rebaseFrame_store,
    localSymbol_rebase, rebaseHistory_pending, rebaseHistory_installed, rebaseHistory_related]
  cases p.entryRecord with
  | none => rfl
  | some e =>
    simp only [Option.bind_some, bind, Option.bind]
    cases e.child <;> try rfl
    simp only [Option.bind_some]
    by_cases h : e.root = r
    · rw [if_pos h]; cases f.history.live e.root <;> rfl
    · rw [if_neg h]

theorem frameTargets_rebase {p : Program} {f : BlockValues} {r a : Slot} {t : Term} (ht : DC1Term p r t) :
    frameTargets p (rebaseFrame r a f) t = (frameTargets p f t).map (List.map (rebaseFact r a)) := by
  cases t <;> simp only [DC1Term] at ht <;> try exact absurd ht id
  case branchValue id yes no =>
    simp only [frameTargets, executedOperand_rebase, rebaseFrame_store]
    cases p.scalarSignature <;> try rfl
    simp only [Option.bind_some, bind, Option.bind]
    cases executedOperand f id <;> try rfl
    simp only [Option.bind_some, guard]; split <;> (rename_i heq; rw [heq]) <;> simp [rebaseFact]
  case edges targets => simp [frameTargets, successors, rebaseFact]
  case ret v => rfl
  case impossible => rfl
  case present src yes no =>
    simp only [frameTargets, successors, rebaseFrame_store, fieldAccess_rebase, owner_get_rebase]
    rw [rebaseStore_get']
    cases hb : f.store[src]? with
    | none => rfl
    | some b =>
      simp only [Option.map_some', Option.bind_some, bind, Option.bind]
      by_cases e : src = r
      · simp only [e, if_true]
        cases b with
        | bytes fam k n =>
          cases fam <;> simp only [rebaseBinding, guard] <;> split <;> (rename_i heq; rw [heq]) <;> simp [rebaseFact]
        | loan m bk => simp only [rebaseBinding, guard]; split <;> (rename_i heq; rw [heq]) <;> simp [rebaseFact]
        | owner fam => simp only [rebaseBinding, guard]; split <;> (rename_i heq; rw [heq]) <;> simp [rebaseFact]
        | sized fam k => simp only [rebaseBinding, guard]; split <;> (rename_i heq; rw [heq]) <;> simp [rebaseFact]
        | null => simp only [rebaseBinding, guard]; split <;> (rename_i heq; rw [heq]) <;> simp [rebaseFact]
        | _ => simp only [rebaseBinding, guard]; split <;> (rename_i heq; rw [heq]) <;> simp [rebaseFact]
      · simp only [e, if_false]
        cases b <;> simp only [guard] <;> split <;> (rename_i heq; rw [heq]) <;> simp [rebaseFact]
  case compare op l rr yes no =>
    obtain ⟨fs, hF, hfs⟩ := ht
    simp only [frameTargets, successors, rebaseFrame_store, compareTargets_rebase p r a f.store op l rr yes no fs hF hfs]
  case resizeChild c t al old new yes no =>
    obtain ⟨hc, htt, fs, hF, hfs⟩ := ht
    simp only [frameTargets, resizeChildAdmitted, resizeChildConditions_rebase p f c old hc]
    split <;> try rfl
    simp only [successors, rebaseFrame_store, resizeChildStores_rebase p r a f.store c t al old new hc htt fs hF hfs]
    cases resizeChildStores p f.store c t al old new <;> simp [rebaseFact]

theorem fresh_installed (h : AllocationHistory) (t : Slot) ev dest :
    (h.fresh t ev dest).installed = fun i => if i = t then (dest.bind fun pf => (h.live pf.1).map fun receiver =>
      (receiver.identity, pf.2, AllocationName.created h.next)) else h.installed i := by
  funext i; simp only [AllocationHistory.fresh]; by_cases e : i = t <;> simp [e]
  cases dest <;> simp [Option.bind]; rename_i pf; cases h.live pf.1 <;> rfl
theorem fresh_related (h : AllocationHistory) (t : Slot) ev dest :
    (h.fresh t ev dest).related = fun i => if i = t then none else h.related i := rfl
theorem fresh_pending (h : AllocationHistory) (t : Slot) ev dest : (h.fresh t ev dest).pending = h.pending := rfl
theorem fresh_prefix (h : AllocationHistory) (t : Slot) ev dest : (h.fresh t ev dest).prefixBounds = h.prefixBounds := rfl
theorem fresh_live (h : AllocationHistory) (t : Slot) ev dest :
    (h.fresh t ev dest).live = fun i => if i = t then some ⟨.created h.next, none, ev⟩ else h.live i := rfl
theorem fresh_next (h : AllocationHistory) (t : Slot) ev dest : (h.fresh t ev dest).next = h.next + 1 := rfl
theorem fresh_epoch (h : AllocationHistory) (t : Slot) ev dest : (h.fresh t ev dest).contentEpoch = h.contentEpoch := rfl

theorem fresh_rebase (h : AllocationHistory) (t : Slot) (ev : Option AllocationEvidence) (dest : Option (Slot × OwnedProjection))
    (ht : t ≠ r) : (rebaseHistory r a h).fresh t ev dest = rebaseHistory r a (h.fresh t ev dest) := by
  apply rebaseHistory_ext
  · rfl
  · rfl
  · intro i
    simp only [fresh_live, rebaseHistory_live, rebaseHistory_next]
    by_cases e : i = t <;> by_cases e' : i = r <;> simp_all
  · simp only [fresh_installed, rebaseHistory_installed, rebaseHistory_next]
    funext i
    by_cases e : i = t
    · simp only [e, if_true]
      cases dest with
      | none => rfl
      | some pf =>
        show Option.map _ (if pf.1 = r then Option.map (rebaseLive a) (h.live pf.1) else h.live pf.1) = Option.map _ (h.live pf.1)
        by_cases e2 : pf.1 = r
        · rw [if_pos e2]; cases h.live pf.1 <;> rfl
        · rw [if_neg e2]
    · simp [e]
  · rfl
  · rfl
  · rfl

theorem afterEdge_rebase {p : Program} {h : AllocationHistory} {r a : Slot} {t : Term} (ht : DC1Term p r t) (i : Nat) :
    (rebaseHistory r a h).afterEdge p i t = rebaseHistory r a (h.afterEdge p i t) := by
  cases t <;> simp only [DC1Term] at ht <;> try exact absurd ht id
  all_goals try rfl
  case resizeChild c tt al old new yes no =>
    obtain ⟨hc, htt, _⟩ := ht
    simp only [AllocationHistory.afterEdge]
    split
    · rw [retire_rebase _ _ hc, fresh_rebase _ _ _ _ htt]
      apply rebaseHistory_ext
      · rfl
      · rfl
      · intro j; rfl
      · rfl
      · rfl
      · simp only [AllocationHistory.withPending, AllocationHistory.withPrefix, rebaseHistory_live, hc, if_false,
          rebaseHistory_next]
        cases p.entryRecord with
        | none => rfl
        | some e =>
          simp only [Option.bind_some, bind, Option.bind]
          by_cases e2 : e.root = r
          · rw [if_pos e2]; cases h.live e.root <;> rfl
          · rw [if_neg e2]; rfl
      · simp only [AllocationHistory.withPending, AllocationHistory.withPrefix, rebaseHistory_live, hc, if_false,
          rebaseHistory_next, rebaseHistory_prefix]
    · rfl

def rebasePoint (r a : Slot) (q : ExecutionPoint) : ExecutionPoint :=
  {q with store := rebaseStore r a q.store, history := rebaseHistory r a q.history}

theorem frameSuccessors_rebase {p : Program} {point point' : ExecutionPoint} {f : BlockValues} {r a : Slot} {t : Term}
    (ht : DC1Term p r t) (hv : point'.visit = point.visit) (hi : point'.invocation = point.invocation) :
    frameSuccessors p point' t (rebaseFrame r a f) = (frameSuccessors p point t f).map (List.map (rebasePoint r a)) := by
  simp only [frameSuccessors, frameTargets_rebase ht, hv, hi, rebaseFrame_history, rebaseFrame_definitions]
  cases frameTargets p f t with
  | none => rfl
  | some ns =>
    simp only [Option.map_some', Option.bind_some, bind, Option.bind, pure, Option.some.injEq]
    apply List.ext_getElem
    · simp
    · intro j h1 h2
      simp only [List.getElem_map, List.getElem_zipIdx, rebaseFact, rebasePoint, afterEdge_rebase ht]

/-! ### Blocks: the effect fold -/

theorem foldl_rebase {p : Program} {r a : Slot} (ops : List Effect) (hops : ∀ op ∈ ops, DC1Op p r op)
    (f : BlockValues) (inv : Inv r f) :
    ops.foldlM (fun (frame : BlockValues) op => executeInstruction p frame op) (rebaseFrame r a f) =
      (ops.foldlM (fun (frame : BlockValues) op => executeInstruction p frame op) f).map (rebaseFrame r a) ∧
    (∀ f', ops.foldlM (fun (frame : BlockValues) op => executeInstruction p frame op) f = some f' → Inv r f') := by
  induction ops generalizing f with
  | nil => exact ⟨rfl, fun f' h => by simp at h; exact h ▸ inv⟩
  | cons op rest ih =>
    have hop := hops op (List.mem_cons.mpr (Or.inl rfl))
    have hrest : ∀ o ∈ rest, DC1Op p r o := fun o m => hops o (List.mem_cons_of_mem _ m)
    simp only [List.foldlM_cons, bind, Option.bind]
    rw [executeInstruction_rebase inv hop]
    cases hx : executeInstruction p f op with
    | none => exact ⟨rfl, fun f' h => by simp at h⟩
    | some f1 =>
      have inv1 := executeInstruction_inv inv hop hx
      obtain ⟨e1, e2⟩ := ih hrest f1 inv1
      exact ⟨by simpa using e1, e2⟩

def InvP (r : Slot) (q : ExecutionPoint) : Prop :=
  (∀ x k n live ev, q.store[r]? = some (.bytes (some x) k n) → q.history.live r = some live →
    live.evidence = some ev → ev.allocator = x) ∧ ∀ pr, q.history.pending = some pr → pr.child ≠ r

def DC1Block (p : Program) (r : Slot) (b : Block) : Prop := (∀ op ∈ b.ops, DC1Op p r op) ∧ DC1Term p r b.term

theorem evaluateEffects_rebase {p : Program} {r a : Slot} {q : ExecutionPoint} {ops : List Effect}
    (hops : ∀ op ∈ ops, DC1Op p r op) (inv : InvP r q) :
    evaluateEffects p (rebasePoint r a q) ops = (evaluateEffects p q ops).map (rebaseFrame r a) ∧
    (∀ f, evaluateEffects p q ops = some f → Inv r f) := by
  unfold evaluateEffects
  have init := foldl_rebase (a := a) ops hops
    ⟨q.store, q.history, q.definitions.filter (fun defn => defn.2.pc != q.pc), definitionBase p.blocks q.pc, q.visit,
     q.pc, q.invocation⟩ inv
  simp only [rebasePoint, rebaseHistory_pending]
  split
  · exact ⟨rfl, fun f h => by simp at h⟩
  · exact ⟨init.1, init.2⟩

/-! ### Theorem 2 for terminators: successors keep the invariant -/

theorem relocate_root_bytes {s : Store} {old : Slot} {dest : Option Slot} {r x k : Slot} {n : Nat}
    (h : (relocate s old dest)[r]? = some (.bytes (some x) k n)) : s[r]? = some (.bytes (some x) k n) := by
  simp only [relocate, List.getElem?_map] at h
  cases h0 : s[r]? with
  | none => simp [h0] at h
  | some b0 =>
    simp only [h0, Option.map_some', Option.some.injEq] at h
    cases b0 with
    | view bk w act =>
      cases act
      · by_cases e : old = bk
        · cases dest <;> simp [e] at h
        · simp [e] at h
      · simp at h
    | _ => simp_all

theorem some_singleton_mem {α} {x y : α} {ys : List α} (h : some [x] = some ys) (m : y ∈ ys) : y = x := by
  simp only [Option.some.injEq] at h; subst h; simpa using m

theorem targets_root_bytes {p : Program} {r : Slot} {f : BlockValues} {t : Term} (ht : DC1Term p r t)
    {ts} (ok : frameTargets p f t = some ts) : ∀ n ∈ ts, ∀ x k m, n.store[r]? = some (.bytes (some x) k m) →
      f.store[r]? = some (.bytes (some x) k m) := by
  intro n hn x k m hr
  cases t <;> simp only [DC1Term] at ht <;> try exact absurd ht id
  case branchValue id yes no =>
    simp only [frameTargets, bind, Option.bind] at ok
    cases h1 : p.scalarSignature with
    | none => simp [h1] at ok
    | some sig =>
      simp only [h1] at ok
      cases h2 : executedOperand f id with
      | none => simp [h2] at ok
      | some d =>
        simp only [h2] at ok
        obtain ⟨_, ok⟩ := bind_guard_some' ok
        rw [some_singleton_mem ok hn] at hr; exact hr
  case edges targets =>
    simp only [frameTargets, successors, Option.some.injEq] at ok; subst ok
    obtain ⟨_, _, rfl⟩ := List.mem_map.mp hn; exact hr
  case ret => simp [frameTargets, successors] at ok
  case impossible => simp [frameTargets, successors] at ok
  case present src yes no =>
    simp only [frameTargets, successors, bind, Option.bind] at ok
    cases hb : f.store[src]? with
    | none => simp [hb] at ok
    | some b =>
      simp only [hb] at ok
      cases b <;> (simp only [guard] at ok; split at ok <;> (try simp at ok) <;> (try (subst ok; simp at hn; subst hn; exact hr)))
  case compare op l rr yes no =>
    obtain ⟨fs, hF, hfs⟩ := ht
    simp only [frameTargets, successors, compareTargets, compareOutcomes, hF, Option.isSome_some, if_true, bind,
      Option.bind] at ok
    cases hpc : providerCompare p f.store op l rr with
    | none => simp [hpc] at ok
    | some outs =>
      simp only [hpc, pure, Option.some.injEq] at ok; subst ok
      obtain ⟨⟨tk, s'⟩, hm, rfl⟩ := List.mem_map.mp hn
      simp only at hr
      simp only [providerCompare, hF, Option.bind_some, bind, Option.bind] at hpc
      cases hf : f.store[fs]? with
      | none => simp [hf] at hpc
      | some b =>
        simp only [hf] at hpc
        cases b with
        | facts rows =>
          simp only at hpc
          cases h1 : p.sizeBits with
          | none => simp [h1] at hpc
          | some bits =>
            simp only [h1] at hpc
            cases h2 : operandRow p f.store l with
            | none => simp [h2] at hpc
            | some rl =>
              simp only [h2] at hpc
              cases h3 : operandRow p f.store rr with
              | none => simp [h3] at hpc
              | some rr' =>
                simp only [h3] at hpc
                split at hpc
                · split at hpc
                  · obtain ⟨_, hpc⟩ := bind_guard_some' hpc
                    simp only [pure, Option.some.injEq] at hpc; subst hpc
                    simp at hm; obtain ⟨_, rfl⟩ := hm; exact hr
                  · simp only [pure, Option.some.injEq] at hpc; subst hpc
                    simp at hm
                    rcases hm with ⟨_, rfl⟩ | ⟨_, rfl⟩ <;> rwa [get_set_ne_bytes hfs] at hr
                · simp at hpc
        | _ => simp at hpc
  case resizeChild c tt al old new yes no =>
    obtain ⟨hc, htt, fs, hF, hfs⟩ := ht
    simp only [frameTargets] at ok
    split at ok
    · simp only [successors, bind, Option.bind] at ok
      cases hr2 : resizeChildStores p f.store c tt al old new with
      | none => simp [hr2] at ok
      | some pr =>
        obtain ⟨fresh, failed⟩ := pr
        simp only [hr2, pure, Option.some.injEq] at ok; subst ok
        simp only [resizeChildStores, bind, Option.bind] at hr2
        cases h1 : ownerInstance f.store[c]? with
        | none => simp [h1] at hr2
        | some i =>
          simp only [h1, hF] at hr2
          cases hf : f.store[fs]? with
          | none => simp [hf] at hr2
          | some b =>
            simp only [hf] at hr2
            cases b with
            | facts rows =>
              simp only at hr2
              cases h3 : localSymbol p f.store new with
              | none => simp [h3] at hr2
              | some kk =>
                simp only [h3] at hr2
                cases h4 : operandRow p f.store (.value new) with
                | none => simp [h4] at hr2
                | some rk =>
                  simp only [h4] at hr2
                  obtain ⟨_, hr2⟩ := bind_guard_some' hr2
                  simp only [pure, Option.some.injEq, Prod.mk.injEq] at hr2
                  obtain ⟨rfl, rfl⟩ := hr2
                  simp at hn
                  rcases hn with rfl | rfl
                  · simp only at hr; rw [get_set_ne_bytes htt, get_set_ne_bytes hc] at hr; exact relocate_root_bytes hr
                  · simp only at hr; rwa [get_set_ne_bytes htt] at hr
            | _ => simp at hr2
    · simp at ok

theorem afterEdge_root {p : Program} {r : Slot} {h : AllocationHistory} {t : Term} (ht : DC1Term p r t) (i : Nat) :
    (∀ l', (h.afterEdge p i t).live r = some l' → ∃ l, h.live r = some l ∧ l.evidence = l'.evidence) ∧
    (∀ pr, (h.afterEdge p i t).pending = some pr → h.pending = some pr ∨ pr.child ≠ r) := by
  cases t <;> simp only [DC1Term] at ht <;> try exact absurd ht id
  all_goals try (exact ⟨fun l' e => ⟨l', e, rfl⟩, fun pr e => Or.inl e⟩)
  case resizeChild c tt al old new yes no =>
    obtain ⟨hc, htt, _⟩ := ht
    simp only [AllocationHistory.afterEdge]
    split
    · refine ⟨fun l' e => ?_, fun pr e => ?_⟩
      · simp only [AllocationHistory.withPrefix, AllocationHistory.withPending, fresh_live] at e
        rw [if_neg (fun h => htt h.symm)] at e
        have : (h.retire c).live r = h.live r := by
          show (if r = c then none else h.live r) = _; simp [Ne.symm hc]
        rw [this] at e; exact ⟨l', e, rfl⟩
      · right
        simp only [AllocationHistory.withPrefix, AllocationHistory.withPending] at e
        cases he : p.entryRecord with
        | none => simp [he] at e
        | some en =>
          simp only [he, Option.bind_some, bind, Option.bind] at e
          cases h1 : h.live en.root with
          | none => simp [h1] at e
          | some root =>
            simp only [h1] at e
            cases h2 : h.live c with
            | none => simp [h2] at e
            | some old =>
              simp only [h2, pure, Option.some.injEq] at e
              subst e; exact hc
    · exact ⟨fun l' e => ⟨l', e, rfl⟩, fun pr e => Or.inl e⟩

theorem frameSuccessors_inv {p : Program} {r : Slot} {point : ExecutionPoint} {f : BlockValues} {t : Term}
    (ht : DC1Term p r t) (inv : Inv r f) {ns} (ok : frameSuccessors p point t f = some ns) : ∀ n ∈ ns, InvP r n := by
  simp only [frameSuccessors, bind, Option.bind] at ok
  cases hT : frameTargets p f t with
  | none => simp only [hT] at ok; cases ok
  | some targets =>
    simp only [hT, pure, Option.some.injEq] at ok
    subst ok
    intro n hn
    obtain ⟨⟨fact, i⟩, hm, rfl⟩ := List.mem_map.mp hn
    have hfact : fact ∈ targets := by
      have h2 := List.mk_mem_zipIdx_iff_getElem?.mp hm
      exact List.mem_of_getElem? h2
    have hst := targets_root_bytes ht hT fact hfact
    have hed := afterEdge_root (h := f.history) ht i
    refine ⟨fun x k m live ev hb hl hev => ?_, fun pr hp => ?_⟩
    · obtain ⟨l, hl0, hev0⟩ := hed.1 live hl
      exact inv.1 x k m l ev (hst x k m hb) hl0 (hev0.trans hev)
    · rcases hed.2 pr hp with e | e
      · exact inv.2 pr e
      · exact e

/-! ### Theorem 6: the borrowed-provider verifier is invariant under the root rebase -/

/-- A DC1 program: every block's operations and terminator are in the DC1 set. -/
def DC1Program (p : Program) (r : Slot) : Prop := ∀ b ∈ p.blocks, DC1Block p r b

theorem allNextPoints_rebase {p : Program} {r a : Slot} {q : ExecutionPoint} (hp : DC1Program p r) (inv : InvP r q) :
    allNextPoints p (rebasePoint r a q) = (allNextPoints p q).map (List.map (rebasePoint r a)) ∧
    (∀ ns, allNextPoints p q = some ns → ∀ n ∈ ns, InvP r n) := by
  unfold allNextPoints
  have hpc : (rebasePoint r a q).pc = q.pc := rfl
  rw [hpc]
  cases hb : p.blocks[q.pc]? with
  | none => exact ⟨rfl, fun ns h => by simp at h⟩
  | some b =>
    have hB := hp b (List.mem_of_getElem? hb)
    obtain ⟨e1, e2⟩ := evaluateEffects_rebase (a := a) hB.1 inv
    simp only [Option.bind_some, bind, Option.bind]
    rw [e1]
    cases he : evaluateEffects p q b.ops with
    | none => exact ⟨rfl, fun ns h => by simp at h⟩
    | some f =>
      have invf := e2 f he
      simp only [Option.map_some']
      refine ⟨frameSuccessors_rebase hB.2 rfl rfl, fun ns h n hn => frameSuccessors_inv hB.2 invf h n hn⟩

theorem atReturn_rebase (p : Program) (q : ExecutionPoint) : (p.blocks[(rebasePoint r a q).pc]?) = p.blocks[q.pc]? := rfl

theorem evaluateOutcomeAt_rebase {p : Program} {r a : Slot} {q : ExecutionPoint} (hp : DC1Program p r) (inv : InvP r q) :
    evaluateOutcomeAt .void p (rebasePoint r a q) [] =
      (evaluateOutcomeAt .void p q []).map (fun (f, u) => (rebaseFrame r a f, u)) := by
  simp only [evaluateOutcomeAt, guard, List.isEmpty_nil, if_true, pure, Option.bind_some, bind, Option.bind]
  have hpc : (rebasePoint r a q).pc = q.pc := rfl
  rw [hpc]
  cases hb : p.blocks[q.pc]? with
  | none => rfl
  | some b =>
    have hB := hp b (List.mem_of_getElem? hb)
    simp only
    split
    · rw [(evaluateEffects_rebase (a := a) hB.1 inv).1]
      cases evaluateEffects p q b.ops <;> rfl
    · rfl

theorem checkOutcomes_rebase {p : Program} {r a : Slot} (hp : DC1Program p r) (R : BlockValues → Bool) :
    ∀ fuel q, InvP r q →
      checkOutcomes .void p [] (fun f _ => R f) fuel (rebasePoint r a q) =
      checkOutcomes .void p [] (fun f _ => R (rebaseFrame r a f)) fuel q := by
  intro fuel
  induction fuel with
  | zero => intro q _; rfl
  | succ n ih =>
    intro q inv
    simp only [checkOutcomes]
    split <;> split
    · rw [evaluateOutcomeAt_rebase hp inv]
      cases evaluateOutcomeAt .void p q [] <;> rfl
    · rename_i h1 h2; exact absurd h1 h2
    · rename_i h1 h2; exact absurd h2 h1
    · obtain ⟨e1, e2⟩ := allNextPoints_rebase (a := a) hp inv
      rw [e1]
      cases hn : allNextPoints p q with
      | none => rfl
      | some ns =>
        simp only [Option.map_some', Option.any_some, List.all_map, Function.comp_def]
        have hl : (List.map (rebasePoint r a) ns).isEmpty = ns.isEmpty := by cases ns <;> rfl
        rw [hl]
        congr 1
        have key : ∀ (l : List ExecutionPoint), (∀ x ∈ l, InvP r x) →
            (l.all fun x => checkOutcomes ReturnKind.void p [] (fun f _ => R f) n (rebasePoint r a x)) =
            l.all (checkOutcomes ReturnKind.void p [] (fun f _ => R (rebaseFrame r a f)) n) := by
          intro l hl
          induction l with
          | nil => rfl
          | cons y ys ihl =>
            simp only [List.all_cons]
            rw [ih y (hl y (List.mem_cons.mpr (Or.inl rfl))), ihl (fun x m => hl x (List.mem_cons_of_mem _ m))]
        exact key ns (e2 ns hn)

/-! ### Idempotence, canonical points and the entry starts -/

theorem rebaseBinding_twice (a b : Slot) (x : Binding) : rebaseBinding b (rebaseBinding a x) = rebaseBinding b x := by
  cases x with | bytes fam k n => cases fam <;> rfl | _ => rfl

theorem rebaseStore_twice (r a b : Slot) (s : Store) : rebaseStore r b (rebaseStore r a s) = rebaseStore r b s := by
  apply List.ext_getElem?; intro i
  rw [rebaseStore_get, rebaseStore_get, rebaseStore_get]
  by_cases e : i = r <;> simp [e]; cases s[r]? <;> simp [rebaseBinding_twice]

theorem rebaseHistory_twice (r a b : Slot) (h : AllocationHistory) :
    rebaseHistory r b (rebaseHistory r a h) = rebaseHistory r b h := by
  apply rebaseHistory_ext <;> try rfl
  intro i; simp only [rebaseHistory_live]
  by_cases e : i = r <;> simp [e]; cases h.live r <;> simp [rebaseLive]
  rename_i l; cases l.evidence <;> rfl

theorem rebaseFrame_twice (r a b : Slot) (f : BlockValues) :
    rebaseFrame r b (rebaseFrame r a f) = rebaseFrame r b f := by
  simp [rebaseFrame, rebaseStore_twice, rebaseHistory_twice]

/-- A point whose root (when it is a bytes binding, and in its live evidence) names allocator `x`. -/
def Canon (r x : Slot) (q : ExecutionPoint) : Prop :=
  (∀ y k n, q.store[r]? = some (.bytes (some y) k n) → y = x) ∧
  (∀ l ev, q.history.live r = some l → l.evidence = some ev → ev.allocator = x)

theorem rebasePoint_canon {r x : Slot} {q : ExecutionPoint} (c : Canon r x q) : rebasePoint r x q = q := by
  have hs : rebaseStore r x q.store = q.store := by
    apply List.ext_getElem?; intro i
    rw [rebaseStore_get]; by_cases e : i = r
    · subst e; simp only [if_true]
      cases hb : q.store[i]? with
      | none => rfl
      | some b => cases b with
        | bytes fam k n => cases fam with
          | none => rfl
          | some y => have := c.1 y k n hb; subst this; rfl
        | _ => rfl
    · simp [e]
  have hh : rebaseHistory r x q.history = q.history := by
    apply rebaseHistory_ext <;> try rfl
    intro i; simp only [rebaseHistory_live]; by_cases e : i = r
    · subst e; simp only [if_true]
      cases hl : q.history.live i with
      | none => rfl
      | some l =>
        simp only [Option.map_some', rebaseLive, Option.some.injEq]
        cases he : l.evidence with
        | none => cases l; simp_all
        | some ev => have := c.2 l ev hl he; cases l; cases ev; simp_all
    · simp [e]
  cases q; simp only [rebasePoint] at hs hh ⊢; rw [hs, hh]

/-- Main theorem (void borrowed providers). For a DC1 program, the borrowed-provider verifier's verdict from an
entry point whose root names allocator `inst` equals its verdict from the same point with the root's allocator
replaced by an arbitrary `a`, when the exit check reads the root's allocator only relative to its entry value. -/
theorem borrowedProviderInvocation_root_unobservable {p : Program} {r inst : Slot} (hp : DC1Program p r)
    {q : ExecutionPoint} (inv : InvP r q) (canon : Canon r inst q) (a : Slot) (fuel : Nat) :
    borrowedProviderInvocation p fuel q =
      checkOutcomes .void p [] (fun f _ => borrowedExit p (rebaseFrame r inst f)) fuel (rebasePoint r a q) := by
  unfold borrowedProviderInvocation
  rw [checkOutcomes_rebase hp (fun f => borrowedExit p (rebaseFrame r inst f)) fuel q inv]
  simp only [rebaseFrame_twice]
  conv => lhs; rw [← rebasePoint_canon canon]
  exact checkOutcomes_rebase hp (fun f => borrowedExit p f) fuel q inv

/-! ### Int-result (scalar) borrowed providers -/

theorem returnFromFrame_rebase (sig : ScalarSignature) (params : List CInt.Val) (e : CInt.Expr) (f : BlockValues) :
    returnFromFrame sig params e (rebaseFrame r a f) = (returnFromFrame sig params e f).map (fun (g, ev) => (rebaseFrame r a g, ev)) := by
  unfold returnFromFrame
  have henv : returnEnvironment params (rebaseFrame r a f) = returnEnvironment params f := rfl
  simp only [henv, executedOperand_rebase, map_bind]
  rfl

theorem evaluateReturnAt_rebase {p : Program} {r a : Slot} {q : ExecutionPoint} (hp : DC1Program p r) (inv : InvP r q)
    (params : List CInt.Val) :
    evaluateReturnAt p (rebasePoint r a q) params =
      (evaluateReturnAt p q params).map (fun (f, ev) => (rebaseFrame r a f, ev)) := by
  unfold evaluateReturnAt
  have hpc : (rebasePoint r a q).pc = q.pc := rfl
  rw [hpc]
  cases p.scalarSignature with
  | none => rfl
  | some sig =>
    simp only [Option.bind_some, bind, Option.bind]
    cases hb : p.blocks[q.pc]? with
    | none => rfl
    | some b =>
      have hB := hp b (List.mem_of_getElem? hb)
      simp only
      split
      · rw [(evaluateEffects_rebase (a := a) hB.1 inv).1]
        cases evaluateEffects p q b.ops with
        | none => rfl
        | some f => simp only [Option.map_some']; exact returnFromFrame_rebase sig params _ f
      · rfl

theorem checkOutcomes_rebase_scalar {p : Program} {r a : Slot} (hp : DC1Program p r)
    (R : BlockValues → ReturnKind.Evidence .scalar → Bool) (params : List CInt.Val) :
    ∀ fuel q, InvP r q →
      checkOutcomes .scalar p params R fuel (rebasePoint r a q) =
      checkOutcomes .scalar p params (fun f ev => R (rebaseFrame r a f) ev) fuel q := by
  intro fuel
  induction fuel with
  | zero => intro q _; rfl
  | succ n ih =>
    intro q inv
    simp only [checkOutcomes]
    split <;> split
    · show ((evaluateReturnAt p (rebasePoint r a q) params).any fun x => R x.1 x.2) =
        ((evaluateReturnAt p q params).any fun x => R (rebaseFrame r a x.1) x.2)
      rw [evaluateReturnAt_rebase hp inv]
      cases evaluateReturnAt p q params <;> rfl
    · rename_i h1 h2; exact absurd h1 h2
    · rename_i h1 h2; exact absurd h2 h1
    · obtain ⟨e1, e2⟩ := allNextPoints_rebase (a := a) hp inv
      rw [e1]
      cases hn : allNextPoints p q with
      | none => rfl
      | some ns =>
        simp only [Option.map_some', Option.any_some, List.all_map, Function.comp_def]
        have hl : (List.map (rebasePoint r a) ns).isEmpty = ns.isEmpty := by cases ns <;> rfl
        rw [hl]
        congr 1
        have key : ∀ (l : List ExecutionPoint), (∀ x ∈ l, InvP r x) →
            (l.all fun x => checkOutcomes .scalar p params R n (rebasePoint r a x)) =
            l.all (checkOutcomes .scalar p params (fun f ev => R (rebaseFrame r a f) ev) n) := by
          intro l hl
          induction l with
          | nil => rfl
          | cons y ys ihl =>
            simp only [List.all_cons]
            rw [ih y (hl y (List.mem_cons.mpr (Or.inl rfl))), ihl (fun x m => hl x (List.mem_cons_of_mem _ m))]
        exact key ns (e2 ns hn)

/-- Main theorem (int-result borrowed providers, M2a): as `borrowedProviderInvocation_root_unobservable`. -/
theorem borrowedScalarProviderInvocation_root_unobservable {p : Program} {r inst : Slot} (hp : DC1Program p r)
    {q : ExecutionPoint} (inv : InvP r q) (canon : Canon r inst q) (a : Slot) (fuel : Nat) :
    borrowedScalarProviderInvocation p fuel q =
      checkOutcomes .scalar p [] (fun f _ => borrowedExit p (rebaseFrame r inst f)) fuel (rebasePoint r a q) := by
  unfold borrowedScalarProviderInvocation
  rw [checkOutcomes_rebase_scalar hp (fun f _ => borrowedExit p (rebaseFrame r inst f)) [] fuel q inv]
  simp only [rebaseFrame_twice]
  conv => lhs; rw [← rebasePoint_canon canon]
  exact checkOutcomes_rebase_scalar hp (fun f _ => borrowedExit p f) [] fuel q inv

/-! ### Every entry start is canonical and satisfies the invariant -/

def RootBytesFrom (r x : Slot) (st : Store) : Prop := ∀ y k n, st[r]? = some (.bytes (some y) k n) → y = x

theorem rootBytesFrom_set {r x : Slot} {st : Store} (h : RootBytesFrom r x st) (i : Slot) (b : Binding)
    (hb : ∀ y k n, b = .bytes (some y) k n → y = x) : RootBytesFrom r x (st.set i b) := by
  intro y k n e
  rw [List.getElem?_set] at e
  split at e
  · rename_i hi; split at e
    · exact hb y k n (Option.some.inj e)
    · simp at e
  · exact h y k n e

theorem rootBytesFrom_foldl {α} {r x : Slot} (l : List α) (g : Store → α → Store)
    (hg : ∀ st a, RootBytesFrom r x st → RootBytesFrom r x (g st a)) :
    ∀ st, RootBytesFrom r x st → RootBytesFrom r x (l.foldl g st) := by
  induction l with
  | nil => intro st h; exact h
  | cons a rest ih => intro st h; exact ih _ (hg st a h)

theorem rootBytesFrom_entryRanged {p : Program} {e : EntryRecord} {r x : Slot} {st : Store}
    (h : RootBytesFrom r x st) : RootBytesFrom r x (entryRanged p e st) := by
  unfold entryRanged
  have h1 := rootBytesFrom_foldl e.scalars (fun st (y : Nat × Slot) => st.set y.2 (.range 0 (2 ^ (p.sizeBits.getD 64) - 1)))
    (fun st a hs => rootBytesFrom_set hs _ _ (by intro y k n e; cases e)) st h
  have h2 := rootBytesFrom_foldl p.inputValues
    (fun st (y : Nat × Slot × Slot) => (st.set y.2.2 (.range 0 (2 ^ (p.sizeBits.getD 64) - 1))).set y.2.1 (.value y.2.2))
    (fun st a hs => rootBytesFrom_set (rootBytesFrom_set hs _ _ (by intro y k n e; cases e)) _ _ (by intro y k n e; cases e)) _ h1
  simp only
  split
  · exact rootBytesFrom_set h2 _ _ (by intro y k n e; cases e)
  · exact h2

theorem rootBytesFrom_record (n : Nat) (r x k : Slot) : RootBytesFrom r x ((List.replicate n Binding.empty).set r (.bytes (some x) k 0)) := by
  apply rootBytesFrom_set _ _ _ (by intro y k' n' e; cases e; rfl)
  intro y k' n' e; simp [List.getElem?_replicate] at e

theorem entryStarts_canon_inv {p : Program} {e : EntryRecord} (he : p.entryRecord = some e) {q : ExecutionPoint}
    (hq : q ∈ entryStarts p) : InvP e.root q ∧ Canon e.root e.inst q := by
  unfold entryStarts at hq
  rw [he] at hq
  cases hl : p.integerRecord with
  | none => simp [hl] at hq
  | some layout =>
    simp only [hl] at hq
    have rec := rootBytesFrom_record p.slots.length e.root e.inst e.key
    have evRoot : ∀ l ev, (entryRoot e layout) = l → l.evidence = some ev → ev.allocator = e.inst := by
      intro l ev h1 h2; subst h1; simp [entryRoot] at h2; rw [← h2]
    cases hc : e.child with
    | none =>
      simp only [hc, List.mem_singleton] at hq
      subst hq
      have st := rootBytesFrom_entryRanged (p := p) (e := e) rec
      refine ⟨⟨fun x k n l ev hb hlv hev => ?_, fun pr hp => by simp at hp⟩, fun y k n hb => st y k n hb, fun l ev hlv hev => ?_⟩
      · have := st x k n hb; subst this
        simp only [if_true, Option.some.injEq] at hlv
        exact evRoot l ev hlv hev
      · simp only [if_true, Option.some.injEq] at hlv
        exact evRoot l ev hlv hev
    | some c =>
      simp only [hc] at hq
      have st1 := rootBytesFrom_entryRanged (p := p) (e := e) (rootBytesFrom_set rec c.slot (.owner (some e.inst)) (by intro y k n e; cases e))
      have st2 := rootBytesFrom_entryRanged (p := p) (e := e) (rootBytesFrom_set rec c.slot .null (by intro y k n e; cases e))
      have liveEv : ∀ (h : AllocationHistory), (h = {(⟨0, 0, fun i => if i = e.root then some (entryRoot e layout) else none,
            fun _ => none, fun _ => none, none, fun _ => none⟩ : AllocationHistory) with
          live := fun i => if i = c.slot then some ⟨.incoming c.slot, none, none⟩ else
            (if i = e.root then some (entryRoot e layout) else none)} ∨
          h = (⟨0, 0, fun i => if i = e.root then some (entryRoot e layout) else none,
            fun _ => none, fun _ => none, none, fun _ => none⟩ : AllocationHistory)) →
          ∀ l ev, h.live e.root = some l → l.evidence = some ev → ev.allocator = e.inst := by
        intro h hh l ev hlv hev
        rcases hh with rfl | rfl
        · by_cases ec : e.root = c.slot
          · simp only [ec, if_true, Option.some.injEq] at hlv; subst hlv; simp at hev
          · simp only [ec, if_false, if_true, Option.some.injEq] at hlv; exact evRoot l ev hlv hev
        · simp only [if_true, Option.some.injEq] at hlv; exact evRoot l ev hlv hev
      split at hq
      · simp only [List.mem_cons, List.mem_singleton, List.not_mem_nil, or_false] at hq
        rcases hq with rfl | rfl
        · refine ⟨⟨fun x k n l ev hb hlv hev => ?_, fun pr hp => by simp at hp⟩, fun y k n hb => st1 y k n hb,
            fun l ev hlv hev => liveEv _ (Or.inl rfl) l ev hlv hev⟩
          have := st1 x k n hb; subst this; exact liveEv _ (Or.inl rfl) l ev hlv hev
        · refine ⟨⟨fun x k n l ev hb hlv hev => ?_, fun pr hp => by simp at hp⟩, fun y k n hb => st2 y k n hb,
            fun l ev hlv hev => liveEv _ (Or.inr rfl) l ev hlv hev⟩
          have := st2 x k n hb; subst this; exact liveEv _ (Or.inr rfl) l ev hlv hev
      · simp only [List.mem_singleton] at hq
        subst hq
        refine ⟨⟨fun x k n l ev hb hlv hev => ?_, fun pr hp => by simp at hp⟩, fun y k n hb => st1 y k n hb,
          fun l ev hlv hev => liveEv _ (Or.inl rfl) l ev hlv hev⟩
        have := st1 x k n hb; subst this; exact liveEv _ (Or.inl rfl) l ev hlv hev

/-- The DC1 result for the verifier as run: every entry start of a DC1 program. -/
theorem dc1_root_allocation_unobservable {p : Program} {e : EntryRecord} (he : p.entryRecord = some e)
    (hp : DC1Program p e.root) {q : ExecutionPoint} (hq : q ∈ entryStarts p) (a : Slot) (fuel : Nat) :
    borrowedProviderInvocation p fuel q =
      checkOutcomes .void p [] (fun f _ => borrowedExit p (rebaseFrame e.root e.inst f)) fuel (rebasePoint e.root a q) ∧
    borrowedScalarProviderInvocation p fuel q =
      checkOutcomes .scalar p [] (fun f _ => borrowedExit p (rebaseFrame e.root e.inst f)) fuel (rebasePoint e.root a q) := by
  obtain ⟨inv, canon⟩ := entryStarts_canon_inv he hq
  exact ⟨borrowedProviderInvocation_root_unobservable hp inv canon a fuel,
         borrowedScalarProviderInvocation_root_unobservable hp inv canon a fuel⟩

/-! ### Non-vacuity witnesses (kernel-checked; no `native_decide`) -/

def layout0 : IntegerRecordLayout := { declaration := 0, bytes := 72, alignment := 8, pointerBits := 64, members := [{ offset := 32, alignment := 8, kind := MemberKind.descriptor }, { offset := 40, alignment := 8, kind := MemberKind.owned }, { offset := 48, alignment := 8, kind := MemberKind.int { signed := false, bits := 64, rank := 4 } }, { offset := 56, alignment := 8, kind := MemberKind.int { signed := false, bits := 64, rank := 4 } }, { offset := 64, alignment := 8, kind := MemberKind.int { signed := false, bits := 64, rank := 4 } }] }

/-- Shared DC1 witness: slots 0 allocator (instance), 1 root, 2 key, 3 loan, 4 another allocator slot (the rebase target). -/
def wS : Program where
  slots := [Kind.allocator, Kind.owner, Kind.symbol, Kind.loan, Kind.allocator]
  shape := some { parent := 1, allocator := some 0, children := [] }
  blocks := [{ ops := [Effect.borrow Mode.shared 1 3, Effect.loadDescriptor 3 0 0 0, Effect.finish 3], term := Term.ret Exit.plain }]
  intent := Intent.drop
  sizeBits := some 64
  literals := [(2, 72)]
  integerRecord := some layout0
  allocatorInstances := [0, 4]
  voidResult := true
  entryRecord := some { root := 1, inst := 0, key := 2, alignment := 8, descriptor := some (0, 0) }
  borrowShape := true
  receiver := some ReceiverMode.shared

def u64 : CInt.Ty := { signed := false, bits := 64, rank := 4 }

/-- Exclusive DC1 witness: an exclusive loan of the root, a defined u64 value stored into member 3, the loan ended. -/
def wX : Program where
  slots := [Kind.allocator, Kind.owner, Kind.symbol, Kind.loan, Kind.allocator]
  shape := some { parent := 1, allocator := some 0, children := [] }
  blocks := [{ ops := [Effect.borrow Mode.exclusive 1 3, Effect.defineScalar (CInt.Expr.literal u64 5),
                       Effect.storeMember 3 { record := 0, member := 3, ty := u64 } 1, Effect.finish 3],
               term := Term.ret Exit.plain }]
  intent := Intent.drop
  sizeBits := some 64
  literals := [(2, 72)]
  integerRecord := some layout0
  allocatorInstances := [0, 4]
  voidResult := true
  entryRecord := some { root := 1, inst := 0, key := 2, alignment := 8, descriptor := some (0, 0) }
  borrowShape := true
  receiver := some ReceiverMode.exclusive


theorem wS_dc1 : DC1Program wS 1 := by
  intro b hb
  simp only [wS, List.mem_singleton] at hb
  subst hb
  refine ⟨fun op hop => ?_, trivial⟩
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hop
  rcases hop with rfl | rfl | rfl <;> simp [DC1Op]

theorem wX_dc1 : DC1Program wX 1 := by
  intro b hb
  simp only [wX, List.mem_singleton] at hb
  subst hb
  refine ⟨fun op hop => ?_, trivial⟩
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hop
  rcases hop with rfl | rfl | rfl | rfl <;> simp [DC1Op]

theorem wS_admitted : entryComposes wS = true ∧ interfaceFootprintOk wS = true := by decide
theorem wX_admitted : entryComposes wX = true ∧ interfaceFootprintOk wX = true := by decide

/-- The canonical verifier accepts both witnesses. -/
theorem wS_accepted : (entryStarts wS).all (borrowedProviderInvocation wS 4) = true := by decide
theorem wX_accepted : (entryStarts wX).all (borrowedProviderInvocation wX 4) = true := by decide

/-- The rebase is not the identity: the root's binding names another allocator (slot 4). -/
theorem wS_rebase_moves : (entryStarts wS).all (fun q => (rebasePoint 1 4 q).store != q.store) = true := by decide
theorem wX_rebase_moves : (entryStarts wX).all (fun q => (rebasePoint 1 4 q).store != q.store) = true := by decide

/-- From the rebased root, with the exit check relative to the entry allocator: accepted (as the theorem states). -/
theorem wS_rebased_accepted :
    (entryStarts wS).all (fun q => checkOutcomes .void wS [] (fun f _ => borrowedExit wS (rebaseFrame 1 0 f)) 4
      (rebasePoint 1 4 q)) = true := by decide
theorem wX_rebased_accepted :
    (entryStarts wX).all (fun q => checkOutcomes .void wX [] (fun f _ => borrowedExit wX (rebaseFrame 1 0 f)) 4
      (rebasePoint 1 4 q)) = true := by decide

/-- With the unchanged exit check, the rebased root is rejected: the exit check is the one place that reads the
root's allocator, and it reads it only as "the entry allocator". -/
theorem wS_rebased_raw_rejected :
    (entryStarts wS).all (fun q => checkOutcomes .void wS [] (fun f _ => borrowedExit wS f) 4 (rebasePoint 1 4 q)) = false := by
  decide
theorem wX_rebased_raw_rejected :
    (entryStarts wX).all (fun q => checkOutcomes .void wX [] (fun f _ => borrowedExit wX f) 4 (rebasePoint 1 4 q)) = false := by
  decide

/-- The general theorem, instantiated: it applies to both witnesses (hypotheses discharged, not assumed). -/
theorem wS_instance (q : ExecutionPoint) (hq : q ∈ entryStarts wS) :
    borrowedProviderInvocation wS 4 q =
      checkOutcomes .void wS [] (fun f _ => borrowedExit wS (rebaseFrame 1 0 f)) 4 (rebasePoint 1 4 q) :=
  (dc1_root_allocation_unobservable (e := { root := 1, inst := 0, key := 2, alignment := 8, descriptor := some (0, 0) })
    rfl wS_dc1 hq 4 4).1
theorem wX_instance (q : ExecutionPoint) (hq : q ∈ entryStarts wX) :
    borrowedProviderInvocation wX 4 q =
      checkOutcomes .void wX [] (fun f _ => borrowedExit wX (rebaseFrame 1 0 f)) 4 (rebasePoint 1 4 q) :=
  (dc1_root_allocation_unobservable (e := { root := 1, inst := 0, key := 2, alignment := 8, descriptor := some (0, 0) })
    rfl wX_dc1 hq 4 4).1

end DirectRecord
end CRust.ResourceCFG
