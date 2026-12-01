import Ownership

namespace CRust.ResourceCFG

-- Machine integer facts independent of resource identity and pointer provenance.
namespace CInt

structure Ty where
  signed : Bool
  bits : Nat
  rank : Nat
  deriving DecidableEq, BEq, Repr, Inhabited

def modulus (t : Ty) : Int := Int.ofNat (2 ^ t.bits)
def lower (t : Ty) : Int := if t.signed then -(2 ^ (t.bits - 1) : Int) else 0
def upper (t : Ty) : Int := if t.signed then (2 ^ (t.bits - 1) : Int) - 1 else modulus t - 1
def fits (t : Ty) (z : Int) : Bool := decide (lower t ≤ z ∧ z ≤ upper t)
def checked (t : Ty) (z : Int) : Option Int := if fits t z then some z else none

-- Conversion to unsigned is reduction modulo 2^bits. Out-of-range conversion
-- to signed is implementation-defined and has no evaluation in this subset.
def convert (t : Ty) (z : Int) : Option Int :=
  if t.signed then checked t z else some (z % modulus t)

theorem checked_exact {t : Ty} {z v : Int} (ok : checked t z = some v) :
    v = z ∧ lower t ≤ v ∧ v ≤ upper t := by
  by_cases h : lower t ≤ z ∧ z ≤ upper t <;> simp [checked, fits, h] at ok
  subst v
  exact ⟨rfl,h⟩

theorem unsigned_residue (h : t.signed = false) :
    convert t z = some (z % modulus t) := by simp [convert,h]

theorem representable_cast (h : fits t z = true) : convert t z = some z := by
  cases s : t.signed
  · have limits : 0 ≤ z ∧ z ≤ modulus t - 1 := by simpa [fits,lower,upper,s] using h
    simp [convert,s,Int.emod_eq_of_lt limits.1 (by omega : z < modulus t)]
  · simp [convert,checked,s,h]

-- All operators below are post-promotion. Operands carry their intermediate
-- ranks as well as signedness and width. A value conversion is its own node.
structure Val where
  ty : Ty
  z : Int
  deriving BEq, DecidableEq, Repr

inductive Op
  | neg | inv | add | sub | mul | div | rem | shl | shr | eq | ne | lt | le | gt | ge
  deriving DecidableEq, BEq, Repr

def unary (op : Op) (t : Ty) (x : Val) : Option Int := do
  guard (x.ty == t && t.rank ≥ 3)
  match op with
  | .neg => checked t (-x.z)
  | .inv => guard (!t.signed); checked t (upper t - x.z)
  | _ => none

def binary (op : Op) (t : Ty) (a b : Val) : Option Int := do
  guard (a.ty.rank ≥ 3 && b.ty.rank ≥ 3)
  match op with
  | .eq | .ne | .lt | .le | .gt | .ge =>
    guard (a.ty == b.ty && t.rank == 3 && t.signed)
    let truth := match op with
      | .eq => a.z == b.z | .ne => a.z != b.z | .lt => decide (a.z < b.z)
      | .le => decide (a.z ≤ b.z) | .gt => decide (b.z < a.z) | _ => decide (b.z ≤ a.z)
    return if truth then 1 else 0
  | .shl | .shr =>
    guard (a.ty == t && !t.signed && 0 ≤ b.z && b.z < (t.bits : Int))
    let scale : Int := 2 ^ b.z.toNat
    checked t (if op == .shl then a.z * scale else a.z / scale)
  | _ =>
    guard (a.ty == t && b.ty == t)
    match op with
    | .add => checked t (a.z + b.z)
    | .sub => checked t (a.z - b.z)
    | .mul => checked t (a.z * b.z)
    | .div | .rem =>
      guard (b.z != 0 && !(t.signed && a.z == lower t && b.z == -1))
      checked t (if op == .div then a.z.tdiv b.z else a.z.tmod b.z)
    | _ => none

-- Values at every intermediate conversion remain part of the expression.
inductive Expr
  | literal (ty : Ty) (value : Int)
  | input (ty : Ty) (slot : Nat)
  | cast (ty : Ty) (arg : Expr)
  | one (op : Op) (ty : Ty) (arg : Expr)
  | two (op : Op) (ty : Ty) (lhs rhs : Expr)
  deriving DecidableEq, Repr

def eval (env : Nat → Option Val) : Expr → Option Val
  | .literal t v => return ⟨t, ← checked t v⟩
  | .input t i => do
    let x ← env i
    guard (x.ty == t && fits t x.z)
    return x
  | .cast t e => do
    let x ← eval env e
    return ⟨t, ← convert t x.z⟩
  | .one op t e => return ⟨t, ← unary op t (← eval env e)⟩
  | .two op t a b => return ⟨t, ← binary op t (← eval env a) (← eval env b)⟩

theorem conversion_chain (env : Nat → Option Val) (e : Expr)
    (narrow wide : Ty) (h : eval env e = some x)
    (middle : convert narrow x.z = some v) :
    eval env (.cast wide (.cast narrow e)) = (convert wide v).map (fun n => ⟨wide,n⟩) := by
  simp [eval,h,middle]
  cases convert wide v <;> rfl

theorem symbolic_equality (same : lhs = rhs) (env : Nat → Option Val) :
    eval env lhs = eval env rhs := congrArg (eval env) same

structure Interval where
  lo : Int
  hi : Int
  deriving DecidableEq, Repr

def contains (a : Interval) (v : Int) : Prop := a.lo ≤ v ∧ v ≤ a.hi
def join (a b : Interval) : Interval := ⟨min a.lo b.lo, max a.hi b.hi⟩
def refineUpper (a : Interval) (n : Int) : Interval := ⟨a.lo, min a.hi n⟩

theorem join_sound (h : contains a x ∨ contains b x) : contains (join a b) x := by
  simp [contains,join] at *
  omega

theorem refine_upper_sound (h : contains a x) (condition : x ≤ n) :
    contains (refineUpper a n) x := by simp [contains,refineUpper] at *; omega

-- These hulls describe the mathematical result only when evaluation has
-- separately checked the machine result. Empty intervals denote no values.
def addBounds (a b : Interval) : Interval := ⟨a.lo+b.lo, a.hi+b.hi⟩
def subBounds (a b : Interval) : Interval := ⟨a.lo-b.hi, a.hi-b.lo⟩

theorem add_bounds (ax : contains a x) (by' : contains b y) : contains (addBounds a b) (x+y) := by
  simp [contains,addBounds] at *; omega

theorem sub_bounds (ax : contains a x) (by' : contains b y) : contains (subBounds a b) (x-y) := by
  simp [contains,subBounds] at *; omega

theorem mul_within (ax : contains a x) (by' : contains b y)
    (ha : 0 ≤ a.lo) (hb : 0 ≤ b.lo) : a.lo*b.lo ≤ x*y ∧ x*y ≤ a.hi*b.hi := by
  obtain ⟨al,ah⟩ := ax
  obtain ⟨bl,bh⟩ := by'
  exact ⟨Int.le_trans (Int.mul_le_mul_of_nonneg_right al hb)
                      (Int.mul_le_mul_of_nonneg_left bl (Int.le_trans ha al)),
         Int.le_trans (Int.mul_le_mul_of_nonneg_right ah (Int.le_trans hb bl))
                      (Int.mul_le_mul_of_nonneg_left bh (Int.le_trans ha (Int.le_trans al ah)))⟩

-- Static mathematical inequalities are equivalent to this machine-safe check
-- when the operands are known to represent unsigned values of the same type.
def within (offset bytes capacity : Nat) : Bool :=
  decide (offset ≤ capacity ∧ bytes ≤ capacity - offset)

@[simp] theorem within_iff : within o n cap = true ↔ o + n ≤ cap := by
  simp [within]; omega

def separate (a na b nb : Nat) : Bool :=
  decide ((a ≤ b ∧ na ≤ b - a) ∨ (b ≤ a ∧ nb ≤ a - b))

@[simp] theorem separate_iff : separate a na b nb = true ↔ a + na ≤ b ∨ b + nb ≤ a := by
  simp [separate]; omega

theorem separate_no_common_byte (h : separate a na b nb = true)
    (left : a ≤ i ∧ i < a + na) : ¬(b ≤ i ∧ i < b + nb) := by
  rw [separate_iff] at h; omega

end CInt


-- An owner slot is the canonical name of its current fresh resource. Moves
-- require no live loan. Generation and numeric address cannot be observed in
-- this IR fragment. Resource names on different paths are alpha-equivalent.
inductive Kind | owner | loan | allocator | symbol | extent | view deriving DecidableEq, Repr
abbrev Family := Option Slot
structure Window where
  offset : Nat
  bytes : Nat
  permission : Mode
  deriving DecidableEq, Repr
inductive Binding
  | empty | null | owner (allocator : Family) | loan (permission : Mode) (backing : Slot)
  | sized (allocator : Family) (bytes : Slot) | extent (bytes : Slot)
  | bytes (allocator : Family) (extentKey : Slot) (initialized : Nat)
  | view (backing : Slot) (window : Window) (active : Bool)
  deriving DecidableEq, Repr
abbrev Store := List Binding
structure Shape where
  parent : Slot
  allocator : Family
  children : List Slot
  deriving DecidableEq, Repr
inductive Intent | construct | mutate | drop deriving DecidableEq, Repr
structure ExtentRelation where
  child : Slot
  metadata : Slot
  initialToken : Slot
  deriving DecidableEq, Repr
inductive Effect
  | alloc (atSlot : Slot) | move (src dst : Slot) | destroy (src : Slot) (via : Family)
  | borrow (mode : Mode) (src dst : Slot) | finish (loan : Slot)
  | access (src : Slot) (write : Bool)
  | initialize (view : Slot)
  | scalarLoad (field term : Nat) | scalarStore (field term : Nat)
  | setExtent (value metadata : Slot)
  | bindView (src dst : Slot) | park (src : Slot) | resume (src : Slot)
  deriving Repr
inductive Exit | plain | null | package (parent : Slot) | projected (src : Slot) (via : Family) deriving DecidableEq, Repr
inductive Term
  | impossible | ret (result : Exit) | edges (targets : List Nat)
  | present (src yes no : Nat) | create (dst : Slot) (via : Family) (yes no : Nat)
  | createSized (dst allocator extentKey yes no : Nat)
  | replace (child temporary allocator bytes yes no : Nat)
  deriving Repr
structure Block where
  ops : List Effect
  term : Term
  deriving Repr
structure Program where
  slots : List Kind
  shape : Option Shape
  blocks : List Block
  intent : Intent := .construct
  relations : List ExtentRelation := []
  sizeBits : Option Nat := none
  literals : List (Slot × Nat) := []
  prefixes : List (Slot × Slot × Nat) := []
  windows : List (Slot × Window) := []
  projection : Option (String × String × String) := none
  firstMember : Option (String × String × String) := none
  scalarHeader : List (List String) := []
  scalarBranches : List (Nat × List String) := []
  scalarRequests : List (Nat × Nat) := []
  scalarCreations : List (Nat × Nat × Bool) := [] -- block, byte term, positive-only contract
  scalarEvals : List (Nat × Nat) := []
  deriving Repr
structure Fact where
  pc : Nat
  store : Store
  deriving DecidableEq, Repr
inductive Outcome | next (targets : List Fact) | leave (result : Exit)
  deriving DecidableEq, Repr

-- A metadata cell can retain its symbolic byte value after destruction. It
-- contributes no outstanding capability and cannot be used as an owner place.
def vacant : Binding → Bool | .empty | .null | .extent _ => true | _ => false
def owner : Binding → Bool | .owner _ | .sized _ _ | .bytes .. => true | _ => false
def hasFamily (expected : Family) : Binding → Bool
  | .owner f | .sized f _ | .bytes f _ _ => expected == f
  | _ => false
def rootOfOpen (p : Program) (i : Slot) :=
  p.intent != .construct && p.shape.any (·.parent == i)
def token (p : Program) (s : Store) (i : Slot) : Option Slot := do
  match ← p.slots[i]? with
  | .symbol => return i
  | .extent =>
    let some (.extent k) := s[i]? | none
    return k
  | _ => none
def permitted (s : Store) (a : Slot) (allowShared : Bool) : Bool :=
  s.all fun b => match b with
    | .loan mode origin => origin != a || (allowShared && mode == .shared)
    | .view backing w true => backing != a || (allowShared && w.permission == .shared)
    | _ => true

def disjoint (a b : Window) : Bool :=
  CInt.separate a.offset a.bytes b.offset b.bytes

def windowAllowed (s : Store) (backing : Slot) (w : Window) (ignore : Option Slot := none) : Bool :=
  s.zipIdx.all fun (value,j) => ignore == some j || match value with
    | .loan mode origin => origin != backing || (mode == .shared && w.permission == .shared)
    | .view origin other true => origin != backing || disjoint w other ||
                                  (other.permission == .shared && w.permission == .shared)
    | _ => true

theorem windowAllowed_no_overlap {s : Store} {b j i : Nat} {w other : Window}
    {ignore : Option Nat} (ok : windowAllowed s b w ignore = true)
    (live : (Binding.view b other true, j) ∈ s.zipIdx)
    (active : ignore ≠ some j)
    (conflict : ¬ (other.permission = .shared ∧ w.permission = .shared))
    (inside : w.offset ≤ i ∧ i < w.offset + w.bytes) :
    ¬ (other.offset ≤ i ∧ i < other.offset + other.bytes) := by
  have atView := List.all_eq_true.mp ok _ live
  have split : disjoint w other = true := by
    simpa [active, conflict, beq_iff_eq] using atView
  exact CInt.separate_no_common_byte split inside

-- A dormant descriptor is attached to one lifetime but carries no authority.
-- It is retargeted with ownership, or erased on the end of that lifetime.
def relocate (s : Store) (old : Slot) (dest : Option Slot) : Store :=
  s.map fun b => match b with
    | .view backing w false =>
      if old == backing then dest.elim Binding.empty (fun d => .view d w false) else b
    | _ => b

def allocationKey : Binding → Option Slot
  | .sized _ k | .bytes _ k _ => some k
  | _ => none

def bounded (p : Program) (s : Store) (src : Slot) (w : Window) : Bool :=
  ((s[src]?).bind allocationKey).any fun k =>
    (p.literals.lookup k).any fun bytes => w.bytes > 0 && CInt.within w.offset w.bytes bytes

-- Ordinary read/write lacks an offset and width. A loan cannot launder an
-- uninitialized sized creation into such an opaque operation.
def allowsOpaqueAccess (s : Store) : Nat → Slot → Bool
  | 0, _ => false
  | n+1, i => match s[i]? with
    | some (.loan _ parent) => allowsOpaqueAccess s n parent
    | some (.bytes ..) => false
    | some b => owner b
    | none => false

def viewAccess (s : Store) (target : Slot) (w : Window) (write : Bool) : Bool :=
  match s[target]? with
  | some (.bytes _ _ initialized) => !write && CInt.within w.offset w.bytes initialized
  | _ => true

def fieldAccess (p : Program) (s : Store) (a : Slot) : Bool :=
  p.shape.all fun g => !g.children.contains a ||
    ((s[g.parent]?).any owner && permitted s g.parent false)
def clearMetadata (p : Program) (s : Store) (a : Slot) : Store :=
  if p.intent == .construct && p.shape.any (·.parent == a) then
    p.relations.foldl (fun t r => t.set r.metadata .empty) s
  else s

def clearFields (p : Program) (s : Store) (a : Slot) : Store :=
  match p.shape with
  | some g => if g.parent == a then g.children.foldl (fun t c => t.set c .empty) (clearMetadata p s a) else s
  | none => s
def childrenVacant (p : Program) (s : Store) (a : Slot) : Bool :=
  p.shape.all fun g => g.parent != a || g.children.all fun c => (s[c]?).any vacant

-- Follow immediate lenders with a decreasing bound, rejecting cycles in supplied facts.
def rooted (s : Store) : Nat → Slot → Mode → Bool
  | 0, _, _ => false
  | n+1, i, required =>
    match s[i]? with
    | some (.loan m parent) =>
        (required == .shared || m == .exclusive) && rooted s n parent m
    | some b => owner b
    | none => false

def apply (p : Program) (s : Store) : Effect → Option Store
  | .alloc dst => do
    guard (!rootOfOpen p dst && (s[dst]?).any vacant && fieldAccess p s dst && permitted s dst false)
    return s.set dst (.owner none)
  | .move src dst => do
    let binding ← s[src]?
    guard (owner binding && !rootOfOpen p src && !rootOfOpen p dst && src != dst && (s[dst]?).any vacant && fieldAccess p s src && fieldAccess p s dst &&
           childrenVacant p s src && permitted s src false && permitted s dst false &&
           p.shape.all (fun g => src != g.parent || !g.children.contains dst))
    return ((relocate (clearMetadata p (clearFields p s src) dst) src (some dst)).set src .empty).set dst binding
  | .destroy src via => do
    guard (!(p.intent == .mutate && rootOfOpen p src) && (s[src]?).any (hasFamily via) && fieldAccess p s src && childrenVacant p s src &&
           permitted s src false)
    return (relocate (clearFields p s src) src none).set src .empty
  | .borrow mode src dst => do
    guard (rooted s (s.length+1) src mode && (s[dst]?).any vacant && fieldAccess p s src &&
           childrenVacant p s src && permitted s src (mode == .shared))
    return s.set dst (.loan mode src)
  | .finish src => do
    guard (permitted s src false)
    match ← s[src]? with
    | .loan .. | .view .. => return s.set src .empty
    | _ => none
  | .access src write => do
    let b ← s[src]?
    match b with
    | .loan mode target =>
      guard ((!write || mode == .exclusive) && rooted s (s.length+1) target mode && permitted s src (!write) && fieldAccess p s target &&
             allowsOpaqueAccess s (s.length+1) target)
    | .view target w true =>
      guard ((!write || w.permission == .exclusive) && bounded p s target w && fieldAccess p s target &&
             viewAccess s target w write)
    | .owner _ | .sized _ _ => guard (fieldAccess p s src && permitted s src (!write))
    | _ => none
    return s
  | .initialize v => do
    let some (.view b w true) := s[v]? | none
    let some (.bytes fam k initialized) := s[b]? | none
    guard (w.permission == .exclusive && bounded p s b w && fieldAccess p s b &&
           decide (w.offset ≤ initialized))
    return s.set b (.bytes fam k (max initialized (w.offset + w.bytes)))
  | .scalarStore .. | .scalarLoad .. => do
    let g ← p.shape
    guard (p.intent == .construct && (s[g.parent]?).any owner && permitted s g.parent false)
    return s
  | .setExtent source dest => do
    guard (if p.shape.isNone then p.slots[source]? == some .symbol && (p.literals.lookup source).isSome
           else p.relations.any (·.metadata == dest) &&
                p.shape.any (fun g => (s[g.parent]?).any owner && permitted s g.parent false))
    let k ← token p s source
    return s.set dest (.extent k)
  | .bindView src dst => do
    let w ← p.windows.lookup dst
    guard (s[dst]? == some .empty && bounded p s src w && fieldAccess p s src &&
           windowAllowed s src w)
    return s.set dst (.view src w true)
  | .park src => do
    let some (.view b w true) := s[src]? | none
    return s.set src (.view b w false)
  | .resume src => do
    let some (.view b w false) := s[src]? | none
    guard (bounded p s b w && fieldAccess p s b && windowAllowed s b w)
    return s.set src (.view b w true)

theorem live_child_blocks_end (h : permitted s i false = false) :
    apply p s (.finish i) = none := by simp [apply, h, guard]

theorem shared_cannot_lend_exclusive (h : s[i]? = some (.loan .shared parent)) :
    apply p s (.borrow .exclusive i dest) = none := by simp [apply, rooted, h, guard]

def members (g : Shape) := g.parent :: g.children
def afterExport (s : Store) (g : Shape) : Store :=
  s.map fun b => match b with
    | .view backing _ false => if (members g).contains backing then .empty else b
    | _ => b

def exactExport (s : Store) (g : Shape) : Bool :=
  (members g).all (fun n => (s[n]?).any (hasFamily g.allocator)) &&
  s.zipIdx.all (fun (b,n) => (members g).contains n || vacant b)

def equalExtent (s : Store) (r : ExtentRelation) : Bool :=
  match s[r.child]?, s[r.metadata]? with
  | some (.sized _ k), some (.extent v) | some (.bytes _ k _), some (.extent v) => k == v
  | _, _ => false

def establishedPrefix (s : Store) (post : Slot × Slot × Nat) : Bool :=
  match s[post.1]? with
  | some (.bytes _ key initialized) => key == post.2.1 && decide (post.2.2 ≤ initialized)
  | _ => false

def close (p : Program) (s : Store) (e : Exit) : Bool :=
  match p.shape, e with
  | none, .plain => p.projection.isNone && s.all vacant
  | none, .null => p.projection.isSome && s.all vacant
  | none, .projected src via =>
    p.projection.isSome && (s[src]?).any (hasFamily via) && permitted s src false &&
    ((relocate s src none).set src .empty).all vacant
  | some _, .plain => p.intent == .drop && s.all vacant
  | some _, .null => p.intent == .construct && s.all vacant
  | some g, .package root =>
    p.intent != .drop && root == g.parent && exactExport (afterExport s g) g && p.relations.all (equalExtent s) &&
    p.prefixes.all (establishedPrefix s)
  | _, _ => false

def eligibleReplace (p : Program) (s : Store) (c t : Slot) : Bool :=
  p.intent != .construct && p.relations.any (·.child == c) && fieldAccess p s c &&
  permitted s c false && (s[t]?).any vacant && p.shape.all (fun g => !(members g).contains t) &&
  c != t && decide (t < s.length)

def replacement (p : Program) (s : Store) (c t a x : Slot) : Option (Store × Store) :=
  match s[c]?, token p s x with
  | some (.sized (some via) _), some k =>
    if eligibleReplace p s c t && via == a && p.literals.lookup k != some 0 then
      some (((relocate s c none).set c .empty).set t (.sized (some via) k), s.set t .null)
    else none
  | _, _ => none

def successors (p : Program) (s : Store) : Term → Option (List Fact)
  | .ret _ | .impossible => none
  | .edges targets => some (targets.map fun pc => ⟨pc,s⟩)
  | .create dst fam yes no => do
    guard (!rootOfOpen p dst && (s[dst]?).any vacant && fieldAccess p s dst && permitted s dst false)
    return [⟨yes,s.set dst (.owner fam)⟩, ⟨no,s.set dst .null⟩]
  | .createSized dst a k yes no => do
    guard (!rootOfOpen p dst && (s[dst]?).any vacant && fieldAccess p s dst && permitted s dst false &&
           (p.literals.lookup k).any (· > 0))
    return [⟨yes,s.set dst (.bytes (some a) k 0)⟩, ⟨no,s.set dst .null⟩]
  | .present src yes no => do
    guard (fieldAccess p s src)
    match ← s[src]? with
    | .null => return [⟨no,s⟩]
    | .owner _ | .sized _ _ | .bytes .. => return [⟨yes,s⟩]
    | _ => none
  | .replace c t a x yes no => do
    let (fresh,failed) ← replacement p s c t a x
    return [⟨yes,fresh⟩,⟨no,failed⟩]

def execute (p : Program) (f : Fact) : Option Outcome := do
  let b ← p.blocks[f.pc]?
  let s ← b.ops.foldlM (apply p) f.store
  match b.term with
  | .ret r => guard (close p s r); return .leave r
  | term => Outcome.next <$> successors p s term

def initialStore (p : Program) := Id.run do
  let empty := List.replicate p.slots.length Binding.empty
  let some g := p.shape | return empty
  if p.intent == .construct then return empty
  let tree := (members g).foldl (fun (t : Store) i => t.set i (.owner g.allocator)) empty
  return p.relations.foldl (fun (t : Store) r =>
    (t.set r.child (.sized g.allocator r.initialToken)).set r.metadata (.extent r.initialToken)) tree
def initial (p : Program) : Fact := ⟨0,initialStore p⟩
def covered (p : Program) (w : List Fact) (f : Fact) : Bool :=
  match execute p f with
  | some (.leave _) => true
  | some (.next targets) => targets.all fun v => decide (v ∈ w)
  | none => false

-- Interpret a loan slot in the same nominal slot/mode vocabulary as Ownership.
-- Its backing name here is canonical only while the resource is live.
def loanAt (s : Store) (i : Slot) : Option (Slot × Loan) := do
  match ← s[i]? with
  | .loan m backing => return (backing, ⟨i,m⟩)
  | .view backing w true => return (backing, ⟨i,w.permission⟩)
  | _ => none

def permissionAt (s : Store) (i : Slot) : Option Resource := do
  guard ((s[i]?).any owner)
  let loans := (List.range s.length).filterMap fun j => do
    let (b,l) ← loanAt s j
    guard (b == i)
    return l
  return ⟨i,loans⟩

def compatibleLoan (s : Store) (i backing : Slot) (m : Mode) : Bool :=
  s.zipIdx.all fun (value,j) => match value with
    | .loan mode target => i == j || backing != target || (m == .shared && mode == .shared)
    | .view target w true => i == j || backing != target || (m == .shared && w.permission == .shared)
    | _ => true

def coherent (p : Program) (s : Store) : Bool :=
  s.length == p.slots.length && s.zipIdx.all fun (value,i) =>
    match value with
    | .empty => true
    | .null => p.slots[i]? == some .owner
    | .owner via => p.slots[i]? == some .owner &&
        via.all (fun a => p.slots[a]? == some .allocator) && fieldAccess p s i
    | .sized f k => p.slots[i]? == some .owner && fieldAccess p s i &&
        f.all (fun a => p.slots[a]? == some .allocator) && p.slots[k]? == some .symbol
    | .bytes (some a) k initialized => p.slots[i]? == some .owner && fieldAccess p s i &&
        p.slots[a]? == some .allocator && p.slots[k]? == some .symbol &&
        (p.literals.lookup k).any (fun bytes => bytes > 0 && initialized ≤ bytes)
    | .bytes none .. => false
    | .extent k => p.slots[i]? == some .extent && p.slots[k]? == some .symbol
    | .loan mode backing => p.slots[i]? == some .loan && rooted s (s.length+1) backing mode &&
        compatibleLoan s i backing mode
    | .view backing w active => p.slots[i]? == some .view && p.windows.lookup i == some w &&
        bounded p s backing w && (!active || windowAllowed s backing w (some i))

def check (p : Program) (w : List Fact) : Bool :=
  decide (initial p ∈ w) && w.all (fun f => coherent p f.store && covered p w f)

inductive Reach (p : Program) : Fact → Prop where
  | entry : Reach p (initial p)
  | edge : Reach p f → execute p f = some (.next targets) → n ∈ targets → Reach p n

theorem reach_in_witness (ok : check p w = true) (reach : Reach p f) : f ∈ w := by
  simp [check] at ok
  induction reach with
  | entry => exact ok.1
  | edge prior run member ih =>
    have h := (ok.2 _ ih).2
    simp [covered, run] at h
    exact h _ member

-- A separate judgment from ordinary ownership replay. In the ownership model an
-- opaque replacement extent can rely on a front-end proof of positive size.
-- Here the graph itself must establish the value at the consuming terminator.
def positiveExtent (p : Program) (key : Option Slot) : Bool :=
  (do
    let k ← key
    let bytes ← p.literals.lookup k
    let width ← p.sizeBits
    return decide (0 < bytes ∧ bytes < 2^width)).getD false

def allocationExtentBound (p : Program) (f : Fact) : Bool :=
  match p.blocks[f.pc]? with
  | none => false
  | some b => match b.term with
    | .createSized _ _ k .. => positiveExtent p (some k)
    | .replace _ _ _ x .. => positiveExtent p (b.ops.foldlM (apply p) f.store >>= fun s => token p s x)
    | _ => true

theorem positiveExtent_value (h : positiveExtent p key = true) :
    ∃ k bytes width, key = some k ∧ p.literals.lookup k = some bytes ∧
      p.sizeBits = some width ∧ 0 < bytes ∧ bytes < 2^width := by
  cases key with
  | none => simp [positiveExtent] at h
  | some k =>
    cases hk : p.literals.lookup k with
    | none => simp [positiveExtent,hk] at h
    | some bytes =>
      cases hw : p.sizeBits with
      | none => simp [positiveExtent,hk,hw] at h
      | some width =>
        exact ⟨k,bytes,width,rfl,hk,rfl,by simpa [positiveExtent,hk,hw] using h⟩

def checkAllocationExtents (p : Program) (w : List Fact) : Bool :=
  check p w && w.all (allocationExtentBound p)

theorem reachable_extent_bound (ok : checkAllocationExtents p w = true) (h : Reach p f) :
    allocationExtentBound p f = true := by
  obtain ⟨checked, bounds⟩ := Bool.and_eq_true_iff.mp ok
  exact List.all_eq_true.mp bounds f (reach_in_witness checked h)

theorem no_stuck_block (ok : check p w = true) (reach : Reach p f) :
    ∃ r, execute p f = some r := by
  have within := reach_in_witness ok reach
  have h := (Bool.and_eq_true_iff.mp ok).2
  have good := (Bool.and_eq_true_iff.mp (List.all_eq_true.mp h f within)).2
  cases run : execute p f with
  | none => simp [covered,run] at good
  | some r => exact ⟨r,rfl⟩

theorem reachable_permissions (ok : check p w = true) (reach : Reach p f) :
    coherent p f.store = true := by
  have within := reach_in_witness ok reach
  have h := (Bool.and_eq_true_iff.mp ok).2
  exact (Bool.and_eq_true_iff.mp (List.all_eq_true.mp h f within)).1

theorem owner_named (h : permissionAt s i = some r) : r.owner = i := by
  unfold permissionAt at h
  cases hv : (s[i]?).any owner <;> simp [hv,guard,Option.bind] at h
  subst r
  rfl

-- Erasure to the existing ownership calculus. The fresh-history semantics
-- of allocation recycling still needs a simulation modulo identity renaming.
def ownershipHeap (s : Store) : CRust.Store :=
  (List.range s.length).map (permissionAt s)

theorem slot_erasure {s : Store} (inside : i < s.length) :
    (ownershipHeap s)[i]? = some (permissionAt s i) := by
  simp [ownershipHeap,inside]

theorem erased_owns {s : Store} (inside : i < s.length) :
    CRust.owns (ownershipHeap s) i j ↔ i = j ∧ ∃ r, permissionAt s i = some r := by
  simp only [CRust.owns,slot_erasure inside,Option.some.injEq]
  constructor
  · rintro ⟨r,h,eq⟩
    exact ⟨(owner_named h).symm.trans eq, r,h⟩
  · rintro ⟨rfl,r,h⟩
    exact ⟨r,h,owner_named h⟩

theorem exit_inventory (run : execute p f = some (.leave e)) :
    ∃ b s, p.blocks[f.pc]? = some b ∧ b.ops.foldlM (apply p) f.store = some s ∧
      b.term = .ret e ∧ close p s e = true := by
  unfold execute at run
  cases blk : p.blocks[f.pc]? with
  | none => simp [blk] at run
  | some b =>
    cases post : b.ops.foldlM (apply p) f.store with
    | none => simp [blk,post] at run
    | some s =>
      refine ⟨b,s,rfl,post,?_⟩
      cases term : b.term with
      | ret r =>
        cases closed : close p s r <;> simp_all [guard,Option.bind]
      | _ =>
        simp [blk,post,term] at run

theorem sealed_members_owned (ok : exactExport s g = true) (h : i ∈ members g) :
    (s[i]?).any (hasFamily g.allocator) = true := by
  simp only [exactExport,Bool.and_eq_true,List.all_eq_true] at ok
  exact ok.1 _ h

theorem sealed_frame_empty (ok : exactExport s g = true) (h : (b,i) ∈ s.zipIdx)
    (out : i ∉ members g) : vacant b = true := by
  have frame := (Bool.and_eq_true_iff.mp ok).2
  have here := List.all_eq_true.mp frame (b,i) h
  simpa [out] using here

theorem nullable_failure_discharges {p : Program} (ok : close {p with shape := some g, intent := .construct} s .null = true)
    (h : b ∈ s) : vacant b = true := List.all_eq_true.mp ok b h

-- A successfully replayed package return certifies every declared owned field,
-- the allocating family and the absence of residual local capabilities. Slot
-- layout and allocation-size/callback facts remain separate C admission claims.
theorem afterExport_preserves_owners {s : Store} {i : Slot} :
    ((afterExport s g)[i]?).any (hasFamily via) = (s[i]?).any (hasFamily via) := by
  simp only [afterExport,List.getElem?_map]
  cases h : s[i]? with
  | none => rfl
  | some b =>
    cases b <;> try rfl
    case view backing w active =>
      cases active <;> by_cases member : backing ∈ members g <;> simp [hasFamily,member]

theorem package_return_postcondition {p : Program} (shape : p.shape = some g)
    (run : execute p f = some (.leave (.package root))) :
    ∃ b s, p.blocks[f.pc]? = some b ∧ b.ops.foldlM (apply p) f.store = some s ∧
      root = g.parent ∧ (∀ i ∈ members g, (s[i]?).any (hasFamily g.allocator) = true) ∧
      (∀ binding i, (binding,i) ∈ (afterExport s g).zipIdx → i ∉ members g → vacant binding = true) := by
  obtain ⟨b,s,blk,effects,_,closed⟩ := exit_inventory run
  simp only [close,shape,Bool.and_eq_true,beq_iff_eq] at closed
  exact ⟨b,s,blk,effects,closed.1.1.1.2,fun _ member => afterExport_preserves_owners ▸ sealed_members_owned closed.1.1.2 member,
         fun _ _ member outside => sealed_frame_empty closed.1.1.2 member outside⟩

theorem replacement_paths (h : replacement p s c t a x = some (fresh,failed)) :
    ∃ old k, s[c]? = some (.sized (some a) old) ∧ token p s x = some k ∧
      eligibleReplace p s c t = true ∧
      fresh = ((relocate s c none).set c .empty).set t (.sized (some a) k) ∧ failed = s.set t .null := by
  unfold replacement at h
  split at h
  next via old k origin term =>
    split at h
    next perm =>
      simp only [Bool.and_eq_true,beq_iff_eq] at perm
      obtain ⟨⟨ready,rfl⟩,_⟩ := perm
      cases h
      exact ⟨old,k,origin,term,ready,rfl,rfl⟩
    next => contradiction
  next => contradiction

theorem failure_preserves_storage (h : replacement p s c t a x = some (fresh,failed)) :
    failed[c]? = s[c]? ∧ ∀ i, i ≠ t → failed[i]? = s[i]? := by
  obtain ⟨_,_,_,_,pre,_,rfl⟩ := replacement_paths h
  simp [eligibleReplace] at pre
  constructor
  · simp [Ne.symm pre.1.2]
  · intro i ne
    simp [Ne.symm ne]

theorem success_retires_old (h : replacement p s c t a x = some (fresh,failed)) :
    fresh[c]? = some .empty ∧ ∃ k, token p s x = some k ∧ fresh[t]? = some (.sized (some a) k) := by
  obtain ⟨old,k,hc,hk,pre,rfl,_⟩ := replacement_paths h
  have within := (List.getElem?_eq_some_iff.mp hc).1
  simp [eligibleReplace] at pre
  exact ⟨by simp [Ne.symm pre.1.2,within,relocate], k,hk,by simp [pre.2,relocate]⟩

theorem old_field_unusable (h : replacement p s c t a x = some (fresh,failed)) :
    apply p fresh (.access c false) = none ∧ apply p fresh (.access c true) = none := by
  have revoked := (success_retires_old h).1
  simp [apply,revoked]

theorem replacement_requires_exclusivity (h : replacement p s c t a x = some (fresh,failed)) :
    permitted s c false = true ∧ fieldAccess p s c = true := by
  obtain ⟨_,_,_,_,pre,_,_⟩ := replacement_paths h
  simp [eligibleReplace] at pre
  exact ⟨pre.1.1.1.1.2,pre.1.1.1.1.1.2⟩

-- One-step interpretation under the external replacement primitive's fresh
-- lifetime contract. A runtime address is deliberately absent from Binding.
-- The old and replacement addresses may be identical; logical identity differs.
structure AllocationObservation where
  lifetime : Rid
  address : Nat
  family : Family
  bytes : Nat
  deriving DecidableEq, Repr

def representsSized (valuation : Slot → Nat) (b : Option Binding) (actual : AllocationObservation) : Prop :=
  ∃ k, b = some (.sized actual.family k) ∧ valuation k = actual.bytes

theorem replacement_at_reused_address {valuation : Slot → Nat}
    (h : replacement p s c t a x = some (fresh,failed))
    (old : AllocationObservation) (represented : representsSized valuation s[c]? old)
    (freshId : Rid) (unreused : freshId ≠ old.lifetime) :
    representsSized valuation failed[c]? old ∧
    ∃ k result, token p s x = some k ∧ representsSized valuation fresh[t]? result ∧
      result.lifetime ≠ old.lifetime ∧ result.family = old.family ∧ result.address = old.address := by
  obtain ⟨prior,k,hslot,hk,_,_,_⟩ := replacement_paths h
  obtain ⟨prev,phys,_⟩ := represented
  have families : old.family = some a := by rw [hslot] at phys; simp_all
  have survived := (failure_preserves_storage h).1
  constructor
  · rw [survived]
    exact ⟨prev,phys,by assumption⟩
  · obtain ⟨chosen,hterm,owned⟩ := (success_retires_old h).2
    exact ⟨chosen,⟨freshId,old.address,some a,valuation chosen⟩,hterm,
           ⟨chosen,owned,rfl⟩,unreused,families.symm,rfl⟩

-- Only a slot holding the claimed backing lifetime can justify this bound.
theorem view_bounded (valid : bounded p s b w = true) :
    ∃ k n, ((s[b]?).bind allocationKey) = some k ∧ p.literals.lookup k = some n ∧
      0 < w.bytes ∧ w.offset + w.bytes ≤ n := by
  unfold bounded at valid
  cases hk : (s[b]?).bind allocationKey with
  | none => simp [hk] at valid
  | some k =>
    cases hn : p.literals.lookup k with
    | none => simp [hk,hn] at valid
    | some n => exact ⟨k,n,rfl,hn,by simpa [hk,hn] using valid⟩

theorem bind_requires_bounds (run : apply p s (.bindView b v) = some next) :
    ∃ w, p.windows.lookup v = some w ∧ bounded p s b w = true ∧
      windowAllowed s b w = true ∧ next = s.set v (.view b w true) := by
  unfold apply at run
  cases get : p.windows.lookup v with
  | none => simp [get] at run
  | some w =>
    by_cases cond : ((s[v]? = some .empty ∧ bounded p s b w = true) ∧ fieldAccess p s b = true) ∧
                    windowAllowed s b w = true
    · have eq : next = s.set v (.view b w true) := by simpa [get,guard,Option.bind,cond] using run.symm
      exact ⟨w,rfl,cond.1.1.2,cond.2,eq⟩
    · simp [get,guard,Option.bind,cond] at run


theorem view_use_requires_bounds (h : s[v]? = some (.view b w true))
    (ok : apply p s (.access v write) = some next) :
    (write = true → w.permission = .exclusive) ∧ bounded p s b w = true ∧ next = s := by
  by_cases cond : (((write = false ∨ w.permission = .exclusive) ∧ bounded p s b w = true) ∧ fieldAccess p s b = true) ∧ viewAccess s b w write = true
  · have eq : next = s := by simpa [apply,h,guard,Option.bind,cond] using ok.symm
    exact ⟨fun yes => by simpa [yes] using cond.1.1.1,cond.1.1.2,eq⟩
  · simp [apply,h,guard,Option.bind,cond] at ok

-- A creation step branches exhaustively even when no C-level pointer value
-- is available. The fresh resource's canonical name is its vacant owner slot.
theorem sized_creation_outcomes
    (step : successors p s (.createSized i a k yes no) = some targets) :
    (s[i]?).any vacant = true ∧
    targets = [⟨yes,s.set i (.bytes (some a) k 0)⟩, ⟨no,s.set i .null⟩] := by
  by_cases cond : (((rootOfOpen p i = false ∧ (s[i]?).any vacant = true) ∧ fieldAccess p s i = true) ∧ permitted s i false = true) ∧ (p.literals.lookup k).any (· > 0) = true
  · exact ⟨cond.1.1.1.2, by simpa [successors,guard,Option.bind,cond] using step.symm⟩
  · simp [successors,guard,Option.bind,cond] at step

theorem initialized_read (vref : s[v]? = some (.view b w true))
    (back : s[b]? = some (.bytes f k initialized))
    (read : apply p s (.access v false) = some next) :
    w.offset + w.bytes ≤ initialized := by
  by_cases inside : w.offset + w.bytes ≤ initialized
  · exact inside
  · simp [apply,vref,viewAccess,back,guard,Option.bind,inside] at read

theorem initialize_preserves_allocation
    (vref : s[v]? = some (.view b w true)) (back : s[b]? = some (.bytes f k initialized))
    (step : apply p s (.initialize v) = some next) :
    w.permission = .exclusive ∧ w.offset ≤ initialized ∧ bounded p s b w = true ∧
    next = s.set b (.bytes f k (max initialized (w.offset + w.bytes))) := by
  by_cases cond : ((w.permission = .exclusive ∧ bounded p s b w = true) ∧ fieldAccess p s b = true) ∧ w.offset ≤ initialized
  · exact ⟨cond.1.1.1,cond.2,cond.1.1.2,by simpa [apply,vref,back,guard,Option.bind,cond] using step.symm⟩
  · simp [apply,vref,back,guard,Option.bind,cond] at step

-- An initializing write preserves the family and extent and cannot grow the
-- established prefix beyond capacity. All other places retain their contents.
theorem initialize_preserves_inventory_and_bounds
    (vref : s[v]? = some (.view b w true)) (back : s[b]? = some (.bytes f k initialized))
    (literal : p.literals.lookup k = some capacity) (before : initialized ≤ capacity)
    (step : apply p s (.initialize v) = some next) :
    ∃ n, next[b]? = some (.bytes f k n) ∧ initialized ≤ n ∧ n ≤ capacity ∧
      ∀ j, j ≠ b → next[j]? = s[j]? := by
  obtain ⟨_,_,bound,rfl⟩ := initialize_preserves_allocation vref back step
  have inside := (List.getElem?_eq_some_iff.mp back).1
  have range : 0 < w.bytes ∧ w.offset + w.bytes ≤ capacity := by
    simpa [bounded,back,allocationKey,literal] using bound
  exact ⟨max initialized (w.offset + w.bytes),by simp [inside],Nat.le_max_left ..,by omega,
    fun j different => by simp [Ne.symm different]⟩

-- The represented set is the complete contiguous range [0,n). Extending a
-- prefix by an adjoining or overlapping write cannot fill a gap on paper.
theorem write_covers_new_bytes {i old off len : Nat}
    (adjoins : off ≤ old) (newByte : old ≤ i ∧ i < max old (off + len)) :
    off ≤ i ∧ i < off + len := by omega

theorem exported_initialization (shape : p.shape = some g)
    (closed : close p s (.package root) = true) (claim : (i,k,n) ∈ p.prefixes) :
    ∃ f initialized, s[i]? = some (.bytes f k initialized) ∧ n ≤ initialized := by
  simp only [close,shape,Bool.and_eq_true,List.all_eq_true] at closed
  have post := closed.2 _ claim
  simp only [establishedPrefix] at post
  split at post
  next f key initialized binding =>
    simp at post
    exact ⟨f,initialized,post.1 ▸ binding,post.2⟩
  next => contradiction

theorem retirement_erases_descriptor {s : Store} {v : Slot} (h : s[v]? = some (.view b w false)) :
    (relocate s b none)[v]? = some .empty := by simp [relocate,h]

theorem movement_tracks_descriptor {s : Store} {v : Slot} (h : s[v]? = some (.view b w false)) :
    (relocate s b (some dst))[v]? = some (.view dst w false) := by simp [relocate,h]

theorem shared_view_read_only (h : s[v]? = some (.view backing ⟨off,bytes,.shared⟩ true)) :
    apply p s (.access v true) = none := by simp [apply,h,guard,Option.bind]

theorem parked_is_inaccessible (h : s[v]? = some (.view backing w false)) (write : Bool) :
    apply p s (.access v write) = none := by simp [apply,h]

theorem active_view_excludes_replacement
    (live : Binding.view c w true ∈ s)
    (run : replacement p s c t a x = some (fresh,failed)) : False := by
  have allowed := List.all_eq_true.mp (replacement_requires_exclusivity run).1 _ live
  simp at allowed

theorem outcome_sensitive_view (h : replacement p s c t a x = some (fresh,failed))
    (parked : s[v]? = some (.view c w false)) (vc : v ≠ c) (vt : v ≠ t) :
    fresh[v]? = some .empty ∧ failed[v]? = some (.view c w false) := by
  obtain ⟨_,_,_,_,_,rfl,rfl⟩ := replacement_paths h
  simp [Ne.symm vc,Ne.symm vt,retirement_erases_descriptor parked,parked]

theorem retired_cannot_resume (expired : s[v]? = some .empty) :
    apply p s (.resume v) = none := by simp [apply,expired]

theorem same_address_view_expires {valuation : Slot → Nat}
    (h : replacement p s c t a x = some (fresh,failed))
    (parked : s[v]? = some (.view c w false)) (vc : v ≠ c) (vt : v ≠ t)
    (old : AllocationObservation) (represented : representsSized valuation s[c]? old)
    (freshId : Rid) (unreused : freshId ≠ old.lifetime) :
    failed[v]? = some (.view c w false) ∧ apply p fresh (.resume v) = none ∧
    ∃ k result, token p s x = some k ∧ representsSized valuation fresh[t]? result ∧
      result.lifetime ≠ old.lifetime ∧ result.family = old.family ∧ result.address = old.address := by
  obtain ⟨dead,survived⟩ := outcome_sensitive_view h parked vc vt
  exact ⟨survived, retired_cannot_resume dead,
         (replacement_at_reused_address h old represented freshId unreused).2⟩

theorem projected_owner_and_frame (shape : p.shape = none)
    (h : close p s (.projected src via) = true) :
    p.projection.isSome = true ∧ (s[src]?).any (hasFamily via) = true ∧
      permitted s src false = true ∧ ((relocate s src none).set src .empty).all vacant = true := by
  simpa [close,shape,Bool.and_assoc] using h

theorem close_restores_extents (shape : p.shape = some g)
    (h : close p s (.package root) = true) (r : ExtentRelation) (member : r ∈ p.relations) :
    equalExtent s r = true := by
  simp only [close,shape,Bool.and_eq_true,List.all_eq_true] at h
  exact h.1.2 _ member

-- Interpretation of a package's count tokens is partial. An opaque symbol is
-- never turned into a numerical extent by treating its slot number as a value.
def countValue (d : Slot → Option Int) (s : Store) (i : Slot) : Option Int :=
  (s[i]?).bind fun b => (allocationKey b).bind d

def metadataValue (d : Slot → Option Int) (s : Store) (i : Slot) : Option Int := do
  let some (.extent k) := s[i]? | none
  d k

theorem setExtent_updates (run : apply p s (.setExtent source dst) = some next)
    (inside : dst < s.length) :
    ∃ k, token p s source = some k ∧ next[dst]? = some (.extent k) ∧
      (∀ i, i ≠ dst → next[i]? = s[i]?) := by
  let permit := if p.shape.isNone then p.slots[source]? == some .symbol && (p.literals.lookup source).isSome
                else p.relations.any (·.metadata == dst) &&
                     p.shape.any (fun g => (s[g.parent]?).any owner && permitted s g.parent false)
  change (do
    guard permit
    let k ← token p s source
    pure (s.set dst (.extent k))) = some next at run
  by_cases ok : permit = true
  · cases hk : token p s source with
    | none => simp [guard,ok,hk,Option.bind] at run
    | some k =>
      have hn : next = s.set dst (.extent k) := by
        simpa [guard,ok,hk] using run.symm
      subst next
      exact ⟨k,rfl,by simp [inside],fun i hi => by simp [Ne.symm hi]⟩
  · simp [guard,ok,Option.bind,failure] at run

theorem setExtent_value (run : apply p s (.setExtent source dst) = some next)
    (inside : dst < s.length) (captured : token p s source = some k) :
    metadataValue d next dst = d k ∧ (∀ i, i ≠ dst → next[i]? = s[i]?) := by
  obtain ⟨stored,eq,dest,rest⟩ := setExtent_updates run inside
  obtain rfl := Option.some.inj (eq.symm.trans captured)
  exact ⟨by simp [metadataValue,dest], rest⟩

theorem replacement_count_values (run : replacement p s child tmp allocator source = some (fresh,failed))
    (captured : token p s source = some k) :
    countValue d fresh tmp = d k ∧ countValue d fresh child = none ∧
    countValue d failed child = countValue d s child := by
  obtain ⟨retired,k',got,installed⟩ := success_retires_old run
  obtain rfl := Option.some.inj (got.symm.trans captured)
  have old := (failure_preserves_storage run).1
  simp [countValue,retired,installed,allocationKey,old]

theorem exported_count_key (shape : p.shape = some g) (member : r ∈ p.relations)
    (exported : close p s (.package root) = true) :
    ∃ k, ((s[r.child]?).bind allocationKey) = some k ∧ s[r.metadata]? = some (.extent k) := by
  have eq := close_restores_extents shape exported r member
  cases hc : s[r.child]? with
  | none => simp [equalExtent,hc] at eq
  | some binding =>
    cases binding <;> try (solve | simp [equalExtent,hc] at eq)
    all_goals
      cases hm : s[r.metadata]? with
      | none => simp [equalExtent,hc,hm] at eq
      | some md =>
        cases md <;> simp [equalExtent,hc,hm] at eq
        subst_vars
        exact ⟨_,rfl,rfl⟩

theorem exported_count_values (shape : p.shape = some g) (member : r ∈ p.relations)
    (exported : close p s (.package root) = true)
    (defined : ∀ k, ((s[r.child]?).bind allocationKey) = some k → (d k).isSome) :
    ∃ k z, d k = some z ∧ countValue d s r.child = some z ∧ metadataValue d s r.metadata = some z := by
  obtain ⟨k,child,md⟩ := exported_count_key shape member exported
  obtain ⟨z,hz⟩ := Option.isSome_iff_exists.mp (defined k child)
  exact ⟨k,z,hz,by simpa [countValue,← Option.bind_assoc,child] using hz,by simp [metadataValue,md,hz]⟩

theorem drop_discharges (shape : p.shape = some g)
    (h : close p s .plain = true) (member : b ∈ s) : vacant b = true := by
  simp only [close,shape,Bool.and_eq_true,List.all_eq_true] at h
  exact h.2 _ member

end CRust.ResourceCFG

namespace CRust.ResourceCFG
private def natural (w : String) : Option Nat := do
  guard (!w.isEmpty && w.length ≤ 10 && w.toList.all Char.isDigit)
  let n ← w.toNat?
  guard (n ≤ 4294967295)
  return n
private def location (w : String) : Bool :=
  w.startsWith "@" && (natural (w.drop 1)).isSome
private def family (w : String) : Option Family :=
  if w == "default" then some none else some <$> natural w
private def parseKind : String → Option Kind
  | "owner" => some .owner | "loan" => some .loan | "allocator" => some .allocator
  | "symbol" => some .symbol | "extent" => some .extent | "view" => some .view
  | _ => none
private def hasKind (p : Program) (i : Nat) (k : Kind) := p.slots[i]? == some k
private def parseEffect (p : Program) : List String → Option Effect
  | ["scalar_load",field,term,loc] => do
    guard (location loc)
    return .scalarLoad (← natural field) (← natural term)
  | ["scalar_store",field,term,loc] => do
    guard (location loc)
    return .scalarStore (← natural field) (← natural term)
  | [op,src,loc] => do
    guard (location loc)
    let i ← natural src
    match op with
    | "alloc" => guard (hasKind p i .owner); return .alloc i
    | "destroy" => guard (hasKind p i .owner); return .destroy i none
    | "end" => guard (hasKind p i .loan || hasKind p i .view); return .finish i
    | "init_bytes" => guard (hasKind p i .view); return .initialize i
    | "view_park" => guard (hasKind p i .view); return .park i
    | "view_resume" => guard (hasKind p i .view); return .resume i
    | "read" | "write" =>
      guard (hasKind p i .owner || hasKind p i .loan || hasKind p i .view)
      return .access i (op == "write")
    | _ => none
  | [op,src,dst,loc] => do
    guard (location loc)
    let i ← natural src
    let j ← natural dst
    if op == "extent_set" then
      guard ((hasKind p i .symbol || hasKind p i .extent) && hasKind p j .extent &&
             (p.relations.any (·.metadata == j) || (p.shape.isNone && hasKind p i .symbol && (p.literals.lookup i).isSome)))
      return .setExtent i j
    guard (hasKind p i .owner || ((op == "shared" || op == "exclusive") && hasKind p i .loan))
    match op with
    | "view_bind" => guard (hasKind p j .view); return .bindView i j
    | "move" => guard (hasKind p j .owner); return .move i j
    | "destroy_with" => guard (hasKind p j .allocator); return .destroy i (some j)
    | "shared" | "exclusive" =>
      guard (hasKind p j .loan)
      return .borrow (if op == "shared" then .shared else .exclusive) i j
    | _ => none
  | _ => none

private def parseTerm (p : Program) : List String → Option Term
  | ["unreachable"] => some .impossible
  | ["return"] => some (.ret .plain)
  | "edges" :: a :: more => .edges <$> (a :: more).mapM natural
  | [op,src,loc,yes,no] => do
    guard (location loc)
    let a ← natural src
    guard (hasKind p a .owner)
    let y ← natural yes
    let n ← natural no
    if op == "try_alloc" then return .create a none y n
    guard (op == "present")
    return .present a y n
  | ["try_alloc_with",src,via,loc,yes,no] => do
    guard (location loc)
    let a ← natural src
    let v ← natural via
    guard (hasKind p a .owner && hasKind p v .allocator)
    return .create a (some v) (← natural yes) (← natural no)
  | ["try_alloc_sized",src,via,bytes,loc,yes,no] => do
    let i ← natural src
    let a ← natural via
    let k ← natural bytes
    guard (location loc && hasKind p i .owner && hasKind p a .allocator && hasKind p k .symbol &&
           (p.literals.lookup k).any (· > 0))
    return .createSized i a k (← natural yes) (← natural no)
  | ["try_replace",ch,tmp,via,bytes,loc,yes,no] => do
    guard (location loc && p.intent != .construct)
    let c ← natural ch
    let t ← natural tmp
    let a ← natural via
    let k ← natural bytes
    guard (hasKind p c .owner && hasKind p t .owner && hasKind p a .allocator &&
           (hasKind p k .symbol || hasKind p k .extent) && p.relations.any (·.child == c) &&
           p.shape.all fun g => !(members g).contains t)
    return .replace c t a k (← natural yes) (← natural no)
  | _ => none

private def allowedEffect (p : Program) : Effect → Bool
  | .alloc dst => !rootOfOpen p dst
  | .move src dst => !rootOfOpen p src && !rootOfOpen p dst
  | .destroy src _ => !(p.intent == .mutate && rootOfOpen p src)
  | _ => true

private def allowedTerm (p : Program) : Term → Bool
  | .create dst _ _ _ | .createSized dst _ _ _ _ => !rootOfOpen p dst
  | _ => true

private def dests : Term → List Nat
  | .edges targets => targets
  | .createSized _ _ _ yes no | .create _ _ yes no | .present _ yes no | .replace _ _ _ _ yes no => [yes,no]
  | .ret _ | .impossible => []

-- Every permitted resource outcome is included when arithmetic forgets the resource store.
theorem resource_successor_target {p s t fs f} (ok : successors p s t = some fs)
    (member : f ∈ fs) : f.pc ∈ dests t := by
  cases t with
  | ret | impossible => simp [successors] at ok
  | edges targets =>
    simp [successors] at ok
    cases ok
    obtain ⟨x,hx,rfl⟩ := List.mem_map.mp member
    exact hx
  | create dst fam yes no | createSized dst fam k yes no =>
    simp only [successors,bind,Option.bind_eq_some] at ok
    obtain ⟨_,_,heq⟩ := ok
    cases heq
    simpa [dests] using List.mem_map_of_mem (f := Fact.pc) member
  | replace c t a x yes no =>
    cases h : replacement p s c t a x with
    | none => simp [successors,h] at ok
    | some pair =>
      rcases pair with ⟨a,b⟩
      simp [successors,h] at ok
      cases ok
      simpa [dests] using List.mem_map_of_mem (f := Fact.pc) member
  | present src yes no =>
    cases h : s[src]? with
    | none => simp [successors,h,bind,Option.bind_eq_some] at ok
    | some v =>
      cases v <;> simp [successors,h,bind,Option.bind_eq_some] at ok
      all_goals obtain ⟨_,_,rfl⟩ := ok
      all_goals simp_all [dests]

private def rows (s : String) : Option (List (List String)) := do
  guard (s.utf8ByteSize ≤ 1048576)
  let lines := s.trimRight.splitOn "\n"
  guard (lines.all fun l => !l.trim.isEmpty && l.utf8ByteSize ≤ 4096)
  return lines.map fun l => ((l.trim.map fun c => if c == '\t' then ' ' else c).splitOn " ").filter (!·.isEmpty)

private def sizeNumber (s : String) : Option Nat := do
  guard (!s.isEmpty && s.length ≤ 20 && s.toList.all Char.isDigit)
  let n ← s.toNat?
  guard (n < 2 ^ 64)
  return n

private def identifier (s : String) : Bool :=
  match s.toList with
  | [] => false
  | first :: rest =>
    (first.isAlpha || first == '_') && rest.all (fun c => c.isAlphanum || c == '_')

private def parseProgramCore (source : String) : Option Program := do
  let ["crust-ir","1"] :: lines ← rows source | none
  let mut p : Program := {slots := [], shape := none, blocks := []}
  let mut inBlock := false
  let mut ops : List Effect := []
  let mut exported : Option Exit := none
  for line in lines do
    if !inBlock then
      match line with
      | ["size_bits", width] =>
        guard (p.sizeBits.isNone && p.slots.isEmpty && p.blocks.isEmpty && (width == "32" || width == "64"))
        p := {p with sizeBits := some (← natural width)}
      | ["first_member", origin, member, interface, "0"] =>
        guard (p.shape.isSome && p.firstMember.isNone && p.slots.isEmpty && p.blocks.isEmpty &&
               identifier origin && identifier member && identifier interface &&
               origin != interface)
        p := {p with firstMember := some (origin,member,interface)}
      | ["prefix_result", ownerSlot, key, required] =>
        guard (p.shape.isSome && p.intent == .construct && p.slots.isEmpty && p.blocks.isEmpty)
        p := {p with prefixes := p.prefixes ++ [(← natural ownerSlot, ← natural key, ← sizeNumber required)]}
      | ["extent_literal", k, n] =>
        guard (p.slots.isEmpty && p.blocks.isEmpty)
        p := {p with literals := p.literals ++ [(← natural k, ← sizeNumber n)]}
      | ["view_range", v, o, l, mode] =>
        guard (p.slots.isEmpty && p.blocks.isEmpty && (mode == "exclusive" || mode == "shared"))
        let w : Window := ⟨← sizeNumber o, ← sizeNumber l, if mode == "shared" then .shared else .exclusive⟩
        p := {p with windows := p.windows ++ [(← natural v, w)]}
      | op :: root :: via :: cs =>
        if op == "aggregate_result" || op == "aggregate_mut" || op == "aggregate_drop" then
          guard (p.shape.isNone && p.projection.isNone && p.slots.isEmpty && p.blocks.isEmpty && !cs.isEmpty)
          let intent := if op == "aggregate_result" then .construct else if op == "aggregate_mut" then .mutate else .drop
          p := {p with shape := some ⟨← natural root, ← family via, ← cs.mapM natural⟩, intent := intent}
        else if op == "interface_result" then
          let [interface] := cs | none
          guard (p.shape.isNone && p.projection.isNone && p.slots.isEmpty && p.blocks.isEmpty &&
                 identifier root && identifier via && identifier interface && root != interface)
          p := {p with projection := some (root,via,interface)}
        else if op == "extent_relation" then
          let [initial] := cs | none
          guard (p.shape.isSome && p.slots.isEmpty && p.blocks.isEmpty)
          p := {p with relations := p.relations ++ [⟨← natural root, ← natural via, ← natural initial⟩]}
        else if op == "slot" && cs.isEmpty then
          guard (p.blocks.isEmpty && p.slots.length < 128 && (← natural root) == p.slots.length)
          p := {p with slots := p.slots ++ [← parseKind via]}
        else none
      | ["block",n] =>
        guard (p.blocks.length < 8192 && (← natural n) == p.blocks.length)
        inBlock := true
        ops := []
        exported := none
      | _ => none
    else if let some term := parseTerm p line then
      guard (allowedTerm p term)
      let t ← match term,exported with
        | .ret _, some e => pure (.ret e)
        | _, none => pure term
        | _, _ => none
      p := {p with blocks := p.blocks ++ [⟨ops.reverse,t⟩]}
      inBlock := false
    else
      guard exported.isNone
      match line with
      | ["export_null",loc] => guard ((p.shape.isSome || p.projection.isSome) && p.intent == .construct && location loc); exported := some .null
      | ["export",s,loc] =>
        let id ← natural s
        guard (p.projection.isSome && hasKind p id .owner && location loc)
        exported := some (.projected id none)
      | ["export_with",s,a,loc] =>
        let id ← natural s
        let via ← natural a
        guard (p.projection.isSome && hasKind p id .owner && hasKind p via .allocator && location loc)
        exported := some (.projected id (some via))
      | ["export_aggregate",s,loc] =>
        let id ← natural s
        guard (p.shape.any (·.parent == id) && p.intent != .drop && location loc)
        exported := some (.package id)
      | _ =>
        let subject ← parseEffect p line
        guard (allowedEffect p subject)
        ops := subject :: ops
  guard (!inBlock && !p.blocks.isEmpty && p.blocks.all (fun b => (dests b.term).all (· < p.blocks.length)))
  let exports := p.blocks.filterMap fun b => match b.term with
    | .ret (.projected _ via) => some via
    | _ => none
  guard (exports.all fun via => exports.head? == some via)
  if let some g := p.shape then
    guard (decide (members g).Nodup && (members g).all (fun id => hasKind p id .owner) &&
           g.allocator.all (fun id => hasKind p id .allocator))
    guard (decide (p.prefixes.map Prod.fst).Nodup)
    guard (p.prefixes.all fun (i,k,n) => (members g).contains i && hasKind p k .symbol &&
           (p.literals.lookup k).any (fun bytes => bytes > 0 && n ≤ bytes))
    guard (decide (p.relations.map (·.child)).Nodup && decide (p.relations.map (·.metadata)).Nodup)
    guard (p.relations.all fun r => g.children.contains r.child && hasKind p r.metadata .extent &&
                                   hasKind p r.initialToken .symbol &&
                                   (p.intent != .construct || p.prefixes.any (fun (i,k,_) => i == r.child && k == r.initialToken)))
  if !(p.literals.isEmpty && p.windows.isEmpty) then
    let some width := p.sizeBits | none
    let lim := 2 ^ width
    guard (decide (p.literals.map Prod.fst).Nodup && decide (p.windows.map Prod.fst).Nodup)
    guard (p.literals.all fun (i,n) => hasKind p i .symbol && n < lim)
    guard (p.windows.all fun (i,w) => hasKind p i .view && w.bytes > 0 && CInt.within w.offset w.bytes (lim - 1))
  guard (p.slots.zipIdx.all fun (k,i) => k != .view || (p.windows.lookup i).isSome)
  return p

def printBinding : Binding → String
  | .empty => "-" | .null => "n" | .owner none => "o"
  | .owner (some a) => s!"a{a}"
  | .sized none k => s!"o:{k}" | .sized (some a) k => s!"a{a}:{k}" | .extent k => s!"v{k}"
  | .bytes none k initialized => s!"o:{k}:{initialized}"
  | .bytes (some a) k initialized => s!"a{a}:{k}:{initialized}"
  | .view b w active =>
    let m := match w.permission, active with
      | .shared, true => "S" | .shared, false => "P"
      | .exclusive, true => "X" | .exclusive, false => "Q"
    s!"{m}{b}:{w.offset}:{w.bytes}"
  | .loan .shared b => s!"s{b}" | .loan .exclusive b => s!"x{b}"
private def parseBinding (p : Program) (k : Kind) (s : String) : Option Binding := do
  if s == "-" then return .empty
  if k == .owner then
    if s == "n" then return .null
    let familyOf (x : String) : Option Family := do
      if x == "o" then return none
      guard (x.startsWith "a")
      let a ← natural (x.drop 1)
      guard (hasKind p a .allocator)
      return some a
    match s.splitOn ":" with
    | [via] => return .owner (← familyOf via)
    | [via,extent,initialized] =>
      let key ← natural extent
      guard (hasKind p key .symbol)
      return .bytes (← familyOf via) key (← sizeNumber initialized)
    | [via,extent] =>
      let key ← natural extent
      guard (hasKind p key .symbol)
      return .sized (← familyOf via) key
    | _ => none
  if k == .extent then
    guard (s.startsWith "v")
    let v ← natural (s.drop 1)
    guard (hasKind p v .symbol)
    return .extent v
  if k == .view then
    let [backing,o,l] := s.splitOn ":" | none
    let mode := backing.take 1
    guard (["S","P","Q","X"].contains mode)
    let w : Window := ⟨← sizeNumber o, ← sizeNumber l, if mode == "S" || mode == "P" then .shared else .exclusive⟩
    return .view (← natural (backing.drop 1)) w (mode == "S" || mode == "X")
  guard (k == .loan && (s.startsWith "s" || s.startsWith "x"))
  let a ← natural (s.drop 1)
  guard (hasKind p a .owner || hasKind p a .loan)
  return .loan (if s.startsWith "s" then .shared else .exclusive) a

def layoutHeader (p : Program) : List (List String) :=
  [["crust-witness","1"]] ++ p.firstMember.toList.map fun (origin, member, interface) =>
    ["first_member", origin, member, interface, "0"]

def arithmeticHeader (p : Program) : List (List String) :=
  p.windows.map fun (v,w) =>
    ["arith_window", toString v, toString (p.sizeBits.getD 0), toString w.offset,
     toString w.bytes, toString (w.offset+w.bytes)]

def witnessHeader (p : Program) := layoutHeader p ++ arithmeticHeader p

def parseStates (p : Program) (entries : List (List String)) : Option (List Fact) := do
  guard (entries.length ≤ 8192)
  entries.mapM fun row => do
    let "at" :: label :: vals := row | none
    let pc ← natural label
    guard (pc < p.blocks.length && vals.length == p.slots.length)
    let store ← (p.slots.zip vals).mapM fun (k,s) => parseBinding p k s
    return ⟨pc,store⟩

-- Check the projection as part of the proof of this specific supplied graph.
-- Establishing the graph's first-member clause from Clang remains a separate obligation.
def replayRows (p : Program) (lines : List (List String)) : Bool :=
  let header := witnessHeader p
  lines.take header.length == header &&
    (parseStates p (lines.drop header.length)).any (check p)

def replayText (p : Program) (text : String) : Bool :=
  (rows text).any (replayRows p)

theorem accepted_projection_clause
    (layout : p.firstMember = some (origin,member,interface)) (ok : replayText p text = true) :
    ∃ lines, rows text = some lines ∧
      lines.take 2 = [["crust-witness","1"],["first_member",origin,member,interface,"0"]] := by
  cases parsed : rows text with
  | none => simp [replayText,parsed] at ok
  | some lines =>
    refine ⟨lines,rfl,?_⟩
    have accepted : replayRows p lines = true := by simpa [replayText,parsed] using ok
    have header := (Bool.and_eq_true_iff.mp accepted).1
    have eq := congrArg (List.take 2) (beq_iff_eq.mp header)
    simpa [witnessHeader,layoutHeader,layout,List.take_take] using eq

namespace CInt

-- Widths are supplied by the registered compilation profile, one per standard
-- integer conversion rank. No target-dependent type for size_t is guessed.
private def profile (row : List String) : Option (List Nat) := do
  let ["integer_profile",c,s,i,l,ll] := row | none
  let ws ← [c,s,i,l,ll].mapM String.toNat?
  let [wc,ws',wi,wl,wll] := ws | none
  guard (wc == 8 && ws' ≥ 16 && wi ≥ ws' && wl ≥ max 32 wi && wll ≥ max 64 wl && wll ≤ 64)
  return ws

private def tyOf (widths : List Nat) (token : String) : Option Ty := do
  let [b,r] := (token.drop 1).splitOn "r" | none
  let rank ← r.toNat?
  let bits ← b.toNat?
  guard (rank ≥ 1 && widths[rank-1]? == some bits)
  guard (token.startsWith "s" || token.startsWith "u")
  return ⟨token.startsWith "s",bits,rank⟩

private def opOf : String → Option Op
  | "add" => some .add | "sub" => some .sub | "mul" => some .mul
  | "div" => some .div | "rem" => some .rem | "shl" => some .shl
  | "shr" => some .shr | "inv" => some .inv | "neg" => some .neg
  | "eq" => some .eq | "ne" => some .ne | "lt" => some .lt
  | "le" => some .le | "gt" => some .gt | "ge" => some .ge
  | _ => none

-- An evidence node claims the result of every intermediate operation. Erasure
-- retains its typed operation and children but discards the asserted result.
inductive Derivation
  | literal (ty : Ty) (value : Int)
  | cast (ty : Ty) (value : Int) (arg : Derivation)
  | one (op : Op) (ty : Ty) (value : Int) (arg : Derivation)
  | two (op : Op) (ty : Ty) (value : Int) (lhs rhs : Derivation)
  deriving Repr

def erase : Derivation → Expr
  | .literal t v => .literal t v
  | .cast t _ a => .cast t (erase a)
  | .one op t _ a => .one op t (erase a)
  | .two op t _ a b => .two op t (erase a) (erase b)

private def confirm (t : Ty) (claim : Int) (actual : Option Int) : Option Val := do
  let z ← actual
  guard (z == claim)
  return ⟨t,z⟩

def replay : Derivation → Option Val
  | .literal t v => confirm t v (checked t v)
  | .cast t v a => do let x ← replay a; confirm t v (convert t x.z)
  | .one op t v a => do let x ← replay a; confirm t v (unary op t x)
  | .two op t v a b => do let x ← replay a; let y ← replay b; confirm t v (binary op t x y)

private theorem confirm_sound (ok : confirm t claim actual = some x) :
    (actual.bind (fun v => some (⟨t,v⟩ : Val))) = some x := by
  cases h : actual with
  | none => simp [confirm,h] at ok
  | some z =>
    by_cases same : z = claim
    · simpa [confirm,h,same,guard,Option.bind] using ok
    · simp [confirm,h,same,guard,Option.bind] at ok

theorem derivation_sound (d : Derivation) (ok : replay d = some x) :
    eval env (erase d) = some x := by
  induction d generalizing x with
  | literal t v =>
    have h := confirm_sound ok
    simpa [erase,eval] using h
  | cast t v a ih =>
    cases ha : replay a with
    | none => simp [replay,ha] at ok
    | some av =>
      have h := confirm_sound (by simpa [replay,ha] using ok : confirm t v (convert t av.z) = some x)
      simpa [erase,eval,ih ha] using h
  | one op t v a ih =>
    cases ha : replay a with
    | none => simp [replay,ha] at ok
    | some av =>
      have h := confirm_sound (by simpa [replay,ha] using ok : confirm t v (unary op t av) = some x)
      simpa [erase,eval,ih ha] using h
  | two op t v a b ai bi =>
    cases ha : replay a with
    | none => simp [replay,ha] at ok
    | some av =>
      cases hb : replay b with
      | none => simp [replay,ha,hb] at ok
      | some bv =>
        have h := confirm_sound (by simpa [replay,ha,hb] using ok : confirm t v (binary op t av bv) = some x)
        simpa [erase,eval,ai ha,bi hb] using h

private def stepScalar (widths : List Nat) (stack : List Derivation) (token : String) :
    Option (List Derivation) := do
  let [code, tag, decimal] := token.splitOn ":" | none
  guard (decimal.length ≤ 21 && tag.length ≤ 8)
  let t ← tyOf widths tag
  let claim ← decimal.toInt?
  if code == "lit" then return .literal t claim :: stack
  let operand :: rest := stack | none
  if code == "cast" then return .cast t claim operand :: rest
  let op ← opOf code
  if op == .neg || op == .inv then return .one op t claim operand :: rest
  let lhs :: tail := rest | none
  return .two op t claim lhs operand :: tail

private def checkClosed (widths : List Nat) (trace : List String) : Bool :=
  trace.length ≤ 512 && (trace.foldlM (stepScalar widths) []).any fun
    | [tree] => (replay tree).isSome
    | _ => false

def checkFile (text : String) : Option (List Bool) := do
  let header :: traces ← rows text | none
  guard (!traces.isEmpty && traces.length ≤ 4096)
  let widths ← profile header
  return traces.map (checkClosed widths)

namespace Boxes

structure Box where
  ty : Ty
  bounds : Interval
  deriving DecidableEq

def representable (b : Box) : Bool :=
  b.bounds.lo ≤ b.bounds.hi && fits b.ty b.bounds.lo && fits b.ty b.bounds.hi

def le (a b : Box) : Bool :=
  a.ty == b.ty && representable a && representable b && a.bounds.hi ≤ b.bounds.lo

theorem le_sound (checked : le a b = true) (lhs : contains a.bounds x)
    (rhs : contains b.bounds y) : x ≤ y := by
  simp [le] at checked
  exact Int.le_trans lhs.2 (Int.le_trans checked.2 rhs.1)

theorem fit_sound (checked : representable a = true) (h : contains a.bounds x) :
    fits a.ty x = true := by
  simp [representable,fits] at checked ⊢
  obtain ⟨hl,hh⟩ := h
  omega

private def interval (l h : String) : Option Interval := do
  guard (l.length ≤ 50 && h.length ≤ 50)
  let lo ← l.toInt?
  let hi ← h.toInt?
  guard (lo ≤ hi)
  return ⟨lo,hi⟩

private def castBox (t : Ty) (b : Box) : Option Interval := do
  if fits t b.bounds.lo && fits t b.bounds.hi then return b.bounds
  if b.bounds.lo == b.bounds.hi then
    let z ← convert t b.bounds.lo
    return ⟨z,z⟩
  guard (!t.signed)
  return ⟨lower t,upper t⟩

private theorem scale_bounds {l x h : Int} (lo : l ≤ x) (hi : x ≤ h) (k : Int) :
    min (l*k) (h*k) ≤ x*k ∧ x*k ≤ max (l*k) (h*k) := by
  by_cases sign : 0 ≤ k
  · have a := Int.mul_le_mul_of_nonneg_right lo sign
    have b := Int.mul_le_mul_of_nonneg_right hi sign
    omega
  · have a := Int.mul_le_mul_of_nonpos_right lo (by omega : k ≤ 0)
    have b := Int.mul_le_mul_of_nonpos_right hi (by omega : k ≤ 0)
    omega

def productHull (a b : Interval) : Interval :=
  let ll := a.lo*b.lo
  let lh := a.lo*b.hi
  let hl := a.hi*b.lo
  let hh := a.hi*b.hi
  ⟨min (min ll lh) (min hl hh), max (max ll lh) (max hl hh)⟩

theorem product_sound (ha : contains a x) (hb : contains b y) :
    contains (productHull a b) (x*y) := by
  have mid := scale_bounds ha.1 ha.2 y
  have left := scale_bounds hb.1 hb.2 a.lo
  have right := scale_bounds hb.1 hb.2 a.hi
  simp only [Int.mul_comm b.lo, Int.mul_comm b.hi, Int.mul_comm y] at left right
  simp only [contains,productHull]
  omega

private def operationBounds (op : String) (a b : Interval) : Option Interval :=
  match op with
  | "add" => some (addBounds a b)
  | "sub" => some (subBounds a b)
  | "mul" => some (productHull a b)
  | _ => none

private structure State where
  stack : List Box := []
  boxes : List (Nat × Box) := []

private def step (math : Bool) (ws : List Nat) (s : State) (w : String) : Option State := do
  match w.splitOn ":" with
  | ["var",tag,id,l,h] =>
    guard (id.length ≤ 10)
    let key ← id.toNat?
    let b := Box.mk (← tyOf ws tag) (← interval l h)
    guard (representable b)
    if let some previous := s.boxes.lookup key then
      guard (previous = b)
      return {s with stack := b :: s.stack}
    return ⟨b :: s.stack, (key,b) :: s.boxes⟩
  | ["lit",tag,v] =>
    let b := Box.mk (← tyOf ws tag) (← interval v v)
    guard (representable b)
    return {s with stack := b :: s.stack}
  | [op,tag,l,h] =>
    let t ← tyOf ws tag
    let claimed ← interval l h
    let b :: rest := s.stack | none
    if op == "cast" then
      guard (math || representable b)
      let precise ← castBox t b
      let fullResidues := !t.signed && !(fits t b.bounds.lo && fits t b.bounds.hi) &&
        decide (claimed = ⟨lower t,upper t⟩)
      guard (decide (precise = claimed) || fullResidues)
      return {s with stack := ⟨t,claimed⟩ :: rest}
    let a :: tail := rest | none
    guard (a.ty == t && b.ty == t && t.rank ≥ 3)
    let relative := op.startsWith "math_"
    guard (relative == math)
    guard (relative || (representable a && representable b))
    let operation := if relative then op.drop 5 else op
    guard ((← operationBounds operation a.bounds b.bounds) = claimed)
    return {s with stack := ⟨t,claimed⟩ :: tail}
  | _ => none

private def checkTrace (ws : List Nat) (trace : List String) : Bool := Id.run do
  if trace.length > 512 then return false
  let goal :: reversed := trace.reverse | return false
  let math := goal.startsWith "math_"
  let some state := reversed.reverse.foldlM (step math ws) {} | return false
  match goal.splitOn ":", state.stack with
  | ["math_le"], [rhs,lhs] => return lhs.ty == rhs.ty && lhs.bounds.hi ≤ rhs.bounds.lo
  | ["math_lt"], [rhs,lhs] => return lhs.ty == rhs.ty && lhs.bounds.hi < rhs.bounds.lo
  | ["math_fit",tag], [b] => return tyOf ws tag == some b.ty && representable b
  | ["math_fits",tag], [b] =>
    let some t := tyOf ws tag | return false
    return representable ⟨t,b.bounds⟩
  | ["le"], [rhs,lhs] => return le lhs rhs
  | ["lt"], [rhs,lhs] => return le lhs rhs && lhs.bounds.hi < rhs.bounds.lo
  | ["fit",tag], [b] => return tyOf ws tag == some b.ty && representable b
  | ["fits",tag], [b] =>
    let some t := tyOf ws tag | return false
    return representable b && representable ⟨t,b.bounds⟩
  | _, _ => return false

def checkFile (text : String) : Option (List Bool) := do
  let header :: traces ← rows text | none
  guard (!traces.isEmpty && traces.length ≤ 4096)
  return traces.map (checkTrace (← profile header))

end Boxes

namespace Affine

-- A row is [constant, c1, ..., cn] and asserts constant + Σ ci*xi ≤ 0.
-- Integer atoms may denote arbitrary non-affine computations so long as all
-- appearances of an atom denote the same mathematical value on this path.
def dot : List Int → (Nat → Int) → Int
  | [], _ => 0
  | c :: rest, env => c * env 0 + dot rest (fun i => env (i+1))

private def plus : List Int → List Int → List Int
  | [], b => b
  | a :: as', [] => a :: as'
  | a :: as', b :: bs => (a+b) :: plus as' bs

private def scale (w : Nat) (cs : List Int) := cs.map fun c => (w : Int) * c

def weighted : List (Nat × List Int) → List Int
  | [] => []
  | (w,cs) :: rest => plus (scale w cs) (weighted rest)

private theorem dot_plus (a b : List Int) (env : Nat → Int) :
    dot (plus a b) env = dot a env + dot b env := by
  induction a generalizing b env with
  | nil => simp [plus,dot]
  | cons c cs ih =>
    cases b <;> simp [plus,dot,ih,Int.add_mul,Int.add_comm,Int.add_left_comm,Int.add_assoc]

private theorem dot_scale (cs : List Int) (w : Nat) (env : Nat → Int) :
    dot (scale w cs) env = (w : Int) * dot cs env := by
  induction cs generalizing env with
  | nil => simp [scale,dot]
  | cons c cs ih =>
    simp only [scale,List.map_cons,dot] at *
    rw [ih]
    simp [Int.mul_add,Int.mul_assoc]

private theorem nonpositive (system : List (Nat × List Int)) (env : Nat → Int)
    (premises : ∀ entry ∈ system, dot entry.2 env ≤ 0) : dot (weighted system) env ≤ 0 := by
  induction system with
  | nil => simp [weighted,dot]
  | cons pair rest ih =>
    rcases pair with ⟨w,cs⟩
    rw [weighted,dot_plus,dot_scale]
    have h := premises (w,cs) (by simp)
    exact Int.add_nonpos (Int.mul_nonpos_of_nonneg_of_nonpos (by omega) h)
      (ih (fun e mem => premises e (by simp [mem])))

private theorem dot_zero (cs : List Int) (env : Nat → Int) (zero : cs.all (· == 0) = true) :
    dot cs env = 0 := by
  induction cs generalizing env with
  | nil => rfl
  | cons c cs ih =>
    simp at zero
    simp [dot,zero.1,ih _ (by simpa using zero.2)]

def contradiction (system : List (Nat × List Int)) : Bool :=
  match weighted system with
  | [] => false
  | c :: cs => decide (0 < c) && cs.all (· == 0)

-- The checker knows no elimination heuristic. Acceptance means these rows
-- cannot all hold, including for valuations never enumerated by the producer.
theorem contradiction_sound (valid : contradiction system = true) (env : Nat → Int) :
    ¬ (∀ entry ∈ system, dot entry.2 (fun | 0 => 1 | n+1 => env n) ≤ 0) := by
  intro hs
  have bound := nonpositive _ _ hs
  cases h : weighted system with
  | nil => simp [contradiction,h] at valid
  | cons c cs =>
    have facts : 0 < c ∧ cs.all (· == 0) = true := by
      simpa only [contradiction,h,Bool.and_eq_true,decide_eq_true_eq] using valid
    simp [h,dot,dot_zero cs _ facts.2] at bound
    omega

private def parseSystem (words : List String) : Option (List (Nat × List Int)) := do
  let ns :: ms :: data := words | none
  guard (ns.length ≤ 3 && ms.length ≤ 3)
  let n ← ns.toNat?
  let m ← ms.toNat?
  guard (n ≤ 128 && 0 < m && m ≤ 512 && data.length == m + m*(n+1))
  guard (data.all (fun w => w.length ≤ 155))
  let weights ← (data.take m).mapM String.toNat?
  let mut coeffs := data.drop m
  let mut entries := []
  for weight in weights do
    let row ← (coeffs.take (n+1)).mapM String.toInt?
    entries := (weight,row) :: entries
    coeffs := coeffs.drop (n+1)
  return entries.reverse

def checkFile (text : String) : Option (List Bool) := do
  guard (text.utf8ByteSize ≤ 8388608)
  let "affine_rows 1" :: lines := text.trimRight.splitOn "\n" | none
  guard (!lines.isEmpty && lines.length ≤ 4096)
  return lines.map fun line =>
    line.utf8ByteSize ≤ 1048576 && (parseSystem (line.splitOn " ")).any contradiction

end Affine

end CInt

-- Both components of a supplied program use precisely this retained-edge list.
def maskedTargets (mask : String) (yes no : α) : List α :=
  (if mask == "false" then [] else [yes]) ++ (if mask == "true" then [] else [no])

namespace GraphArithmetic
open CInt

-- All coefficients refer to the entry scalar symbols of this function.
-- The constant is column zero. Only nonnegative combinations of premises
-- participate in infeasibility proofs.
abbrev Row := List Int
abbrev Context := List Row
private def combine (a : Int) (x : Row) (b : Int) (y : Row) :=
  x.zipWith (fun i j => a*i+b*j) y
private def adjust (x : Row) (v : Int) := x.modify 0 (· + v)
private def constant (n : Nat) (v : Int) : Row := v :: List.replicate n 0
private def const? (r : Row) := if r.tail.all (· == 0) then r.head? else none

private structure Derived where
  row : Row
  weights : List Int

private def discover (premises : Context) : Option (List Nat) := Id.run do
  let m := premises.length
  if m > 96 then return none
  let mut rs := premises.zipIdx.map fun (r,i) =>
    Derived.mk r ((List.replicate m (0:Int)).set i 1)
  let n := (premises.head?.getD []).length
  for j in [1:n+1] do
    if let some d := rs.find? (fun r => (const? r.row).any (· > 0)) then
      return some (d.weights.map Int.toNat)
    if j == n then return none
    let pos := rs.filter fun d => d.row[j]! > (0:Int)
    let neg := rs.filter fun d => d.row[j]! < (0:Int)
    rs := rs.filter fun d => d.row[j]! == (0:Int)
    if pos.length*neg.length > 1024 then return none
    for p in pos do
      for q in neg do
        let a := -q.row[j]!
        let b := p.row[j]!
        let row := combine a p.row b q.row
        if row.all (fun c => c.natAbs < 2^512) &&
            !(const? row).any (· ≤ 0) && !rs.any (·.row == row) then
          rs := ⟨row,combine a p.weights b q.weights⟩ :: rs
  return none

def close (premises : Context) : Bool :=
  (discover premises).any fun weights => Affine.contradiction (weights.zip premises)

def value (r : Row) (env : Nat → Int) : Int :=
  Affine.dot r (fun | 0 => 1 | n+1 => env n)

def Holds (ctx : Context) (env : Nat → Int) : Prop :=
  ∀ r ∈ ctx, value r env ≤ 0

theorem close_sound (h : close ctx = true) : ¬ Holds ctx env := by
  intro valid
  cases hd : discover ctx with
  | none => simp [close,hd] at h
  | some ws =>
    have bad : Affine.contradiction (ws.zip ctx) = true := by simpa [close,hd] using h
    apply Affine.contradiction_sound bad env
    intro pair member
    exact valid pair.2 (List.of_mem_zip member).2

private def entails (ctx : Context) (r : Row) : Bool :=
  match const? r with
  | some c => decide (c ≤ 0)
  | none => close (adjust (r.map Neg.neg) 1 :: ctx)

private theorem dot_neg (r : Row) (env : Nat → Int) :
    Affine.dot (r.map Neg.neg) env = -Affine.dot r env := by
  induction r generalizing env with
  | nil => simp [Affine.dot]
  | cons c cs ih => simp [Affine.dot,ih,Int.neg_mul]; omega

theorem entails_sound {r : Row} (nonempty : r ≠ []) (h : entails ctx r = true)
    (valid : Holds ctx env) : value r env ≤ 0 := by
  cases r with
  | nil => contradiction
  | cons c cs =>
    by_cases zero : cs.all (· == 0) = true
    · have h' : c ≤ 0 := by simpa [entails,const?,zero] using h
      simpa [value,Affine.dot,Affine.dot_zero cs _ zero] using h'
    · have impossible : close (adjust ((c::cs).map Neg.neg) 1 :: ctx) = true := by
        simpa [entails,const?,zero] using h
      apply Classical.byContradiction
      intro bad
      apply close_sound impossible (env := env)
      intro row member
      rcases List.mem_cons.mp member with eq | inside
      · subst row
        simp [adjust,value,Affine.dot,dot_neg] at bad ⊢
        omega
      · exact valid _ inside

private structure Node where
  ty : Ty
  op : String
  payload : Int
  args : List Nat
  deriving Inhabited

private structure Graph where
  size : Ty
  ptrBytes : Nat
  fields : List (Nat × Nat) := []
  extents : List (Nat × Nat) := []
  terms : Array Node := #[]
  atoms : List Nat := []
  results : List (Nat × Nat × Nat) := []
  expected : List (Nat × Ty × Int) := []

private def readNode (g : Graph) (index : Nat) (ty : Ty) (op : String) (args : List String) : Option Node := do
  match op,args with
  | "lit", [v] => do
    guard (v.length ≤ 21)
    let z ← v.toInt?
    guard (fits ty z)
    pure (Node.mk ty op z [])
  | "invariant",[f,v] => do
    let ordinal ← natural f
    guard (v.length ≤ 21 && !(g.terms.any fun n => n.op == op && n.args == [ordinal]))
    let z ← v.toInt?
    guard (fits ty z)
    pure (Node.mk ty op z [ordinal])
  | "param", [v] | "field", [v] => do
    let k ← natural v
    guard (!(g.terms.any fun n => n.op == op && n.payload == (k:Int)))
    if op == "field" then guard (ty == g.size && (g.fields.lookup k).isSome)
    pure (Node.mk ty op k [])
  | _, _ => do
    let children ← args.mapM natural
    guard (children.all (· < index))
    let unary := ["cast","neg","inv"].contains op
    guard ((unary && children.length == 1) ||
      (["add","sub","mul","div","rem","shl","shr"].contains op && children.length == 2))
    let a := g.terms[children[0]!]!
    if op != "cast" then
      guard (ty.rank ≥ 3 && a.ty == ty)
      if let some b := children[1]? then
        let rhs := g.terms[b]!
        guard (if ["shl","shr"].contains op then !ty.signed && rhs.ty.rank ≥ 3 else rhs.ty == ty)
    pure (Node.mk ty op 0 children)

private def readDecl (p : Program) (ws : List Nat) (g : Graph) (row : List String) : Option Graph := do
  match row with
  | ["scalar_result",child,field,width] => do
    let c ← natural child
    let f ← natural field
    let w ← natural width
    guard (p.intent == .construct && p.shape.any (·.children.contains c) && f < 128 &&
           0 < w && w ≤ 2^20 && (g.results.lookup c).isNone &&
           !g.results.any (·.2.1 == f) && (g.expected.lookup f).isNone)
    return {g with results := (c,f,w) :: g.results}
  | ["scalar_value",field,ty,z] => do
    let f ← natural field
    let t ← CInt.tyOf ws ty
    guard (z.length ≤ 21 && p.intent == .construct && f < 128 &&
           (g.expected.lookup f).isNone && !g.results.any (·.2.1 == f))
    let v ← z.toInt?
    guard (fits t v)
    return {g with expected := (f,t,v) :: g.expected}
  | ["scalar_field",s,w] =>
    let slot ← natural s
    let bytes ← natural w
    guard (bytes > 0 && bytes ≤ 2^20 && (g.fields.lookup slot).isNone &&
           p.relations.any (·.metadata == slot))
    return {g with fields := (slot,bytes) :: g.fields}
  | ["scalar_extent",k,t] =>
    let key ← natural k
    let index ← natural t
    guard (hasKind p key .symbol && (g.extents.lookup key).isNone &&
           (g.terms[index]?).any (·.ty == g.size))
    return {g with extents := (key,index) :: g.extents}
  | "scalar_term" :: i :: t :: op :: args =>
    let index ← natural i
    guard (g.terms.size == index && index < 192)
    let ty ← CInt.tyOf ws t
    let node ← readNode g index ty op args
    let atoms ← if ["param","field"].contains op then do
        guard (g.atoms.length < 24)
        pure (g.atoms ++ [index])
      else pure g.atoms
    return {g with atoms, terms := g.terms.push node}
  | _ => none

private def parse (p : Program) : Option Graph := do
  let target :: rest := p.scalarHeader | none
  guard (target.length == 10 && target[0]! == "scalar_target" &&
         target[8]! == "twos_complement" && target[9]! == "checked")
  let ws ← CInt.profile ("integer_profile" :: (target.drop 1).take 5)
  let sz ← CInt.tyOf ws target[6]!
  let width ← natural target[7]!
  guard (!sz.signed && sz.rank ≥ 3 && [4,8].contains width && p.sizeBits.all (· == sz.bits) &&
         sz.bits == width*8)
  let g ← rest.foldlM (readDecl p ws) ({size := sz, ptrBytes := width})
  if p.intent == .construct then
    guard (g.fields.isEmpty && !g.terms.any fun n => n.op == "field" || n.op == "invariant")
  -- A package's entry metadata binds its count token, before any mutation.
  for r in p.relations do
    let t ← g.extents.lookup r.initialToken
    let n ← g.terms[t]?
    guard (n.op == "field" && n.payload == (r.metadata:Int))
  return g

private def atom (g : Graph) (i : Nat) := (constant g.atoms.length 0).set (1+g.atoms.idxOf i) 1
private def initialConstraints (g : Graph) : Context := Id.run do
  let mut ctx := []
  for id in g.atoms do
    let t := g.terms[id]!
    let a := atom g id
    let high := if t.op == "field" then upper t.ty / ((g.fields.lookup t.payload.toNat).getD 1 : Nat)
                else upper t.ty
    ctx := adjust (a.map Neg.neg) (lower t.ty) :: adjust a (-high) :: ctx
  return ctx


private theorem entry_dot_zeros (n : Nat) (env : Nat → Int) :
    Affine.dot (List.replicate n 0) env = 0 := by
  induction n generalizing env with
  | zero => rfl
  | succ n ih => simp [List.replicate_succ,Affine.dot,ih]

private theorem entry_dot_unit (index count : Nat) (h : index < count) (env : Nat → Int) :
    Affine.dot ((List.replicate count 0).set index 1) env = env index := by
  induction count generalizing index env with
  | zero => omega
  | succ n ih =>
    cases index with
    | zero => simp [List.replicate_succ,Affine.dot,entry_dot_zeros]
    | succ k =>
      have inside : k < n := by omega
      simp [List.replicate_succ,Affine.dot,ih k inside]

theorem atom_value {g : Graph} (h : i ∈ g.atoms) :
    value (atom g i) env = env (g.atoms.idxOf i) := by
  simp [atom,value,constant,Nat.add_comm 1 _,Affine.dot,entry_dot_unit _ _ (List.idxOf_lt_length h)]

private def entryRows (g : Graph) (id : Nat) : Context :=
  let t := g.terms[id]!
  let a := atom g id
  let high := if t.op == "field" then upper t.ty / ((g.fields.lookup t.payload.toNat).getD 1 : Nat)
              else upper t.ty
  [adjust (a.map Neg.neg) (lower t.ty), adjust a (-high)]

-- This is exactly the original loop: prepend both inequalities for each atom.
private theorem entryRows_fold (g : Graph) (ids : List Nat) (prior : Context) :
    ids.foldl (fun ctx id => entryRows g id ++ ctx) prior = ids.reverse.flatMap (entryRows g) ++ prior := by
  induction ids generalizing prior with
  | nil => rfl
  | cons i ids ih => simp [List.foldl,ih]

private theorem initialRows (g : Graph) : initialConstraints g = g.atoms.reverse.flatMap (entryRows g) := by
  simpa [initialConstraints,entryRows] using entryRows_fold g g.atoms []

-- The entry environment is indexed by the graph's atom order. A field atom
-- describes an incoming resource: its count times the ABI element width must
-- fit the allocation's size type. Parameters need only fit their C type.
def AdmittedInputs (g : Graph) (env : Nat → Int) : Prop :=
  ∀ i ∈ g.atoms,
    let t := g.terms[i]!
    let z := env (g.atoms.idxOf i)
    i < g.terms.size ∧ lower t.ty ≤ z ∧ z ≤ upper t.ty ∧
    (t.op = "field" → ∃ width : Nat, g.fields.lookup t.payload.toNat = some width ∧
      0 < width ∧ z * (width : Int) ≤ upper t.ty)

theorem initialConstraints_hold (inputs : AdmittedInputs g env) :
    Holds (initialConstraints g) env := by
  rw [initialRows]
  intro r hr
  obtain ⟨i,hi,mem⟩ := List.mem_flatMap.mp hr
  have inside : i ∈ g.atoms := by simpa using hi
  obtain ⟨_,low,high,field⟩ := inputs i inside
  have av := atom_value (g := g) (env := env) inside
  let a := atom g i
  have nonempty : a ≠ [] := by simp [a,atom,constant,Nat.add_comm 1 _]
  have negne : a.map Neg.neg ≠ [] := by simpa using nonempty
  have adj (x : Row) (hne : x ≠ []) (z : Int) :
      value (adjust x z) env = value x env + z := by
    cases x with
    | nil => contradiction
    | cons c cs => simp [value,adjust,Affine.dot]; omega
  have negv : value (a.map Neg.neg) env = - value a env := dot_neg _ _
  simp only [entryRows,List.mem_cons,List.not_mem_nil,or_false] at mem
  rcases mem with lo | up
  · subst r
    rw [adj _ negne,negv]
    change -value (atom g i) env + _ ≤ 0
    rw [av]
    omega
  · subst r
    rw [adj _ nonempty,av]
    by_cases f : g.terms[i]!.op = "field"
    · obtain ⟨width,look,pos,fits⟩ := field f
      simp [f,look]
      have h := (Int.le_ediv_iff_mul_le (by exact_mod_cast pos : (0:Int) < width)).2 fits
      omega
    · simp [f]; omega
-- Target widths from the parser suffice; a zero element count satisfies
-- these numerical entry conditions. The mathematical entry assumptions have a witness even
-- when the source configuration happens to have no successful factory path.
theorem zero_admitted (declared : ∀ i ∈ g.atoms, i < g.terms.size ∧
    (g.terms[i]!.op = "field" → ∃ w : Nat, g.fields.lookup g.terms[i]!.payload.toNat = some w ∧ 0 < w)) :
    AdmittedInputs g (fun _ => 0) := by
  intro i hi
  obtain ⟨index,hfield⟩ := declared i hi
  let t := g.terms[i]!.ty
  have pow1 : (0:Int) < 2 ^ (t.bits - 1) := Int.pow_pos (by decide)
  have pow2 : 0 < 2 ^ t.bits := Nat.pow_pos (by decide)
  have pow3 : (0:Int) < Int.ofNat (2 ^ t.bits) := Int.ofNat_lt.mpr pow2
  have low : lower t ≤ 0 := by unfold lower; split <;> omega
  have high : 0 ≤ upper t := by unfold upper modulus; split <;> omega
  refine ⟨index,low,high,?_⟩
  intro field
  obtain ⟨w,look,pos⟩ := hfield field
  exact ⟨w,look,pos,by simpa using high⟩

private def DeclaredAtoms (g : Graph) := ∀ i ∈ g.atoms, i < g.terms.size ∧
  (g.terms[i]!.op = "field" → ∃ w : Nat, g.fields.lookup g.terms[i]!.payload.toNat = some w ∧ 0 < w)
-- The parser accumulates only positive field widths, including while no
-- scalar term refers to that field.
private def Decls (g : Graph) := DeclaredAtoms g ∧
  ∀ k w, g.fields.lookup k = some w → 0 < w

private theorem fieldNode {n : Node} (h : readNode g index ty "field" args = some n) :
    n.op = "field" ∧ (g.fields.lookup n.payload.toNat).isSome := by
  cases args with
  | nil => simp [readNode,guard,Option.bind] at h
  | cons name tail =>
    cases tail with
    | nil =>
      cases key : natural name with
      | none => simp [readNode,key] at h
      | some k =>
        by_cases registered : (g.fields.lookup k).isSome
        · simp [readNode,key,guard,failure,Option.bind,registered] at h
          split at h <;> simp_all
          split at h <;> simp_all
          subst n
          simpa using registered
        · simp [readNode,key,guard,failure,Option.bind,registered] at h
          split at h <;> simp_all
    | cons h' tail =>
      simp [readNode,guard,failure,Option.bind] at h
      repeat (split at h <;> simp_all)

private theorem paramNode {n : Node} (h : readNode g index ty "param" args = some n) :
    n.op = "param" := by
  cases args with
  | nil => simp [readNode,guard,Option.bind] at h
  | cons name tail =>
    cases tail with
    | nil =>
      cases key : natural name with
      | none => simp [readNode,key] at h
      | some k =>
        simp [readNode,key,guard,failure,Option.bind] at h
        split at h <;> simp_all
        subst n
        rfl
    | cons h' tail =>
      simp [readNode,guard,failure,Option.bind] at h
      repeat (split at h <;> simp_all)

private theorem pushDecl {g : Graph} {n : Node} (old : Decls g)
    (mode : Bool)
    (fresh : mode = true → (n.op = "field" → ∃ w,
                  g.fields.lookup n.payload.toNat = some w ∧ 0 < w)) :
    Decls {g with terms := g.terms.push n, atoms := if mode then g.atoms ++ [g.terms.size] else g.atoms} := by
  obtain ⟨atoms,widths⟩ := old
  refine ⟨?_,widths⟩
  intro i hi
  by_cases present : i ∈ g.atoms
  · obtain ⟨inside,ok⟩ := atoms i present
    have access : (g.terms.push n)[i]! = g.terms[i]! := by
      rw [getElem!_pos,Array.getElem_push_lt,getElem!_pos] <;> simpa using inside
    exact ⟨by simpa using Nat.lt.step inside,by simpa [access] using ok⟩
  · cases mask : mode with
    | false => simp [mask,present] at hi
    | true =>
      simp [mask,present] at hi
      subst i
      have access : (g.terms.push n)[g.terms.size]! = n := by rw [getElem!_pos,Array.getElem_push_eq]
      simpa [access] using fresh mask

private theorem read_declared (old : Decls g) (accepted : readDecl p ws g line = some out) :
    Decls out := by
  unfold readDecl at accepted
  split at accepted
  all_goals try simp only [Bind.bind,Option.bind_eq_some,Option.pure_def,pure,Option.some.injEq] at accepted
  case h_1 => obtain ⟨_,_,_,_,_,_,_,_,rfl⟩ := accepted; exact old
  case h_2 => obtain ⟨_,_,_,_,_,_,_,_,_,_,rfl⟩ := accepted; exact old
  case h_4 => obtain ⟨_,_,_,_,_,_,rfl⟩ := accepted; exact old
  case h_6 => contradiction
  case h_3 =>
    obtain ⟨k,_,w,_,_,guarded,rfl⟩ := accepted
    have positive : 0 < w := by
      apply Classical.byContradiction; intro neg
      simp [guard,neg] at guarded
    refine ⟨?_,?_⟩
    · intro i hi
      obtain ⟨bound,stored⟩ := old.1 i hi
      refine ⟨bound,?_⟩
      intro field
      obtain ⟨v,found,pos⟩ := stored field
      by_cases eq : g.terms[i]!.payload.toNat = k
      · exact ⟨w,by simp [eq],positive⟩
      · exact ⟨v,by simpa [List.lookup,beq_eq_false_iff_ne.mpr eq] using found,pos⟩
    · intro j v found
      by_cases eq : j = k
      · simp [eq] at found
        simpa [← found] using positive
      · apply old.2 j v
        simpa [List.lookup,beq_eq_false_iff_ne.mpr eq] using found
  case h_5 i t op args =>
    obtain ⟨idx,_,_,guarded,ty,_,n,node,res⟩ := accepted
    have equal : g.terms.size = idx := by
      apply Classical.byContradiction; intro neg
      simp [guard,neg] at guarded
    subst idx
    by_cases active : ["param","field"].contains op = true
    · simp only [if_pos active,Option.bind_eq_some,Option.some.injEq] at res
      obtain ⟨_,_,_,rfl,rfl⟩ := res
      apply pushDecl old true
      intro _ field
      simp at active
      rcases active with rfl | rfl
      · have absurd := paramNode node
        simp_all
      · have present := (fieldNode node).2
        cases found : g.fields.lookup n.payload.toNat with
        | none => simp [found] at present
        | some v => exact ⟨v,rfl,old.2 _ _ found⟩
    · simp only [if_neg active,Option.bind_eq_some,Option.some.injEq] at res
      obtain ⟨_,rfl,res⟩ := res
      subst out
      exact pushDecl old false (by simp)

private theorem fold_declared (entries : List (List String)) (old : Decls g)
    (accepted : entries.foldlM (readDecl p ws) g = some out) : Decls out := by
  induction entries generalizing g with
  | nil => simp [List.foldlM] at accepted; subst out; exact old
  | cons row rest ih =>
    cases h : readDecl p ws g row with
    | none => simp [List.foldlM,h] at accepted
    | some next => exact ih (read_declared old h) (by simpa [List.foldlM,h] using accepted)

private theorem parse_declared (h : parse p = some out) : Decls out := by
  unfold parse at h
  split at h
  all_goals try contradiction
  simp only [Bind.bind,Option.bind_eq_some,Option.pure_def,pure,Option.some.injEq] at h
  obtain ⟨_,_,ws,_,sz,_,width,_,_,_,g,folded,rest⟩ := h
  have gone : g = out := by
    split at rest <;> simp only [Option.bind_eq_some,Option.some.injEq] at rest <;> obtain ⟨_,_,_,_,eq⟩ := rest <;> exact eq
  subst out
  apply fold_declared _ _ folded
  simp [Decls,DeclaredAtoms]

theorem parsed_zero_admitted (ok : parse p = some g) : AdmittedInputs g (fun _ => 0) :=
  zero_admitted (parse_declared ok).1

private def bounds (ctx : Context) (t : Ty) (r : Row) :=
  entails ctx (adjust (r.map Neg.neg) (lower t)) && entails ctx (adjust r (-(upper t)))

theorem bounds_sound {r : Row} (nonempty : r ≠ []) (h : bounds ctx t r = true)
    (envOK : Holds ctx env) : lower t ≤ value r env ∧ value r env ≤ upper t := by
  cases r with
  | nil => contradiction
  | cons c cs =>
    have both := Bool.and_eq_true_iff.mp h
    have low := entails_sound (r := adjust ((c::cs).map Neg.neg) (lower t))
      (by simp [adjust]) both.1 envOK
    have high := entails_sound (r := adjust (c::cs) (-(upper t)))
      (by simp [adjust]) both.2 envOK
    simp [value,adjust,Affine.dot,dot_neg] at *
    omega

private theorem dot_combine (x y : Row) (a b : Int) (env : Nat → Int) (same : x.length = y.length) :
    Affine.dot (combine a x b y) env = a * Affine.dot x env + b * Affine.dot y env := by
  induction x generalizing y env with
  | nil => cases y <;> simp_all [combine,Affine.dot]
  | cons z zs ih =>
    cases y with
    | nil => simp at same
    | cons w ws =>
      have lengths : zs.length = ws.length := by simpa using same
      change (a*z+b*w)*env 0 + Affine.dot (combine a zs b ws) (fun i => env (i+1)) = _
      rw [ih ws _ lengths]
      simp only [Affine.dot,Int.mul_add,Int.add_mul,Int.mul_assoc]
      omega

-- Certificate fields in Prop erase from the executable checker. The concrete
-- interpreter uses machine operations and an entry valuation indexed by atom
-- position. It never consults path inequalities or affine coefficients.
private inductive Form
  | lit (z : Int) | input (k : Nat) | cast (a : Nat)
  | one (op : CInt.Op) (a : Nat) | two (op : CInt.Op) (a b : Nat)
private def form (g : Graph) (id : Nat) (n : Node) : Option Form := do
  match n.op,n.args with
  | "lit", [] | "invariant", [_] => return .lit n.payload
  | "param", [] | "field", [] =>
    let k := g.atoms.idxOf id
    guard (k < g.atoms.length)
    return .input k
  | "cast", [a] => return .cast a
  | s,[a] => return .one (← CInt.opOf s) a
  | s,[a,b] => return .two (← CInt.opOf s) a b
  | _,_ => none

private def compute (t : Ty) (f : Form) (env : Nat → Int) (get : Nat → Option Val) : Option Val := do
  let z ← match f with
    | .lit z => checked t z
    | .input k => checked t (env k)
    | .cast a => do convert t (← get a).z
    | .one op a => do unary op t (← get a)
    | .two op a b => do binary op t (← get a) (← get b)
  return ⟨t,z⟩

def concreteExpr (g : Graph) (env : Nat → Int) (id : Nat) : Option Val := do
  let n ← g.terms[id]?
  let f ← form g id n
  compute n.ty f env (fun a => if _h : a < id then concreteExpr g env a else none)
termination_by id

private theorem value_atom (g : Graph) (id : Nat) (env : Nat → Int) (lt : g.atoms.idxOf id < g.atoms.length) :
    value (atom g id) env = env (g.atoms.idxOf id) := by
  apply atom_value
  by_cases present : id ∈ g.atoms
  · exact present
  · have := List.idxOf_eq_length present
    omega

private theorem value_constant (n : Nat) (z : Int) (env : Nat → Int) :
    value (constant n z) env = z := by simp [constant,value,Affine.dot,entry_dot_zeros]

private theorem value_const {r : Row} (h : const? r = some z) : value r env = z := by
  cases r with
  | nil => simp [const?] at h
  | cons c cs =>
    by_cases zero : cs.all (· == 0) = true
    · simp [const?,zero] at h
      simp [value,Affine.dot,h,Affine.dot_zero _ _ zero]
    · simp [const?,zero] at h

private theorem dot_factor (r : Row) (k : Int) (env : Nat → Int) :
    Affine.dot (r.map (k*·)) env = k*Affine.dot r env := by
  induction r generalizing env with
  | nil => simp [Affine.dot]
  | cons c cs ih => simp [Affine.dot,ih,Int.mul_add,Int.mul_assoc]

private structure Evidence (p : Prop) : Type where
  proof : p

private def exactBounds (ctx : Context) (t : Ty) (r : Row) :
    Option (Evidence (∀ env, Holds ctx env → fits t (value r env) = true)) :=
  if h : r ≠ [] ∧ bounds ctx t r = true then
    some ⟨fun _ ok => by simpa [fits] using bounds_sound h.1 h.2 ok⟩
  else none

private theorem checked_fits (h : fits t z = true) : checked t z = some z := by simp [checked,h]

private structure Certified (g : Graph) (ctx : Context) (id : Nat) where
  ty : Ty
  row : Row
  typeOf : (g.terms[id]?).map (·.ty) = some ty
  sound : ∀ env, Holds ctx env → concreteExpr g env id = some ⟨ty,value row env⟩

private structure BinaryRow (ctx : Context) (op : CInt.Op) (t a b : Ty) (x y : Row) where
  row : Row
  valid : ∀ env, Holds ctx env → binary op t ⟨a,value x env⟩ ⟨b,value y env⟩ = some (value row env)

private def observe (x : Option α) : Option {v : α // x = some v} :=
  match x with | none => none | some v => some ⟨v,rfl⟩

private def known (r : Row) := observe (const? r)

-- Closed operations replay CInt.binary directly. Affine computations must
-- first check the C post-promotion type and prove the exact result fits.
private def linearBinary (ctx : Context) (dims : Nat) (op : CInt.Op) (t a b : Ty) (x y : Row) :
    Option (BinaryRow ctx op t a b x y) := do
  if let some ⟨vx,hx⟩ := known x then
    if let some ⟨vy,hy⟩ := known y then
      let ⟨z,h⟩ ← observe (binary op t ⟨a,vx⟩ ⟨b,vy⟩)
      return ⟨constant dims z,fun env _ => by simpa [value_const hx,value_const hy,value_constant] using h⟩
  if types : 3 ≤ a.rank ∧ 3 ≤ b.rank ∧ (a == t) = true then
    if hsh : op = .shl then
      have sameOp : (Op.shl == Op.shl) = true := rfl
      let some k := const? y | none
      if hy : const? y = some k ∧ t.signed = false ∧ 0 ≤ k ∧ k < (t.bits:Int) then
        let r := x.map ((2 ^ k.toNat : Int)*·)
        let bounds ← exactBounds ctx t r
        return ⟨r,fun env ok => by
          have z := checked_fits (bounds.proof env ok)
          have val : value r env = value x env * (2 ^ k.toNat) := by
            exact (dot_factor x _ _).trans (Int.mul_comm _ _)
          simpa [hsh,sameOp,guard,binary,types.1,types.2.1,types.2.2,hy.2.1,hy.2.2.1,hy.2.2.2,
                 value_const hy.1,val] using z⟩
      else none
    if same : (b == t) = true ∧ x.length = y.length then
      match op with
      | .add =>
        let r := combine 1 x 1 y
        let bounds ← exactBounds ctx t r
        return ⟨r,fun env ok => by
          have val : value r env = value x env + value y env := by simp [r,value,dot_combine _ _ _ _ _ same.2]
          simpa [guard,binary,types.1,types.2.1,types.2.2,same.1,val] using checked_fits (bounds.proof env ok)⟩
      | .sub =>
        let r := combine 1 x (-1) y
        let bounds ← exactBounds ctx t r
        return ⟨r,fun env ok => by
          have val : value r env = value x env - value y env := by
            simp [r,value,dot_combine _ _ _ _ _ same.2,Int.sub_eq_add_neg]
          simpa [guard,binary,types.1,types.2.1,types.2.2,same.1,val] using checked_fits (bounds.proof env ok)⟩
      | .mul =>
        if let some ⟨k,hx⟩ := known x then
          let r := y.map (k*·)
          let bounds ← exactBounds ctx t r
          return ⟨r,fun env ok => by
            have val : value r env = k * value y env := dot_factor y k _
            simpa [guard,binary,types.1,types.2.1,types.2.2,same.1,value_const hx,val] using checked_fits (bounds.proof env ok)⟩
        if let some ⟨k,hy⟩ := known y then
          let r := x.map (k*·)
          let bounds ← exactBounds ctx t r
          return ⟨r,fun env ok => by
            have val : value r env = value x env * k := by exact (dot_factor x _ _).trans (Int.mul_comm _ _)
            simpa [guard,binary,types.1,types.2.1,types.2.2,same.1,value_const hy,val] using checked_fits (bounds.proof env ok)⟩
        none
      | _ => none
    else none
  else none
private def packed {g : Graph} {ctx : Context} {id : Nat} {n : Node} {f : Form}
    (hn : g.terms[id]? = some n) (hf : form g id n = some f) (r : Row)
    (stepOK : ∀ env, Holds ctx env →
      compute n.ty f env (fun a => if a < id then concreteExpr g env a else none) =
        some ⟨n.ty,value r env⟩) : Certified g ctx id :=
  ⟨n.ty,r,by simp [hn],fun env ok => by
    rw [concreteExpr]
    simpa [hn,hf] using stepOK env ok⟩

private abbrev Cache (g : Graph) (ctx : Context) := Array (Option (Σ id, Certified g ctx id))

private def fetch (cache : Cache g ctx) (id : Nat) : Option (Certified g ctx id) := do
  let some ⟨i,v⟩ ← cache[id]? | none
  if h : i = id then return h ▸ v else none

private def certifiedNode (g : Graph) (ctx : Context) (id : Nat) (cache : Cache g ctx) :
    Option (Certified g ctx id) := do
  match hn : g.terms[id]? with
  | none => none
  | some n =>
    match hf : form g id n with
    | none => none
    | some (.lit z) =>
      if fit : fits n.ty z then
        return packed hn hf (constant g.atoms.length z) (fun env _ => by
          simp [compute,checked_fits fit,value_constant])
      else none
    | some (.input k) =>
      if hk : k = g.atoms.idxOf id ∧ k < g.atoms.length then
        let box ← exactBounds ctx n.ty (atom g id)
        return packed hn hf (atom g id) (fun env ok => by
          have val : value (atom g id) env = env k := by
            rw [hk.1]; exact value_atom _ _ _ (hk.1 ▸ hk.2)
          simp [compute,val,checked_fits (val ▸ box.proof env ok)] )
      else none
    | some (.cast a) =>
      if lt : a < id then
        let av ← fetch cache a
        if let some ⟨z,hz⟩ := known av.row then
          let ⟨v,cv⟩ ← observe (convert n.ty z)
          return packed hn hf (constant g.atoms.length v) (fun env ok => by
            simp [compute,lt,av.sound env ok,value_const hz,cv,value_constant])
        let box ← exactBounds ctx n.ty av.row
        return packed hn hf av.row (fun env ok => by
          simp [compute,lt,av.sound env ok,representable_cast (box.proof env ok)])
      else none
    | some (.one op a) =>
      if lt : a < id then
        let av ← fetch cache a
        let some ⟨z,hz⟩ := known av.row | none
        let ⟨v,cv⟩ ← observe (unary op n.ty ⟨av.ty,z⟩)
        return packed hn hf (constant g.atoms.length v) (fun env ok => by
          simp [compute,lt,av.sound env ok,value_const hz,cv,value_constant])
      else none
    | some (.two op a b) =>
      if lt : a < id ∧ b < id then
        let av ← fetch cache a
        let bv ← fetch cache b
        let out ← linearBinary ctx g.atoms.length op n.ty av.ty bv.ty av.row bv.row
        return packed hn hf out.row (fun env ok => by
          simp [compute,lt.1,lt.2,av.sound env ok,bv.sound env ok,out.valid env ok])
      else none

private def derive (g : Graph) (ctx : Context) (id : Nat) : Option (Certified g ctx id) := do
  guard (id < g.terms.size)
  let mut needed := (Array.replicate g.terms.size false).set! id true
  for i in [0:id+1] do
    let j := id-i
    if needed[j]! then
      if g.terms[j]!.op != "invariant" then
        for k in g.terms[j]!.args do needed := needed.set! k true
  let mut cache : Cache g ctx := Array.replicate g.terms.size none
  for j in [0:id+1] do
    if needed[j]! then
      let v ← certifiedNode g ctx j cache
      cache := cache.set! j (some ⟨j,v⟩)
  fetch cache id

-- A row has one constant coefficient and exactly one column per entry atom.
private def expr (g : Graph) (ctx : Context) (id : Nat) : Option Row := do
  let cert ← derive g ctx id
  guard (cert.row.length == g.atoms.length + 1)
  return cert.row

private theorem acceptedExpr {id : Nat} (h : expr g ctx id = some r) :
    ∃ cert : Certified g ctx id, cert.row = r ∧ r.length = g.atoms.length + 1 := by
  cases hd : derive g ctx id with
  | none => simp [expr,hd] at h
  | some cert =>
    by_cases dim : cert.row.length = g.atoms.length + 1
    · have eq : cert.row = r := by simpa [expr,hd,dim,guard] using h
      exact ⟨cert,eq,eq ▸ dim⟩
    · simp [expr,hd,dim,guard] at h; contradiction

theorem expr_dimensions {id : Nat} (h : expr g ctx id = some r) :
    r.length = g.atoms.length + 1 := (acceptedExpr h).choose_spec.2

theorem expr_sound {id : Nat} (h : expr g ctx id = some r) (satisfies : Holds ctx env) :
    ∃ t, (g.terms[id]?).map (·.ty) = some t ∧ concreteExpr g env id = some ⟨t,value r env⟩ := by
  obtain ⟨cert,eq,_⟩ := acceptedExpr h
  exact ⟨cert.ty,cert.typeOf,by simpa [eq] using cert.sound env satisfies⟩

-- Both alternatives for disequality are explicit. Each atom denotes the
-- same entry value throughout a path, even when a numerical address recurs.
inductive Comparison where
  | lt | le | gt | ge | eq | ne
  deriving DecidableEq

private def comparison : String → Option Comparison
  | "lt" => some .lt | "le" => some .le | "gt" => some .gt | "ge" => some .ge
  | "eq" => some .eq | "ne" => some .ne | _ => none

def Comparison.test : Comparison → Int → Int → Bool
  | .lt,x,y => x < y | .le,x,y => x ≤ y | .gt,x,y => x > y | .ge,x,y => x ≥ y
  | .eq,x,y => x == y | .ne,x,y => x != y

private def Comparison.opposite : Comparison → String
  | .lt => "ge" | .le => "gt" | .gt => "le" | .ge => "lt"
  | .eq => "ne" | .ne => "eq"

private def Comparison.rows (c : Comparison) (lhs rhs : Row) : List Context :=
  let ab := combine 1 lhs (-1) rhs
  let ba := ab.map Neg.neg
  match c with
  | .lt => [[adjust ab 1]]
  | .le => [[ab]]
  | .gt => [[adjust ba 1]]
  | .ge => [[ba]]
  | .eq => [[ab,ba]]
  | .ne => [[adjust ab 1],[adjust ba 1]]

private def casesFor (cmp : String) (lhs rhs : Row) : Option (List Context) :=
  let ab := combine 1 lhs (-1) rhs
  let ba := ab.map Neg.neg
  match cmp with
  | "lt" => some [[adjust ab 1]]
  | "le" => some [[ab]]
  | "gt" => some [[adjust ba 1]]
  | "ge" => some [[ba]]
  | "eq" => some [[ab,ba]]
  | "ne" => some [[adjust ab 1],[adjust ba 1]]
  | _ => none

private def inverse : String → String
  | "lt" => "ge" | "le" => "gt" | "gt" => "le" | "ge" => "lt"
  | "eq" => "ne" | "ne" => "eq" | _ => ""

private theorem decoded_tables (decoded : comparison tag = some c) :
    casesFor tag lhs rhs = some (c.rows lhs rhs) ∧ inverse tag = c.opposite := by
  unfold comparison at decoded
  split at decoded <;> simp_all [casesFor,inverse,Comparison.rows,Comparison.opposite] <;> subst c <;> exact ⟨rfl,rfl⟩

theorem inverse_comparison (decoded : comparison tag = some c) (x y : Int) :
    ∃ d, comparison (inverse tag) = some d ∧ d.test x y = !(c.test x y) := by
  let other : Comparison := match c with
    | .lt => .ge | .le => .gt | .gt => .le | .ge => .lt | .eq => .ne | .ne => .eq
  refine ⟨other,?_,?_⟩
  · rw [(decoded_tables (lhs := []) (rhs := []) decoded).2]
    cases c <;> rfl
  · rw [Bool.eq_iff_iff]
    cases c <;> simp [other,Comparison.test] <;> omega

private structure Snapshot where
  store : Store
  -- Byte-request terms follow live allocations across moves. Field-write
  -- terms are meaningful only within the present root allocation's lifetime.
  sizes : List (Slot × Nat) := []
  fields : List (Nat × Nat) := []

private def entryFrame (p : Program) : Option Snapshot :=
  if p.intent == .construct then some { store := initialStore p } else none

private abbrev Pending := Nat × Context × List Nat × Option Snapshot

private def successorsFor (p : Program) (ctx : Context) (prior : List Nat)
    (frame : Option Snapshot) (cmp : String) (lhs rhs : Row) (dest : Nat) (keep : Bool) : Option (List Pending) := do
  let block ← p.blocks[dest]?
  if !keep then
    let .impossible := block.term | none
    guard (block.ops.isEmpty && !p.scalarEvals.any (·.1 == dest))
  let alternatives ← casesFor cmp lhs rhs
  let mut out := []
  for extra in alternatives do
    let path := extra ++ ctx
    if !close path then
      guard keep
      out := (dest,path,prior,frame) :: out
  return out

private def branch (p : Program) (g : Graph) (ctx : Context) (prior : List Nat)
    (frame : Option Snapshot) (row : List String) : Option (List Pending) := do
  let [_,cmp,la,ra,yt,nt,mask] := row | none
  let l ← natural la
  let r ← natural ra
  let lt ← g.terms[l]?
  let rt ← g.terms[r]?
  guard (lt.ty == rt.ty && lt.ty.rank ≥ 3)
  let lhs ← expr g ctx l
  let rhs ← expr g ctx r
  let yes ← successorsFor p ctx prior frame cmp lhs rhs (← natural yt) (mask != "false")
  let no ← successorsFor p ctx prior frame (inverse cmp) lhs rhs (← natural nt) (mask != "true")
  return yes ++ no

private def equalRows (ctx : Context) (lhs rhs : Row) :=
  let diff := combine 1 lhs (-1) rhs
  !lhs.isEmpty && lhs.length == rhs.length && entails ctx diff && entails ctx (diff.map Neg.neg)

private theorem adjusted_value {row : Row} (h : row ≠ []) (z : Int) (env : Nat → Int) :
    value (adjust row z) env = value row env + z := by
  cases row with
  | nil => contradiction
  | cons c cs => simp [value,adjust,Affine.dot]; omega

-- The exact set of environments denoted by the disjunction of alternative
-- contexts equals the concrete comparison on the represented values.
theorem casesFor_exact (decoded : comparison tag = some c)
    (dims : lhs.length = rhs.length) (nonempty : lhs ≠ []) :
    (∃ alternatives, casesFor tag lhs rhs = some alternatives ∧
        ∃ extra ∈ alternatives, Holds extra env) ↔
      c.test (value lhs env) (value rhs env) = true := by
  let ab := combine 1 lhs (-1) rhs
  have abNonempty : ab ≠ [] := by
    intro h
    have := congrArg List.length h
    simp [ab,combine,dims] at this
    simp_all
  have baNonempty : ab.map Neg.neg ≠ [] := by simpa using abNonempty
  have difference : value ab env = value lhs env - value rhs env := by
    simpa [ab,value,Int.sub_eq_add_neg] using
      dot_combine lhs rhs 1 (-1) (fun | 0 => 1 | n+1 => env n) dims
  have opposite : value (ab.map Neg.neg) env = -value ab env := dot_neg _ _
  have ltval := adjusted_value abNonempty 1 env
  have gtval := adjusted_value baNonempty 1 env
  dsimp only [ab] at ltval gtval opposite difference
  rw [(decoded_tables decoded).1]
  cases c <;> simp [Comparison.rows,Holds,Comparison.test,ltval,gtval,opposite,difference] <;> omega

private def sweep (alts : List Context) (ctx : Context) (dest : Nat)
    (prior : List Nat) (frame : Option Snapshot) (keep : Bool) (start : List Pending) :
    Option (List Pending) := do
  let mut out := start
  for extra in alts do
    let path := extra ++ ctx
    if !close path then
      guard keep
      out := (dest,path,prior,frame) :: out
  return out

private theorem sweep_eq (alts : List Context) (ctx : Context) (dest : Nat)
    (prior : List Nat) (frame : Option Snapshot) (keep : Bool) (start : List Pending) :
    let live := (alts.map (· ++ ctx)).filter (fun path => !close path)
    sweep alts ctx dest prior frame keep start =
      if keep || live.isEmpty then some ((live.map (fun p => (dest,p,prior,frame))).reverse ++ start)
      else none := by
  induction alts generalizing start with
  | nil => simp [sweep]
  | cons a rest ih =>
    cases hc : close (a ++ ctx) <;> cases hk : keep <;>
      simp [sweep,hc,hk,guard,Option.bind,List.forIn_cons] at ih ⊢ <;>
      simp_all [List.append_assoc]

private theorem successorsFor_covers {p : Program} {dest : Nat} {prior : List Nat}
    {frame : Option Snapshot} {keep : Bool} (accepted :
      successorsFor p ctx prior frame tag lhs rhs dest keep = some next)
    (ctxOK : Holds ctx env) (decoded : comparison tag = some c)
    (dims : lhs.length = rhs.length) (nonempty : lhs ≠ [])
    (truth : c.test (value lhs env) (value rhs env) = true) :
    keep = true ∧ ∃ path, (dest,path,prior,frame) ∈ next ∧ Holds path env := by
  obtain ⟨alts,listed,extra,member,valid⟩ :=
    (casesFor_exact decoded dims nonempty).2 truth
  have combined : Holds (extra ++ ctx) env := by
    intro row hr
    rcases List.mem_append.mp hr with hr | hr
    · exact valid row hr
    · exact ctxOK row hr
  have possible : close (extra ++ ctx) = false := by
    cases h : close (extra ++ ctx)
    · rfl
    · exact False.elim (close_sound h combined)
  let live := (alts.map (· ++ ctx)).filter (fun path => !close path)
  have hm : extra ++ ctx ∈ live := by
    apply List.mem_filter.mpr
    exact ⟨List.mem_map.mpr ⟨extra,member,rfl⟩,by simp [possible]⟩
  have nonemptyLive : live.isEmpty = false := List.isEmpty_eq_false_iff_exists_mem.mpr ⟨_,hm⟩
  have loop : sweep alts ctx dest prior frame keep [] = some next := by
    cases block : p.blocks[dest]? with
    | none => simp [successorsFor,block] at accepted
    | some b =>
      cases hk : keep with
      | true => simpa [successorsFor,sweep,block,hk,listed] using accepted
      | false =>
        cases ht : b.term <;> simp [successorsFor,block,hk,listed,ht] at accepted
        cases ok : (b.ops.isEmpty && !p.scalarEvals.any fun x => x.1 == dest) with
        | false => simp [ok,guard,Option.bind] at accepted
        | true => simpa [sweep,hk,ok,guard] using accepted
  rw [sweep_eq] at loop
  change (if keep || live.isEmpty then some ((live.map (fun p => (dest,p,prior,frame))).reverse ++ [])
    else none) = some next at loop
  cases hk : keep with
  | false => simp [hk,nonemptyLive] at loop
  | true =>
    simp [hk] at loop
    subst next
    exact ⟨rfl,extra ++ ctx,List.mem_reverse.mpr (List.mem_map.mpr ⟨_,hm,rfl⟩),combined⟩

-- True and false destinations, the supplied mask and the immutable frame
-- all participate in the statement. A concrete outcome cannot be pruned.
theorem branch_simulates {p : Program} {g : Graph} {prior : List Nat}
    {frame : Option Snapshot} (accepted :
      branch p g ctx prior frame [marker,tag,la,ra,yt,nt,mask] = some next)
    (envOK : Holds ctx env) (decoded : comparison tag = some c)
    (leftIdx : natural la = some l) (rightIdx : natural ra = some r)
    (left : expr g ctx l = some lhs) (right : expr g ctx r = some rhs)
    (dims : lhs.length = rhs.length) (nonempty : lhs ≠ [])
    (trueDest : natural yt = some yes) (falseDest : natural nt = some no) :
    let truth := c.test (value lhs env) (value rhs env)
    (if truth then mask != "false" else mask != "true") = true ∧
      ∃ path, ((if truth then yes else no),path,prior,frame) ∈ next ∧ Holds path env := by
  dsimp only
  cases tl : g.terms[l]? with
  | none => simp [branch,leftIdx,rightIdx,tl] at accepted
  | some lt =>
    cases tr : g.terms[r]? with
    | none => simp [branch,leftIdx,rightIdx,tl,tr] at accepted
    | some rt =>
      by_cases ct : (lt.ty == rt.ty) = true ∧ 3 ≤ lt.ty.rank
      · cases y : successorsFor p ctx prior frame tag lhs rhs yes (mask != "false") with
        | none => simp [branch,leftIdx,rightIdx,tl,tr,ct,left,right,trueDest,y,guard,Option.bind] at accepted
        | some ys =>
          cases n : successorsFor p ctx prior frame (inverse tag) lhs rhs no (mask != "true") with
          | none => simp [branch,leftIdx,rightIdx,tl,tr,ct,left,right,trueDest,falseDest,y,n,guard,Option.bind] at accepted
          | some ns =>
            have ans : ys ++ ns = next := by
              simpa [branch,leftIdx,rightIdx,tl,tr,ct,left,right,trueDest,falseDest,y,n,guard,Option.bind] using accepted
            subst next
            cases verdict : c.test (value lhs env) (value rhs env) with
            | true =>
              obtain ⟨kept,path,step,valid⟩ := successorsFor_covers y envOK decoded dims nonempty verdict
              exact ⟨kept,path,List.mem_append_left _ step,valid⟩
            | false =>
              obtain ⟨neg,decoded',flipped⟩ := inverse_comparison decoded (value lhs env) (value rhs env)
              obtain ⟨kept,path,step,valid⟩ := successorsFor_covers n envOK decoded' dims nonempty (by simp [flipped,verdict])
              exact ⟨kept,path,List.mem_append_right _ step,valid⟩
      · simp [branch,leftIdx,rightIdx,tl,tr,ct,guard,Option.bind] at accepted

-- Execute the unmasked branch on concrete target-typed values. The mask is
-- an analyzer prediction and plays no role in selecting the destination.
def concreteBranch (g : Graph) (env : Nat → Int) (row : List String) : Option Nat := do
  let [_,tag,la,ra,yt,nt,_] := row | none
  let c ← comparison tag
  let lhs ← concreteExpr g env (← natural la)
  let rhs ← concreteExpr g env (← natural ra)
  guard (lhs.ty == rhs.ty && lhs.ty.rank ≥ 3)
  let yes ← natural yt
  let no ← natural nt
  return if c.test lhs.z rhs.z then yes else no

private theorem comparison_absent (h : comparison tag = none) :
    casesFor tag lhs rhs = none := by
  unfold comparison at h
  split at h <;> simp_all [casesFor]

private theorem decoded_successor {p : Program} {prior : List Nat} {frame : Option Snapshot}
    (h : successorsFor p ctx prior frame tag lhs rhs dest keep = some next) :
    ∃ c, comparison tag = some c := by
  cases hc : comparison tag with
  | some c => exact ⟨_,rfl⟩
  | none =>
    have absent := comparison_absent (lhs := lhs) (rhs := rhs) hc
    cases hb : p.blocks[dest]? with
    | none => simp [successorsFor,hb] at h
    | some b =>
      cases hk : keep <;> cases ht : b.term <;> simp [successorsFor,hb,hk,ht,absent,guard,Option.bind] at h
      split at h <;> contradiction

private def projectedTargets (row : List String) : Option (List Nat) := do
  let [_,_,_,_,yt,nt,mask] := row | none
  let y ← natural yt
  let n ← natural nt
  return maskedTargets mask y n

private def projectedBlock (p : Program) (item : Block × Nat) : Bool :=
  match p.scalarBranches.lookup item.2, item.1.term with
  | none, .edges _ => false
  | none, _ => true
  | some row, .edges ds => projectedTargets row == some ds
  | some _, _ => false

private theorem concrete_branch_kept {p : Program} {g : Graph} {prior : List Nat}
    {frame : Option Snapshot} (accepted : branch p g ctx prior frame row = some next)
    (envOK : Holds ctx env) :
    ∃ dest path ds, projectedTargets row = some ds ∧ dest ∈ ds ∧ concreteBranch g env row = some dest ∧
      (dest,path,prior,frame) ∈ next ∧ Holds path env := by
  have parsed := accepted
  unfold branch at parsed
  split at parsed <;> try contradiction
  rename_i marker tag la ra yt nt mask
  simp only [bind,Option.bind_eq_some] at parsed
  obtain ⟨l,hl,r,hr,lt,tl,rt,tr,_,hguard,lhs,lv,rhs,rv,yes,yid,ys,yok,no,nid,ns,nok,_⟩ := parsed
  obtain ⟨c,decoded⟩ := decoded_successor yok
  have dl := expr_dimensions lv
  have dr := expr_dimensions rv
  obtain ⟨t,ht,vl⟩ := expr_sound lv envOK
  obtain ⟨u,hu,vr⟩ := expr_sound rv envOK
  have typ : (lt.ty == rt.ty && lt.ty.rank ≥ 3) = true := by
    by_cases valid : (lt.ty == rt.ty && lt.ty.rank ≥ 3) = true
    · exact valid
    · simp [guard,valid] at hguard
  have leftTy : lt.ty = t := by simpa [tl] using ht
  have rightTy : rt.ty = u := by simpa [tr] using hu
  have typ' : (t == u && t.rank ≥ 3) = true := by simpa [← leftTy,← rightTy] using typ
  have nonempty : lhs ≠ [] := by intro nil; simp [nil] at dl
  obtain ⟨kept,path,member,sat⟩ := branch_simulates accepted envOK decoded hl hr lv rv
    (dl.trans dr.symm) nonempty yid nid
  have types : (t == u) = true ∧ 3 ≤ t.rank := by simpa using typ'
  let truth := c.test (value lhs env) (value rhs env)
  have inside : (if truth then yes else no) ∈ maskedTargets mask yes no := by
    cases truthEq : c.test (value lhs env) (value rhs env) with
    | true =>
      simp [truthEq] at kept
      exact List.mem_append_left _ (by simp [truth,truthEq,kept])
    | false =>
      simp [truthEq] at kept
      exact List.mem_append_right _ (by simp [truth,truthEq,kept])
  exact ⟨_,path,_,by simp [projectedTargets,yid,nid],inside,
    by simp [concreteBranch,truth,decoded,hl,hr,vl,vr,guard,types,yid,nid],member,sat⟩

theorem concrete_branch_covered {p : Program} {g : Graph} {prior : List Nat}
    {frame : Option Snapshot} (accepted : branch p g ctx prior frame row = some next)
    (envOK : Holds ctx env) :
    ∃ dest path, concreteBranch g env row = some dest ∧
      (dest,path,prior,frame) ∈ next ∧ Holds path env := by
  obtain ⟨dest,path,_,_,_,eval,mem,sat⟩ := concrete_branch_kept accepted envOK
  exact ⟨dest,path,eval,mem,sat⟩

theorem equalRows_sound (h : equalRows ctx lhs rhs = true) (envOK : Holds ctx env) :
    value lhs env = value rhs env := by
  have data := Bool.and_eq_true_iff.mp h
  have split := Bool.and_eq_true_iff.mp data.1
  have dims := Bool.and_eq_true_iff.mp split.1
  have len : lhs.length = rhs.length := by simpa using dims.2
  have nonempty : combine 1 lhs (-1) rhs ≠ [] := by
    intro empty
    have has := congrArg List.length empty
    simp [combine,len] at has
    simp_all
  have left := entails_sound nonempty split.2 envOK
  have right := entails_sound (r := (combine 1 lhs (-1) rhs).map Neg.neg)
    (by simpa using nonempty) data.2 envOK
  simp [value,dot_neg,dot_combine _ _ _ _ _ len] at left right ⊢
  omega

private def creationOK (ctx : Context) (size : Ty) (positive : Bool) (bytes : Row) : Bool :=
  !bytes.isEmpty && bounds ctx size bytes &&
  (!positive || entails ctx (adjust (bytes.map Neg.neg) 1))

theorem creationOK_values (h : creationOK ctx size positive bytes = true)
    (envOK : Holds ctx env) :
    lower size ≤ value bytes env ∧ value bytes env ≤ upper size ∧
    (positive = true → 0 < value bytes env) := by
  have pair := Bool.and_eq_true_iff.mp h
  have checked := Bool.and_eq_true_iff.mp pair.1
  have nonempty : bytes ≠ [] := by simpa using checked.1
  have fitsSize := bounds_sound nonempty checked.2 envOK
  refine ⟨fitsSize.1,fitsSize.2,?_⟩
  intro strict
  have ok : entails ctx (adjust (bytes.map Neg.neg) 1) = true := by simpa [strict] using pair.2
  cases bytes with
  | nil => contradiction
  | cons c cs =>
    have bound := entails_sound (r := adjust ((c::cs).map Neg.neg) 1) (by simp [adjust]) ok envOK
    simp [value,adjust,Affine.dot,dot_neg] at *
    omega

private def replacementOK (ctx : Context) (size : Ty) (width : Nat) (count bytes : Row) :=
  creationOK ctx size true count &&
  equalRows ctx (count.map ((width:Int)*·)) bytes &&
  creationOK ctx size true bytes

theorem replacementOK_values (h : replacementOK ctx size width count bytes = true)
    (envOK : Holds ctx env) :
    0 < value count env ∧ value bytes env = (width:Int) * value count env ∧
    0 < value bytes env ∧ value bytes env ≤ upper size := by
  have pair := Bool.and_eq_true_iff.mp h
  have checks := Bool.and_eq_true_iff.mp pair.1
  have a := creationOK_values checks.1 envOK
  have b := creationOK_values pair.2 envOK
  have eq := equalRows_sound checks.2 envOK
  have product := Affine.dot_scale count width (fun | 0 => 1 | n+1 => env n)
  have sizeEq : value bytes env = (width:Int) * value count env := by
    exact eq.symm.trans product
  exact ⟨a.2.2 rfl,sizeEq,b.2.2 rfl,b.2.1⟩

def CreationAt (p : Program) (g : Graph) (env : Nat → Int) (pc : Nat) : Prop :=
  ∃ id positive z, p.scalarCreations.lookup pc = some (id,positive) ∧
    concreteExpr g env id = some ⟨g.size,z⟩ ∧ lower g.size ≤ z ∧ z ≤ upper g.size ∧
    (positive = true → 0 < z)

def ReplacementAt (p : Program) (g : Graph) (env : Nat → Int) (pc child count : Nat) : Prop :=
  ∃ byteId countId rel width n bytes,
    p.scalarRequests.lookup pc = some byteId ∧ g.extents.lookup count = some countId ∧
    p.relations.find? (·.child == child) = some rel ∧ g.fields.lookup rel.metadata = some width ∧
    concreteExpr g env countId = some ⟨g.size,n⟩ ∧ concreteExpr g env byteId = some ⟨g.size,bytes⟩ ∧
    0 < n ∧ bytes = (width:Int)*n ∧ 0 < bytes ∧ bytes ≤ upper g.size

private structure SizeTerm (g : Graph) (ctx : Context) (id : Nat) where
  row : Row
  valid : ∀ env, Holds ctx env → concreteExpr g env id = some ⟨g.size,value row env⟩

private def sizeTerm (g : Graph) (ctx : Context) (id : Nat) : Option (SizeTerm g ctx id) := do
  let ⟨r,h⟩ ← observe (expr g ctx id)
  if ty : (g.terms[id]?).map (·.ty) = some g.size then
    return ⟨r,fun env ok => by
      obtain ⟨t,typ,actual⟩ := expr_sound h ok
      have eq := Option.some.inj (typ.symm.trans ty)
      simpa [eq] using actual⟩
  else none

private def request (p : Program) (g : Graph) (ctx : Context) (pc child count : Nat) :
    Option (Evidence (∀ env, Holds ctx env → ReplacementAt p g env pc child count)) := do
  let ⟨byteId,boundB⟩ ← observe (p.scalarRequests.lookup pc)
  let ⟨countId,boundC⟩ ← observe (g.extents.lookup count)
  let ⟨rel,relation⟩ ← observe (p.relations.find? (·.child == child))
  let ⟨width,unitEq⟩ ← observe (g.fields.lookup rel.metadata)
  let n ← sizeTerm g ctx countId
  let bytes ← sizeTerm g ctx byteId
  if valid : replacementOK ctx g.size width n.row bytes.row then
    return ⟨fun env ok => ⟨byteId,countId,rel,width,value n.row env,value bytes.row env,
      boundB,boundC,relation,unitEq,n.valid env ok,bytes.valid env ok,replacementOK_values valid ok⟩⟩
  else none

private def creation (p : Program) (g : Graph) (ctx : Context) (pc : Nat) :
    Option (Evidence (∀ env, Holds ctx env → CreationAt p g env pc)) := do
  let ⟨(id,positive),bound⟩ ← observe (p.scalarCreations.lookup pc)
  let bytes ← sizeTerm g ctx id
  if valid : creationOK ctx g.size positive bytes.row then
    return ⟨fun env ok => ⟨id,positive,value bytes.row env,bound,bytes.valid env ok,creationOK_values valid ok⟩⟩
  else none

def DefinedAt (g : Graph) (env : Nat → Int) (id : Nat) : Prop :=
  ∃ v, concreteExpr g env id = some v

def NumericalTerm (p : Program) (g : Graph) (env : Nat → Int) (pc : Nat) : Term → Prop
  | .create .. => CreationAt p g env pc
  | .replace child _ _ count .. => ReplacementAt p g env pc child count
  | .createSized .. | .impossible => False
  | .edges _ | .ret _ | .present .. => True

def NumericalAt (p : Program) (g : Graph) (env : Nat → Int) (pc : Nat) : Prop :=
  ∀ b, p.blocks[pc]? = some b →
    (∀ i, (pc,i) ∈ p.scalarEvals → DefinedAt g env i) ∧
    (∀ key dst, .setExtent key dst ∈ b.ops →
      ∃ i, g.extents.lookup key = some i ∧ DefinedAt g env i) ∧
    NumericalTerm p g env pc b.term

private def siteChecks (p : Program) (g : Graph) (ctx : Context) (pc : Nat) (b : Block) : Bool :=
  (p.scalarEvals.all (fun e => e.1 != pc || (expr g ctx e.2).isSome)) &&
  (b.ops.all fun op => match op with
    | .setExtent key _ => ((g.extents.lookup key).bind (expr g ctx)).isSome
    | _ => true)

private theorem isSome_defined (h : (expr g ctx i).isSome = true) (envOK : Holds ctx env) :
    DefinedAt g env i := by
  obtain ⟨r,hr⟩ := Option.isSome_iff_exists.mp h
  obtain ⟨t,_,hv⟩ := expr_sound hr envOK
  exact ⟨⟨t,value r env⟩,hv⟩

private def termCertificate (p : Program) (g : Graph) (ctx : Context) (pc : Nat) :
    (t : Term) → Option (Evidence (∀ env, Holds ctx env → NumericalTerm p g env pc t))
  | .create .. => creation p g ctx pc
  | .replace child _ _ count .. => request p g ctx pc child count
  | .createSized .. | .impossible => none
  | .edges _ | .ret _ | .present .. => some ⟨fun _ _ => True.intro⟩

private def checkNumbers (p : Program) (g : Graph) (ctx : Context) (pc : Nat) (b : Block) :
    Option (Evidence (∀ env, Holds ctx env → p.blocks[pc]? = some b →
      (∀ i, (pc,i) ∈ p.scalarEvals → DefinedAt g env i) ∧
      (∀ key dst, .setExtent key dst ∈ b.ops → ∃ i, g.extents.lookup key = some i ∧ DefinedAt g env i) ∧
      NumericalTerm p g env pc b.term)) := do
  let term ← termCertificate p g ctx pc b.term
  if validated : siteChecks p g ctx pc b then
    return ⟨fun env ok _ => by
      obtain ⟨sites,sets⟩ := Bool.and_eq_true_iff.mp validated
      refine ⟨?_,?_,term.proof env ok⟩
      · intro i site
        have h := List.all_eq_true.mp sites (pc,i) site
        exact isSome_defined (by simpa using h) ok
      · intro key dst member
        have h := List.all_eq_true.mp sets (.setExtent key dst) member
        cases hk : g.extents.lookup key with
        | none => simp [hk] at h
        | some i => exact ⟨i,rfl,isSome_defined (by simpa [hk] using h) ok⟩⟩
  else none

private def storeType (g : Graph) (field : Nat) : Option Ty :=
  if g.results.any (·.2.1 == field) then some g.size else (g.expected.lookup field).map Prod.fst

private def recordEffect (p : Program) (g : Graph) (ctx : Context)
    (s : Snapshot) (e : Effect) : Option Snapshot := do
  let next ← apply p s.store e
  let root ← p.shape
  let mut result := {s with store := next}
  match e with
  | .scalarLoad f id =>
    -- The demanded value version must be the one held by the live package
    -- field. Equal source identifiers or reuse of the field ordinal are insufficient.
    guard (s.fields.lookup f == some id)
  | .scalarStore f id =>
    let ty ← storeType g f
    let n ← g.terms[id]?
    guard (n.ty == ty)
    let _ ← expr g ctx id
    result := {result with fields := (f,id) :: s.fields.filter (·.1 != f)}
  | .move src dst =>
    guard (src != root.parent && dst != root.parent)
    let size ← s.sizes.lookup src
    result := {result with sizes := (dst,size) :: s.sizes.filter (fun v => v.1 != src && v.1 != dst)}
  | .destroy src _ =>
    result := {result with
      sizes := s.sizes.filter (·.1 != src)
      fields := if src == root.parent then [] else s.fields}
  | .borrow .. | .finish _ | .access .. => pure ()
  | .alloc _ | .initialize _ | .setExtent .. | .bindView .. | .park _ | .resume _ => none
  return result

private def checkSeal (g : Graph) (ctx : Context) (s : Snapshot) : Option Unit := do
  for (child,f,width) in g.results do
    let n ← expr g ctx (← s.fields.lookup f)
    let bytes ← expr g ctx (← s.sizes.lookup child)
    guard (equalRows ctx (n.map ((width:Int)*·)) bytes)
  for (f,_,v) in g.expected do
    let actual ← expr g ctx (← s.fields.lookup f)
    guard (equalRows ctx actual (constant g.atoms.length v))

private def constructDests (p : Program) (g : Graph) (pc : Nat) (ctx : Context)
    (prior : List Nat) (s : Snapshot) (term : Term) : Option (List Pending) := do
  match term with
  | .ret r =>
    guard (CRust.ResourceCFG.close p s.store r)
    if let .package _ := r then checkSeal g ctx s
    return []
  | .create dst .. =>
    let (id,_) ← p.scalarCreations.lookup pc
    let [success,failure] ← successors p s.store term | none
    let old := s.sizes.filter (·.1 != dst)
    let yes := {s with store := success.store, sizes := (dst,id)::old}
    let no := {s with store := failure.store, sizes := old}
    return [(success.pc,ctx,prior,some yes),(failure.pc,ctx,prior,some no)]
  | .present .. =>
    return (← successors p s.store term).map
      (fun f => (f.pc,ctx,prior,some {s with store := f.store}))
  | .impossible | .createSized .. | .replace .. | .edges _ => none

private def stepContinue (p : Program) (g : Graph) (pc : Nat) (ctx : Context)
    (prior : List Nat) (entry : Option Snapshot) (b : Block) : Option (List Pending) := do
  let frame ← match entry with
    | none => pure none
    | some s => some <$> b.ops.foldlM (recordEffect p g ctx) s
  if let some row := p.scalarBranches.lookup pc then
    return ← branch p g ctx (pc :: prior) frame row
  if let .edges _ := b.term then none
  if let some s := frame then return ← constructDests p g pc ctx (pc :: prior) s b.term
  return (dests b.term).eraseDups.map (fun d => (d,ctx,pc :: prior,none))

private def step (p : Program) (g : Graph) (path : Pending) : Option (List Pending) := do
  let (pc,ctx,prior,entry) := path
  if prior.contains pc || ctx.length > 96 then none
  let b ← p.blocks[pc]?
  let _ ← checkNumbers p g ctx pc b
  stepContinue p g pc ctx prior entry b

theorem step_continue_of_ok {pc : Nat} {ctx : Context} {prior : List Nat} {entry : Option Snapshot}
    (ok : step p g (pc,ctx,prior,entry) = some next) :
    ∃ b, p.blocks[pc]? = some b ∧ stepContinue p g pc ctx prior entry b = some next := by
  cases hb : p.blocks[pc]? with
  | none => simp [step,hb] at ok
  | some b =>
    refine ⟨b,rfl,?_⟩
    cases checked : checkNumbers p g ctx pc b with
    | none => simp [step,hb,checked] at ok
    | some evidence =>
      simp [step,hb,checked] at ok
      exact ok.2

theorem step_numerical {pc : Nat} {ctx : Context} {prior : List Nat} {entry : Option Snapshot}
    (ok : step p g (pc,ctx,prior,entry) = some next) (envOK : Holds ctx env) :
    NumericalAt p g env pc := by
  intro b hb
  cases h : checkNumbers p g ctx pc b with
  | none =>
    simp [step,hb,h] at ok
  | some cert => exact cert.proof env envOK hb

-- Mutation metadata denotes a machine integer captured at an arithmetic use.
-- A symbol with an undefined definition has no numerical interpretation.
def concreteToken (g : Graph) (env : Nat → Int) (k : Slot) : Option Int := do
  let id ← g.extents.lookup k
  return (← concreteExpr g env id).z

private theorem read_form (h : readNode g index ty op args = some n) :
    n.op = op ∧ (n.op = "field" → n.args = []) := by
  unfold readNode at h
  split at h
  all_goals simp only [Bind.bind,Option.bind_eq_some,Option.pure_def,pure,Option.some.injEq] at h
  all_goals repeat first | obtain ⟨_,_,h⟩ := h
  case h_1 => exact ⟨rfl,by rintro h; first | contradiction | rfl⟩
  case h_2 => exact ⟨rfl,fun x => (show "invariant" ≠ "field" by decide) x |>.elim⟩
  case h_3 => exact ⟨rfl,by rintro h; first | contradiction | rfl⟩
  case h_4 =>
    simp [Option.bind_eq_some] at h
    obtain ⟨_,_,rfl⟩ := h
    exact ⟨rfl,fun _ => rfl⟩
  case h_5 =>
    have notField : op ≠ "field" := by
      intro contra
      subst op
      simp_all [guard,failure]
    split at h
    · obtain ⟨_,_,h⟩ := Option.bind_eq_some.mp h
      split at h
      all_goals obtain ⟨_,_,eq⟩ := Option.bind_eq_some.mp h
      all_goals cases Option.some.inj eq
      all_goals exact ⟨rfl,fun x => (notField x).elim⟩
    · simp at h
      subst n
      exact ⟨rfl,fun x => (notField x).elim⟩

private def FieldsComplete (g : Graph) := ∀ i n, g.terms[i]? = some n → n.op = "field" →
    i ∈ g.atoms ∧ n.args = []
private theorem fields_step (old : FieldsComplete g) (accepted : readDecl p ws g line = some out) :
    FieldsComplete out := by
  unfold readDecl at accepted
  split at accepted
  all_goals try simp only [Bind.bind,Option.bind_eq_some,Option.pure_def,pure,Option.some.injEq] at accepted
  case h_1 => obtain ⟨_,_,_,_,_,_,_,_,rfl⟩ := accepted; exact old
  case h_2 => obtain ⟨_,_,_,_,_,_,_,_,_,_,rfl⟩ := accepted; exact old
  case h_3 => obtain ⟨_,_,_,_,_,_,rfl⟩ := accepted; exact old
  case h_4 => obtain ⟨_,_,_,_,_,_,rfl⟩ := accepted; exact old
  case h_6 => contradiction
  case h_5 i t op args =>
    obtain ⟨idx,_,_,guarded,ty,_,n,node,res⟩ := accepted
    have equal : g.terms.size = idx := by
      apply Classical.byContradiction; intro neg
      simp [guard,neg] at guarded
    subst idx
    obtain ⟨tag,length⟩ := read_form node
    by_cases active : ["param","field"].contains op = true
    · simp only [if_pos active,Option.bind_eq_some,Option.some.injEq] at res
      obtain ⟨_,_,_,rfl,rfl⟩ := res
      intro i v found field
      change (g.terms.push n)[i]? = some v at found
      rw [Array.getElem?_push] at found
      split at found
      · cases Option.some.inj found
        exact ⟨by simp_all,length field⟩
      · obtain ⟨mem,empty⟩ := old i v found field
        exact ⟨List.mem_append_left _ mem,empty⟩
    · simp only [if_neg active,Option.bind_eq_some,Option.some.injEq] at res
      obtain ⟨_,rfl,rfl⟩ := res
      intro i v found field
      change (g.terms.push n)[i]? = some v at found
      rw [Array.getElem?_push] at found
      split at found
      · cases Option.some.inj found
        simp_all
      · exact old i v found field
private theorem foldFields (entries : List (List String)) (old : FieldsComplete g)
    (accepted : entries.foldlM (readDecl p ws) g = some out) : FieldsComplete out := by
  induction entries generalizing g with
  | nil => simp [List.foldlM] at accepted; subst out; exact old
  | cons row rest ih =>
    cases h : readDecl p ws g row with
    | none => simp [List.foldlM,h] at accepted
    | some next => exact ih (fields_step old h) (by simpa [List.foldlM,h] using accepted)

private theorem parsed_fields (h : parse p = some out) : FieldsComplete out := by
  unfold parse at h
  split at h
  all_goals try contradiction
  simp only [Bind.bind,Option.bind_eq_some,Option.pure_def,pure,Option.some.injEq] at h
  obtain ⟨_,_,ws,_,sz,_,width,_,_,_,g,folded,rest⟩ := h
  have gone : g = out := by
    split at rest <;> simp only [Option.bind_eq_some,Option.some.injEq] at rest <;> obtain ⟨_,_,_,_,eq⟩ := rest <;> exact eq
  subst out
  apply foldFields _ _ folded
  simp [FieldsComplete]

private def relationOK (g : Graph) (r : ExtentRelation) (_ : PUnit) : Option (ForInStep PUnit) := do
  let t ← g.extents.lookup r.initialToken
  let n ← g.terms[t]?
  guard (n.op == "field" && n.payload == (r.metadata:Int))
  return .yield .unit

private theorem relations_ok {g : Graph} {rs : List ExtentRelation}
    (ok : forIn rs PUnit.unit (relationOK g) = some x) :
    ∀ r ∈ rs, ∃ t n, g.extents.lookup r.initialToken = some t ∧ g.terms[t]? = some n ∧ n.op = "field" := by
  induction rs with
  | nil => simp
  | cons r rs ih =>
    rw [List.forIn_cons] at ok
    obtain ⟨step,one,rest⟩ := Option.bind_eq_some.mp ok
    simp only [relationOK,Bind.bind,Option.bind_eq_some,Option.pure_def,pure,Option.some.injEq] at one
    obtain ⟨t,found,n,node,_,guarded,rfl⟩ := one
    have field : n.op = "field" := by
      apply Classical.byContradiction; intro neg
      simp [guard,neg] at guarded
    intro q hq
    rcases List.mem_cons.mp hq with rfl | tail
    · exact ⟨t,n,found,node,field⟩
    · exact ih rest _ tail

private theorem parsed_relations (h : parse p = some out) :
    ∀ r ∈ p.relations, ∃ t n, out.extents.lookup r.initialToken = some t ∧ out.terms[t]? = some n ∧ n.op = "field" := by
  unfold parse at h
  split at h
  all_goals try contradiction
  simp only [Bind.bind,Option.bind_eq_some,Option.pure_def,pure,Option.some.injEq] at h
  obtain ⟨_,_,ws,_,sz,_,width,_,_,_,g,folded,rest⟩ := h
  split at rest <;> simp only [Option.bind_eq_some,Option.some.injEq] at rest <;>
    obtain ⟨_,_,_,loop,rfl⟩ := rest <;> exact relations_ok loop

theorem parsed_initial_tokens (parsed : parse p = some g) (admitted : AdmittedInputs g env) :
    ∀ r ∈ p.relations, (concreteToken g env r.initialToken).isSome := by
  intro r hr
  obtain ⟨i,n,extent,node,tag⟩ := parsed_relations parsed r hr
  obtain ⟨mem,empty⟩ := parsed_fields parsed i n node tag
  obtain ⟨inside,low,high,_⟩ := admitted i mem
  have eq : g.terms[i]! = n := by simpa [getElem!_pos,inside] using node
  rw [eq] at low high
  have bound := List.idxOf_lt_length mem
  have formOk : form g i n = some (.input (g.atoms.idxOf i)) := by simp [form,tag,empty,bound,guard]
  have evaluated : concreteExpr g env i = some ⟨n.ty,env (g.atoms.idxOf i)⟩ := by
    rw [concreteExpr]
    simp [node,formOk,compute,checked,fits,low,high]
  simp [concreteToken,extent,evaluated]

theorem setExtent_concrete {pc key dst : Nat} {b : Block}
    (arithmetic : NumericalAt p g env pc) (atBlock : p.blocks[pc]? = some b)
    (operation : .setExtent key dst ∈ b.ops) (symbol : p.slots[key]? = some .symbol)
    (run : apply p s (.setExtent key dst) = some next) (inside : dst < s.length) :
    ∃ id v, g.extents.lookup key = some id ∧ concreteExpr g env id = some v ∧
      metadataValue (concreteToken g env) next dst = some v.z ∧
      (∀ j, j ≠ dst → next[j]? = s[j]?) := by
  obtain ⟨id,lookup,v,evaluated⟩ := (arithmetic b atBlock).2.1 key dst operation
  have captured : token p s key = some key := by simp [token,symbol]
  obtain ⟨value,unchanged⟩ := setExtent_value (d := concreteToken g env) run inside captured
  exact ⟨id,v,lookup,evaluated,by simpa [concreteToken,lookup,evaluated] using value,unchanged⟩

theorem replacement_concrete_counts {pc child tmp allocator key yes no : Nat} {b : Block}
    (arithmetic : NumericalAt p g env pc) (atBlock : p.blocks[pc]? = some b)
    (term : b.term = .replace child tmp allocator key yes no) (symbol : p.slots[key]? = some .symbol)
    (run : replacement p s child tmp allocator key = some (fresh,failed)) :
    ∃ requestId countId rel width n bytes,
      p.scalarRequests.lookup pc = some requestId ∧ g.extents.lookup key = some countId ∧
      p.relations.find? (·.child == child) = some rel ∧ g.fields.lookup rel.metadata = some width ∧
      concreteExpr g env requestId = some ⟨g.size,bytes⟩ ∧ concreteExpr g env countId = some ⟨g.size,n⟩ ∧
      countValue (concreteToken g env) fresh tmp = some n ∧ countValue (concreteToken g env) fresh child = none ∧
      countValue (concreteToken g env) failed child = countValue (concreteToken g env) s child ∧
      0 < n ∧ bytes = (width:Int)*n ∧ 0 < bytes ∧ bytes ≤ upper g.size := by
  have req : ReplacementAt p g env pc child key := by
    simpa [term,NumericalTerm] using (arithmetic b atBlock).2.2
  obtain ⟨requestId,countId,rel,width,n,bytes,requestBound,lookup,relation,unitSize,cn,cb,limits⟩ := req
  have captured : token p s key = some key := by simp [token,symbol]
  obtain ⟨installed,retired,preserved⟩ := replacement_count_values (d := concreteToken g env) run captured
  exact ⟨requestId,countId,rel,width,n,bytes,requestBound,lookup,relation,unitSize,cb,cn,
         by simpa [concreteToken,lookup,cn] using installed,retired,preserved,limits⟩

-- Check the graph vocabulary even for a syntactically present block that
-- path exploration proves unreachable. No untyped scalar edge is admissible.
private def validBlock (p : Program) (g : Graph) (entry : Block × Nat) : Bool := Id.run do
  let (b,pc) := entry
  for e in b.ops do
    match e with
    | .scalarStore f i | .scalarLoad f i =>
      if p.intent != .construct || (storeType g f).isNone ||
         (g.terms[i]?).map (·.ty) != storeType g f then return false
    | _ => pure ()
  if let some row := p.scalarBranches.lookup pc then
    let [_,cmp,l,r,y,n,mask] := row | return false
    let some lt := natural l >>= (g.terms[·]?) | return false
    let some rt := natural r >>= (g.terms[·]?) | return false
    if lt.ty != rt.ty || lt.ty.rank < 3 || (inverse cmp).isEmpty then return false
    for (token,kept) in [(y,mask != "false"),(n,mask != "true")] do
      let some d := natural token | return false
      let some target := p.blocks[d]? | return false
      if !kept then
        let .impossible := target.term | return false
        if !target.ops.isEmpty || p.scalarEvals.any (·.1 == d) then return false
    return true
  match b.term with
  | .create _ (some _) .. =>
    let some (i,_) := p.scalarCreations.lookup pc | return false
    return (g.terms[i]?).any (·.ty == g.size)
  | .create _ none .. | .edges _ | .createSized .. => return false
  | .impossible => return b.ops.isEmpty && !p.scalarEvals.any (·.1 == pc)
  | .replace _ _ _ k .. =>
    let some t := p.scalarRequests.lookup pc >>= (g.terms[·]?) | return false
    return t.ty == g.size && (g.extents.lookup k).isSome
  | _ => return true

-- Bounded proof discovery fails closed when there is pending work at zero fuel.
-- The closure theorem ranges over *all* successors returned by a successful
-- step, including every disequality alternative and allocation-result branch.
def explore (advance : α → Option (List α)) : Nat → List α → Bool
  | 0, pending => pending.isEmpty
  | _+1, [] => true
  | fuel+1, x::xs => (advance x).any fun ys => explore advance fuel (ys ++ xs)

inductive CheckedTree (advance : α → Option (List α)) : α → Prop where
  | node : advance x = some children →
      (∀ y ∈ children, CheckedTree advance y) → CheckedTree advance x

theorem explore_covers (ok : explore advance fuel pending = true) :
    ∀ x ∈ pending, CheckedTree advance x := by
  induction fuel generalizing pending with
  | zero =>
    simp [explore] at ok
    simp [ok]
  | succ fuel ih =>
    cases pending with
    | nil => simp
    | cons x xs =>
      cases h : advance x with
      | none => simp [explore,h] at ok
      | some ys =>
        have tail := ih (pending := ys ++ xs) (by simpa [explore,h] using ok)
        intro y member
        rcases List.mem_cons.mp member with rfl | rest
        · exact .node h (fun k inside => tail k (List.mem_append_left _ inside))
        · exact tail _ (List.mem_append_right _ rest)

def verify (p : Program) : Option Unit := do
  let g ← parse p
  guard (p.blocks.zipIdx.all (projectedBlock p) && p.blocks.zipIdx.all (validBlock p g) &&
         p.scalarEvals.all (fun (_,i) => i < g.terms.size))
  guard (explore (step p g) 8192 [(0,initialConstraints g,[],entryFrame p)])

private theorem verified_projection (ok : verify p = some ()) (block : p.blocks[pc]? = some b) :
    projectedBlock p (b,pc) = true := by
  cases parsed : parse p with
  | none => simp [verify,parsed] at ok
  | some g =>
    have all : p.blocks.zipIdx.all (projectedBlock p) = true := by
      by_cases good : p.blocks.zipIdx.all (projectedBlock p) = true
      · exact good
      · simp [verify,parsed,good,guard,Option.bind] at ok
    exact List.all_eq_true.mp all _ (List.mk_mem_zipIdx_iff_getElem?.mpr block)

theorem verified_path_tree (ok : verify p = some ()) :
    ∃ g, parse p = some g ∧ CheckedTree (step p g) (0,initialConstraints g,[],entryFrame p) := by
  cases h : parse p with
  | none => simp [verify,h] at ok
  | some g =>
    refine ⟨g,rfl,?_⟩
    have checks : explore (step p g) 8192 [(0,initialConstraints g,[],entryFrame p)] = true := by
      apply Classical.byContradiction
      intro hn
      simp [verify,h,hn,guard] at ok
      split at ok <;> contradiction
    exact explore_covers checks _ (by simp)


-- Concrete metadata contains machine values; a term identifier is never an allocation identity.
structure NumericSnapshot where
  store : Store
  sizes : List (Slot × Int) := []
  fields : List (Nat × Int) := []

inductive TableRep (d : Nat → Option Int) : List (Nat × Nat) → List (Nat × Int) → Prop
  | nil : TableRep d [] []
  | cons {x y xs ys} : (x.1 = y.1 ∧ d x.2 = some y.2) →
      TableRep d xs ys → TableRep d (x::xs) (y::ys)

def SnapshotRep (d : Nat → Option Int) (s : Snapshot) (c : NumericSnapshot) :=
  s.store = c.store ∧ TableRep d s.sizes c.sizes ∧ TableRep d s.fields c.fields

private theorem table_lookup {id k : Nat} {a c} (h : TableRep d a c)
    (read : a.lookup k = some id) :
    ∃ z, c.lookup k = some z ∧ d id = some z := by
  induction h with
  | nil => simp at read
  | @cons x y _ _ head _ ih =>
    obtain ⟨eq, val⟩ := head
    rcases x with ⟨a,b⟩
    rcases y with ⟨f,v⟩
    simp only at eq val
    subst f
    by_cases test : k = a
    · simp [test] at read ⊢
      subst id
      exact val
    · simpa [List.lookup_cons,show (k == a) = false by simpa using test] using ih (by simpa [List.lookup_cons,show (k == a) = false by simpa using test] using read)

private theorem table_filter {a c} (h : TableRep d a c) (keep : Nat → Bool) :
    TableRep d (a.filter fun x => keep x.1) (c.filter fun x => keep x.1) := by
  induction h with
  | nil => exact .nil
  | @cons x y _ _ head _ ih =>
    cases e : keep x.1 with
    | false => simpa [List.filter_cons,e,← head.1] using ih
    | true => simpa [List.filter_cons,e,← head.1] using TableRep.cons head ih

-- An undefined RHS or a stale field load makes this concrete evaluation fail.
def concreteEffect (p : Program) (d : Nat → Option Int) (s : NumericSnapshot)
    (e : Effect) : Option NumericSnapshot := do
  let next ← apply p s.store e
  let root ← p.shape
  let mut r := {s with store := next}
  match e with
  | .scalarLoad f id =>
    let actual ← s.fields.lookup f
    let expected ← d id
    guard (actual == expected)
  | .scalarStore f id =>
    let val ← d id
    r := {r with fields := (f,val) :: s.fields.filter (·.1 != f)}
  | .move src dst =>
    let bytes ← s.sizes.lookup src
    r := {r with sizes := (dst,bytes) :: s.sizes.filter (fun t => t.1 != src && t.1 != dst)}
  | .destroy src _ =>
    r := {r with sizes := s.sizes.filter (·.1 != src),
                 fields := if src == root.parent then [] else s.fields}
  | .borrow .. | .finish _ | .access .. => pure ()
  | _ => none
  return r

theorem entry_snapshot_rep (d : Nat → Option Int) :
    SnapshotRep d {store := initialStore p} {store := initialStore p} :=
  ⟨rfl,.nil,.nil⟩

-- The expression lemma is a separate premise here. It must establish definedness
-- for all represented inputs before this local refinement can be used end to end.
theorem recordEffect_simulates {p g ctx s c e next} (rep : SnapshotRep d s c)
    (rhs : ∀ id row, expr g ctx id = some row → ∃ z, d id = some z)
    (checked : recordEffect p g ctx s e = some next) :
    ∃ out, concreteEffect p d c e = some out ∧ SnapshotRep d next out := by
  obtain ⟨stores,sizes,fields⟩ := rep
  cases prim : apply p s.store e with
  | none => simp [recordEffect,prim] at checked
  | some t =>
    cases shape : p.shape with
    | none => simp [recordEffect,prim,shape] at checked
    | some root =>
      cases e <;> try (solve | simp [recordEffect,prim,shape] at checked)
      all_goals try (solve | simp [recordEffect,prim,shape] at checked
                             subst next
                             exact ⟨{c with store := t},by simp [concreteEffect,← stores,prim,shape],rfl,sizes,fields⟩)
      case move src dst =>
        by_cases allowed : src ≠ root.parent ∧ dst ≠ root.parent
        · cases lookup : s.sizes.lookup src with
          | none => simp [recordEffect,guard,failure,Option.bind,prim,shape,allowed,lookup] at checked
          | some id =>
            obtain ⟨v,hv,hd⟩ := table_lookup sizes lookup
            simp [recordEffect,guard,failure,Option.bind,prim,shape,allowed,lookup] at checked
            subst next
            refine ⟨{c with store := t, sizes := (dst,v) :: c.sizes.filter (fun x => x.1 != src && x.1 != dst)},by simp [concreteEffect,← stores,prim,shape,hv],rfl,?_,fields⟩
            exact .cons ⟨rfl,hd⟩ (table_filter sizes (fun k => k != src && k != dst))
        · simp [recordEffect,guard,failure,Option.bind,prim,shape,allowed] at checked
      case destroy src via =>
        simp [recordEffect,prim,shape] at checked
        subst next
        refine ⟨{store := t, sizes := c.sizes.filter (·.1 != src), fields := if src == root.parent then [] else c.fields},by simp [concreteEffect,← stores,prim,shape],rfl,table_filter sizes (· != src),?_⟩
        by_cases h : src = root.parent
        · simpa [h] using (TableRep.nil (d := d))
        · simpa [h] using fields
      case scalarLoad f id =>
        by_cases test : s.fields.lookup f = some id
        · obtain ⟨z,actual,val⟩ := table_lookup fields test
          simp [recordEffect,guard,failure,Option.bind,prim,shape,test] at checked
          subst next
          exact ⟨{c with store := t},by simp [concreteEffect,guard,← stores,prim,shape,actual,val],rfl,sizes,fields⟩
        · simp [recordEffect,guard,failure,Option.bind,prim,shape,test] at checked
      case scalarStore f id =>
        cases h1 : storeType g f with
        | none => simp [recordEffect,guard,failure,Option.bind,prim,shape,h1] at checked
        | some ty =>
          cases h2 : g.terms[id]? with
          | none => simp [recordEffect,guard,failure,Option.bind,prim,shape,h1,h2] at checked
          | some node =>
            by_cases h3 : (node.ty == ty) = true
            · cases h4 : expr g ctx id with
              | none => simp [recordEffect,guard,failure,Option.bind,prim,shape,h1,h2,h3,h4] at checked
              | some row =>
                obtain ⟨z,defined⟩ := rhs id row h4
                simp [recordEffect,guard,failure,Option.bind,prim,shape,h1,h2,h3,h4] at checked
                subst next
                refine ⟨{c with store := t, fields := (f,z) :: c.fields.filter (·.1 != f)},by simp [concreteEffect,← stores,prim,shape,defined],rfl,sizes,?_⟩
                exact .cons ⟨rfl,defined⟩ (table_filter fields (· != f))
            · simp [recordEffect,guard,failure,Option.bind,prim,shape,h1,h2,h3] at checked

theorem recordEffects_simulates {p g ctx s c next} {ops : List Effect} (rep : SnapshotRep d s c)
    (rhs : ∀ id row, expr g ctx id = some row → ∃ z, d id = some z)
    (checked : ops.foldlM (recordEffect p g ctx) s = some next) :
    ∃ out, ops.foldlM (concreteEffect p d) c = some out ∧ SnapshotRep d next out := by
  induction ops generalizing s c with
  | nil =>
    simp at checked
    exact ⟨c,rfl,checked ▸ rep⟩
  | cons e rest ih =>
    cases h : recordEffect p g ctx s e with
    | none => simp [List.foldlM_cons,h] at checked
    | some s' =>
      obtain ⟨c',effect,rel⟩ := recordEffect_simulates rep rhs h
      obtain ⟨out,run,preserved⟩ := ih rel (by simpa [List.foldlM_cons,h] using checked)
      exact ⟨out,by simpa [List.foldlM_cons,effect] using run,preserved⟩

private theorem each_yield {test : α → Option (ForInStep PUnit)} {xs : List α}
    (noStop : ∀ x, test x ≠ some (.done .unit))
    (ok : forIn xs PUnit.unit (fun x _ => test x) = some .unit) :
    ∀ x ∈ xs, test x = some (.yield .unit) := by
  induction xs with
  | nil => simp
  | cons a xs ih =>
    rw [List.forIn_cons] at ok
    cases ea : test a with
    | none => simp [ea] at ok
    | some res =>
      cases res with
      | done v => exact False.elim (noStop a ea)
      | yield v =>
        simp [ea] at ok
        intro x member
        rcases List.mem_cons.mp member with rfl | m
        · exact ea
        · exact ih ok _ m

-- No numerical postcondition is assumed in the representation of the package.
def NumericSeal (g : Graph) (c : NumericSnapshot) : Prop :=
  (∀ ch f width, (ch,f,width) ∈ g.results →
    ∃ n bytes, c.fields.lookup f = some n ∧ c.sizes.lookup ch = some bytes ∧
               bytes = (width:Int) * n) ∧
  (∀ f ty z, (f,ty,z) ∈ g.expected → c.fields.lookup f = some z)

theorem seal_simulates (rep : SnapshotRep d s c) (envOK : Holds ctx env)
    (rhs : ∀ id row, expr g ctx id = some row → d id = some (value row env))
    (ok : checkSeal g ctx s = some ()) : NumericSeal g c := by
  let childCheck := fun (x : Nat × Nat × Nat) => do
    let i ← s.fields.lookup x.2.1
    let n ← expr g ctx i
    let j ← s.sizes.lookup x.1
    let bytes ← expr g ctx j
    guard (equalRows ctx (n.map ((x.2.2:Int)*·)) bytes)
    pure (ForInStep.yield PUnit.unit)
  let fieldCheck := fun (x : Nat × Ty × Int) => do
    let j ← s.fields.lookup x.1
    let r ← expr g ctx j
    guard (equalRows ctx r (constant g.atoms.length x.2.2))
    pure (ForInStep.yield PUnit.unit)
  change ((forIn g.results PUnit.unit fun x _ => childCheck x).bind fun _ =>
    (forIn g.expected PUnit.unit fun x _ => fieldCheck x).bind fun _ => some ()) = some () at ok
  obtain ⟨_,cs,rest⟩ := Option.bind_eq_some.mp ok
  obtain ⟨_,fs,_⟩ := Option.bind_eq_some.mp rest
  have noChildStop : ∀ x, childCheck x ≠ some (.done .unit) := by
    intro x h
    simp [childCheck,bind,Option.bind_eq_some,guard] at h
  have noFieldStop : ∀ x, fieldCheck x ≠ some (.done .unit) := by
    intro x h
    simp [fieldCheck,bind,Option.bind_eq_some,guard] at h
  constructor
  · intro ch f width m
    have ran := each_yield noChildStop cs (ch,f,width) m
    simp [childCheck,bind,Option.bind_eq_some,guard] at ran
    obtain ⟨i,hi,n,hn,j,hj,b,hb,eq⟩ := ran
    obtain ⟨v,hv,hd⟩ := table_lookup rep.2.2 hi
    obtain ⟨w,hw,he⟩ := table_lookup rep.2.1 hj
    have hn' := rhs i n hn
    have hb' := rhs j b hb
    rw [hd] at hn'
    rw [he] at hb'
    refine ⟨v,w,hv,hw,?_⟩
    rw [Option.some.inj hn', Option.some.inj hb']
    apply (equalRows_sound eq envOK).symm.trans
    exact Affine.dot_scale n width _
  · intro f ty z m
    have ran := each_yield noFieldStop fs (f,ty,z) m
    simp [fieldCheck,bind,Option.bind_eq_some,guard] at ran
    obtain ⟨j,hj,r,hr,eq⟩ := ran
    obtain ⟨v,hv,hd⟩ := table_lookup rep.2.2 hj
    have hv' := rhs j r hr
    rw [hd] at hv'
    simpa [Option.some.inj hv',equalRows_sound eq envOK,value_constant] using hv

def concreteDests (p : Program) (d : Nat → Option Int) (pc : Nat)
    (c : NumericSnapshot) (term : Term) : Option (List (Nat × NumericSnapshot)) := do
  match term with
  | .ret r => guard (CRust.ResourceCFG.close p c.store r); return []
  | .create dst .. =>
    let (id,_) ← p.scalarCreations.lookup pc
    let bytes ← d id
    let [yes,no] ← successors p c.store term | none
    let retained := c.sizes.filter (·.1 != dst)
    return [(yes.pc,{c with store := yes.store,sizes := (dst,bytes)::retained}),
            (no.pc,{c with store := no.store,sizes := retained})]
  | .present .. =>
    return (← successors p c.store term).map (fun f => (f.pc,{c with store := f.store}))
  | _ => none

theorem concreteDests_simulates {p g pc ctx prior s c term children}
    (rep : SnapshotRep d s c) (envOK : Holds ctx env)
    (rhs : ∀ id row, expr g ctx id = some row → d id = some (value row env))
    (created : ∀ dst fam yes no, term = .create dst fam yes no →
      ∀ id policy, p.scalarCreations.lookup pc = some (id,policy) → ∃ z, d id = some z)
    (h : constructDests p g pc ctx prior s term = some children) :
    (∀ parent, term = .ret (.package parent) → NumericSeal g c) ∧
    ∃ ys, concreteDests p d pc c term = some ys ∧
      ∀ y ∈ ys, ∃ t, (y.1,ctx,prior,some t) ∈ children ∧ SnapshotRep d t y.2 := by
  obtain ⟨store,sizes,fields⟩ := rep
  cases term <;> try (solve | simp [constructDests] at h)
  case ret e =>
    by_cases closed : CRust.ResourceCFG.close p s.store e
    · constructor
      · intro parent same
        cases same
        have ran : checkSeal g ctx s = some () := by
          cases closedResult : checkSeal g ctx s <;> simp_all [constructDests,closed,guard]
        exact seal_simulates ⟨store,sizes,fields⟩ envOK rhs ran
      · exact ⟨[],by simp [concreteDests,← store,closed,guard],by simp⟩
    · simp [constructDests,closed,guard,failure,Option.bind] at h
  case create dst fam yes no =>
    rcases inf : p.scalarCreations.lookup pc with _ | ⟨id,policy⟩
    · simp [constructDests,inf] at h
    obtain ⟨z,hd⟩ := created _ _ _ _ rfl _ _ inf
    cases sh : successors p s.store (.create dst fam yes no) with
    | none => simp [constructDests,inf,sh] at h
    | some fs =>
      rcases fs with _ | ⟨a,bs⟩
      · simp [constructDests,inf,sh] at h
      rcases bs with _ | ⟨b,rest⟩
      · simp [constructDests,inf,sh] at h
      cases rest with
      | cons => simp [constructDests,inf,sh] at h
      | nil =>
        simp [constructDests,inf,sh] at h
        subst children
        refine ⟨by simp,[(a.pc,{c with store := a.store, sizes := (dst,z)::c.sizes.filter (·.1 != dst)}),(b.pc,{c with store := b.store,sizes := c.sizes.filter (·.1 != dst)})],?_,?_⟩
        · simp [concreteDests,← store,inf,hd,sh]
        · intro y mem
          simp only [List.mem_cons,List.not_mem_nil,or_false] at mem
          rcases mem with rfl | rfl
          · refine ⟨_,List.Mem.head _,rfl,?_,fields⟩
            exact .cons ⟨rfl,hd⟩ (table_filter sizes (· != dst))
          · exact ⟨_,List.Mem.tail _ (List.Mem.head _),rfl,table_filter sizes (· != dst),fields⟩
  case present slot yes no =>
    cases sh : successors p s.store (.present slot yes no) with
    | none => simp [constructDests,sh] at h
    | some fs =>
      simp [constructDests,sh] at h
      subst children
      refine ⟨by simp,fs.map (fun f => (f.pc,{c with store := f.store})),?_,?_⟩
      · simp only [concreteDests,← store,sh,Option.bind_some] <;> rfl
      · intro y mem
        obtain ⟨fact,hf,rfl⟩ := List.mem_map.mp mem
        exact ⟨_,List.mem_map.mpr ⟨fact,hf,rfl⟩,rfl,sizes,fields⟩

-- Execution of the arithmetic projection uses concrete integers and original
-- scalar destinations. Constructor frames additionally execute ownership
-- transfers and store actual allocation sizes and field values.
abbrev MachineState := Nat × Option NumericSnapshot
abbrev MachineResult := Option NumericSnapshot × List MachineState

def machineValue (g : Graph) (env : Nat → Int) (id : Nat) :=
  (concreteExpr g env id).map Val.z

def machineEntry (p : Program) : MachineState :=
  (0,if p.intent == .construct then some {store := initialStore p} else none)

private def machineDests (p : Program) (g : Graph) (env : Nat → Int) (pc : Nat)
    (post : Option NumericSnapshot) (b : Block) : Option (List MachineState) := do
  if let some row := p.scalarBranches.lookup pc then
    return [(← concreteBranch g env row,post)]
  if let .edges _ := b.term then none
  if let some s := post then
    return (← concreteDests p (machineValue g env) pc s b.term).map fun (d,t) => (d,some t)
  return (dests b.term).eraseDups.map (fun d => (d,none))

def machineStep (p : Program) (g : Graph) (env : Nat → Int) (state : MachineState) :
    Option MachineResult := do
  let (pc,entry) := state
  let b ← p.blocks[pc]?
  let post ← match entry with
    | none => pure none
    | some s => some <$> b.ops.foldlM (concreteEffect p (machineValue g env)) s
  return (post,← machineDests p g env pc post b)

inductive MachineReach (p : Program) (g : Graph) (env : Nat → Int) : MachineState → Prop
  | start : MachineReach p g env (machineEntry p)
  | next : MachineReach p g env state → machineStep p g env state = some (post,ys) →
      y ∈ ys → MachineReach p g env y

private inductive Frames (p : Program) (d : Nat → Option Int) :
    Option Snapshot → Option NumericSnapshot → Prop
  | absent : p.intent ≠ .construct → Frames p d none none
  | present : SnapshotRep d s c → Frames p d (some s) (some c)

def ReturnedInvariant (p : Program) (g : Graph) (pc : Nat) (post : Option NumericSnapshot) : Prop :=
  p.intent = .construct → p.scalarBranches.lookup pc = none →
    ∀ b parent, p.blocks[pc]? = some b → b.term = .ret (.package parent) →
      ∃ c, post = some c ∧ NumericSeal g c

private def Covers (p : Program) (g : Graph) (env : Nat → Int)
    (children : List Pending) (ys : List MachineState) : Prop :=
  ∀ y ∈ ys, ∃ ctx prior frame, (y.1,ctx,prior,frame) ∈ children ∧
                         Holds ctx env ∧ Frames p (machineValue g env) frame y.2

private theorem machineValue_of_expr {id : Nat} (h : expr g ctx id = some row) (sat : Holds ctx env) :
    machineValue g env id = some (value row env) := by
  obtain ⟨_,_,v⟩ := expr_sound h sat
  simp [machineValue,v]

private theorem creation_defined {id pc : Nat} {b : Block}
    (numbers : NumericalAt p g env pc) (block : p.blocks[pc]? = some b)
    (isCreate : b.term = .create dst fam yes no)
    (lookup : p.scalarCreations.lookup pc = some (id,policy)) :
    ∃ z, machineValue g env id = some z := by
  have n := (numbers b block).2.2
  rw [isCreate] at n
  obtain ⟨_,_,z,ref,eval,_⟩ := n
  rw [lookup] at ref
  cases ref
  exact ⟨z,by simp [machineValue,eval]⟩

private theorem dests_simulate (block : p.blocks[pc]? = some b)
    (numbers : NumericalAt p g env pc) (sat : Holds ctx env)
    (rep : Frames p (machineValue g env) frame post)
    (ok : (do
      if let some row := p.scalarBranches.lookup pc then
        return ← branch p g ctx prior frame row
      if let .edges _ := b.term then none
      if let some s := frame then return ← constructDests p g pc ctx prior s b.term
      return (dests b.term).eraseDups.map (fun d => (d,ctx,prior,none))) = some children) :
    ReturnedInvariant p g pc post ∧
      ∃ ys, machineDests p g env pc post b = some ys ∧ Covers p g env children ys := by
  cases row : p.scalarBranches.lookup pc with
  | some cond =>
    have ran : branch p g ctx prior frame cond = some children := by simpa [row] using ok
    obtain ⟨dest,path,h,mem,valid⟩ := concrete_branch_covered ran sat
    refine ⟨by intro _ missing; simp [row] at missing,[(dest,post)],by simp [machineDests,row,h],?_⟩
    intro y member
    rcases List.mem_singleton.mp member with rfl
    exact ⟨path,prior,frame,mem,valid,rep⟩
  | none =>
    simp only [row] at ok
    have noedges : ∀ ds, b.term ≠ .edges ds := by
      intro ds eq
      simp [row,eq] at ok
    cases rep with
    | absent openMode =>
      have perm : (dests b.term).eraseDups.map (fun d => (d,ctx,prior,(none : Option Snapshot))) = children := by
        cases term : b.term <;> simp_all
      refine ⟨by intro impossible; contradiction,(dests b.term).eraseDups.map (fun d => (d,none)),?_,?_⟩
      · simp only [machineDests,row]
        cases term : b.term <;> simp_all
      · intro y member
        obtain ⟨d,h,rfl⟩ := List.mem_map.mp member
        exact ⟨ctx,prior,none,perm ▸ List.mem_map.mpr ⟨d,h,rfl⟩,sat,.absent openMode⟩
    | @present s c state =>
      have ran : constructDests p g pc ctx prior s b.term = some children := by
        cases term : b.term <;> simp_all
      obtain ⟨sealed,ys,computed,covered⟩ := concreteDests_simulates state sat
        (fun _ _ h => machineValue_of_expr h sat)
        (fun _ _ _ _ ht _ _ found => creation_defined numbers block ht found) ran
      refine ⟨?_,ys.map (fun (d,t) => (d,some t)),?_,?_⟩
      · intro _ _ bb parent hb endBlock
        have eq := Option.some.inj (block.symm.trans hb)
        subst bb
        exact ⟨c,rfl,sealed parent endBlock⟩
      · simp only [machineDests,row]
        cases term : b.term <;> simp_all
      · intro y member
        obtain ⟨⟨d,t⟩,belongs,rfl⟩ := List.mem_map.mp member
        obtain ⟨ss,mem,rel⟩ := covered (d,t) belongs
        exact ⟨ctx,prior,some ss,mem,sat,.present rel⟩

private theorem step_simulates {pc : Nat} {ctx : Context} {prior : List Nat}
    (sat : Holds ctx env) (rep : Frames p (machineValue g env) entry c)
    (ok : step p g (pc,ctx,prior,entry) = some children) :
    NumericalAt p g env pc ∧ ∃ post ys, machineStep p g env (pc,c) = some (post,ys) ∧
      ReturnedInvariant p g pc post ∧ Covers p g env children ys := by
  have numbers := step_numerical ok sat
  obtain ⟨b,block,cont⟩ := step_continue_of_ok ok
  refine ⟨numbers,?_⟩
  cases rep with
  | absent openMode =>
    have rel : Frames p (machineValue g env) none none := .absent openMode
    obtain ⟨sealedReturn,ys,dest,cover⟩ := dests_simulate (prior := pc :: prior) block numbers sat rel
      (by simpa only [stepContinue,Option.bind_some] using cont)
    exact ⟨none,ys,by simp [machineStep,block,dest],sealedReturn,cover⟩
  | @present s cs state =>
    cases folded : b.ops.foldlM (recordEffect p g ctx) s with
    | none => simp [stepContinue,folded] at cont
    | some ss =>
      obtain ⟨cc,concrete,sim⟩ := recordEffects_simulates state
        (fun _ _ h => ⟨_,machineValue_of_expr h sat⟩) folded
      obtain ⟨sealedReturn,ys,dest,cover⟩ := dests_simulate (prior := pc :: prior) block numbers sat (.present sim)
        (by simpa [stepContinue,folded] using cont)
      exact ⟨some cc,ys,by simp [machineStep,block,concrete,dest],sealedReturn,cover⟩

private theorem machine_entry_related (p : Program) (d : Nat → Option Int) :
    Frames p d (entryFrame p) (machineEntry p).2 := by
  cases h : p.intent <;> simp [machineEntry,entryFrame,h]
  · exact .present (entry_snapshot_rep d)
  all_goals exact .absent (by simp [h])

private theorem machine_covered
    (tree : CheckedTree (step p g) (0,initialConstraints g,[],entryFrame p))
    (admitted : AdmittedInputs g env) (reached : MachineReach p g env state) :
    ∃ ctx prior frame, CheckedTree (step p g) (state.1,ctx,prior,frame) ∧
                       Holds ctx env ∧ Frames p (machineValue g env) frame state.2 := by
  induction reached with
  | start =>
    exact ⟨_,[],_,tree,initialConstraints_hold admitted,machine_entry_related _ _⟩
  | @next previous post ys y reached transition member ih =>
    obtain ⟨ctx,prior,frame,tr,valid,related⟩ := ih
    rcases previous with ⟨pc,c⟩
    cases tr with
    | node run subtree =>
      obtain ⟨_,post',children,eval,_,covered⟩ := step_simulates valid related run
      rw [transition] at eval
      cases eval
      obtain ⟨sy,history,frame,mem,valid',related'⟩ := covered y member
      exact ⟨_,_,_,subtree _ mem,valid',related'⟩

-- For every finite concrete prefix, the arithmetic step exists and its
-- reached site obligations and any successful constructor export hold.
theorem verified_finite_prefixes (ok : verify p = some ()) :
    ∃ g, parse p = some g ∧ ∀ env, AdmittedInputs g env →
      ∀ state, MachineReach p g env state →
        NumericalAt p g env state.1 ∧ ∃ post ys, machineStep p g env state = some (post,ys) ∧
          ReturnedInvariant p g state.1 post := by
  obtain ⟨g,parsed,tree⟩ := verified_path_tree ok
  refine ⟨g,parsed,?_⟩
  intro env admitted state reached
  obtain ⟨ctx,prior,frame,checked,valid,rel⟩ := machine_covered tree admitted reached
  cases checked with
  | node run subtree =>
    obtain ⟨numbers,post,ys,executed,sealed,_⟩ := step_simulates valid rel run
    exact ⟨numbers,post,ys,executed,sealed⟩

private theorem keep_dedup {x : Nat} {xs : List Nat} (h : x ∈ xs) : x ∈ xs.eraseDups := by
  have invariant : ∀ (rest done_ : List Nat), x ∈ rest ∨ x ∈ done_ → x ∈ List.eraseDups.loop rest done_ := by
    intro rest
    induction rest with
    | nil => intro acc mem; simpa [List.eraseDups.loop] using mem
    | cons hd tl ih =>
      intro acc mem
      cases found : acc.elem hd with
      | true =>
        simp only [List.eraseDups.loop,found]
        apply ih
        rcases mem with a | b
        · rcases List.mem_cons.mp a with rfl | m
          · exact Or.inr (List.elem_iff.mp found)
          · exact Or.inl m
        · exact Or.inr b
      | false =>
        simp only [List.eraseDups.loop,found]
        apply ih
        simp only [List.mem_cons] at mem ⊢
        rcases mem with (a | a) | a
        · exact Or.inr (Or.inl a)
        · exact Or.inl a
        · exact Or.inr (Or.inr a)
  exact invariant xs [] (Or.inl h)

theorem ownership_actual_machine_edge (ok : verify p = some ()) (block : p.blocks[pc]? = some b)
    (run : successors p s b.term = some fs) (mem : f ∈ fs)
    (chosen : ∀ row, p.scalarBranches.lookup pc = some row → concreteBranch g env row = some f.pc) :
    ∃ ys, machineStep p g env (pc,none) = some (none,ys) ∧ (f.pc,none) ∈ ys := by
  cases hrow : p.scalarBranches.lookup pc with
  | some row =>
    exact ⟨[(f.pc,none)],by simp [machineStep,machineDests,block,hrow,chosen _ hrow], List.Mem.head _⟩
  | none =>
    have aligned := verified_projection ok block
    have allowed : ∀ ds, b.term ≠ .edges ds := by
      intro ds eq
      simp [projectedBlock,hrow,eq] at aligned
    have incoming := keep_dedup (resource_successor_target run mem)
    refine ⟨(dests b.term).eraseDups.map (fun d => (d,(none : Option NumericSnapshot))),
      ?_,List.mem_map.mpr ⟨f.pc,incoming,rfl⟩⟩
    simp only [machineStep,block,machineDests,hrow]
    cases ht : b.term <;> simp_all

theorem concrete_target_retained (ok : verify p = some ()) (parsed : parse p = some g)
    (admitted : AdmittedInputs g env) (reached : MachineReach p g env (pc,frame))
    (block : p.blocks[pc]? = some b) (rowAt : p.scalarBranches.lookup pc = some row) :
    ∃ dest ds, concreteBranch g env row = some dest ∧ b.term = .edges ds ∧ dest ∈ ds := by
  obtain ⟨g',hg,tree⟩ := verified_path_tree ok
  have eq := Option.some.inj (hg.symm.trans parsed)
  subst g'
  obtain ⟨ctx,prior,sf,checked,sat,_⟩ := machine_covered tree admitted reached
  cases checked with
  | node run _ =>
    obtain ⟨bb,lookup,h⟩ := step_continue_of_ok run
    have same := Option.some.inj (lookup.symm.trans block)
    subst bb
    have ran : ∃ sf' more, branch p g ctx (pc :: prior) sf' row = some more := by
      cases initial : sf with
      | none => exact ⟨none,_,by simpa [stepContinue,initial,rowAt] using h⟩
      | some s =>
        cases temp : b.ops.foldlM (recordEffect p g ctx) s with
        | none => simp [stepContinue,initial,rowAt,temp] at h
        | some t => exact ⟨some t,_,by simpa [stepContinue,initial,rowAt,temp] using h⟩
    obtain ⟨_,_,accepted⟩ := ran
    obtain ⟨dest,_,ds,wire,inside,actual,_⟩ := concrete_branch_kept accepted sat
    have align := verified_projection ok block
    cases t : b.term <;> simp [projectedBlock,rowAt,t,wire] at align
    exact ⟨dest,ds,actual,congrArg Term.edges align.symm,inside⟩


theorem constructor_return_sealed {owner : Slot} (accepted : verify p = some ()) (parsed : parse p = some g)
    (admitted : AdmittedInputs g env) (mode : p.intent = .construct)
    (reached : MachineReach p g env (pc,entry)) (block : p.blocks[pc]? = some b)
    (returned : b.term = .ret (.package owner)) :
    ∃ c ys, machineStep p g env (pc,entry) = some (some c,ys) ∧ NumericSeal g c := by
  obtain ⟨_,hg,paths⟩ := verified_finite_prefixes accepted
  cases Option.some.inj (hg.symm.trans parsed)
  obtain ⟨_,post,ys,run,closed⟩ := paths env admitted _ reached
  have noBranch : p.scalarBranches.lookup pc = none := by
    cases row : p.scalarBranches.lookup pc with
    | none => rfl
    | some row =>
      obtain ⟨_,_,_,edges,_⟩ := concrete_target_retained accepted parsed admitted reached block row
      simp [returned] at edges
  obtain ⟨c,rfl,inv⟩ := closed mode noBranch b owner block returned
  exact ⟨c,ys,run,inv⟩

end GraphArithmetic

def bindingKey : Binding → Option Slot
  | .extent k | .bytes _ k _ | .sized _ k => some k
  | _ => none

def KnownBinding (d : Slot → Option Int) (b : Binding) : Prop :=
  ∀ k, bindingKey b = some k → (d k).isSome

def KnownStore (d : Slot → Option Int) (s : Store) : Prop := ∀ b ∈ s, KnownBinding d b

private theorem knownGet {i : Nat} (sOK : KnownStore d s) (h : s[i]? = some v) : KnownBinding d v :=
  sOK _ (List.mem_of_getElem? h)

private theorem known_set (sOK : KnownStore d s) (newOK : KnownBinding d b) :
    KnownStore d (s.set i b) := by
  intro v member
  rcases List.mem_or_eq_of_mem_set member with prev | rfl
  · exact sOK _ prev
  · exact newOK

private theorem known_fold {f : Store → α → Store}
    (xs : List α) (step : ∀ s a, KnownStore d s → KnownStore d (f s a))
    (ok : KnownStore d s) : KnownStore d (xs.foldl f s) := by
  induction xs generalizing s with
  | nil => exact ok
  | cons a xs ih => exact ih (step _ _ ok)

private theorem known_clearMetadata (h : KnownStore d s) : KnownStore d (clearMetadata p s i) := by
  unfold clearMetadata
  split
  · exact known_fold _ (fun _ _ ok => known_set ok (by simp [KnownBinding,bindingKey])) h
  · exact h

private theorem known_clearFields (h : KnownStore d s) : KnownStore d (clearFields p s i) := by
  unfold clearFields
  split
  · split
    · exact known_fold _ (fun _ _ ok => known_set ok (by simp [KnownBinding,bindingKey])) (known_clearMetadata h)
    · exact h
  · exact h

private theorem known_relocate (h : KnownStore d s) : KnownStore d (relocate s i dest) := by
  intro b mem
  obtain ⟨prior,hin,rfl⟩ := List.mem_map.mp mem
  have priorOK := h _ hin
  cases prior <;> try exact priorOK
  case view target win active =>
    by_cases eq : i = target <;> cases active <;> cases dest <;> simp [KnownBinding,bindingKey,eq]

theorem token_defined (known : KnownStore d s) (direct : (d src).isSome)
    (resolved : token p s src = some k) : (d k).isSome := by
  cases ty : p.slots[src]? with
  | none => simp [token,ty] at resolved
  | some kind =>
    cases kind <;> try (solve | simp [token,ty] at resolved)
    case symbol =>
      have eq : src = k := by simpa [token,ty] using resolved
      simpa [← eq] using direct
    case extent =>
      cases val : s[src]? with
      | none => simp [token,ty,val] at resolved
      | some b =>
        cases b <;> simp [token,ty,val] at resolved
        subst_vars
        exact knownGet known val _ rfl

theorem initial_keys (ok : ∀ r ∈ p.relations, (d r.initialToken).isSome) :
    KnownStore d (initialStore p) := by
  let empty := List.replicate p.slots.length Binding.empty
  have base : KnownStore d empty := by
    intro b mem
    have := List.eq_of_mem_replicate mem
    subst b
    simp [KnownBinding,bindingKey]
  cases shape : p.shape with
  | none => simpa [initialStore,shape,empty] using base
  | some g =>
    by_cases ctor : p.intent = .construct
    · simpa [initialStore,shape,ctor,empty] using base
    · let tree := (members g).foldl (fun (t : Store) i => t.set i (.owner g.allocator)) empty
      have opened : KnownStore d tree := known_fold _ (fun _ _ h => known_set h (by simp [KnownBinding,bindingKey])) base
      let bind := fun (t : Store) (r : ExtentRelation) =>
        (t.set r.child (.sized g.allocator r.initialToken)).set r.metadata (.extent r.initialToken)
      have attach (rs : List ExtentRelation) (s : Store) (h : KnownStore d s)
          (all : ∀ r ∈ rs, (d r.initialToken).isSome) : KnownStore d (rs.foldl bind s) := by
        induction rs generalizing s with
        | nil => exact h
        | cons r rs ih =>
          apply ih
          · have val := all r (.head _)
            exact known_set (known_set h (by simpa [KnownBinding,bindingKey] using val)) (by simpa [KnownBinding,bindingKey] using val)
          · exact fun x mem => all x (.tail _ mem)
      simpa [initialStore,shape,ctor,tree,empty,bind] using attach p.relations tree opened ok

-- Every exported token value has a defined mathematical interpretation throughout
-- its allocation lifetime. Uninitialized, empty, and null bindings carry no token.
theorem effect_keys (ok : KnownStore d s)
    (bound : ∀ src dst, e = .setExtent src dst → (d src).isSome)
    (run : apply p s e = some next) : KnownStore d next := by
  cases e with
  | alloc i =>
    obtain ⟨_,_,hq⟩ := Option.bind_eq_some.mp run
    obtain rfl := Option.some.inj hq
    exact known_set ok (by simp [KnownBinding,bindingKey])
  | move src dst =>
    cases atSrc : s[src]? with
    | none => simp [apply,atSrc] at run
    | some b =>
      simp only [apply,atSrc,bind,Option.some_bind] at run
      obtain ⟨_,_,hq⟩ := Option.bind_eq_some.mp run
      obtain rfl := Option.some.inj hq
      exact known_set (known_set (known_relocate (known_clearMetadata (known_clearFields ok)))
        (by simp [KnownBinding,bindingKey])) (knownGet ok atSrc)
  | destroy src fam =>
    obtain ⟨_,_,hq⟩ := Option.bind_eq_some.mp run
    obtain rfl := Option.some.inj hq
    exact known_set (known_relocate (known_clearFields ok)) (by simp [KnownBinding,bindingKey])
  | borrow m src dst =>
    obtain ⟨_,_,hq⟩ := Option.bind_eq_some.mp run
    obtain rfl := Option.some.inj hq
    exact known_set ok (by simp [KnownBinding,bindingKey])
  | finish src =>
    obtain ⟨_,_,hq⟩ := Option.bind_eq_some.mp run
    cases hv : s[src]? with
    | none => simp [hv] at hq
    | some b =>
      cases b <;> simp_all <;> subst next <;> exact known_set ok (by simp [KnownBinding,bindingKey])
  | access src write =>
    obtain ⟨obj,atobj,last⟩ := Option.bind_eq_some.mp run
    clear atobj
    cases obj <;> try (solve | obtain ⟨_,_,endEq⟩ := Option.bind_eq_some.mp last; cases endEq; exact ok)
    case view bk w active => cases active <;> obtain ⟨_,_,endEq⟩ := Option.bind_eq_some.mp last <;> cases endEq <;> exact ok
  | scalarLoad f id | scalarStore f id =>
    cases hp : p.shape with
    | none => simp [apply,hp] at run
    | some g =>
      simp [apply,hp,guard,Option.bind,failure] at run
      split at run <;> simp_all
  | «initialize» v =>
    cases hv : s[v]? with
    | none => simp [apply,hv] at run
    | some vref =>
      cases vref <;> try (solve | simp [apply,hv] at run)
      case view bk w active =>
        cases active with
        | false => simp [apply,hv] at run
        | true =>
          cases hb : s[bk]? with
          | none => simp [apply,hv,hb] at run
          | some owner =>
            cases owner <;> try (solve | simp [apply,hv,hb] at run)
            case bytes fam k n =>
              simp [apply,hv,hb,guard,Option.bind,failure] at run
              split at run <;> simp_all
              subst next
              exact known_set ok (by simpa [KnownBinding,bindingKey] using (knownGet ok hb))
  | setExtent src dst =>
    obtain ⟨_,_,hq⟩ := Option.bind_eq_some.mp run
    obtain ⟨k,read,endEq⟩ := Option.bind_eq_some.mp hq
    obtain rfl := Option.some.inj endEq
    exact known_set ok (by simpa [KnownBinding,bindingKey] using token_defined ok (bound _ _ rfl) read)
  | bindView src dst =>
    cases hv : p.windows.lookup dst with
    | none => simp [apply,hv] at run
    | some w =>
      simp [apply,hv,guard,Option.bind,failure] at run
      split at run <;> simp_all
      subst next
      exact known_set ok (by simp [KnownBinding,bindingKey])
  | park src | resume src =>
    cases hv : s[src]? with
    | none => simp [apply,hv] at run
    | some b =>
      cases b <;> try (solve | simp [apply,hv] at run)
      case view bk w active =>
        cases active <;> simp [apply,hv,guard,Option.bind,failure] at run
        all_goals try (split at run <;> simp_all)
        all_goals subst next; exact known_set ok (by simp [KnownBinding,bindingKey])

namespace GraphArithmetic

theorem effects_known (nums : NumericalAt p g env pc) (block : p.blocks[pc]? = some b)
    (effects : b.ops.foldlM (apply p) s = some post)
    (known : KnownStore (concreteToken g env) s) : KnownStore (concreteToken g env) post := by
  have go (es : List Effect) (s : Store) (sub : ∀ a ∈ es, a ∈ b.ops)
      (start : KnownStore (concreteToken g env) s) (run : es.foldlM (apply p) s = some post) :
      KnownStore (concreteToken g env) post := by
    induction es generalizing s with
    | nil => cases run; exact start
    | cons e tail ih =>
      obtain ⟨mid,one,rest⟩ := Option.bind_eq_some.mp run
      apply ih mid (fun a mem => sub a (.tail _ mem)) _ rest
      apply effect_keys start _ one
      intro src dst eq
      obtain ⟨i,found,v,hv⟩ := (nums b block).2.1 src dst (eq ▸ sub e (.head _))
      simp [concreteToken,found,hv]
  exact go b.ops s (fun _ x => x) known effects

theorem successor_known (arithmetic : NumericalTerm p g env pc term)
    (run : successors p s term = some fs) (mem : f ∈ fs)
    (known : KnownStore (concreteToken g env) s) : KnownStore (concreteToken g env) f.store := by
  cases term with
  | ret | impossible => simp [successors] at run
  | createSized => exact False.elim arithmetic
  | edges _ =>
    cases run
    obtain ⟨_,_,rfl⟩ := List.mem_map.mp mem
    exact known
  | create =>
    obtain ⟨_,_,endEq⟩ := Option.bind_eq_some.mp run
    cases endEq
    simp only [List.mem_cons,List.not_mem_nil,or_false] at mem
    rcases mem with rfl | rfl <;> exact known_set known (by simp [KnownBinding,bindingKey])
  | present src yes no =>
    cases h : s[src]? with
    | none => simp [successors,h,bind,Option.bind_eq_some] at run
    | some v =>
      cases v <;> simp [successors,h,bind,Option.bind_eq_some] at run
      all_goals obtain ⟨_,_,rfl⟩ := run
      all_goals simp only [List.mem_singleton] at mem; subst f; exact known
  | replace c t a src yes no =>
    obtain ⟨byteId,countId,rel,width,n,bytes,_,lookup,_,_,value,_,_⟩ := arithmetic
    have direct : (concreteToken g env src).isSome := by simp [concreteToken,lookup,value]
    obtain ⟨⟨fresh,failed⟩,replaceOk,endEq⟩ := Option.bind_eq_some.mp run
    cases endEq
    obtain ⟨_,k,_,captured,_,rfl,rfl⟩ := replacement_paths replaceOk
    have val := token_defined known direct captured
    simp only [List.mem_cons,List.not_mem_nil,or_false] at mem
    rcases mem with rfl | rfl
    · exact known_set (known_set (known_relocate known) (by simp [KnownBinding,bindingKey]))
        (by simpa [KnownBinding,bindingKey] using val)
    · exact known_set known (by simp [KnownBinding,bindingKey])

-- Every prefix uses the same pc, branch and primitive outcome in both semantics.
inductive Synchronized (p : Program) (g : Graph) (env : Nat → Int) : Fact → Prop
  | start : Synchronized p g env (initial p)
  | next : Synchronized p g env prev → p.blocks[prev.pc]? = some b →
      b.ops.foldlM (apply p) prev.store = some post → successors p post b.term = some fs → f ∈ fs →
      machineStep p g env (prev.pc,none) = some (frame,ys) → (f.pc,none) ∈ ys →
      Synchronized p g env f

theorem synchronized_machine (mode : p.intent ≠ .construct) (path : Synchronized p g env f) :
    MachineReach p g env (f.pc,none) := by
  induction path with
  | start =>
    have h : machineEntry p = ((initial p).pc,none) := by simp [machineEntry,initial,mode]
    exact h ▸ MachineReach.start
  | next _ _ _ _ _ edge mem ih => exact MachineReach.next ih edge mem

theorem synchronized_keys (mode : p.intent ≠ .construct)
    (entry : ∀ r ∈ p.relations, (concreteToken g env r.initialToken).isSome)
    (checked : ∀ state, MachineReach p g env state → NumericalAt p g env state.1)
    (path : Synchronized p g env f) : KnownStore (concreteToken g env) f.store := by
  induction path with
  | start => exact initial_keys entry
  | next prior block effects term mem _ _ ih =>
    have nums := checked _ (synchronized_machine mode prior)
    exact successor_known (nums _ block).2.2 term mem (effects_known nums block effects ih)

theorem synchronized_export (mode : p.intent ≠ .construct)
    (entry : ∀ r ∈ p.relations, (concreteToken g env r.initialToken).isSome)
    (checked : ∀ state, MachineReach p g env state → NumericalAt p g env state.1)
    (shape : p.shape = some sh) (path : Synchronized p g env f)
    (run : execute p f = some (.leave (.package root))) :
    ∃ b s, p.blocks[f.pc]? = some b ∧ b.ops.foldlM (apply p) f.store = some s ∧
      ∀ r ∈ p.relations, ∃ k z, concreteToken g env k = some z ∧
        countValue (concreteToken g env) s r.child = some z ∧
        metadataValue (concreteToken g env) s r.metadata = some z := by
  obtain ⟨b,s,hb,effects,_,closed⟩ := exit_inventory run
  have known := effects_known (checked _ (synchronized_machine mode path)) hb effects
    (synchronized_keys mode entry checked path)
  refine ⟨b,s,hb,effects,?_⟩
  intro r member
  obtain ⟨k,ck,mk⟩ := exported_count_key shape member closed
  obtain ⟨z,val⟩ := Option.isSome_iff_exists.mp (knownGet known mk k rfl)
  exact ⟨k,z,val,by simpa [countValue,← Option.bind_assoc,ck] using val,
        by simp [metadataValue,mk,val]⟩

-- A mutable export on the accepted graph needs no separately supplied live-key
-- totality assumption. Only the package entry contract and machine inputs are admitted.
theorem verified_mutable_exports (accepted : verify p = some ()) (parsed : parse p = some g)
    (admitted : AdmittedInputs g env) (mode : p.intent = .mutate)
    (shape : p.shape = some sh) (path : Synchronized p g env f)
    (exit : execute p f = some (.leave (.package root))) :
    ∃ b s, p.blocks[f.pc]? = some b ∧ b.ops.foldlM (apply p) f.store = some s ∧
      ∀ r ∈ p.relations, ∃ k z, concreteToken g env k = some z ∧
        countValue (concreteToken g env) s r.child = some z ∧
        metadataValue (concreteToken g env) s r.metadata = some z := by
  obtain ⟨g',same,allPaths⟩ := verified_finite_prefixes accepted
  have eq := Option.some.inj (same.symm.trans parsed)
  subst g'
  exact synchronized_export (by simp [mode]) (parsed_initial_tokens parsed admitted)
    (fun st reachable => (allPaths env admitted st reachable).1) shape path exit

-- Execution of mutable/consuming resource blocks before branch masking.
-- A scalar edge is selected solely by its original comparison. Resource
-- primitives retain the outcome relation of the common resource semantics.
inductive OriginalEdge (p : Program) (g : Graph) (env : Nat → Int) : Fact → Fact → Prop
  | scalar : p.blocks[f.pc]? = some b → b.ops.foldlM (apply p) f.store = some post →
      p.scalarBranches.lookup f.pc = some row → concreteBranch g env row = some dest →
      OriginalEdge p g env f ⟨dest,post⟩
  | resource : p.blocks[f.pc]? = some b → b.ops.foldlM (apply p) f.store = some post →
      p.scalarBranches.lookup f.pc = none → successors p post b.term = some fs → next ∈ fs →
      OriginalEdge p g env f next

inductive OriginalReach (p : Program) (g : Graph) (env : Nat → Int) : Fact → Prop
  | start : OriginalReach p g env (initial p)
  | next : OriginalReach p g env prev → OriginalEdge p g env prev f → OriginalReach p g env f

private theorem execute_next {p f b post fs} (block : p.blocks[f.pc]? = some b)
    (effects : b.ops.foldlM (apply p) f.store = some post)
    (term : successors p post b.term = some fs) : execute p f = some (.next fs) := by
  cases t : b.term <;> simp only [t] at term <;>
    first | solve | simp [execute,block,effects,t,term] | simp [successors] at term

private theorem scalar_fact {p : Program} {s post : Store} {b : Block}
    (_effects : b.ops.foldlM (apply p) s = some post)
    (edges : b.term = .edges ds) (member : dest ∈ ds) :
    ∃ outcomes, successors p post b.term = some outcomes ∧ (⟨dest,post⟩ : Fact) ∈ outcomes :=
  ⟨ds.map (fun d => ⟨d,post⟩),by simp [edges,successors],List.mem_map.mpr ⟨dest,member,rfl⟩⟩

theorem original_prefix_covered {f : Fact} (accepted : verify p = some ())
    (parsed : parse p = some g) (admitted : AdmittedInputs g env) (mode : p.intent ≠ .construct)
    (r : OriginalReach p g env f) : Synchronized p g env f ∧ Reach p f := by
  induction r with
  | start => exact ⟨.start,.entry⟩
  | @next prev f _ edge ih =>
    cases edge with
    | scalar block effects row eval =>
      obtain ⟨dest,ds,seen,targets,mem⟩ := concrete_target_retained accepted parsed admitted
        (synchronized_machine mode ih.1) block row
      cases Option.some.inj (eval.symm.trans seen)
      obtain ⟨_,permitted,inside⟩ := scalar_fact effects targets mem
      obtain ⟨ys,stepped,yin⟩ := ownership_actual_machine_edge accepted block permitted inside
        (by intro row' found; cases Option.some.inj (row.symm.trans found); exact eval)
      exact ⟨.next ih.1 block effects permitted inside stepped yin,
             .edge ih.2 (execute_next block effects permitted) inside⟩
    | resource block effects noBranch term mem =>
      obtain ⟨ys,stepped,yin⟩ := ownership_actual_machine_edge (g := g) (env := env)
        accepted block term mem (by intro row found; simp [noBranch] at found)
      exact ⟨.next ih.1 block effects term mem stepped yin,.edge ih.2 (execute_next block effects term) mem⟩

-- Progress at the endpoint rules out selecting only successful complete runs.
-- In particular, a concrete comparison must have an original successor even
-- if an erroneous mask would otherwise make the resource graph stop there.
theorem original_prefix_safe (accepted : verify p = some ()) (parsed : parse p = some g)
    (admitted : AdmittedInputs g env) (mode : p.intent ≠ .construct)
    (ownership : check p facts = true) (r : OriginalReach p g env f) :
    NumericalAt p g env f.pc ∧ (∃ o, execute p f = some o) ∧
    (∀ row, p.scalarBranches.lookup f.pc = some row → ∃ next, OriginalEdge p g env f next) := by
  obtain ⟨sync,resource⟩ := original_prefix_covered accepted parsed admitted mode r
  have reached := synchronized_machine mode sync
  obtain ⟨g',found,safe⟩ := verified_finite_prefixes accepted
  cases Option.some.inj (found.symm.trans parsed)
  obtain ⟨o,ran⟩ := no_stuck_block ownership resource
  refine ⟨(safe _ admitted _ reached).1,⟨o,ran⟩,?_⟩
  intro row lookup
  cases block : p.blocks[f.pc]? with
  | none => simp [execute,block] at ran
  | some b =>
    cases effects : b.ops.foldlM (apply p) f.store with
    | none => simp [execute,block,effects] at ran
    | some post =>
      obtain ⟨dest,_,eval,_,_⟩ := concrete_target_retained accepted parsed admitted reached block lookup
      exact ⟨_,.scalar block effects lookup eval⟩

theorem original_mutable_export (accepted : verify p = some ()) (parsed : parse p = some g)
    (admitted : AdmittedInputs g env) (mode : p.intent = .mutate)
    (shape : p.shape = some sh) (r : OriginalReach p g env f)
    (returned : execute p f = some (.leave (.package root))) :
    ∃ b s, p.blocks[f.pc]? = some b ∧ b.ops.foldlM (apply p) f.store = some s ∧
      ∀ rel ∈ p.relations, ∃ k z, concreteToken g env k = some z ∧
        countValue (concreteToken g env) s rel.child = some z ∧
        metadataValue (concreteToken g env) s rel.metadata = some z :=
  verified_mutable_exports accepted parsed admitted mode shape
    (original_prefix_covered accepted parsed admitted (by simp [mode]) r).1 returned

end GraphArithmetic

-- Scalar guards retain both original destinations in the scalar judgment.
-- Their checked mask supplies the projected successor list to ownership replay.
private structure ScalarInput where
  graph : List (List String) := []
  decls : List (List String) := []
  branches : List (Nat × List String) := []
  requests : List (Nat × Nat) := []
  creations : List (Nat × Nat × Bool) := []
  evals : List (Nat × Nat) := []
  block : Option Nat := none
  startedSlots : Bool := false

private def collectScalar (s : ScalarInput) (row : List String) : Option ScalarInput := do
  let op :: _ := row | none
  if ["scalar_target","scalar_term","scalar_field","scalar_extent","scalar_result","scalar_value"].contains op then
    guard (!s.startedSlots && s.block.isNone && s.decls.length < 256)
    return {s with decls := row :: s.decls}
  if op == "scalar_store" || op == "scalar_load" then
    guard (!s.decls.isEmpty && s.block.isSome)
    return {s with graph := row :: s.graph}
  if op == "scalar_eval" then
    let [_,id,loc] := row | none
    let pc ← s.block
    guard (!s.decls.isEmpty && location loc)
    return {s with evals := (pc,← natural id) :: s.evals}
  if op == "scalar_branch" then
    let [_,_,_,_,yes,no,mask] := row | none
    let pc ← s.block
    let y ← natural yes
    let n ← natural no
    guard (!s.decls.isEmpty && y != n && ["both","true","false"].contains mask)
    let ds := maskedTargets mask yes no
    return {s with graph := ("edges" :: ds) :: s.graph, branches := (pc,row) :: s.branches, block := none}
  if op == "try_alloc_with" && row.length == 8 then
    let [_,dst,via,term,policy,loc,yes,no] := row | none
    let pc ← s.block
    guard (!s.decls.isEmpty && ["zero_allowed","positive"].contains policy)
    return {s with graph := [op,dst,via,loc,yes,no] :: s.graph,
                   creations := (pc,← natural term,policy == "positive") :: s.creations, block := none}
  if op == "try_replace" && row.length == 9 then
    let [_,ch,tmp,via,count,bytes,loc,yes,no] := row | none
    let pc ← s.block
    guard (!s.decls.isEmpty)
    return {s with graph := [op,ch,tmp,via,count,loc,yes,no] :: s.graph,
                   requests := (pc,← natural bytes) :: s.requests, block := none}
  let block ← match row with
    | ["block",n] => some <$> natural n
    | _ => pure (if ["return","edges","present","try_alloc","try_alloc_with","try_alloc_sized",
                       "try_replace","unreachable"].contains op then none else s.block)
  return {s with graph := row :: s.graph, block, startedSlots := s.startedSlots || op == "slot"}

def parseProgram (source : String) : Option Program := do
  let lines ← rows source
  let info ← lines.foldlM collectScalar {}
  let p ← parseProgramCore (String.intercalate "\n" (info.graph.reverse.map (String.intercalate " ")))
  if info.decls.isEmpty then
    guard (p.blocks.all fun b => match b.term with | .impossible => false | _ => true)
    return {p with scalarHeader := []}
  let p := {p with scalarHeader := info.decls.reverse, scalarBranches := info.branches,
                     scalarRequests := info.requests, scalarCreations := info.creations, scalarEvals := info.evals}
  GraphArithmetic.verify p
  return p


-- Parsing a numeric wire graph cannot bypass the checker whose acceptance
-- is the premise of verified_finite_prefixes.
theorem parsed_numeric_verified {source : String} {p : Program}
    (parsed : parseProgram source = some p) (typed : p.scalarHeader ≠ []) :
    GraphArithmetic.verify p = some () := by
  simp only [parseProgram,bind,Option.bind_eq_some] at parsed
  obtain ⟨_,_,info,_,base,_,choice⟩ := parsed
  split at choice
  · simp [bind,Option.bind_eq_some] at choice
    obtain ⟨_,_,rfl⟩ := choice
    exact (typed rfl).elim
  · simp [bind,Option.bind_eq_some] at choice
    obtain ⟨⟨⟨⟩,ok⟩,rfl⟩ := choice
    exact ok

-- Strong admission classifies the entire statement, including unvisited blocks.
-- The two profiles deliberately cannot import assumptions from one another.
namespace Consumer
private def symbolicEffect (g : Program) (e : Effect) : Bool :=
  match e with
  | .alloc _ | .initialize _ | .bindView .. | .park _ | .resume _ => false
  | .scalarStore .. | .scalarLoad .. => g.intent == .construct
  | .setExtent key _ => g.scalarHeader.any fun row =>
      match row with
      | ["scalar_extent",k,_] => natural k == some key
      | _ => false
  | .move .. | .destroy .. | .borrow .. | .access .. | .finish _ => true

private def symbolicTerm (p : Program) (pc : Nat) : Term → Bool
  | .create .. => (p.scalarCreations.lookup pc).isSome
  | .replace .. => (p.scalarRequests.lookup pc).isSome
  | .edges _ => (p.scalarBranches.lookup pc).isSome
  | .createSized .. => false
  | .ret _ | .present .. | .impossible => true

private def compatibleElementUnits (p : Program) : Bool :=
  let widths := p.scalarHeader.filterMap fun row =>
    match row with
    | ["scalar_field",_,width] => some width
    | _ => none
  widths.all fun width => widths.head? == some width

def symbolicSyntax (p : Program) : Bool :=
  (p.intent != .construct || p.scalarHeader.any (fun row => row.head? == some "scalar_result" ||
                                                         row.head? == some "scalar_value")) &&
  compatibleElementUnits p && !p.scalarHeader.isEmpty && p.sizeBits.isNone && p.literals.isEmpty &&
  p.windows.isEmpty && p.prefixes.isEmpty && p.projection.isNone && p.firstMember.isNone &&
  p.blocks.zipIdx.all fun (b,pc) => b.ops.all (symbolicEffect p) && symbolicTerm p pc b.term

private def literalEffect : Effect → Bool
  | .alloc _ | .scalarStore .. | .scalarLoad .. => false
  | .move .. | .destroy .. | .borrow .. | .finish _ | .access .. | .initialize _ |
    .setExtent .. | .bindView .. | .park _ | .resume _ => true

private def literalTerm : Term → Bool
  | .createSized .. | .present .. | .ret _ => true
  | .replace .. | .edges _ | .create .. | .impossible => false

def literalSyntax (p : Program) : Bool :=
  p.scalarHeader.isEmpty && p.scalarEvals.isEmpty && p.scalarBranches.isEmpty &&
  p.scalarRequests.isEmpty && p.scalarCreations.isEmpty && p.intent == .construct &&
  p.projection.isNone && p.firstMember.isNone && p.sizeBits.any ([32,64].contains ·) &&
  p.literals.all (fun (_,n) => p.sizeBits.any (fun w => n < 2^w)) &&
  p.blocks.all fun b => literalTerm b.term && b.ops.all literalEffect

-- Check at the point of use; a write followed by a read in one block observes
-- the prefix after the write. A binding is resolved against its concrete store.
def windowOK (p : Program) (s : Store) (owner : Slot) (w : Window)
    (read init : Bool) : Bool :=
  match s[owner]? with
  | some (.bytes _ key initialized) =>
    (p.literals.lookup key).any fun cap => p.sizeBits.any fun bits =>
      decide (0 < w.bytes ∧ cap < 2^bits ∧ initialized ≤ cap) &&
      CInt.within w.offset w.bytes cap &&
      (!read || CInt.within w.offset w.bytes initialized) && (!init || decide (w.offset ≤ initialized))
  | _ => false

def effectOK (p : Program) (s : Store) : Effect → Bool
  | .bindView src dst => (p.windows.lookup dst).any (windowOK p s src · false false)
  | .access v write => match s[v]? with
    | some (.view b w true) => !write && windowOK p s b w true false
    | _ => false
  | .initialize v => match s[v]? with
    | some (.view b w true) => w.permission == .exclusive && windowOK p s b w false true
    | _ => false
  | .resume v => match s[v]? with
    | some (.view b w false) => windowOK p s b w false false
    | _ => false
  | .setExtent src _ => ((token p s src).bind p.literals.lookup).any fun n =>
      p.sizeBits.any (fun w => n < 2^w)
  | .alloc _ | .scalarStore .. | .scalarLoad .. => false
  | .move .. | .destroy .. | .borrow .. | .finish _ | .park _ => true

def opsOK (p : Program) (s : Store) : List Effect → Bool
  | [] => true
  | e :: es => effectOK p s e && (apply p s e).any fun t => opsOK p t es

def blockOK (p : Program) (f : Fact) : Bool :=
  (p.blocks[f.pc]?).any (fun b => opsOK p f.store b.ops) && allocationExtentBound p f

def checkLiteral (p : Program) (w : List Fact) : Bool :=
  literalSyntax p && check p w && w.all (blockOK p)

-- A SmallStep prefix is a concrete execution up to an instruction in a block.
-- Branches, success/failure of allocation, moves and prior writes are governed
-- by the existing ResourceCFG.execute/apply semantics.
inductive AtEffect (p : Program) : Store → List Effect → Store → Effect → Prop where
  | here : AtEffect p s (e::es) s e
  | later : apply p s e = some t → AtEffect p t es u wanted →
      AtEffect p s (e::es) u wanted

theorem opsOK_at (h : opsOK p s es = true) (atOp : AtEffect p s es t op) :
    effectOK p t op = true := by
  induction atOp with
  | here => exact (Bool.and_eq_true_iff.mp h).1
  | later applied _ ih =>
    apply ih
    simpa [opsOK,applied] using (Bool.and_eq_true_iff.mp h).2

theorem literal_reachable_obligations (h : checkLiteral p w = true) (r : Reach p f) :
    allocationExtentBound p f = true ∧
    ∀ b, p.blocks[f.pc]? = some b → ∀ t op,
      AtEffect p f.store b.ops t op → effectOK p t op = true := by
  have hh := Bool.and_eq_true_iff.mp h
  have hw := (Bool.and_eq_true_iff.mp hh.1).2
  have hb := Bool.and_eq_true_iff.mp (List.all_eq_true.mp hh.2 f (reach_in_witness hw r))
  refine ⟨hb.2,?_⟩
  intro b found t op here
  apply opsOK_at _ here
  simpa [found] using hb.1

theorem windowOK_values {owner : Slot} {read init : Bool} (h : windowOK p s owner w read init = true) :
    ∃ a k n capacity bits, s[owner]? = some (.bytes a k n) ∧
      p.literals.lookup k = some capacity ∧ p.sizeBits = some bits ∧
      0 < w.bytes ∧ capacity < 2^bits ∧ n ≤ capacity ∧
      w.offset + w.bytes ≤ capacity ∧ (read = true → w.offset + w.bytes ≤ n) ∧
      (init = true → w.offset ≤ n) := by
  cases hs : s[owner]? with
  | none => simp [windowOK,hs] at h
  | some value =>
    cases value <;> try simp [windowOK,hs] at h
    case bytes a k n =>
      cases hc : p.literals.lookup k with
      | none => simp [hc] at h
      | some cap =>
        cases hb : p.sizeBits with
        | none => simp [hb,hc] at h
        | some bits =>
          refine ⟨a,k,n,cap,bits,rfl,hc,rfl,?_⟩
          cases read <;> cases init <;> simpa [hc,hb,and_assoc] using h

end Consumer

-- A bounded producer for fixtures. Acceptance is decided separately by check.
def propose (p : Program) : Option (List Fact) := do
  let mut todo := [initial p]
  let mut seen := [initial p]
  for _ in [:8192] do
    let f :: rest := todo | return seen.reverse
    todo := rest
    if let .next next ← execute p f then
      for n in next do
        if !seen.contains n then
          todo := n :: todo
          seen := n :: seen
  guard todo.isEmpty
  return seen.reverse

def printFacts (p : Program) (fs : List Fact) : String := String.intercalate "\n" <|
  ((witnessHeader p).map (String.intercalate " ")) ++ fs.map fun f =>
    String.intercalate " " (["at",toString f.pc] ++ f.store.map printBinding)

end CRust.ResourceCFG

open CRust.ResourceCFG in
private def replayFile (program witness : String) : IO UInt32 := do
  let some p := parseProgram (← IO.FS.readFile program) | IO.println "unsupported"; return 2
  let accepted := replayText p (← IO.FS.readFile witness)
  IO.println (if accepted then "accepted" else "rejected")
  return if accepted then 0 else 1

private def batch : List String → IO UInt32
  | [] => pure 0
  | program :: witness :: rest => do
    let _ ← replayFile program witness
    batch rest
  | _ => pure 2

open CRust.ResourceCFG in
private def decisions (programs : List String) : IO UInt32 := do
  for program in programs do
    match parseProgram (← IO.FS.readFile program) with
    | none => IO.println "unsupported"
    | some p => IO.println (if (propose p).any (check p) then "accepted" else "rejected")
  return 0

open CRust.ResourceCFG in
def main (args : List String) : IO UInt32 := do
  match args with
  | ["arithmetic",path] | ["affine",path] | ["interval",path] => do
    let checker := if args.head? == some "arithmetic" then CInt.checkFile
      else if args.head? == some "interval" then CInt.Boxes.checkFile else CInt.Affine.checkFile
    let some verdicts := checker (← IO.FS.readFile path) | IO.println "unsupported"; return 2
    for v in verdicts do IO.println (if v then "accepted" else "rejected")
    return if verdicts.all id then 0 else 1
  | ["admit-report",program,witness] | ["admit-extents",program,witness] | ["admit-complete",program,witness] => do
    let complete := args.head? == some "admit-complete"
    let some p := parseProgram (← IO.FS.readFile program) |
      if complete then IO.println "unsupported"
      return 2
    let some lines := rows (← IO.FS.readFile witness) |
      if complete then IO.println "rejected"
      return 1
    let header := witnessHeader p
    if lines.take header.length != header then
      if complete then IO.println "rejected"
      return 1
    let some facts := parseStates p (lines.drop header.length) |
      if complete then IO.println "rejected"
      return 1
    if !check p facts then
      if complete then IO.println "rejected"
      return 1
    if complete then
      let accepted := Consumer.symbolicSyntax p || Consumer.checkLiteral p facts
      IO.println (if accepted then "accepted" else "unsupported")
      return if accepted then 0 else 2
    let bound := !p.scalarHeader.isEmpty || facts.all (allocationExtentBound p)
    if args.head? == some "admit-extents" then
      let positive := bound && p.scalarCreations.all (fun (_,_,strict) => strict)
      IO.println (if positive then "accepted" else "unsupported")
      return if positive then 0 else 2
    IO.println "accepted"
    let required := facts.any fun f => (p.blocks[f.pc]?).any fun b =>
      match b.term with
      | .createSized .. | .replace .. => true
      | _ => false
    IO.println (if !p.scalarCreations.isEmpty then "request-bound" else if !required then "no-sized-operation" else if bound then "extent-bound" else "extent-unestablished")
    if !p.scalarHeader.isEmpty then
      let count := if p.scalarCreations.isEmpty then "" else s!" {p.scalarCreations.length}"
      IO.println s!"scalar-checked {p.scalarBranches.length} {p.scalarEvals.length} {p.scalarRequests.length}{count}"
    return 0
  | ["admit",program,witness] => replayFile program witness
  | "batch" :: rest => batch rest
  | "decisions" :: rest => decisions rest
  | ["propose",program] =>
    let some p := parseProgram (← IO.FS.readFile program) | return 2
    let some fs := propose p | return 1
    IO.println (printFacts p fs)
    return 0
  | _ => return 2
