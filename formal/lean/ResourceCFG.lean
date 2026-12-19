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

end GraphArithmetic


-- In a closed ownership store, slots name the current resource only while
-- it is live. Function proofs that carry content evidence across transitions
-- also thread AllocationHistory. Numeric addresses never name lifetimes.
inductive Kind | owner | loan | allocator | symbol | extent | view | facts deriving DecidableEq, Repr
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
  -- An allocator descriptor that designates a declared instance other than its
  -- own. It carries no ownership obligation. A declared descriptor that still
  -- holds `.empty` designates itself; `.null` designates no instance.
  | designates (inst : Slot)
  -- The current unsigned range of a produced input token (an exported-record
  -- construction's converted scalar input). It carries no obligation.
  | range (lo hi : Nat)
  -- A scalar local of an exported-record construction: it denotes the symbol `k`
  -- (an extent literal or an input token). It carries no obligation and, unlike a
  -- package metadata cell (`extent`), no arithmetic key.
  | value (k : Slot)
  -- The path facts of a record provider (M2c): affine rows `c + Σ aᵢ·xᵢ ≤ 0` over symbol slots
  -- (`GraphArithmetic.Row`, column i+1 is slot i), established on this path: comparison
  -- outcomes and the definitions of checked results. It carries no obligation.
  | facts (rows : List (List Int))
  deriving DecidableEq, Repr
abbrev Store := List Binding
inductive AllocationName
  | incoming (name : Nat)
  | created (occurrence : Nat)
  deriving DecidableEq, BEq, Repr

structure AllocationEvidence where
  allocator : Slot
  extent : Nat
  alignment : Option Nat
  deriving DecidableEq, Repr

-- Declaration identities are local to the configured program. A projection
-- table describes the declaration of an existing owner slot in Shape.
structure OwnedProjection where
  record : Nat
  member : Nat
  deriving DecidableEq, BEq, Repr

structure ChildFormal where
  receiverOrdinal : Nat
  projection : OwnedProjection
  operandSlot : Slot
  releaseFamily : Slot
  deriving DecidableEq, Repr

-- Produced at a successful argument binding; never read from wire evidence.
structure ChildBinding where
  loan : Slot
  receiver : Slot
  receiverLifetime : AllocationName
  child : Slot
  childLifetime : AllocationName
  projection : OwnedProjection
  allocation : AllocationEvidence
  deriving DecidableEq, Repr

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
structure ScalarPlace where
  record : Nat
  member : Nat
  ty : CInt.Ty
  deriving DecidableEq, BEq, Repr


inductive FormalUse | place | shared | nullableShared | exclusive deriving DecidableEq, BEq, Repr
abbrev FormalArgument := Option (FormalUse × Slot)

inductive CallArgument
  | scalar (definition : Nat)
  | place (slot : Slot)
  deriving DecidableEq, BEq, Repr

-- A data-pointer member's stored representation. `nonnull` is a pointer to
-- storage outside every tracked resource (a string literal or an object of static
-- storage duration); it is evidence of initialization and non-nullness only.
inductive PointerValue | null | nonnull
  deriving DecidableEq, BEq, Repr

-- A target-width unsigned comparison or arithmetic operand: a scalar local or a constant.
inductive Operand | value (s : Slot) | const (n : Nat) deriving DecidableEq, Repr
-- The derived decidable equality of this many constructors needs more than the default budget.
set_option maxHeartbeats 1000000 in
inductive Effect
  | alloc (atSlot : Slot) | move (src dst : Slot) | destroy (src : Slot) (via : Family)
  | callLocal (entry : Nat) (arguments : List CallArgument)
  | argumentInt (ordinal : Nat)
  | defineScalar (expr : CInt.Expr)
  | storeMember (owner : Slot) (place : ScalarPlace) (rhs : Nat)
  | loadMember (loan : Slot) (place : ScalarPlace)
  -- Typed data-pointer members: store a constant representation, or evaluate
  -- `member != NULL` as an int. Neither confers authority over the pointee.
  | storePointer (owner : Slot) (record member : Nat) (value : PointerValue)
  | testPointer (loan : Slot) (record member : Nat)
  -- Descriptor members: store a reference to descriptor storage; a load names the
  -- storage it claims the member references, and the claim is checked.
  | storeDescriptor (owner : Slot) (record member : Nat) (storage : Slot)
  | loadDescriptor (loan : Slot) (record member : Nat) (storage : Slot)
  | storeRoot (slot receiver : Slot) (field : OwnedProjection) (ty : CInt.Ty) (alignment rhs : Nat)
  | loadRoot (slot receiver : Slot) (field : OwnedProjection) (ty : CInt.Ty) (alignment : Nat)
  | destroySized (src allocator definition : Nat)
  | borrow (mode : Mode) (src dst : Slot) | finish (loan : Slot)
  | readField (src : Slot) (place : ScalarPlace)
  | access (src : Slot) (write : Bool)
  | setNull (dst : Slot)
  | checkMetadata (field key : Slot)
  | initialize (view : Slot)
  | sliceRead (child loan offset length index : Nat)
  | slice (child loan offset length : Nat)
  | byteAccess (child offset stop : Nat) (write : Bool)
  | scalarEval (term : Nat)
  | scalarLoad (field term : Nat) | scalarStore (field term : Nat)
  | setExtent (value metadata : Slot)
  | bindView (src dst : Slot) | park (src : Slot) | resume (src : Slot)
  -- Declaration-bound allocator instances. A copy transports the designation,
  -- a write to descriptor storage removes it, and an acquisition is preceded by
  -- the check that its evaluated descriptor designates the captured instance.
  | allocatorCopy (src dst : Slot) | allocatorRequire (descriptor inst : Slot)
  | allocatorInvalidate (descriptor : Slot)
  | releaseSized (src descriptor size offset : Nat)
  -- A release whose size is the owning record's extent member: valid only while
  -- the entry relation between that member and this child still holds.
  | releaseMember (src descriptor record member offset : Nat)
  -- Exported-record construction. A scalar local (an extent slot) denotes an
  -- immutable symbol: an extent literal or an input token. `valueInput` produces
  -- the token of one input conversion; `valueSet` rebinds a local. A value store
  -- writes the symbol into an unsigned size member (and may establish the extent
  -- relation of the owned field it belongs to); a function store writes a static
  -- designator into a function member.
  | valueInput (v token : Slot) | valueSet (v source : Slot)
  | storeValue (owner : Slot) (record member : Nat) (v : Slot)
  -- A record provider's read of a symbolic scalar member into a scalar local (M2b). Like a
  -- descriptor load it names the symbol it claims the member holds, and the claim is checked.
  | loadValue (v loan : Slot) (record member : Nat) (symbol : Slot)
  -- Checked unsigned addition or subtraction of a record provider (M2c): the local `v` denotes the
  -- fresh symbol `d`, defined as `a + b` or `a - b`, once the path facts establish that the result
  -- is representable (no wrap).
  | valueArith (add : Bool) (v : Slot) (a b : Operand) (d : Slot)
  -- M2d: `a * k` (checked: the product is established representable) or `a / k` (the exact
  -- unsigned quotient), `k` a positive constant; the fresh symbol `d` is defined by it.
  | valueScale (mul : Bool) (v : Slot) (a : Operand) (k : Nat) (d : Slot)
  -- M5: `memcpy(child + off, source, n)` into the receiver's owned child, from the byte-source formal
  -- `src` (an ordinal); `off`, `n` and `end` are scalar locals, `end` the checked `off + n`.
  | copyBytes (child off n endv : Slot) (src : Nat)
  | storeFunction (owner : Slot) (record member id : Nat)
  deriving DecidableEq, Repr
inductive Exit | scalar (value : CInt.Expr) | plain | null | package (parent : Slot) | projected (src : Slot) (via : Family)
  | exported (root : Slot) deriving DecidableEq, Repr
-- A target-width unsigned comparison operand: a scalar local or a constant.
inductive Cmp | gt | ge | lt | le | eq | ne deriving DecidableEq, Repr
inductive FailureEffect | preserve | consume deriving DecidableEq, BEq, Repr
inductive Term
  | impossible | ret (result : Exit) | edges (targets : List Nat)
  | branchValue (id yes no : Nat)
  | present (src yes no : Nat) | create (dst : Slot) (via : Family) (yes no : Nat)
  | resize (old tmp allocator key : Slot) (failure : FailureEffect) (yes no : Nat)
  | createSized (dst allocator extentKey yes no : Nat) (destination : Option (Slot × OwnedProjection) := none)
  | replace (child temporary allocator bytes yes no : Nat)
  -- A pure query of a descriptor formal (both edges), and a target-width unsigned
  -- comparison whose edges refine a compared input token.
  | query (descriptor yes no : Nat)
  | compare (op : Cmp) (left right : Operand) (yes no : Nat)
  -- A sized acquisition whose size is a scalar local: the allocation is keyed by
  -- the immutable symbol the local denotes when executed.
  | createValue (dst allocator value yes no : Nat) (destination : Option (Slot × OwnedProjection) := none)
  -- M3: a borrowed receiver's owned child resized through its allocator instance: `old` holds the
  -- child's captured extent, `new` the requested (positive) extent, which the replacement captures.
  | resizeChild (child tmp allocator old new yes no : Nat)
  -- L3b: an indirect call `recv->slot(recv, args…)` through the receiver's own interface, applying the
  -- verified provider's contract summary: `args` the provider's formals after the receiver (a byte source by
  -- the caller's own byte-source ordinal, a size by a scalar local), `current` the symbols the provider's
  -- scalar members hold here (checked), `fresh` one unused symbol slot per scalar member, `test` the int
  -- result's comparison with a literal routing each outcome to `yes` or `no` (none: every outcome to `yes`).
  | dispatch (slot recv provider : Nat) (args : List Nat) (current fresh : List Slot) (test : Option (Cmp × Int))
      (yes no : Nat)
  -- M1: a direct call of a qualified provider (resolved by `directTargets`, not by an interface slot), applying its
  -- summary exactly as a dispatch does (`applicationAdmitted`, `dispatchStores`, `dispatchHistory`).
  | call (recv provider : Nat) (args : List Nat) (current fresh : List Slot) (test : Option (Cmp × Int))
      (yes no : Nat)
  -- M1.2: a direct call of a qualified nullable-entry provider (resolved by `directTargets` to `nullableTargets`):
  -- from a null receiver its null-receiver outcomes (the caller's abstract state unchanged), from a live receiver
  -- the common application of its live summary (`applicationAdmitted`, `dispatchStoresWith`, `dispatchHistoryWith?`).
  | callNullable (recv provider : Nat) (args : List Nat) (current fresh : List Slot) (test : Option (Cmp × Int))
      (yes no : Nat)
  deriving DecidableEq, Repr
structure Block where
  ops : List Effect
  term : Term
  deriving DecidableEq, Repr
structure ScalarSignature where
  parameters : List (Nat × CInt.Ty)
  result : CInt.Ty
  deriving DecidableEq, Repr

structure SharedFormal where
  parameter : Nat
  slot : Slot
  field : ScalarPlace
  offsetBits : Nat
  onNull : Int
  deriving DecidableEq, Repr

-- The declared type of one member of a configured flat record. A data pointer
-- member holds an object representation only: no access, ownership, lifetime or
-- allocator authority is ever derived from it.
inductive MemberKind
  | int (ty : CInt.Ty)
  | dataPointer
  -- A pointer to allocator-descriptor storage. It is the authoritative
  -- representation of such a member; it is never also an opaque pointer cell.
  | descriptor
  -- An ownership-bearing pointer member. Its only representation is the child
  -- owner slot that the program's shape binds to it (`owned_field`); it never
  -- has a cell, so no integer, pointer or descriptor operation applies to it.
  | owned
  -- A function-pointer member written only with a static function designator.
  -- No load, call, dispatch or retention is defined for it.
  | function
  deriving DecidableEq, BEq, Repr

structure RecordMember where
  offset : Nat
  alignment : Nat
  kind : MemberKind
  deriving DecidableEq, BEq, Repr

-- Configured layout of a complete flat struct of integer and data-pointer
-- members, in declaration order. Offsets and alignments are in eight-bit C bytes;
-- `pointerBits` is the target's data-pointer width. Bytes outside every member
-- interval (padding) carry no member and no evidence.
structure IntegerRecordLayout where
  declaration : Nat
  bytes : Nat
  alignment : Nat
  pointerBits : Nat
  members : List RecordMember
  deriving DecidableEq, Repr

def RecordMember.width (pointerBits : Nat) (m : RecordMember) : Nat :=
  match m.kind with
  | .int ty => ty.bits / 8
  | .dataPointer | .descriptor | .owned | .function => pointerBits / 8

def IntegerRecordLayout.offsets (r : IntegerRecordLayout) : List Nat := r.members.map (·.offset)

-- The legacy `integer_record` form: every member is the signature's int type.
def IntegerRecordLayout.uniform (declaration bytes alignment intAlignment : Nat) (ty : CInt.Ty)
    (offsets : List Nat) : IntegerRecordLayout :=
  ⟨declaration,bytes,alignment,0,offsets.map fun o => ⟨o,intAlignment,.int ty⟩⟩

-- Every member lies inside the record at its own alignment, the record alignment
-- is a multiple of every member alignment, and member intervals are ordered and
-- pairwise disjoint.
def IntegerRecordLayout.valid (r : IntegerRecordLayout) : Bool :=
  r.alignment > 0 && r.bytes % r.alignment == 0 && !r.members.isEmpty && r.members.length ≤ 128 &&
  r.members.all (fun m =>
    (match m.kind with
     | .int ty => [16,32,64].contains ty.bits
     | .dataPointer | .descriptor | .owned | .function => [32,64].contains r.pointerBits) &&
    m.alignment > 0 && r.alignment % m.alignment == 0 && m.offset % m.alignment == 0 &&
    m.offset ≤ r.bytes && m.width r.pointerBits ≤ r.bytes - m.offset) &&
  r.members.Pairwise (fun a b => a.offset + a.width r.pointerBits ≤ b.offset)

-- Entry premises of a consumed-record provider (E1-E7): the record owner slot,
-- the premised instance, the symbol of the record's captured extent and its
-- premised base alignment; optionally the descriptor member and its referenced
-- storage, and the owned child with its extent member (nullable: both a null and
-- a live child are replayed).
structure EntryChild where
  slot : Slot
  cap : Nat
  nullable : Bool
  deriving DecidableEq, Repr
-- A borrowed receiver: the caller keeps the record's ownership and lends it for the
-- call. A shared receiver admits reads only; an exclusive receiver admits the record
-- operations of the consumed-record route, and every return must give the record
-- back in its entry lifetime with the entry invariant re-established.
inductive ReceiverMode | shared | exclusive deriving DecidableEq, BEq, Repr
-- A declared relation between symbolic entry values (M2b), by member: `a <= b`, or
-- `x > 0 => a <= b`. A trusted entry premise about the entry symbols, never about the
-- members, which later stores rebind.
inductive EntryRelation | le (a b : Nat) | leIfPositive (x a b : Nat) deriving DecidableEq, BEq, Repr
structure EntryRecord where
  root : Slot
  inst : Slot
  key : Slot
  alignment : Nat
  descriptor : Option (Nat × Slot) := none
  child : Option EntryChild := none
  -- Symbolic scalar entry values (M2b): member and its entry symbol slot.
  scalars : List (Nat × Slot) := []
  relations : List EntryRelation := []
  -- M4: relations declared as exit obligations (opt-in), checked over the members' current symbols
  -- at every return; the scalar member whose value bounds the child's initialized prefix (entry
  -- premise and exit obligation); and whether the resize interface preserves the initialized prefix
  -- (R5: the first min(old, new) bytes keep the original's contents).
  exitRelations : List EntryRelation := []
  initialized : Option Nat := none
  prefixPreserved : Bool := false
  deriving DecidableEq, Repr

-- The successful exit of an exported-record construction (factory route): the
-- exported root from the premised instance with its captured extent symbol and
-- premised base alignment; optionally the descriptor member and the storage it
-- must reference, and the owned child with its extent member.
structure ExitRecord where
  root : Slot
  inst : Slot
  key : Slot
  alignment : Nat
  descriptor : Option (Nat × Slot) := none
  child : Option (Slot × Nat) := none
  deriving DecidableEq, Repr

-- L3b: a verified provider's normal-return outcomes, grouped by returned value and by what happened to the
-- receiver's owned child: kept in its lifetime (preserve), replaced by a new lifetime (replace), or null.
inductive ChildOutcome | preserve | replace | null deriving DecidableEq, Repr
structure OutcomeClass where
  value : Option Int
  child : ChildOutcome
  -- scalar members (ordinals) holding their entry symbol at every return of the class
  unchanged : List Nat
  -- E1: the class's returns all come from the entry state whose owned child is null (true) or live (false)
  entryNull : Bool := false
  deriving DecidableEq, Repr
-- The contract a dispatch applies: the provider's entry declarations and premises, and its outcome classes.
structure DispatchSummary where
  entry : EntryRecord
  layout : IntegerRecordLayout
  sizeBits : Option Nat
  table : Option (Nat × Nat)
  iface : Option (List (Nat × Nat))
  receiver : Option ReceiverMode
  void : Bool
  inputs : List (Nat × String)
  regions : List (Nat × Nat)
  disjoint : List Nat
  unshared : List Nat
  classes : List OutcomeClass
  -- a consumed-record provider: every outcome discharges the record and its child (destruction)
  consumes : Bool := false
  -- the provider's owned-field projections (its child's member)
  owned : List (OwnedProjection × Slot) := []
  deriving DecidableEq, Repr

-- M1.2: a qualified nullable-entry provider's contract: its live-receiver summary (exactly `summaryOf`) and the result
-- values of its null-receiver normal returns (from `nullRootStarts`, where nothing is premised and nothing is live).
structure NullableSummary where
  live : DispatchSummary
  nullValues : List (Option Int)
  deriving DecidableEq, Repr

structure Program where
  slots : List Kind
  shape : Option Shape
  blocks : List Block
  localStorage : Bool := false
  intent : Intent := .construct
  relations : List ExtentRelation := []
  sizeBits : Option Nat := none
  literals : List (Slot × Nat) := []
  initializedThrough : List (Slot × Slot) := []
  resizeSizes : List (Nat × Slot) := []
  viewIndices : List (Slot × Slot) := []
  metadataResults : List (Slot × Slot) := []
  prefixes : List (Slot × Slot × Nat) := []
  windows : List (Slot × Window) := []
  projection : Option (String × String × String) := none
  firstMember : Option (String × String × String) := none
  scalarHeader : List (List String) := []
  scalarBranches : List (Nat × List String) := []
  scalarRequests : List (Nat × Nat) := []
  scalarCreations : List (Nat × Nat × Bool) := [] -- block, byte term, positive-only contract
  -- Block-local typed result definitions. The legacy wire decoder does not
  -- admit these operands until the modular checker also validates its entry.
  ownedProjections : List (OwnedProjection × Slot) := []
  consumedChildren : List (Nat × ChildFormal) := []
  boundChild : Option ChildBinding := none
  voidEntries : List Nat := []
  localEntries : List (Nat × List FormalArgument) := []
  integerRecord : Option IntegerRecordLayout := none
  allocatorAlignments : List (Slot × Nat) := []
  -- Descriptor slots whose instance is supplied by a declared entry premise.
  allocatorInstances : List Slot := []
  sharedFormal : Option SharedFormal := none
  scalarSignature : Option ScalarSignature := none
  voidResult : Bool := false
  entryRecord : Option EntryRecord := none
  -- Borrowed-receiver provider: the shape is `aggregate_borrow` and the mode is declared.
  borrowShape : Bool := false
  receiver : Option ReceiverMode := none
  -- Further provider formals after the receiver (M2a), in signature order: ordinal and kind
  -- (`size` or `byte_source`). Declared only: no slot, value or region is bound to them.
  providerInputs : List (Nat × String) := []
  -- Path arithmetic (M2c): the slot holding the path facts, and the `size` formals bound to scalar
  -- locals denoting fresh symbols (ordinal, local, symbol).
  factsSlot : Option Slot := none
  inputValues : List (Nat × Slot × Slot) := []
  -- M5: trusted caller premises of a byte-source formal, each declared separately: a readable region,
  -- initialized and valid throughout the invocation, of at least the value of a declared `size`
  -- formal (source ordinal, length ordinal); no overlap with the receiver's record or owned child in
  -- any lifetime; no interfering writes during the invocation.
  sourceRegions : List (Nat × Nat) := []
  sourceDisjoint : List Nat := []
  sourceUnshared : List Nat := []
  -- L3a: the configured byte range (offset, size) of the record's function-pointer table, and the
  -- receiver's interface at entry, an entry premise: each slot's byte offset and the designator it holds.
  interfaceTable : Option (Nat × Nat) := none
  entryInterface : Option (List (Nat × Nat)) := none
  -- Exported-record construction: a pointer result (NULL or the export), input
  -- tokens with their conversion width, owned-field extent members and the exit.
  pointerResult : Bool := false
  tokens : List (Slot × Nat) := []
  ownedExtents : List (Slot × Nat × Nat) := []
  exitRecord : Option ExitRecord := none
  designators : List (Nat × String) := []
  -- L3b: provider summaries by provider id, each derived from an embedded, verified provider graph.
  dispatchTargets : List (Nat × DispatchSummary) := []
  -- M1: the ids of `dispatchTargets` a `call` may resolve to (qualified direct providers)
  directTargets : List Nat := []
  -- M1.2: qualified nullable-entry direct targets by provider id (a `call_nullable` resolves to them; never a
  -- dispatch target, never in `dispatchTargets`)
  nullableTargets : List (Nat × NullableSummary) := []
  -- L3d: a borrowed caller's entry root is nullable: besides the premised live record, the null
  -- alternative (the root null, nothing else premised or established) is checked separately.
  entryRootNullable : Bool := false
  deriving DecidableEq, Repr
-- Block-level arithmetic obligations are a projection of actual instructions.
def Program.scalarEvals (p : Program) : List (Nat × Nat) :=
  p.blocks.zipIdx.flatMap fun (b,pc) => b.ops.filterMap fun op => match op with
    | .scalarEval id => some (pc,id)
    | _ => none

-- M3: the program resizes its receiver's child (L3b: or dispatches, which may replace it).
def Program.resizesChild (p : Program) : Bool :=
  p.blocks.any fun b => match b.term with | .resizeChild .. | .dispatch .. | .call .. | .callNullable .. => true | _ => false

structure Fact where
  pc : Nat
  store : Store
  deriving DecidableEq, Repr
inductive Outcome | next (targets : List Fact) | leave (result : Exit)
  deriving DecidableEq, Repr

-- A metadata cell can retain its symbolic byte value after destruction. It
-- contributes no outstanding capability and cannot be used as an owner place.
def vacant : Binding → Bool | .empty | .null | .extent _ | .designates _ | .range _ _ | .value _ | .facts _ => true | _ => false
def owner : Binding → Bool | .owner _ | .sized _ _ | .bytes .. => true | _ => false
-- The instance currently designated by an allocator descriptor slot.
def designated (p : Program) (s : Store) (d : Slot) : Option Slot :=
  match s[d]? with
  | some .empty => if p.allocatorInstances.contains d then some d else none
  | some (.designates i) => some i
  | _ => none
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
-- The symbol a scalar local denotes, or an extent literal itself.
def localSymbol (p : Program) (s : Store) (i : Slot) : Option Slot := do
  match ← p.slots[i]? with
  | .symbol => if (p.literals.lookup i).isSome then pure i else none
  | .extent =>
    let some (.value k) := s[i]? | none
    pure k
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
    ((p.relations.map (·.metadata)) ++ p.metadataResults.map Prod.fst ++ p.initializedThrough.map Prod.snd).foldl (fun t i => t.set i .empty) s
  else s

def clearFields (p : Program) (s : Store) (a : Slot) : Store :=
  match p.shape with
  | some g => if g.parent == a then g.children.foldl (fun t c => t.set c .empty) (clearMetadata p s a) else s
  | none => s
def childrenVacant (p : Program) (s : Store) (a : Slot) : Bool :=
  p.shape.all fun g => g.parent != a || g.children.all fun c => (s[c]?).any vacant

-- A byte-backed receiver already rejects opaque access through any loan chain.
-- Lending it can retain live children when no descendant carries an active
-- permission. Direct child access remains gated by fieldAccess until loan end.
def mayLendChildren (p : Program) (s : Store) (a : Slot) : Bool :=
  childrenVacant p s a ||
    ((s[a]?).any (fun b => match b with | .bytes .. => true | _ => false) &&
     p.shape.all fun g => g.parent != a || g.children.all fun c => permitted s c false)

-- Follow immediate lenders with a decreasing bound, rejecting cycles in supplied facts.
def rooted (s : Store) : Nat → Slot → Mode → Bool
  | 0, _, _ => false
  | n+1, i, required =>
    match s[i]? with
    | some (.loan m parent) =>
        (required == .shared || m == .exclusive) && rooted s n parent m
    | some b => owner b
    | none => false

def independentMetadata (p : Program) (i : Slot) : Bool :=
  p.metadataResults.any (·.1 == i) || p.initializedThrough.any (·.2 == i)

def declaredMetadata (p : Program) (i : Slot) : Bool :=
  p.relations.any (·.metadata == i) || independentMetadata p i

-- Resolve an index from the current store when the view is obtained. Later
-- metadata updates do not retroactively change the bound view's offset.
def metadataMatches (p : Program) (s : Store) (field value : Nat) : Bool :=
  match s[field]? with
  | some (.extent k) => decide (p.literals.lookup k = some value) &&
      p.shape.all fun g => (s[g.parent]?).any owner && permitted s g.parent false
  | _ => false

def indexMatches (p : Program) (s : Store) (v : Slot) (w : Window) : Bool :=
  (p.viewIndices.lookup v).all fun field => metadataMatches p s field w.offset

def requestMatches (p : Program) (s : Store) (field key : Slot) : Bool :=
  (p.literals.lookup key).any (metadataMatches p s field)

-- A readable loan slot has one immutable descriptor at every definition.
-- Ordinary borrows cannot populate that slot, even along a different CFG edge.
private def sliceOrigin (p : Program) (child loan off len : Nat) : Bool :=
  let ops := p.blocks.flatMap Block.ops
  ops.any (fun e => match e with
    | .slice c v o n => v == loan && c == child && o == off && n == len
    | _ => false) &&
  ops.all (fun e => match e with
    | .slice c v o n => v != loan || (c == child && o == off && n == len)
    | .borrow _ _ v => v != loan
    | _ => true)

def accessResource (p : Program) (s : Store) (src : Slot) (write : Bool) : Option Store := do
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

def canStore (s : Store) (arg : Slot) : Bool :=
  match s[arg]? with
  | some (.loan .exclusive backing) =>
    arg != backing && permitted s arg false && permitted (s.set arg .empty) backing false
  | some binding => owner binding && permitted s arg false
  | none => false

private def hasProjectedRelease (p : Program) (s : Store) (src : Slot) (via : Family) : Bool :=
  p.boundChild.any fun b =>
    src == b.child && via == some b.allocation.allocator &&
    p.ownedProjections.lookup b.projection == some src &&
    p.shape.any (fun g => g.parent == b.receiver && g.children.contains src) &&
    s[b.loan]? == some (.loan .exclusive b.receiver) && canStore s b.loan &&
    (s[b.receiver]?).any owner

def releaseResource (p : Program) (s : Store) (src : Slot) (via : Family) : Option Store := do
    guard (!(p.intent == .mutate && rootOfOpen p src) && (s[src]?).any (hasFamily via) && (fieldAccess p s src || hasProjectedRelease p s src via) && childrenVacant p s src &&
           permitted s src false)
    return (relocate (clearFields p s src) src none).set src .empty

/-! ### Path arithmetic of record providers (M2c)

A row `[c, a₀, a₁, …]` asserts `c + Σ aᵢ·xᵢ ≤ 0`, where `xᵢ` is the mathematical (integer) value
of the symbol in slot `i` (`GraphArithmetic.value r env`, with `env i` that value). Every row has
width `p.slots.length + 1`. The facts available at a program point are:

* the path facts in the facts slot (comparison outcomes; definitions of checked results);
* the range of every symbol bound in the store (`lo ≤ x ≤ hi`);
* the declared entry relations (`a ≤ b`), and a conditional one (`x > 0 ⇒ a ≤ b`) only when its
  condition `x ≥ 1` is itself established from the others.

A goal row is established when the negated goal together with these facts is infeasible by
Fourier–Motzkin elimination with a checked certificate (`GraphArithmetic.close`, `close_sound`).
Machine arithmetic is never assumed: an unsigned addition or subtraction is admitted only when its
mathematical result is established to lie in `[0, 2^bits − 1]`; it then equals the C result. -/

def rowWidth (p : Program) : Nat := p.slots.length + 1
-- The constant `c`, and the variable `x_k` (coefficient 1 at column k+1).
def rowConst (p : Program) (c : Int) : GraphArithmetic.Row := c :: List.replicate p.slots.length 0
def rowUnit (p : Program) (k : Slot) : GraphArithmetic.Row :=
  0 :: (List.replicate p.slots.length (0 : Int)).set k 1
def rowAdd (x y : GraphArithmetic.Row) : GraphArithmetic.Row := x.zipWith (· + ·) y
def rowScale (c : Int) (x : GraphArithmetic.Row) : GraphArithmetic.Row := x.map (c * ·)
def rowSub (x y : GraphArithmetic.Row) : GraphArithmetic.Row := rowAdd x (rowScale (-1) y)

-- The linear value of an operand: a constant, an extent literal, or a ranged symbol.
def operandRow (p : Program) (s : Store) : Operand → Option GraphArithmetic.Row
  | .const n => some (rowConst p n)
  | .value v => do
    guard (p.slots[v]? == some .extent)
    let k ← localSymbol p s v
    match p.literals.lookup k with
    | some n => some (rowConst p n)
    | none => match s[k]? with
      | some (.range _ _) => some (rowUnit p k)
      | _ => none

-- `lo ≤ x ≤ hi` for every symbol bound to a range in the store.
def rangeRows (p : Program) (s : Store) : List GraphArithmetic.Row :=
  s.zipIdx.flatMap fun (b,k) => match b with
    | .range lo hi => [rowSub (rowConst p lo) (rowUnit p k), rowSub (rowUnit p k) (rowConst p hi)]
    | _ => []

-- The entry symbol of a declared scalar member.
def entrySymbol (p : Program) (member : Nat) : Option Slot :=
  p.entryRecord.bind fun e => e.scalars.lookup member

-- Unconditional entry relations `a ≤ b`, and conditional ones `(x ≥ 1, a ≤ b)`.
def relationRows (p : Program) : List GraphArithmetic.Row :=
  (p.entryRecord.map (·.relations)).getD [] |>.filterMap fun r => match r with
    | .le a b => do return rowSub (rowUnit p (← entrySymbol p a)) (rowUnit p (← entrySymbol p b))
    | .leIfPositive .. => none
def conditionalRows (p : Program) : List (GraphArithmetic.Row × GraphArithmetic.Row) :=
  (p.entryRecord.map (·.relations)).getD [] |>.filterMap fun r => match r with
    | .leIfPositive x a b => do
      return (rowSub (rowConst p 1) (rowUnit p (← entrySymbol p x)),
              rowSub (rowUnit p (← entrySymbol p a)) (rowUnit p (← entrySymbol p b)))
    | .le .. => none

-- A goal row `r` (`value r ≤ 0`) follows from `ctx`: it is a nonpositive constant, or adding its
-- negation `1 − r ≤ 0` makes `ctx` infeasible.
-- `value r ≥ 1`, i.e. `1 − value r ≤ 0`: the negation of the goal `value r ≤ 0` over the integers.
def negatedGoal : GraphArithmetic.Row → GraphArithmetic.Row
  | c :: cs => (1 - c) :: cs.map Neg.neg
  | [] => [1]

-- Equality substitution (M2d), before elimination: a row `p` whose exact negation is also a premise
-- is an equality (`value p = 0`). When `p` has a coefficient ±1 at a variable column `j` (the last
-- such), every other row `x` of the same width becomes `x − (x[j]·p[j])·p`, which no longer mentions
-- column `j` and has the same value under any valuation satisfying `p = 0`; then `p` and its
-- negation are dropped. Defined result symbols are thus eliminated without the pairwise growth of
-- Fourier–Motzkin elimination. Only rows are rewritten or dropped, so every valuation satisfying the
-- premises satisfies the result (`substitute_holds`).
def substituteRow (x p : GraphArithmetic.Row) (j : Nat) : GraphArithmetic.Row :=
  let t := (x[j]?.getD 0) * (p[j]?.getD 0)
  x.zipWith (fun a b => a - t * b) p

def unitColumn (p : GraphArithmetic.Row) : Option Nat :=
  ((List.range p.length).reverse).find? fun j => j ≥ 1 && (p[j]?.getD 0 == 1 || p[j]?.getD 0 == -1)

def substituteOnce (rows : List GraphArithmetic.Row) : Option (List GraphArithmetic.Row) :=
  match rows.find? (fun p => rows.contains (p.map Neg.neg) && (unitColumn p).isSome) with
  | none => none
  | some p => do
    let j ← unitColumn p
    let q := p.map Neg.neg
    return (rows.filter fun x => x != p && x != q).map fun x =>
      if x.length == p.length then substituteRow x p j else x

def substitute : Nat → List GraphArithmetic.Row → List GraphArithmetic.Row
  | 0, rows => rows
  | fuel + 1, rows => match substituteOnce rows with
    | some next => substitute fuel next
    | none => rows

-- The primary attempt (M2d) eliminates after equality substitution. When it establishes nothing, a
-- fallback eliminates over the original premises: substitution can make rows denser, so that one
-- elimination step exceeds its pair limit where plain elimination does not. Both attempts are
-- bounded by `GraphArithmetic.close`'s premise (96), per-step pair (1024) and coefficient limits, so
-- the total reasoning is at most two bounded eliminations; each conclusion is a checked certificate.
def pathEntails (ctx : GraphArithmetic.Context) (r : GraphArithmetic.Row) : Bool :=
  (match r with
   | c :: cs => cs.all (· == 0) && decide (c ≤ 0)
   | [] => false) ||
  GraphArithmetic.close (substitute (ctx.length + 1) (negatedGoal r :: ctx)) ||
  GraphArithmetic.close (negatedGoal r :: ctx)

private theorem dot_substitute (x p : List Int) (t : Int) (env : Nat → Int) (same : x.length = p.length) :
    CInt.Affine.dot (x.zipWith (fun a b => a - t * b) p) env = CInt.Affine.dot x env - t * CInt.Affine.dot p env := by
  induction x generalizing p env with
  | nil =>
    cases p with
    | nil => simp [CInt.Affine.dot]
    | cons w ws => exact Nat.noConfusion same
  | cons z zs ih =>
    cases p with
    | nil => exact Nat.noConfusion same
    | cons w ws =>
      have lengths : zs.length = ws.length := Nat.succ.inj same
      simp only [List.zipWith_cons_cons, CInt.Affine.dot]
      rw [ih ws _ lengths]
      simp only [Int.sub_mul, Int.mul_add, Int.mul_assoc]
      omega

theorem substituteOnce_holds {rows next : List GraphArithmetic.Row} {env : Nat → Int}
    (h : substituteOnce rows = some next) (valid : GraphArithmetic.Holds rows env) : GraphArithmetic.Holds next env := by
  unfold substituteOnce at h
  split at h
  · exact Option.noConfusion h
  · rename_i p found
    have pin : p ∈ rows := List.mem_of_find?_eq_some found
    have qin : p.map Neg.neg ∈ rows := by
      have := List.find?_some found
      simp only [Bool.and_eq_true, List.contains_iff_mem] at this
      exact this.1
    have hp : GraphArithmetic.value p env ≤ 0 := valid p pin
    have hq : GraphArithmetic.value (p.map Neg.neg) env ≤ 0 := valid _ qin
    have zero : GraphArithmetic.value p env = 0 := by
      have neg := GraphArithmetic.dot_neg p (fun | 0 => 1 | n+1 => env n)
      unfold GraphArithmetic.value at hp hq ⊢
      rw [neg] at hq
      omega
    cases hj : unitColumn p with
    | none => rw [hj] at h; exact Option.noConfusion h
    | some j =>
      rw [hj] at h
      injection h with h
      subst h
      intro x member
      obtain ⟨y, yfilter, rfl⟩ := List.mem_map.mp member
      have yin : y ∈ rows := (List.mem_filter.mp yfilter).1
      have hy : GraphArithmetic.value y env ≤ 0 := valid y yin
      by_cases same : (y.length == p.length) = true
      · rw [if_pos same]
        unfold substituteRow GraphArithmetic.value
        rw [dot_substitute y p _ _ (beq_iff_eq.mp same)]
        unfold GraphArithmetic.value at hy zero
        rw [zero]
        omega
      · rw [if_neg same]
        exact hy

theorem substitute_holds {fuel} {rows : List GraphArithmetic.Row} {env : Nat → Int}
    (valid : GraphArithmetic.Holds rows env) : GraphArithmetic.Holds (substitute fuel rows) env := by
  induction fuel generalizing rows with
  | zero => simpa [substitute] using valid
  | succ n ih =>
    unfold substitute
    split
    · rename_i next h
      exact ih (substituteOnce_holds h valid)
    · exact valid

theorem pathEntails_sound {ctx r env} (h : pathEntails ctx r = true) (valid : GraphArithmetic.Holds ctx env) :
    GraphArithmetic.value r env ≤ 0 := by
  -- The negated goal holds whenever the goal fails; every infeasibility certificate refutes it.
  have negated : 0 < GraphArithmetic.value r env → GraphArithmetic.Holds (negatedGoal r :: ctx) env := by
    intro pos row member
    rcases List.mem_cons.mp member with eq | inside
    · subst row
      cases r with
      | nil => simp [GraphArithmetic.value, CInt.Affine.dot] at pos
      | cons c cs =>
        simp [negatedGoal, GraphArithmetic.value, CInt.Affine.dot, GraphArithmetic.dot_neg] at pos ⊢
        omega
    · exact valid _ inside
  unfold pathEntails at h
  rcases Bool.or_eq_true_iff.mp h with primary | plain
  · rcases Bool.or_eq_true_iff.mp primary with constant | infeasible
    · cases r with
      | nil => simp at constant
      | cons c cs =>
        simp only [Bool.and_eq_true, decide_eq_true_eq] at constant
        simp [GraphArithmetic.value, CInt.Affine.dot, CInt.Affine.dot_zero cs _ constant.1, constant.2]
    · rcases (show 0 < GraphArithmetic.value r env ∨ GraphArithmetic.value r env ≤ 0 by omega) with pos | nonpos
      · exact absurd (substitute_holds (negated pos)) (GraphArithmetic.close_sound infeasible)
      · exact nonpos
  · rcases (show 0 < GraphArithmetic.value r env ∨ GraphArithmetic.value r env ≤ 0 by omega) with pos | nonpos
    · exact absurd (negated pos) (GraphArithmetic.close_sound plain)
    · exact nonpos

-- The facts available at a point: path facts, symbol ranges, unconditional relations, and each
-- conditional relation whose condition is established from those.
def pathContext (p : Program) (s : Store) (rows : List GraphArithmetic.Row) : GraphArithmetic.Context :=
  let base := rows ++ rangeRows p s ++ relationRows p
  base ++ (conditionalRows p).filterMap fun (cond, row) => if pathEntails base cond then some row else none

-- The premises a valuation must satisfy: the base facts, and every conditional relation as an
-- implication. Then every row of the context holds.
theorem pathContext_sound {p s rows env}
    (base : GraphArithmetic.Holds (rows ++ rangeRows p s ++ relationRows p) env)
    (conditional : ∀ cr ∈ conditionalRows p, GraphArithmetic.value cr.1 env ≤ 0 → GraphArithmetic.value cr.2 env ≤ 0) :
    GraphArithmetic.Holds (pathContext p s rows) env := by
  intro r member
  unfold pathContext at member
  rcases List.mem_append.mp member with inBase | activated
  · exact base r inBase
  · obtain ⟨⟨cond, row⟩, mem, sel⟩ := List.mem_filterMap.mp activated
    by_cases e : pathEntails (rows ++ rangeRows p s ++ relationRows p) cond = true
    · simp only [e, if_true, Option.some.injEq] at sel
      subst sel
      exact conditional _ mem (pathEntails_sound e base)
    · have e' : ¬ pathEntails (rows ++ (rangeRows p s ++ relationRows p)) cond = true := by
        simpa [List.append_assoc] using e
      simp [e'] at sel

-- The obligation of a checked operation: `a + b ≤ 2^bits − 1`, or `b ≤ a`.
def arithGoal (p : Program) (add : Bool) (bits : Nat) (ra rb : GraphArithmetic.Row) : GraphArithmetic.Row :=
  if add then rowSub (rowAdd ra rb) (rowConst p (2 ^ bits - 1)) else rowSub rb ra

-- M2d: the obligation of `a * k`, `k·a − (2^bits − 1) ≤ 0`.
def scaleGoal (p : Program) (bits k : Nat) (ra : GraphArithmetic.Row) : GraphArithmetic.Row :=
  rowSub (rowScale k ra) (rowConst p (2 ^ bits - 1))

-- M2d: the rows defining `d`. For `a * k`: `d = k·a`. For `a / k`: the exact unsigned quotient
-- `⌊a / k⌋`, which is the unique integer with `k·d ≤ a ≤ k·d + k − 1` (`quotient_rows`); and, for a
-- constant dividend `c`, `d = c / k` itself.
def scaleRows (p : Program) (mul : Bool) (k : Nat) (ra : GraphArithmetic.Row) (d : Slot) :
    List GraphArithmetic.Row :=
  if mul then [rowSub (rowUnit p d) (rowScale k ra), rowSub (rowScale k ra) (rowUnit p d)]
  else
    let kd := rowScale k (rowUnit p d)
    [rowSub kd ra, rowSub (rowSub ra kd) (rowConst p (k - 1))] ++
    (match ra with
     | c :: cs => if cs.all (· == 0) then
         [rowSub (rowUnit p d) (rowConst p (c / k)), rowSub (rowConst p (c / k)) (rowUnit p d)] else []
     | [] => [])

-- The integer quotient the division rows describe: for `k > 0`, `k·(a / k) ≤ a ≤ k·(a / k) + k − 1`.
theorem quotient_rows (a k : Int) (hk : 0 < k) : k * (a / k) ≤ a ∧ a ≤ k * (a / k) + (k - 1) := by
  have h1 := Int.emod_add_ediv a k
  have h2 := Int.emod_nonneg a (Int.ne_of_gt hk)
  have h3 := Int.emod_lt_of_pos a hk
  constructor <;> omega

-- The rows added by a comparison outcome `l op r` (≠ adds none).
def compareRows (p : Program) (op : Cmp) (rl rr : GraphArithmetic.Row) : List GraphArithmetic.Row :=
  let d := rowSub rl rr
  match op with
  | .gt => [rowAdd (rowScale (-1) d) (rowConst p 1)]
  | .ge => [rowScale (-1) d]
  | .lt => [rowAdd d (rowConst p 1)]
  | .le => [d]
  | .eq => [d, rowScale (-1) d]
  | .ne => []
def Cmp.negate : Cmp → Cmp
  | .gt => .le | .le => .gt | .ge => .lt | .lt => .ge | .eq => .ne | .ne => .eq

def apply (p : Program) (s : Store) : Effect → Option Store
  | .sliceRead child loan off len _ => do
    guard (sliceOrigin p child loan off len && s[loan]? == some (.loan .shared child) &&
           (s[child]?).any owner && permitted s loan true && fieldAccess p s child)
    return s
  | .slice src dst _ _ => do
    guard (p.intent == .construct && p.shape.any (·.children.contains src) &&
           p.slots[dst]? == some .loan && (s[src]?).any owner && (s[dst]?).any vacant &&
           fieldAccess p s src && childrenVacant p s src && permitted s src true)
    return s.set dst (.loan .shared src)
  | .byteAccess child _ _ write => do
    guard (p.intent == .construct && p.shape.any (·.children.contains child) &&
           (s[child]?).any owner && fieldAccess p s child && permitted s child (!write))
    return s
  | .checkMetadata field key => if requestMatches p s field key then some s else none
  | .setNull dst => do
    guard (!rootOfOpen p dst && (s[dst]?).any vacant && fieldAccess p s dst && permitted s dst false)
    return s.set dst .null
  | .alloc dst => do
    guard (!rootOfOpen p dst && (s[dst]?).any vacant && fieldAccess p s dst && permitted s dst false)
    return s.set dst (.owner none)
  | .move src dst => do
    let binding ← s[src]?
    guard (owner binding && !rootOfOpen p src && !rootOfOpen p dst && src != dst && (s[dst]?).any vacant && fieldAccess p s src && fieldAccess p s dst &&
           childrenVacant p s src && permitted s src false && permitted s dst false &&
           p.shape.all (fun g => src != g.parent || !g.children.contains dst))
    return ((relocate (clearMetadata p (clearFields p s src) dst) src (some dst)).set src .empty).set dst binding
  | .destroy src via => releaseResource p s src via
  | .destroySized src allocator _ => releaseResource p s src (some allocator)
  | .releaseSized src descriptor _ _ | .releaseMember src descriptor _ _ _ => do
    let i ← designated p s descriptor
    releaseResource p s src (some i)
  | .allocatorCopy src dst => do
    guard (src != dst && p.slots[src]? == some .allocator && p.slots[dst]? == some .allocator)
    return s.set dst (match designated p s src with | some i => .designates i | none => .null)
  | .allocatorRequire descriptor i => do
    guard (designated p s descriptor == some i)
    return s
  | .allocatorInvalidate descriptor => do
    guard (p.slots[descriptor]? == some .allocator)
    return s.set descriptor .null
  | .borrow mode src dst => do
    guard (rooted s (s.length+1) src mode && (s[dst]?).any vacant && fieldAccess p s src &&
           mayLendChildren p s src && permitted s src (mode == .shared))
    return s.set dst (.loan mode src)
  | .finish src => do
    guard (permitted s src false)
    match ← s[src]? with
    | .loan .. | .view .. => return s.set src .empty
    | _ => none
  | .access src write => accessResource p s src write
  | .argumentInt _ | .callLocal .. => none
  | .scalarEval _ | .defineScalar _ | .storeMember .. | .loadMember .. | .storePointer .. | .testPointer .. | .storeDescriptor .. | .loadDescriptor .. | .storeRoot .. | .loadRoot .. | .storeValue .. | .storeFunction .. => some s
  | .valueInput v t => do
    -- The token of one input conversion, produced once, spans its whole width.
    let bits ← p.tokens.lookup t
    guard (p.exitRecord.isSome && p.slots[v]? == some .extent && p.slots[t]? == some .symbol &&
           s[t]? == some .empty && v != t)
    return (s.set t (.range 0 (2 ^ bits - 1))).set v (.value t)
  | .valueArith add v a b d => do
    -- A checked unsigned addition or subtraction: its result is established representable from
    -- the facts at this point; the fresh symbol `d` is then defined by it.
    let f ← p.factsSlot
    let some (.facts rows) := s[f]? | none
    let bits ← p.sizeBits
    let ra ← operandRow p s a
    let rb ← operandRow p s b
    guard (pathEntails (pathContext p s rows) (arithGoal p add bits ra rb))
    guard (p.slots[v]? == some .extent && p.slots[d]? == some .symbol && s[d]? == some .empty &&
           v != d && f != d && f != v)
    let result := if add then rowAdd ra rb else rowSub ra rb
    let defs := [rowSub (rowUnit p d) result, rowSub result (rowUnit p d)]
    return ((s.set d (.range 0 (2 ^ bits - 1))).set v (.value d)).set f (.facts (rows ++ defs))
  | .copyBytes c _ _ _ _ => do
    -- M5: the store-level authority of a copy into the receiver's owned child: an exclusive
    -- receiver's premised child, live (an owner, or an installed replacement), not lent. Every
    -- other obligation is established on the history (`copyObligations`); no binding changes.
    let e ← p.entryRecord
    let ch ← e.child
    let live : Bool := match s[c]? with
      | some (.owner (some _)) | some (.bytes (some _) _ _) => true
      | _ => false
    guard (p.receiver == some .exclusive && ch.slot == c && live && permitted s c false)
    return s
  | .valueScale mul v a k d => do
    -- M2d: multiplication by a constant (checked) or division by a positive constant (exact).
    let f ← p.factsSlot
    let some (.facts rows) := s[f]? | none
    let bits ← p.sizeBits
    let ra ← operandRow p s a
    guard (0 < k && k < 2 ^ bits)
    guard (!mul || pathEntails (pathContext p s rows) (scaleGoal p bits k ra))
    guard (p.slots[v]? == some .extent && p.slots[d]? == some .symbol && s[d]? == some .empty &&
           v != d && f != d && f != v)
    return ((s.set d (.range 0 (2 ^ bits - 1))).set v (.value d)).set f (.facts (rows ++ scaleRows p mul k ra d))
  | .loadValue v loan _ _ k => do
    -- The local denotes the claimed entry symbol (the claim is checked on the history).
    guard (p.slots[v]? == some .extent && p.slots[k]? == some .symbol && v != loan &&
           (p.entryRecord.any fun e => !e.scalars.isEmpty))
    return s.set v (.value k)
  | .valueSet v src => do
    -- A local is rebound to an extent literal or to another local's symbol; the
    -- symbol itself is immutable.
    -- Factories, and (M2d) record providers with path facts: a reassigned scalar local.
    guard ((p.exitRecord.isSome || p.factsSlot.isSome) && p.slots[v]? == some .extent && v != src &&
           (p.tokens.lookup src).isNone &&
           ((p.slots[src]? == some .symbol && (p.literals.lookup src).isSome) || p.slots[src]? == some .extent))
    let k ← localSymbol p s src
    return s.set v (.value k)
  | .readField src _ => accessResource p s src false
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
           else declaredMetadata p dest &&
                p.shape.any (fun g => (s[g.parent]?).any owner && permitted s g.parent false))
    let k ← token p s source
    return s.set dest (.extent k)
  | .bindView src dst => do
    let w ← p.windows.lookup dst
    guard (s[dst]? == some .empty && bounded p s src w && fieldAccess p s src &&
           windowAllowed s src w && indexMatches p s dst w)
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

-- A separate package postcondition relates a stored scalar to initialized
-- bytes. This check creates neither a byte allocation nor initialized data.
def initializedThroughField (p : Program) (s : Store) (pair : Slot × Slot) : Bool :=
  match s[pair.1]?,s[pair.2]? with
  | some (.bytes _ _ initialized), some (.extent k) =>
    (p.literals.lookup k).any fun n => decide (n ≤ initialized)
  | _,_ => false

def close (p : Program) (s : Store) (e : Exit) : Bool :=
  match p.shape, e with
  | none, .plain => p.projection.isNone && s.all vacant
  | none, .null => p.projection.isSome && s.all vacant
  | none, .projected src via =>
    p.projection.isSome && (s[src]?).any (hasFamily via) && permitted s src false &&
    ((relocate s src none).set src .empty).all vacant
  | some _, .plain => (p.localStorage || p.intent == .drop) && s.all vacant
  | some _, .null => !p.localStorage && p.intent == .construct && s.all vacant
  | some g, .package root =>
    !p.localStorage && p.intent != .drop && root == g.parent && exactExport (afterExport s g) g && p.relations.all (equalExtent s) &&
    (p.prefixes.all (establishedPrefix s) &&
      ((p.metadataResults.all fun (i,k) => decide (s[i]? = some (.extent k))) &&
       p.initializedThrough.all (initializedThroughField p s)))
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

-- Only explicit null qualifies for first allocation. Empty denotes an
-- uninitialized or moved binding; reading it as a null C pointer is invalid.
def resizeBytes (p : Program) (s : Store) (old tmp a key : Slot) (failure : FailureEffect) :
    Option (Store × Store) := do
  let size ← p.literals.lookup key
  let bits ← p.sizeBits
  guard ([32,64].contains bits && 0 < size && size < 2 ^ bits && old != tmp &&
         (s[tmp]?).any vacant && permitted s old false && permitted s tmp false &&
         fieldAccess p s old && p.shape.all fun g => old != g.parent && !(members g).contains tmp)
  match ← s[old]? with
  | .null => return (s.set tmp (.bytes (some a) key 0), s.set tmp .null)
  | .bytes (some via) k initialized =>
    let capacity ← p.literals.lookup k
    guard (a == via && 0 < capacity && capacity < 2 ^ bits && initialized ≤ capacity)
    let retired := (relocate s old none).set old .empty
    return (retired.set tmp (.bytes (some a) key (min initialized size)),
            (if failure = .consume then retired else s).set tmp .null)
  | _ => none

-- A symbol is a positive extent: a positive literal, or a token whose current
-- range excludes zero.
def positiveKey (p : Program) (s : Store) (k : Slot) : Bool :=
  (p.literals.lookup k).any (· > 0) || (match s[k]? with | some (.range lo _) => lo > 0 | _ => false)

-- The value of a comparison operand: a constant, an extent literal, or a token
-- with its current range (`some token`).
def operandRange (p : Program) (s : Store) : Operand → Option (Option Slot × Nat × Nat)
  | .const n => some (none, n, n)
  | .value v => do
    guard (p.slots[v]? == some .extent)
    let k ← localSymbol p s v
    match p.literals.lookup k with
    | some n => some (none, n, n)
    | none => match s[k]? with
      | some (.range lo hi) => some (some k, lo, hi)
      | _ => none

def Cmp.holds : Cmp → Nat → Nat → Bool
  | .gt, a, b => decide (a > b) | .ge, a, b => decide (a ≥ b) | .lt, a, b => decide (a < b)
  | .le, a, b => decide (a ≤ b) | .eq, a, b => decide (a = b) | .ne, a, b => decide (a ≠ b)
def Cmp.flip : Cmp → Cmp | .gt => .lt | .lt => .gt | .ge => .le | .le => .ge | c => c

private def clipRange (a b : Nat) : Option (Nat × Nat) := if a ≤ b then some (a,b) else none

-- The ranges of `x` in [lo,hi] with `x op k` (first) and with its negation (second).
def Cmp.refine (op : Cmp) (lo hi k : Nat) : Option (Nat × Nat) × Option (Nat × Nat) :=
  match op with
  | .gt => (clipRange (max lo (k+1)) hi, clipRange lo (min hi k))
  | .ge => (clipRange (max lo k) hi, if k = 0 then none else clipRange lo (min hi (k-1)))
  | .lt => (if k = 0 then none else clipRange lo (min hi (k-1)), clipRange (max lo k) hi)
  | .le => (clipRange lo (min hi k), clipRange (max lo (k+1)) hi)
  | .eq => (pinned lo hi k, without lo hi k)
  | .ne => (without lo hi k, pinned lo hi k)
where
  -- Equality pins the token; disequality removes `k` only when it is an endpoint.
  pinned (lo hi k : Nat) : Option (Nat × Nat) := if lo ≤ k ∧ k ≤ hi then some (k,k) else none
  without (lo hi k : Nat) : Option (Nat × Nat) :=
    if lo = k ∧ hi = k then none else if lo = k then some (lo+1,hi) else if hi = k then some (lo,hi-1) else some (lo,hi)

-- Feasible outcomes of a target-width unsigned comparison, each with its store:
-- an outcome on which a token is compared with a constant carries the token's
-- refined range.
-- The store an admitted checked operation produces (M2c).
theorem valueArith_store {p : Program} {s s' : Store} {add : Bool} {v d : Slot} {a b : Operand}
    (ok : apply p s (.valueArith add v a b d) = some s') :
    ∃ f rows bits ra rb, p.factsSlot = some f ∧ s[f]? = some (.facts rows) ∧ p.sizeBits = some bits ∧
      operandRow p s a = some ra ∧ operandRow p s b = some rb ∧
      pathEntails (pathContext p s rows) (arithGoal p add bits ra rb) = true ∧
      s' = ((s.set d (.range 0 (2 ^ bits - 1))).set v (.value d)).set f
        (.facts (rows ++ [rowSub (rowUnit p d) (if add then rowAdd ra rb else rowSub ra rb),
                          rowSub (if add then rowAdd ra rb else rowSub ra rb) (rowUnit p d)])) := by
  unfold apply at ok
  cases hf : p.factsSlot with
  | none => simp [hf] at ok
  | some f =>
    cases hs : s[f]? with
    | none => simp [hf, hs] at ok
    | some bnd =>
      cases bnd
      case facts rows =>
        cases hb : p.sizeBits with
        | none => simp [hf, hs, hb] at ok
        | some bits =>
          cases ha : operandRow p s a with
          | none => simp [hf, hs, hb, ha] at ok
          | some ra =>
            cases hrb : operandRow p s b with
            | none => simp [hf, hs, hb, ha, hrb] at ok
            | some rb =>
              by_cases e : pathEntails (pathContext p s rows) (arithGoal p add bits ra rb) = true
              · simp only [hf, hs, hb, ha, hrb, e, bind, Option.bind, guard, failure, pure, if_true] at ok
                split at ok
                next => simp at ok
                next =>
                  simp only [Option.some.injEq] at ok
                  exact ⟨f, rows, bits, ra, rb, rfl, hs, rfl, rfl, rfl, e, ok.symm⟩
              · simp [hf, hs, hb, ha, hrb, e, guard, failure] at ok
      all_goals simp [hf, hs] at ok

-- Soundness of checked arithmetic (M2c): an admitted operation's obligation holds for every
-- valuation satisfying the facts at that point; so its mathematical result lies in
-- `[0, 2^bits − 1]` and the C operation does not wrap.
-- M5: a copy changes no binding.
theorem copyBytes_store {p s c o n d x s'} (ok : apply p s (.copyBytes c o n d x) = some s') : s' = s := by
  unfold apply at ok
  cases he : p.entryRecord with
  | none => simp [he] at ok
  | some e =>
    cases hc : e.child with
    | none => simp [he, hc] at ok
    | some ch =>
      simp only [he, hc, bind, Option.bind, pure, guard, failure] at ok
      split at ok
      · exact Option.noConfusion ok
      · exact (Option.some.inj ok).symm

theorem valueArith_obligation {p s add v a b d s'} (ok : apply p s (.valueArith add v a b d) = some s') :
    ∃ f rows bits ra rb, p.factsSlot = some f ∧ s[f]? = some (.facts rows) ∧ p.sizeBits = some bits ∧
      operandRow p s a = some ra ∧ operandRow p s b = some rb ∧
      ∀ env, GraphArithmetic.Holds (pathContext p s rows) env →
        GraphArithmetic.value (arithGoal p add bits ra rb) env ≤ 0 := by
  obtain ⟨f, rows, bits, ra, rb, hf, hs, hb, ha, hrb, e, _⟩ := valueArith_store ok
  exact ⟨f, rows, bits, ra, rb, hf, hs, hb, ha, hrb, fun env holds => pathEntails_sound e holds⟩

-- The store an admitted scaling produces (M2d).
theorem valueScale_store {p : Program} {s s' : Store} {mul : Bool} {v d : Slot} {a : Operand} {k : Nat}
    (ok : apply p s (.valueScale mul v a k d) = some s') :
    ∃ f rows bits ra, p.factsSlot = some f ∧ s[f]? = some (.facts rows) ∧ p.sizeBits = some bits ∧
      operandRow p s a = some ra ∧ 0 < k ∧ k < 2 ^ bits ∧
      (mul = true → pathEntails (pathContext p s rows) (scaleGoal p bits k ra) = true) ∧
      s' = ((s.set d (.range 0 (2 ^ bits - 1))).set v (.value d)).set f (.facts (rows ++ scaleRows p mul k ra d)) := by
  unfold apply at ok
  cases hf : p.factsSlot with
  | none => simp [hf] at ok
  | some f =>
    cases hs : s[f]? with
    | none => simp [hf, hs] at ok
    | some bnd =>
      cases bnd
      case facts rows =>
        cases hb : p.sizeBits with
        | none => simp [hf, hs, hb] at ok
        | some bits =>
          cases ha : operandRow p s a with
          | none => simp [hf, hs, hb, ha] at ok
          | some ra =>
            by_cases hk : (0 < k ∧ k < 2 ^ bits)
            · by_cases e : (!mul || pathEntails (pathContext p s rows) (scaleGoal p bits k ra)) = true
              · simp only [hf, hs, hb, ha, bind, Option.bind, guard, failure, pure] at ok
                simp only [show (decide (0 < k) && decide (k < 2 ^ bits)) = true by simp [hk.1, hk.2], if_true,
                  e] at ok
                split at ok
                next => simp at ok
                next =>
                  simp only [Option.some.injEq] at ok
                  refine ⟨f, rows, bits, ra, rfl, hs, rfl, rfl, hk.1, hk.2, ?_, ok.symm⟩
                  intro m
                  simpa [m] using e
              · simp only [hf, hs, hb, ha, bind, Option.bind, guard, failure, pure] at ok
                simp only [show (decide (0 < k) && decide (k < 2 ^ bits)) = true by simp [hk.1, hk.2], if_true] at ok
                simp [e] at ok
            · simp only [hf, hs, hb, ha, bind, Option.bind, guard, failure, pure] at ok
              have : (decide (0 < k) && decide (k < 2 ^ bits)) = false := by
                cases h1 : decide (0 < k) <;> cases h2 : decide (k < 2 ^ bits)
                all_goals first | rfl | exact absurd ⟨of_decide_eq_true h1, of_decide_eq_true h2⟩ hk
              simp [this] at ok
      all_goals simp [hf, hs] at ok

-- Soundness of checked multiplication (M2d): an admitted `a * k`'s obligation holds for every
-- valuation satisfying the facts at that point, so `k·a ≤ 2^bits − 1` and the C operation does not
-- wrap. Division by a positive constant has no obligation; its rows are exact (`quotient_rows`).
theorem valueScale_obligation {p s v a k d s'} (ok : apply p s (.valueScale true v a k d) = some s') :
    ∃ f rows bits ra, p.factsSlot = some f ∧ s[f]? = some (.facts rows) ∧ p.sizeBits = some bits ∧
      operandRow p s a = some ra ∧ 0 < k ∧
      ∀ env, GraphArithmetic.Holds (pathContext p s rows) env →
        GraphArithmetic.value (scaleGoal p bits k ra) env ≤ 0 := by
  obtain ⟨f, rows, bits, ra, hf, hs, hb, ha, hk, _, e, _⟩ := valueScale_store ok
  exact ⟨f, rows, bits, ra, hf, hs, hb, ha, hk, fun env holds => pathEntails_sound (e rfl) holds⟩

-- A record provider's comparison (M2c): a comparison of two constants has its one outcome; any
-- other has both, each extending the path facts with its outcome (`≠` adds none).
def providerCompare (p : Program) (s : Store) (op : Cmp) (l r : Operand) : Option (List (Bool × Store)) := do
  let f ← p.factsSlot
  let some (.facts rows) := s[f]? | none
  let bits ← p.sizeBits
  let rl ← operandRow p s l
  let rr ← operandRow p s r
  match rl, rr with
  | cl :: ls, cr :: rs =>
    if ls.all (· == 0) && rs.all (· == 0) then
      guard (0 ≤ cl && 0 ≤ cr && cl < 2 ^ bits && cr < 2 ^ bits)
      return [(op.holds cl.toNat cr.toNat, s)]
    else
      return [(true, s.set f (.facts (rows ++ compareRows p op rl rr))),
              (false, s.set f (.facts (rows ++ compareRows p op.negate rl rr)))]
  | _, _ => none

def compareOutcomes' (p : Program) (s : Store) (op : Cmp) (l r : Operand) : Option (List (Bool × Store)) := do
  let bits ← p.sizeBits
  guard p.exitRecord.isSome
  let (lt, llo, lhi) ← operandRange p s l
  let (rt, rlo, rhi) ← operandRange p s r
  guard (lhi < 2 ^ bits && rhi < 2 ^ bits)
  let refined (t : Slot) (o : Cmp) (lo hi k : Nat) : List (Bool × Store) :=
    let (y,n) := o.refine lo hi k
    (y.toList.map fun (a,b) => (true, s.set t (.range a b))) ++ (n.toList.map fun (a,b) => (false, s.set t (.range a b)))
  match lt, rt with
  | none, none => return [(op.holds llo rlo, s)]
  | some a, some b => do guard (a == b); return [(op.holds 0 0, s)]
  | some a, none => return refined a op llo lhi rlo
  | none, some b => return refined b op.flip rlo rhi llo

def compareOutcomes (p : Program) (s : Store) (op : Cmp) (l r : Operand) : Option (List (Bool × Store)) :=
  if p.factsSlot.isSome then providerCompare p s op l r else compareOutcomes' p s op l r

def compareTargets (p : Program) (s : Store) (op : Cmp) (l r : Operand) (yes no : Nat) : Option (List Fact) := do
  let outcomes ← compareOutcomes p s op l r
  return outcomes.map fun (taken, s') => ⟨if taken then yes else no, s'⟩

theorem compareTargets_pc (ok : compareTargets p s op l r yes no = some fs) (m : f ∈ fs) :
    f.pc = yes ∨ f.pc = no := by
  simp only [compareTargets,bind,Option.bind_eq_some] at ok
  obtain ⟨outs,_,h⟩ := ok
  simp only [pure,Option.some.injEq] at h
  subst h
  obtain ⟨⟨taken,_⟩,_,rfl⟩ := List.mem_map.mp m
  cases taken <;> simp

-- M3: the two stores of a child resize. Success retires the child (its slot vacated) and `t` owns
-- the replacement, from the same instance, capturing `new`'s symbol as its extent, with no
-- initialized prefix; failure leaves every binding as it was and `t` null. The request is positive
-- by the path facts.
-- The instance of a live owner binding: an entry child (`.owner`) or an installed replacement (`.bytes`).
def ownerInstance : Option Binding → Option Slot
  | some (.owner (some i)) | some (.bytes (some i) _ _) => some i
  | _ => none

def resizeChildStores (p : Program) (s : Store) (c t a old new : Slot) : Option (Store × Store) := do
  let i ← ownerInstance s[c]?
  let fs ← p.factsSlot
  let some (.facts rows) := s[fs]? | none
  let k ← localSymbol p s new
  let rk ← operandRow p s (.value new)
  guard (designated p s a == some i && c != t && (s[t]?).any vacant && permitted s c false &&
         permitted s t false && p.slots[old]? == some .extent && p.slots[t]? == some .owner &&
         pathEntails (pathContext p s rows) (rowSub (rowConst p 1) rk))
  return (((relocate s c none).set c .empty).set t (.bytes (some i) k 0), s.set t .null)

-- L3b: dispatch outcomes (store side). One fact per outcome class and assignment of the provider's
-- conditional exit relations (`x > 0 ⇒ a ≤ b` split as `x ≤ 0`, or `x ≥ 1 ∧ a ≤ b`).
def slotRow (p : Program) (k : Slot) : GraphArithmetic.Row :=
  match p.literals.lookup k with
  | some n => rowConst p n
  | none => rowUnit p k

def postSymbol (S : DispatchSummary) (cl : OutcomeClass) (current fresh : List Slot) (m : Nat) : Option Slot := do
  let j ← S.entry.scalars.findIdx? (·.1 == m)
  if cl.unchanged.contains m then current[j]? else fresh[j]?

def conditionCombos (p : Program) : List (GraphArithmetic.Row × GraphArithmetic.Row) → List (List GraphArithmetic.Row)
  | [] => [[]]
  | (rx, rab) :: rest => (conditionCombos p rest).flatMap fun r => [rx :: r, rowSub (rowConst p 1) rx :: rab :: r]

def dispatchRelations (p : Program) (S : DispatchSummary) (cl : OutcomeClass) (current fresh : List Slot) :
    Option (List GraphArithmetic.Row × List (GraphArithmetic.Row × GraphArithmetic.Row)) :=
  let post := fun m => (postSymbol S cl current fresh m).map (slotRow p)
  S.entry.exitRelations.foldlM (init := (([] : List GraphArithmetic.Row), ([] : List (GraphArithmetic.Row × GraphArithmetic.Row))))
    fun acc r => match r with
      | .le a b => do return (acc.1 ++ [rowSub (← post a) (← post b)], acc.2)
      | .leIfPositive x a b => do return (acc.1, acc.2 ++ [((← post x), rowSub (← post a) (← post b))])

def cmpInt : Cmp → Int → Int → Bool
  | .gt, a, b => decide (a > b) | .ge, a, b => decide (a ≥ b) | .lt, a, b => decide (a < b)
  | .le, a, b => decide (a ≤ b) | .eq, a, b => a == b | .ne, a, b => a != b

def dispatchTarget (test : Option (Cmp × Int)) (value : Option Int) (yes no : Nat) : Nat :=
  match test, value with
  | some (op, k), some v => if cmpInt op v k then yes else no
  | _, _ => yes

-- The index of the provider's extent member among its scalars (a replacement's captured extent).
def capIndex (S : DispatchSummary) : Option Nat := do
  let c ← S.entry.child
  S.entry.scalars.findIdx? (·.1 == c.cap)

-- The caller's store after one outcome class: each changed scalar's fresh symbol ranges over size_t (a
-- replacement's captured extent, its extent member's fresh symbol, from 1); a replacement's child binding.
-- The fresh symbols an outcome class binds: each changed scalar's, ranging over size_t (a replacement's captured
-- extent from 1).
def freshBindings (S : DispatchSummary) (cl : OutcomeClass) (fresh : List Slot) (bits : Nat) :
    Option (List (Slot × Binding)) :=
  (S.entry.scalars.zipIdx.filter fun (x : (Nat × Slot) × Nat) => !cl.unchanged.contains x.1.1).mapM
    fun (x : (Nat × Slot) × Nat) => do
      let k ← fresh[x.2]?
      return (k, .range (if cl.child == .replace && capIndex S == some x.2 then 1 else 0) (2 ^ bits - 1))

def bindAll (s : Store) (pairs : List (Slot × Binding)) : Store := pairs.foldl (fun st (x : Slot × Binding) => st.set x.1 x.2) s

def classStore (p : Program) (s : Store) (S : DispatchSummary) (cl : OutcomeClass) (fresh : List Slot) : Option Store :=
  match p.entryRecord with
  | none => none
  | some e =>
    -- destruction: the record and its child are discharged; no permission remains
    if S.consumes then
      some (match e.child with | some c => (s.set e.root .empty).set c.slot .empty | none => s.set e.root .empty)
    else match freshBindings S cl fresh (p.sizeBits.getD 64) with
      | none => none
      | some pairs =>
        match cl.child with
        | .replace =>
          match e.child, capIndex S with
          | some c, some j =>
            if cl.unchanged.contains c.cap then none
            else (fresh[j]?).map fun k => (bindAll s pairs).set c.slot (.bytes (some e.inst) k 0)
          | _, _ => none
        -- a null child at the provider's return: the caller's child is null (its lifetime ended or never began)
        | .null => some (match e.child with | some c => (bindAll s pairs).set c.slot .null | none => bindAll s pairs)
        | _ => some (bindAll s pairs)

def splitCount (S : DispatchSummary) : Nat :=
  2 ^ (S.entry.exitRelations.filter fun r => match r with | .leIfPositive .. => true | _ => false).length

def dispatchFacts (p : Program) (s : Store) (S : DispatchSummary) (fs : Slot) (rows : List GraphArithmetic.Row)
    (current fresh : List Slot) (test : Option (Cmp × Int)) (yes no : Nat) : Option (List Fact) := do
  let perClass ← S.classes.mapM fun cl => do
    let (plain, conds) ← dispatchRelations p S cl current fresh
    let st ← classStore p s S cl fresh
    let combos := conditionCombos p conds
    if combos.length == splitCount S then
      some (combos.map fun combo => (⟨dispatchTarget test cl.value yes no, st.set fs (.facts (rows ++ plain ++ combo))⟩ : Fact))
    else none
  return perClass.flatten

theorem mapM_option_mem {α β} {g : α → Option β} : ∀ {xs : List α} {ys : List β}, xs.mapM g = some ys →
    ∀ y ∈ ys, ∃ x ∈ xs, g x = some y
  | [], ys, h, y, mem => by simp at h; subst h; cases mem
  | x :: xs, ys, h, y, mem => by
    simp only [List.mapM_cons, bind, Option.bind_eq_some, pure, Option.some.injEq] at h
    obtain ⟨b, hb, rest, hr, rfl⟩ := h
    rcases List.mem_cons.mp mem with rfl | inner
    · exact ⟨x, List.mem_cons_self .., hb⟩
    · obtain ⟨x', mx, hx⟩ := mapM_option_mem hr y inner
      exact ⟨x', List.mem_cons_of_mem _ mx, hx⟩

theorem dispatchTarget_dest (test : Option (Cmp × Int)) (v : Option Int) (yes no : Nat) :
    dispatchTarget test v yes no = yes ∨ dispatchTarget test v yes no = no := by
  unfold dispatchTarget
  split
  · split <;> simp
  · simp

theorem dispatchFacts_pc {p s S fs rows current fresh test yes no out x}
    (ok : dispatchFacts p s S fs rows current fresh test yes no = some out) (mem : x ∈ out) :
    x.pc = yes ∨ x.pc = no := by
  unfold dispatchFacts at ok
  simp only [bind, Option.bind_eq_some, pure, Option.some.injEq] at ok
  obtain ⟨perClass, hp, rfl⟩ := ok
  obtain ⟨l, ml, hx⟩ := List.mem_flatten.mp mem
  obtain ⟨cl, _, hcl⟩ := mapM_option_mem hp l ml
  simp only [Option.bind_eq_some] at hcl
  obtain ⟨⟨plain, conds⟩, _, st, _, rest⟩ := hcl
  split at rest
  · simp only [Option.some.injEq] at rest
    subst rest
    obtain ⟨_, _, rfl⟩ := List.mem_map.mp hx
    exact dispatchTarget_dest test cl.value yes no
  · cases rest

-- E1: a program's owned child is null in this store (no owned child: false), and in this history (no live child).
def childNullIn (p : Program) (s : Store) : Bool :=
  match p.entryRecord.bind (·.child) with
  | some c => s[c.slot]? == some .null
  | none => false

-- E1: the classes applicable from an entry state whose owned child is null (`b`), or live. A consuming summary's
-- (destruction) class applies whatever the child's state.
def withEntry (S : DispatchSummary) (b : Bool) : DispatchSummary :=
  if S.consumes then S else {S with classes := S.classes.filter (·.entryNull == b)}

def dispatchStores (p : Program) (s : Store) (provider : Nat) (current fresh : List Slot) (test : Option (Cmp × Int))
    (yes no : Nat) : Option (List Fact) := do
  let S0 ← p.dispatchTargets.lookup provider
  let S := withEntry S0 (childNullIn p s)
  let fs ← p.factsSlot
  let some (.facts rows) := s[fs]? | none
  guard (!S.classes.isEmpty && current.length == S.entry.scalars.length && fresh.length == S.entry.scalars.length)
  dispatchFacts p s S fs rows current fresh test yes no

theorem dispatchStores_pc {p s pr cur fr test yes no out x}
    (ok : dispatchStores p s pr cur fr test yes no = some out) (mem : x ∈ out) : x.pc = yes ∨ x.pc = no := by
  unfold dispatchStores at ok
  simp only [bind, Option.bind_eq_some] at ok
  obtain ⟨S, _, fs, _, ok⟩ := ok
  split at ok
  · simp only [guard, failure, Option.bind_eq_some] at ok
    obtain ⟨_, _, ok⟩ := ok
    exact dispatchFacts_pc ok mem
  · cases ok

-- M1.2: the common store application with the summary given: `dispatchStores`' body after its lookup (equal to it
-- through the lookup, `dispatchStores_with`); the live-receiver case of `call_nullable` applies it to the live summary.
def dispatchStoresWith (p : Program) (s : Store) (S0 : DispatchSummary) (current fresh : List Slot)
    (test : Option (Cmp × Int)) (yes no : Nat) : Option (List Fact) := do
  let S := withEntry S0 (childNullIn p s)
  let fs ← p.factsSlot
  let some (.facts rows) := s[fs]? | none
  guard (!S.classes.isEmpty && current.length == S.entry.scalars.length && fresh.length == S.entry.scalars.length)
  dispatchFacts p s S fs rows current fresh test yes no

theorem dispatchStores_with (p : Program) (s : Store) (pr : Nat) (cur fr : List Slot) (test : Option (Cmp × Int))
    (yes no : Nat) :
    dispatchStores p s pr cur fr test yes no =
      (p.dispatchTargets.lookup pr).bind (fun S0 => dispatchStoresWith p s S0 cur fr test yes no) := by
  unfold dispatchStores dispatchStoresWith
  cases p.dispatchTargets.lookup pr <;> rfl

-- M1.2: the null-receiver successors: one per null-receiver result value, routed by the test; the store unchanged.
def nullCallStores (s : Store) (N : NullableSummary) (test : Option (Cmp × Int)) (yes no : Nat) : List Fact :=
  N.nullValues.map fun v => ⟨dispatchTarget test v yes no, s⟩

-- M1.2: the successors of a `call_nullable` (store-only: the null case is the root slot holding null, which
-- `nullableCallAdmitted` confirms against the history).
def nullableSuccessors (p : Program) (s : Store) (recv provider : Nat) (current fresh : List Slot)
    (test : Option (Cmp × Int)) (yes no : Nat) : Option (List Fact) := do
  let N ← p.nullableTargets.lookup provider
  if (p.entryRecord.any (·.root == recv)) && s[recv]? == some .null then
    if N.nullValues.isEmpty then none else some (nullCallStores s N test yes no)
  else if fresh.all (fun k => (p.literals.lookup k).isNone) then dispatchStoresWith p s N.live current fresh test yes no
  else none

theorem dispatchStoresWith_pc {p s S0 cur fr test yes no out x}
    (ok : dispatchStoresWith p s S0 cur fr test yes no = some out) (mem : x ∈ out) : x.pc = yes ∨ x.pc = no := by
  unfold dispatchStoresWith at ok
  simp only [bind, Option.bind_eq_some] at ok
  obtain ⟨fs, _, ok⟩ := ok
  split at ok
  · simp only [guard, failure, Option.bind_eq_some] at ok
    obtain ⟨_, _, ok⟩ := ok
    exact dispatchFacts_pc ok mem
  · cases ok

theorem nullableSuccessors_pc {p s recv pr cur fr test yes no out x}
    (ok : nullableSuccessors p s recv pr cur fr test yes no = some out) (mem : x ∈ out) : x.pc = yes ∨ x.pc = no := by
  unfold nullableSuccessors at ok
  simp only [bind, Option.bind_eq_some] at ok
  obtain ⟨N, _, ok⟩ := ok
  split at ok
  · split at ok
    · cases ok
    · simp only [Option.some.injEq] at ok
      subst ok
      simp only [nullCallStores] at mem
      obtain ⟨v, _, rfl⟩ := List.mem_map.mp mem
      exact dispatchTarget_dest test v yes no
  · split at ok
    · exact dispatchStoresWith_pc ok mem
    · cases ok

def successors (p : Program) (s : Store) : Term → Option (List Fact)
  | .ret _ | .impossible => none
  | .branchValue _ yes no => some [⟨yes,s⟩,⟨no,s⟩]
  | .edges targets => some (targets.map fun pc => ⟨pc,s⟩)
  | .create dst fam yes no => do
    guard (!rootOfOpen p dst && (s[dst]?).any vacant && fieldAccess p s dst && permitted s dst false)
    return [⟨yes,s.set dst (.owner fam)⟩, ⟨no,s.set dst .null⟩]
  | .createSized dst a k yes no destination => do
    guard (!rootOfOpen p dst && (s[dst]?).any vacant && fieldAccess p s dst && permitted s dst false &&
           (p.literals.lookup k).any (· > 0) && destination.all (fun (receiver,field) =>
             p.shape.any (fun g => g.parent == receiver && receiver != dst && g.children.contains dst) &&
             p.ownedProjections.lookup field == some dst && canStore s receiver))
    return [⟨yes,s.set dst (.bytes (some a) k 0)⟩, ⟨no,s.set dst .null⟩]
  | .createValue dst a v yes no destination => do
    guard (p.exitRecord.isSome && p.slots[v]? == some .extent)
    let key ← localSymbol p s v
    guard (!rootOfOpen p dst && (s[dst]?).any vacant && fieldAccess p s dst && permitted s dst false &&
           positiveKey p s key && destination.all (fun (receiver,field) =>
             p.shape.any (fun g => g.parent == receiver && receiver != dst && g.children.contains dst) &&
             p.ownedProjections.lookup field == some dst && canStore s receiver))
    return [⟨yes,s.set dst (.bytes (some a) key 0)⟩, ⟨no,s.set dst .null⟩]
  | .query d yes no => do
    guard (p.exitRecord.isSome && p.allocatorInstances.contains d && p.slots[d]? == some .allocator)
    return [⟨yes,s⟩, ⟨no,s⟩]
  | .compare op l r yes no => compareTargets p s op l r yes no
  | .present src yes no => do
    let binding ← s[src]?
    guard (fieldAccess p s src && (match binding with
      | .loan mode backing => mode == .shared && (s[backing]?).any owner &&
          (p.sharedFormal.any (fun formal => formal.slot == src) || !p.localEntries.isEmpty)
      | _ => true))
    match binding with
    | .null => return [⟨no,s⟩]
    | .owner _ | .sized _ _ | .bytes .. | .loan .. => return [⟨yes,s⟩]
    | _ => none
  | .resize c t a k failure yes no => do
    let (fresh,failed) ← resizeBytes p s c t a k failure
    return [⟨yes,fresh⟩,⟨no,failed⟩]
  | .resizeChild c t a old new yes no => do
    let (fresh,failed) ← resizeChildStores p s c t a old new
    return [⟨yes,fresh⟩,⟨no,failed⟩]
  | .dispatch _ _ provider _ current fresh test yes no => dispatchStores p s provider current fresh test yes no
  -- M1: the same successors; the fresh symbols' non-literal guard (Gap A, implied by `callAdmitted`'s `freshOk`) is
  -- carried here, as `successors_rangeOk` (unchanged) supplies it only for `.dispatch`.
  | .call _ provider _ current fresh test yes no =>
    if fresh.all (fun k => (p.literals.lookup k).isNone) then dispatchStores p s provider current fresh test yes no
    else none
  | .callNullable recv provider _ current fresh test yes no => nullableSuccessors p s recv provider current fresh test yes no
  | .replace c t a x yes no => do
    let (fresh,failed) ← replacement p s c t a x
    return [⟨yes,fresh⟩,⟨no,failed⟩]

def execute (p : Program) (f : Fact) (acceptExit : Store → Exit → Bool := close p) : Option Outcome := do
  let b ← p.blocks[f.pc]?
  let s ← b.ops.foldlM (apply p) f.store
  match b.term with
  | .ret r => guard (acceptExit s r); return .leave r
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

-- Occupancy survives an admitted loan of the receiver. This predicate checks
-- stored facts only. Executable accesses continue to require fieldAccess.
private def fieldOccupied (p : Program) (s : Store) (i : Slot) : Bool :=
  fieldAccess p s i || p.shape.any (fun g =>
    g.children.contains i && (s[g.parent]?).any owner && mayLendChildren p s g.parent)

def coherent (p : Program) (s : Store) : Bool :=
  s.length == p.slots.length && s.zipIdx.all fun (value,i) =>
    match value with
    | .empty => true
    | .null => p.slots[i]? == some .owner
    | .owner via => p.slots[i]? == some .owner &&
        via.all (fun a => p.slots[a]? == some .allocator) && fieldOccupied p s i
    | .sized f k => p.slots[i]? == some .owner && fieldOccupied p s i &&
        f.all (fun a => p.slots[a]? == some .allocator) && p.slots[k]? == some .symbol
    | .bytes (some a) k initialized => p.slots[i]? == some .owner && fieldOccupied p s i &&
        p.slots[a]? == some .allocator && p.slots[k]? == some .symbol &&
        (p.literals.lookup k).any (fun bytes => bytes > 0 && initialized ≤ bytes)
    | .bytes none .. => false
    | .extent k => p.slots[i]? == some .extent && p.slots[k]? == some .symbol
    | .designates inst => p.slots[i]? == some .allocator && p.allocatorInstances.contains inst
    | .range lo hi => p.slots[i]? == some .symbol && (p.tokens.lookup i).isSome && decide (lo ≤ hi)
    | .value k => p.slots[i]? == some .extent && p.slots[k]? == some .symbol
    | .facts _ => p.slots[i]? == some .facts
    | .loan mode backing => p.slots[i]? == some .loan && rooted s (s.length+1) backing mode &&
        compatibleLoan s i backing mode
    | .view backing w active => p.slots[i]? == some .view && p.windows.lookup i == some w &&
        bounded p s backing w && (!active || windowAllowed s backing w (some i))

def closedEntryProfile (p : Program) : Bool :=
  p.boundChild.isNone && p.sharedFormal.isNone && p.scalarSignature.isNone && p.blocks.all fun b =>
    (match b.term with | .ret (.scalar _) | .createSized _ _ _ _ _ (some _) => false | _ => true) &&
    b.ops.all fun op => match op with | .argumentInt _ | .callLocal .. | .storeMember .. | .loadMember .. | .storePointer .. | .testPointer .. | .storeDescriptor .. | .loadDescriptor .. | .storeRoot .. | .loadRoot .. | .defineScalar _ | .readField .. | .destroySized .. => false | _ => true

def check (p : Program) (w : List Fact) : Bool :=
  (closedEntryProfile p && decide (initial p ∈ w)) && w.all (fun f => coherent p f.store && covered p w f)

inductive Reach (p : Program) : Fact → Prop where
  | entry : Reach p (initial p)
  | edge : Reach p f → execute p f = some (.next targets) → n ∈ targets → Reach p n

theorem reach_in_witness (ok : check p w = true) (reach : Reach p f) : f ∈ w := by
  simp [check] at ok
  induction reach with
  | entry => exact ok.1.2
  | edge prior run member ih =>
    have h := (ok.2 _ ih).2
    simp [covered, run] at h
    exact h _ member


-- Obtain the outgoing ownership store from the executed instructions; the
-- entry state of a return block can differ from its state at return.
def blockPost (p : Program) (post : Store → Exit → Prop) (f : Fact) (e : Exit) : Prop :=
  ∃ block final, p.blocks[f.pc]? = some block ∧
    block.ops.foldlM (apply p) f.store = some final ∧ post final e

-- A proof certificate may describe an unbounded family of invocation states.
-- Locals are interpreted in the execution's slot environment; no entry alloc.
structure ContractProof (p : Program) (entry : Store → Prop)
    (post : Store → Store → Exit → Prop) (exitCheck : Store → Store → Exit → Bool) where
  invariant : Store → Fact → Prop
  start : ∀ s, entry s → invariant s ⟨0,s⟩
  block : ∀ s f, invariant s f →
    match execute p f (exitCheck s) with
    | none => False
    | some (.next targets) => ∀ n ∈ targets, invariant s n
    | some (.leave e) => blockPost p (post s) f e

inductive FromEntry (p : Program) (incoming : Store) (exitCheck : Store → Store → Exit → Bool) : Fact → Prop where
  | start : FromEntry p incoming exitCheck ⟨0,incoming⟩
  | edge : FromEntry p incoming exitCheck f → execute p f (exitCheck incoming) = some (.next ns) →
      next ∈ ns → FromEntry p incoming exitCheck next

theorem ContractProof.at_reached (proof : ContractProof p entry post exitCheck) (admitted : entry s)
    (reach : FromEntry p s exitCheck f) : proof.invariant s f := by
  induction reach with
  | start => exact proof.start _ admitted
  | edge _ run member ih =>
    have step := proof.block _ _ ih
    rw [run] at step
    exact step _ member

theorem ContractProof.safe (proof : ContractProof p entry post exitCheck) (admitted : entry s)
    (reach : FromEntry p s exitCheck f) : (execute p f (exitCheck s)).isSome := by
  have step := proof.block _ _ (proof.at_reached admitted reach)
  cases run : execute p f (exitCheck s) with
  | none => rw [run] at step; contradiction
  | some => rfl

theorem ContractProof.returned (proof : ContractProof p entry post exitCheck) (admitted : entry s)
    (reach : FromEntry p s exitCheck f) (returned : execute p f (exitCheck s) = some (.leave e)) : blockPost p (post s) f e := by
  have step := proof.block _ _ (proof.at_reached admitted reach)
  rwa [returned] at step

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
    | .resize _ _ _ k .. | .createSized _ _ k .. => positiveExtent p (some k)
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
    (h : b ∈ s) : vacant b = true := List.all_eq_true.mp (Bool.and_eq_true_iff.mp ok).2 b h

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

theorem resize_outcomes (run : resizeBytes p s old tmp a key policy = some (fresh,failed)) :
    ∃ size bits, p.literals.lookup key = some size ∧ p.sizeBits = some bits ∧
      0 < size ∧ size < 2 ^ bits ∧ old ≠ tmp ∧ tmp < s.length ∧ permitted s old false = true ∧
      ((s[old]? = some .null ∧
        fresh = s.set tmp (.bytes (some a) key 0) ∧ failed = s.set tmp .null) ∨
       ∃ prior initialized capacity, s[old]? = some (.bytes (some a) prior initialized) ∧
        p.literals.lookup prior = some capacity ∧ initialized ≤ capacity ∧ capacity < 2 ^ bits ∧
        let retired := (relocate s old none).set old .empty
        fresh = retired.set tmp (.bytes (some a) key (min initialized size)) ∧
        failed = (if policy = .consume then retired else s).set tmp .null) := by
  unfold resizeBytes at run
  simp only [bind,Option.bind_eq_some] at run
  obtain ⟨size,lookup,bits,target,_,guarded,source,atOld,results⟩ := run
  simp [guard,Option.bind,failure] at guarded
  obtain ⟨_,positive,bounded,ne,vacant,excl,_⟩ := guarded
  have within : tmp < s.length := by
    cases h : s[tmp]? with
    | none => simp [h] at vacant
    | some b => exact (List.getElem?_eq_some_iff.mp h).1
  refine ⟨size,bits,lookup,target,positive,bounded,ne,within,excl,?_⟩
  cases source <;> try contradiction
  case null =>
    cases results
    exact .inl ⟨atOld,rfl,rfl⟩
  case bytes family k initialized =>
    cases family with
    | none => contradiction
    | some via =>
      simp only [Option.bind_eq_some] at results
      obtain ⟨n,known,_,valid,h⟩ := results
      simp [guard,Option.bind,failure] at valid
      obtain ⟨rfl,_,limit,init⟩ := valid
      cases h
      exact .inr ⟨k,initialized,n,atOld,known,init,limit,rfl,rfl⟩
-- Preservation across an allocation-site or numerical address reuse follows
-- from deleting every parked descriptor of the retired lifetime.
theorem resize_from_null (input : s[old]? = some .null)
    (run : resizeBytes p s old tmp a key policy = some (fresh,failed)) :
    fresh[tmp]? = some (.bytes (some a) key 0) ∧ failed[tmp]? = some .null ∧
    fresh[old]? = some .null ∧ failed[old]? = some .null ∧
    ∀ i, i ≠ tmp → failed[i]? = s[i]? := by
  obtain ⟨_,_,_,_,_,_,ne,within,_,cases⟩ := resize_outcomes run
  rcases cases with ⟨_,rfl,rfl⟩ | ⟨_,_,_,notNull,_⟩
  · simp [within,Ne.symm ne,input]
    intro i hi
    simp [Ne.symm hi]
  · simp [input] at notNull

theorem resize_live_inventory (input : s[old]? = some (.bytes (some a) prior initialized))
    (run : resizeBytes p s old tmp a key policy = some (fresh,failed)) :
    ∃ size, p.literals.lookup key = some size ∧
      fresh[tmp]? = some (.bytes (some a) key (min initialized size)) ∧ fresh[old]? = some .empty ∧
      failed[tmp]? = some .null ∧
      (policy = .preserve → ∀ i, i ≠ tmp → failed[i]? = s[i]?) ∧
      (policy = .consume → failed[old]? = some .empty) ∧
      (∀ v w, s[v]? = some (.view old w false) → v ≠ old → v ≠ tmp →
        fresh[v]? = some .empty ∧ failed[v]? = some (if policy = .consume then .empty else .view old w false)) := by
  obtain ⟨size,_,amount,_,_,_,ne,within,_,cases⟩ := resize_outcomes run
  rcases cases with ⟨h,_⟩ | ⟨_,_,_,h,_,_,_,rfl,rfl⟩
  · simp [input] at h
  · rw [input] at h
    cases h
    have oldWithin := (List.getElem?_eq_some_iff.mp input).1
    refine ⟨size,amount,?_,?_,?_,?_,?_,?_⟩
    · simp [within,relocate]
    · simp [within,oldWithin,Ne.symm ne,relocate]
    · cases policy <;> simp [within,relocate]
    · rintro rfl i hi; simp [Ne.symm hi]
    · rintro rfl; simp [Ne.symm ne,oldWithin,relocate]
    · intro v w parked vo vt
      cases policy <;> simp [relocate,Ne.symm vt,Ne.symm vo,parked]

theorem resize_excludes_active_view (live : Binding.view old w true ∈ s)
    (run : resizeBytes p s old tmp a key policy = some (fresh,failed)) : False := by
  obtain ⟨_,_,_,_,_,_,_,_,permitted,_⟩ := resize_outcomes run
  have allowed := List.all_eq_true.mp permitted _ live
  simp at allowed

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
  simp [apply,accessResource,revoked]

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

theorem bind_checks_index (run : apply p s (.bindView b v) = some next) :
    ∃ w, p.windows.lookup v = some w ∧ bounded p s b w = true ∧
      windowAllowed s b w = true ∧ indexMatches p s v w = true ∧
      next = s.set v (.view b w true) := by
  unfold apply at run
  cases get : p.windows.lookup v with
  | none => simp [get] at run
  | some w =>
    by_cases cond : (((s[v]? = some .empty ∧ bounded p s b w = true) ∧ fieldAccess p s b = true) ∧
                    windowAllowed s b w = true) ∧ indexMatches p s v w = true
    · have eq : next = s.set v (.view b w true) := by simpa [get,guard,Option.bind,cond] using run.symm
      exact ⟨w,rfl,cond.1.1.1.2,cond.1.2,cond.2,eq⟩
    · simp [get,guard,Option.bind,cond] at run

theorem bind_requires_bounds (run : apply p s (.bindView b v) = some next) :
    ∃ w, p.windows.lookup v = some w ∧ bounded p s b w = true ∧
      windowAllowed s b w = true ∧ next = s.set v (.view b w true) := by
  obtain ⟨w,a,b,c,_,d⟩ := bind_checks_index run
  exact ⟨w,a,b,c,d⟩

theorem indexed_view_uses_current_metadata (index : p.viewIndices.lookup v = some field)
    (run : apply p s (.bindView b v) = some next) :
    ∃ w k, p.windows.lookup v = some w ∧ s[field]? = some (.extent k) ∧
      p.literals.lookup k = some w.offset ∧ next = s.set v (.view b w true) := by
  obtain ⟨w,window,_,_,ok,step⟩ := bind_checks_index run
  cases curr : s[field]? with
  | none => simp [indexMatches,metadataMatches,index,curr] at ok
  | some a =>
    cases a <;> simp [indexMatches,metadataMatches,index,curr] at ok
    case extent k => exact ⟨w,k,window,rfl,ok.1,step⟩

theorem view_use_requires_bounds (h : s[v]? = some (.view b w true))
    (ok : apply p s (.access v write) = some next) :
    (write = true → w.permission = .exclusive) ∧ bounded p s b w = true ∧ next = s := by
  by_cases cond : (((write = false ∨ w.permission = .exclusive) ∧ bounded p s b w = true) ∧ fieldAccess p s b = true) ∧ viewAccess s b w write = true
  · have eq : next = s := by simpa [apply,accessResource,h,guard,Option.bind,cond] using ok.symm
    exact ⟨fun yes => by simpa [yes] using cond.1.1.1,cond.1.1.2,eq⟩
  · simp [apply,accessResource,h,guard,Option.bind,cond] at ok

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
  · simp [apply,accessResource,vref,viewAccess,back,guard,Option.bind,inside] at read

-- The concrete record contains initialized, valid scalar values at declaration
-- ordinals. A callable instance obtains it from the current allocation history.
inductive CellValue
  | int (v : CInt.Val)
  | pointer (v : PointerValue)
  -- The descriptor storage (an allocator slot) a descriptor member points to.
  -- Its designation is the storage's current one, read through the existing
  -- allocator semantics at each use; the cell itself designates nothing.
  | descriptor (storage : Slot)
  -- An unsigned size member holding a symbol (an extent literal or an input
  -- token), and a function member holding a static designator.
  | symbol (k : Slot)
  | function (id : Nat)
  deriving DecidableEq, BEq, Repr

structure ScalarRecord where
  declaration : Nat
  -- The member ordinal is relative to this record declaration. A cell is
  -- `none` until a store of its declared kind in the current allocation lifetime.
  cells : List (Option CellValue)

abbrev InitializedFields := Slot → Option ScalarRecord

def initializedField (fields : InitializedFields) (backing : Slot) (place : ScalarPlace) :
    Option CInt.Val := do
  let object ← fields backing
  guard (object.declaration = place.record)
  let some (.int v) := (← object.cells[place.member]?) | none
  return v

def loadSharedField (p : Program) (s : Store) (fields : InitializedFields)
    (arg : Slot) (place : ScalarPlace) : Option CInt.Val := do
  let some (.loan .shared backing) := s[arg]? | none
  guard ((s[backing]?).any owner && permitted s backing true)
  guard (apply p s (.access arg false) = some s)
  let v ← initializedField fields backing place
  guard (v.ty = place.ty ∧ CInt.fits v.ty v.z = true)
  return v

theorem sharedField_exact {p s fields arg place value}
    (ok : loadSharedField p s fields arg place = some value) :
    ∃ backing, s[arg]? = some (.loan .shared backing) ∧
      (s[backing]?).any owner = true ∧ permitted s backing true = true ∧
      apply p s (.access arg false) = some s ∧ initializedField fields backing place = some value ∧
      value.ty = place.ty ∧ CInt.fits value.ty value.z = true := by
  unfold loadSharedField at ok
  split at ok
  · rename_i backing binding
    refine ⟨backing, binding, ?_⟩
    cases h : initializedField fields backing place with
    | none => simp [h, guard] at ok
    | some v =>
      simp [h, guard] at ok
      split at ok <;> simp_all [failure, Option.bind]
      split at ok <;> simp_all [failure, Option.bind]
      split at ok <;> simp_all [failure, Option.bind]
  · contradiction

theorem sharedLoan_blocksRootWrite {s : Store} {arg backing : Slot}
    (active : s[arg]? = some (.loan .shared backing)) : permitted s backing false = false := by
  have mem := List.mem_of_getElem? active
  apply Bool.eq_false_iff.mpr
  intro allowed
  have := List.all_eq_true.mp allowed _ mem
  simp at this

theorem sharedLoan_deniesOwnerWrite {s : Store} {arg backing : Slot} {p fam}
    (active : s[arg]? = some (.loan .shared backing))
    (base : s[backing]? = some (.owner fam)) :
    apply p s (.access backing true) = none := by
  simp [apply,accessResource, base, sharedLoan_blocksRootWrite active, guard, failure, Option.bind]

-- Check the return operand against the contract independently of values.
-- Equal runtime integers in two fields do not justify substituting one place.
def returnSharedField (p : Program) (s : Store) (fields : InitializedFields)
    (arg : Slot) (required actual : ScalarPlace) (onNull : Int) : Option CInt.Val := do
  guard (required = actual)
  match ← s[arg]? with
  | .null => return ⟨required.ty, ← CInt.checked required.ty onNull⟩
  | .loan .shared _ => loadSharedField p s fields arg required
  | _ => none

theorem nullFieldReturn {p s fields arg place z} (isNull : s[arg]? = some .null)
    (fits : CInt.fits place.ty z = true) :
    returnSharedField p s fields arg place place z = some ⟨place.ty, z⟩ := by
  simp [returnSharedField, isNull, CInt.checked, fits, guard]

theorem differentFieldRefused {p s fields arg required actual z} (h : required ≠ actual) :
    returnSharedField p s fields arg required actual z = none := by
  simp [returnSharedField, guard, h, failure, Option.bind]

theorem nonnullFieldReturn {p s fields arg required actual z value backing}
    (loan : s[arg]? = some (.loan .shared backing))
    (ok : returnSharedField p s fields arg required actual z = some value) :
    required = actual ∧ initializedField fields backing required = some value ∧
    apply p s (.access arg false) = some s ∧ permitted s backing false = false := by
  by_cases same : required = actual
  · have read : loadSharedField p s fields arg required = some value := by
      simpa [returnSharedField, guard, same, loan] using ok
    obtain ⟨b, found, _, _, step, initialized, _, _⟩ := sharedField_exact read
    have eq : backing = b := by simpa [loan] using found
    exact ⟨same, eq ▸ initialized, step, sharedLoan_blocksRootWrite loan⟩
  · simp [differentFieldRefused same] at ok

-- Interface arguments are evaluated actual places in declaration order. The
-- caller owns the store; binding a formal neither copies nor opens that store.
structure IncomingField where
  parameter : Nat
  place : ScalarPlace
  onNull : Int

-- An interpretation of the formal backing name for this invocation. The
-- value comes from the current initialized cell, including its machine type.
inductive FieldArgument where
  | absent
  | present (backing : Slot) (value : CInt.Val)
  deriving DecidableEq

inductive SatisfiesField (p : Program) (s : Store) (fields : InitializedFields)
    (arg : Slot) (pre : IncomingField) : FieldArgument → Prop where
  | absent (binding : s[arg]? = some .null)
      (fits : CInt.fits pre.place.ty pre.onNull = true) :
      SatisfiesField p s fields arg pre .absent
  | present (binding : s[arg]? = some (.loan .shared b))
      (live : (s[b]?).any owner = true) (shared : permitted s b true = true)
      (readable : apply p s (.access arg false) = some s)
      (cell : initializedField fields b pre.place = some v)
      (typeEq : v.ty = pre.place.ty) (fits : CInt.fits v.ty v.z = true) :
      SatisfiesField p s fields arg pre (.present b v)

def FieldArgument.result (pre : IncomingField) : FieldArgument → CInt.Val
  | .absent => ⟨pre.place.ty, pre.onNull⟩
  | .present _ value => value

-- Totality under entry premises, as opposed to a theorem conditional on an
-- already successful return. No particular caller identity or value is fixed.
theorem fieldReturn_of_entry {p s fields arg pre actual}
    (entry : SatisfiesField p s fields arg pre actual) :
    returnSharedField p s fields arg pre.place pre.place pre.onNull =
      some (actual.result pre) := by
  cases entry with
  | absent binding fits => exact nullFieldReturn binding fits
  | present binding live shared readable cell typeEq fits =>
    simp [returnSharedField, loadSharedField, binding, live, shared, readable,
      cell, typeEq, typeEq ▸ fits, FieldArgument.result, guard]

-- Bind using the actual argument at the formal ordinal. No independent
-- backing operand can be supplied by a witness at postcondition application.
def bindFieldArgument (p : Program) (s : Store) (fields : InitializedFields)
    (arguments : List Slot) (pre : IncomingField) : Option FieldArgument := do
  let arg ← arguments[pre.parameter]?
  match ← s[arg]? with
  | .null =>
    guard (CInt.fits pre.place.ty pre.onNull)
    return .absent
  | .loan .shared backing =>
    return .present backing (← loadSharedField p s fields arg pre.place)
  | _ => none

theorem bindFieldArgument_sound {p s fields arguments pre actual}
    (ok : bindFieldArgument p s fields arguments pre = some actual) :
    ∃ arg, arguments[pre.parameter]? = some arg ∧ SatisfiesField p s fields arg pre actual := by
  cases ha : arguments[pre.parameter]? with
  | none => simp [bindFieldArgument, ha] at ok
  | some arg =>
    refine ⟨arg, rfl, ?_⟩
    cases hb : s[arg]? with
    | none => simp [bindFieldArgument, ha, hb] at ok
    | some binding =>
      cases binding <;> simp [bindFieldArgument, ha, hb] at ok
      case null =>
        by_cases fit : CInt.fits pre.place.ty pre.onNull = true
        · simp [guard, fit] at ok
          subst actual
          exact .absent hb fit
        · simp [guard, fit, failure, Option.bind] at ok
      case loan mode b =>
        cases mode <;> simp at ok
        case shared =>
          cases hv : loadSharedField p s fields arg pre.place with
          | none => simp [hv] at ok
          | some v =>
            simp [hv] at ok
            subst actual
            obtain ⟨base, bind, live, shared, read, cell, ty, fit⟩ := sharedField_exact hv
            have eq : b = base := by simpa [hb] using bind
            subst base
            exact .present hb live shared read cell ty fit

section ExecutionEvidence

-- Names are scoped to one execution. Imported lifetimes and dynamic creations
-- use disjoint namespaces; neither contains a machine address.
private def allocationEvidence (p : Program) (allocator key : Slot) : Option AllocationEvidence := do
  let extent ← p.literals.lookup key
  return ⟨allocator,extent,p.allocatorAlignments.lookup allocator⟩

inductive TypedObject
  | record (cells : ScalarRecord)
  | scalar (value : CInt.Val)

structure LiveAllocation where
  identity : AllocationName
  object : Option TypedObject
  evidence : Option AllocationEvidence := none

def LiveAllocation.fields (a : LiveAllocation) : Option ScalarRecord :=
  match a.object with | some (.record r) => some r | _ => none

-- A pending replacement of a borrowed receiver's owned child (M3). A successful `resizeChild`
-- sets it, naming the receiver lifetime, the child member's slot, the retired child lifetime, the
-- replacement lifetime and the allocator instance. It is discharged only by storing the
-- replacement's captured extent into the receiver's extent member once that member's slot holds
-- exactly the replacement lifetime from exactly that instance (the install, a plain `move`); the
-- discharge records the installation and the relation. While it is set, only moves, that store and
-- scalar operations run (`pendingAllows`), and no provider returns (`borrowHoldsReplacing`).
structure PendingReplacement where
  receiver : AllocationName
  child : Slot
  retired : AllocationName
  replacement : AllocationName
  inst : Slot
  deriving DecidableEq, Repr

structure AllocationHistory where
  next : Nat
  contentEpoch : Nat
  live : Slot → Option LiveAllocation
  installed : Slot → Option (AllocationName × OwnedProjection × AllocationName) := fun _ => none
  -- Entry extent relation (consumed-record providers): the child's captured
  -- extent is the value of this member of this record lifetime, until either
  -- operand is written, moved or retired.
  related : Slot → Option (AllocationName × Nat) := fun _ => none
  pending : Option PendingReplacement := none
  -- M4: initialized-prefix evidence per allocation lifetime: symbols S such that at least the first
  -- min(S) bytes of that lifetime are initialized. A resize's replacement inherits its child's S
  -- only under R5, and the discharge adds the replacement's captured extent.
  prefixBounds : AllocationName → Option (List Slot) := fun _ => none

-- E1: a program's owned child has no live lifetime in this history (no owned child: false).
def childNullAt (p : Program) (h : AllocationHistory) : Bool :=
  match p.entryRecord.bind (·.child) with
  | some c => (h.live c.slot).isNone
  | none => false

namespace AllocationHistory
variable {h : AllocationHistory} {a : LiveAllocation} {new : Option LiveAllocation}

def entry (s : Store) (fields : InitializedFields) : AllocationHistory :=
  ⟨0, 0, fun slot =>
    if (s[slot]?).any owner then some ⟨.incoming slot, (fields slot).map TypedObject.record, none⟩ else none,
   fun _ => none, fun _ => none, none, fun _ => none⟩

private def set (h : AllocationHistory) (slot : Slot) (a : Option LiveAllocation) :=
  {h with live := fun i => if i = slot then a else h.live i,
          installed := fun i => if i = slot then none else h.installed i,
          related := fun i => if i = slot then none else h.related i}

-- A write to `member` of the record lifetime `record` ends every relation naming it.
def dropRelated (h : AllocationHistory) (record : AllocationName) (member : Nat) : AllocationHistory :=
  {h with related := fun i => match h.related i with
    | some (r,m) => if r = record ∧ m = member then none else some (r,m)
    | none => none}

def fresh (h : AllocationHistory) (slot : Slot) (evidence : Option AllocationEvidence := none)
    (destination : Option (Slot × OwnedProjection) := none) :=
  let written := do
    let (parent,field) ← destination
    let receiver ← h.live parent
    return (receiver.identity,field,AllocationName.created h.next)
  {(h.set slot (some ⟨.created h.next, none, evidence⟩)) with
    next := h.next + 1
    installed := fun i => if i = slot then written else h.installed i}

def retire (h : AllocationHistory) (slot : Slot) := h.set slot none

-- The pending replacement updated; every live, installed and related entry is unchanged.
def withPending (h : AllocationHistory) (q : Option PendingReplacement) : AllocationHistory :=
  {h with pending := q}

-- The initialized-prefix evidence updated; every live, installed and related entry is unchanged.
def withPrefix (h : AllocationHistory) (b : AllocationName → Option (List Slot)) : AllocationHistory :=
  {h with prefixBounds := b}

-- L3b: one child's extent relation set; every live, installed and prefix entry is unchanged.
def withRelated (h : AllocationHistory) (c : Slot) (r : AllocationName × Nat) : AllocationHistory :=
  {h with related := fun i => if i = c then some r else h.related i}

def move (h : AllocationHistory) (src dst : Slot) := (h.retire src).set dst (h.live src)

-- A generic write has no verified field value. Conservatively forget field
-- contents, including facts reachable through aliases. Byte-prefix evidence
-- continues to be managed by the underlying resource transfer.
def forgetContents (h : AllocationHistory) : AllocationHistory :=
  {h with contentEpoch := h.contentEpoch + 1,
          installed := fun _ => none,
          related := fun _ => none,
          live := fun i => (h.live i).map fun a => {a with object := none}}

def fieldEnv (h : AllocationHistory) : InitializedFields := fun i => (h.live i).bind (·.fields)

def Bounded (h : AllocationHistory) : Prop :=
  ∀ i a n, h.live i = some a → a.identity = .created n → n < h.next

-- M3: an entry history has no replacement pending.
theorem entry_idle (s fields) : (entry s fields).pending = none := rfl

theorem entry_bounded (s fields) : (entry s fields).Bounded := by
  intro i a n found name
  simp [entry] at found
  obtain ⟨_,rfl⟩ := found
  contradiction

theorem fresh_distinct (prior : h.Bounded) (old : h.live i = some a) :
    a.identity ≠ .created h.next := by
  intro eq
  exact Nat.lt_irrefl _ (prior i a _ old eq)

theorem fresh_uninitialized (h : AllocationHistory) (slot) :
    (h.fresh slot).fieldEnv slot = none := by simp [fresh, fieldEnv, set, LiveAllocation.fields]

theorem retire_absent (h : AllocationHistory) (slot) :
    (h.retire slot).live slot = none := by simp [retire, set]

theorem fresh_bounded (prior : h.Bounded) : (h.fresh dst evidence destination).Bounded := by
  intro i a n found name
  by_cases eq : i = dst
  · simp [fresh, set, eq] at found
    subst a
    simp_all [fresh]
  · simp [fresh, set, eq] at found
    exact Nat.lt_trans (prior i a n found name) (Nat.lt_succ_self _)

theorem set_bounded (prior : h.Bounded)
    (value : ∀ a n, new = some a → a.identity = .created n → n < h.next) :
    (h.set dst new).Bounded := by
  intro i a n found name
  by_cases eq : i = dst
  · exact value a n (by simpa [set,eq] using found) name
  · exact prior i a n (by simpa [set,eq] using found) name

theorem retire_bounded (prior : h.Bounded) : (h.retire dst).Bounded :=
  set_bounded prior (by simp)

theorem move_bounded (prior : h.Bounded) : (h.move src dst).Bounded :=
  set_bounded (retire_bounded prior) (prior src)

theorem forget_bounded (prior : h.Bounded) : h.forgetContents.Bounded := by
  intro i a n found name
  cases hval : h.live i with
  | none => simp [forgetContents, hval] at found
  | some old =>
    simp [forgetContents, hval] at found
    subst a
    exact prior i old n hval name

def afterEffect (h : AllocationHistory) : Effect → AllocationHistory
  | .alloc dst => h.fresh dst
  | .destroy src _ | .destroySized src .. | .releaseSized src .. | .releaseMember src .. => h.retire src
  | .move src dst => h.move src dst
  | .allocatorCopy .. | .allocatorRequire .. | .allocatorInvalidate _ => h
  | .access _ true | .byteAccess _ _ _ true | .initialize _ | .scalarStore .. | .setExtent .. =>
    h.forgetContents
  | .loadValue .. | .valueArith .. | .valueScale .. | .borrow .. | .finish .. | .setNull .. | .checkMetadata .. | .sliceRead .. | .slice .. |
    .argumentInt _ | .callLocal .. | .storeMember .. | .loadMember .. | .storePointer .. | .testPointer .. | .storeDescriptor .. | .loadDescriptor .. | .storeRoot .. | .loadRoot .. | .defineScalar _ | .scalarEval _ | .scalarLoad .. | .bindView .. | .park .. | .resume .. | .access _ false | .readField .. |
    .byteAccess _ _ _ false | .valueInput .. | .valueSet .. | .storeValue .. | .storeFunction .. | .copyBytes .. => h

-- L3b: one live allocation's object replaced; identities, installation, relations and evidence unchanged.
def withObject (h : AllocationHistory) (slot : Slot) (object : TypedObject) : AllocationHistory :=
  {h with contentEpoch := h.contentEpoch + 1,
          live := (fun i => (h.live i).map (fun (a : LiveAllocation) => if i = slot then {a with object := some object} else a))}

-- L3b: the caller's history after outcome `outcome` of a dispatch: the receiver keeps its lifetime, its
-- changed members hold their fresh symbols; the child keeps its lifetime (preserve) or is replaced by a fresh
-- lifetime installed in the receiver at its member and related to its extent member (replace); the child's
-- initialized-prefix evidence is the initialized member's value after the call.
-- Destruction: the record's and its child's lifetimes end.
def consumedHistory (h : AllocationHistory) (e : EntryRecord) : Option AllocationHistory :=
  some (match e.child with | some c => (h.retire e.root).retire c.slot | none => h.retire e.root)

-- A kept receiver: same lifetime, changed members holding their fresh symbols, the child kept or replaced.
def keptHistory (h : AllocationHistory) (p : Program) (S : DispatchSummary) (cl : OutcomeClass) (e : EntryRecord)
    (current fresh : List Slot) : Option AllocationHistory := do
  let root ← h.live e.root
  let object ← root.fields
  let cells := S.entry.scalars.zipIdx.foldl (fun cs (x : (Nat × Slot) × Nat) =>
    if cl.unchanged.contains x.1.1 then cs else match fresh[x.2]? with
      | some k => cs.set x.1.1 (some (.symbol k))
      | none => cs) object.cells
  let h1 := h.withObject e.root (.record ⟨object.declaration, cells⟩)
  let bound := (do let m ← S.entry.initialized; postSymbol S cl current fresh m).map ([·])
  match cl.child, e.child with
  | .replace, some c => do
    let (proj, _) ← p.ownedProjections.find? (·.2 == c.slot)
    let h3 := ((h1.retire c.slot).fresh c.slot none (some (e.root, proj))).withRelated c.slot (root.identity, c.cap)
    return h3.withPrefix (fun n => if n = .created h.next then bound else h3.prefixBounds n)
  | .preserve, some c => do
    -- the same lifetime keeps its evidence (initialized bytes stay initialized) unless the provider establishes
    -- its declared initialized prefix, which then bounds it
    let live ← h1.live c.slot
    return h1.withPrefix (fun n => if n = live.identity then bound.or (h1.prefixBounds n) else h1.prefixBounds n)
  -- A null child at the provider's return: from a live child, the verified provider ended it (nothing else is
  -- live at its return); from a null one, it stays null. Either way the caller's child lifetime ends.
  | .null, some c => return h1.retire c.slot
  | _, _ => return h1

-- L3b: the caller's history after outcome `outcome` of a dispatch: the receiver keeps its lifetime, its
-- changed members hold their fresh symbols; the child keeps its lifetime (preserve) or is replaced by a fresh
-- lifetime installed in the receiver at its member and related to its extent member (replace); the child's
-- initialized-prefix evidence is the initialized member's value after the call. A consuming provider ends both
-- lifetimes.
def dispatchHistory? (h : AllocationHistory) (p : Program) (outcome provider : Nat) (current fresh : List Slot) :
    Option AllocationHistory := do
  let S0 ← p.dispatchTargets.lookup provider
  let S := withEntry S0 (childNullAt p h)
  let cl ← S.classes[outcome / splitCount S]?
  let e ← p.entryRecord
  if S.consumes then h.consumedHistory e else h.keptHistory p S cl e current fresh

-- (Every branch keeps the pending replacement; it is kept by construction.)
def dispatchHistory (h : AllocationHistory) (p : Program) (outcome provider : Nat) (current fresh : List Slot) :
    AllocationHistory := {(h.dispatchHistory? p outcome provider current fresh).getD h with pending := h.pending}

-- M1.2: the common history application with the summary given (`dispatchHistory?`'s body after its lookup;
-- `dispatchHistory?_with`).
def dispatchHistoryWith? (h : AllocationHistory) (p : Program) (outcome : Nat) (S0 : DispatchSummary)
    (current fresh : List Slot) : Option AllocationHistory := do
  let S := withEntry S0 (childNullAt p h)
  let cl ← S.classes[outcome / splitCount S]?
  let e ← p.entryRecord
  if S.consumes then h.consumedHistory e else h.keptHistory p S cl e current fresh

theorem dispatchHistory?_with (h : AllocationHistory) (p : Program) (o pr : Nat) (cur fr : List Slot) :
    h.dispatchHistory? p o pr cur fr = (p.dispatchTargets.lookup pr).bind (fun S0 => h.dispatchHistoryWith? p o S0 cur fr) := by
  unfold dispatchHistory? dispatchHistoryWith?
  cases p.dispatchTargets.lookup pr <;> rfl

-- M1.2: the caller's history after a `call_nullable` outcome: from a null receiver (no root lifetime live)
-- unchanged; from a live receiver the common history application of the live summary.
def nullableCallHistory (h : AllocationHistory) (p : Program) (outcome provider : Nat) (current fresh : List Slot) :
    AllocationHistory :=
  match p.nullableTargets.lookup provider, p.entryRecord with
  | some N, some e =>
    if (h.live e.root).isNone then h
    else {(h.dispatchHistoryWith? p outcome N.live current fresh).getD h with pending := h.pending}
  | _, _ => h

theorem withObject_bounded {slot object} (prior : h.Bounded) : (h.withObject slot object).Bounded := by
  intro i a n hl hid
  simp only [withObject] at hl
  cases hb : h.live i with
  | none => simp [hb] at hl
  | some b =>
    simp only [hb, Option.map_some', Option.some.injEq] at hl
    subst hl
    split at hid <;> exact prior i b n hb hid

theorem keptHistory_parts {p S cl e cur fr h'} (run : h.keptHistory p S cl e cur fr = some h') :
    h'.pending = h.pending ∧ (h.Bounded → h'.Bounded) := by
  unfold keptHistory at run
  simp only [bind, Option.bind_eq_some, pure] at run
  obtain ⟨root, _, object, _, run⟩ := run
  split at run
  · simp only [Option.bind_eq_some, Option.some.injEq] at run
    obtain ⟨⟨proj, _⟩, _, rfl⟩ := run
    exact ⟨rfl, fun prior => fresh_bounded (destination := some (e.root, proj)) (retire_bounded (withObject_bounded prior))⟩
  · simp only [Option.bind_eq_some, Option.some.injEq] at run
    obtain ⟨_, _, rfl⟩ := run
    exact ⟨rfl, fun prior => withObject_bounded prior⟩
  · simp only [Option.some.injEq] at run
    subst run
    exact ⟨rfl, fun prior => retire_bounded (withObject_bounded prior)⟩
  · simp only [Option.some.injEq] at run
    subst run
    exact ⟨rfl, fun prior => withObject_bounded prior⟩

theorem dispatchHistory?_parts {p o pr cur fr h'} (run : h.dispatchHistory? p o pr cur fr = some h') :
    h'.pending = h.pending ∧ (h.Bounded → h'.Bounded) := by
  unfold dispatchHistory? at run
  simp only [bind, Option.bind_eq_some] at run
  obtain ⟨S, _, cl, _, e, _, run⟩ := run
  split at run
  · simp only [consumedHistory, Option.some.injEq] at run
    subst run
    split
    · exact ⟨rfl, fun prior => retire_bounded (retire_bounded prior)⟩
    · exact ⟨rfl, fun prior => retire_bounded prior⟩
  · exact keptHistory_parts run

theorem dispatchHistory_bounded {p o pr cur fr} (prior : h.Bounded) : (h.dispatchHistory p o pr cur fr).Bounded := by
  unfold dispatchHistory
  cases run : h.dispatchHistory? p o pr cur fr with
  | none => exact prior
  | some h' => exact (dispatchHistory?_parts run).2 prior

theorem dispatchHistory_pending {p o pr cur fr} : (h.dispatchHistory p o pr cur fr).pending = h.pending := rfl

-- M1.2: the same parts for the common history application with the summary given, and for a `call_nullable`.
theorem dispatchHistoryWith?_parts {p o S0 cur fr h'} (run : h.dispatchHistoryWith? p o S0 cur fr = some h') :
    h'.pending = h.pending ∧ (h.Bounded → h'.Bounded) := by
  unfold dispatchHistoryWith? at run
  simp only [bind, Option.bind_eq_some] at run
  obtain ⟨cl, _, e, _, run⟩ := run
  split at run
  · simp only [consumedHistory, Option.some.injEq] at run
    subst run
    split
    · exact ⟨rfl, fun prior => retire_bounded (retire_bounded prior)⟩
    · exact ⟨rfl, fun prior => retire_bounded prior⟩
  · exact keptHistory_parts run

theorem nullableCallHistory_bounded {p o pr cur fr} (prior : h.Bounded) :
    (h.nullableCallHistory p o pr cur fr).Bounded := by
  unfold nullableCallHistory
  split
  · split
    · exact prior
    · cases run : h.dispatchHistoryWith? p o _ cur fr with
      | none => exact prior
      | some h' => exact (dispatchHistoryWith?_parts run).2 prior
  · exact prior

theorem nullableCallHistory_pending {p o pr cur fr} : (h.nullableCallHistory p o pr cur fr).pending = h.pending := by
  unfold nullableCallHistory
  split
  · split <;> rfl
  · rfl

-- L3 review (caller frame): the history primitives a dispatch uses change only the slot they name.
theorem set_other {slot i a} (ne : i ≠ slot) :
    (h.set slot a).live i = h.live i ∧ (h.set slot a).installed i = h.installed i ∧
      (h.set slot a).related i = h.related i := by
  simp [set, ne]

theorem fresh_other {slot i ev dest} (ne : i ≠ slot) :
    (h.fresh slot ev dest).live i = h.live i ∧ (h.fresh slot ev dest).installed i = h.installed i ∧
      (h.fresh slot ev dest).related i = h.related i := by
  simp [fresh, set, ne]

theorem withObject_other {slot object i} (ne : i ≠ slot) :
    (h.withObject slot object).live i = h.live i ∧ (h.withObject slot object).installed i = h.installed i ∧
      (h.withObject slot object).related i = h.related i := by
  refine ⟨?_, rfl, rfl⟩
  simp only [withObject]
  cases h.live i <;> simp [ne]

-- L3 review (caller frame): a dispatch's history changes only the receiver's root (its object, never its
-- lifetime) and its owned child. Every other slot keeps its allocation (identity, evidence, captured
-- extent and provenance), its installation and its extent relation.
theorem dispatchHistory_frame {p o pr cur fr e i} (he : p.entryRecord = some e) (notRoot : i ≠ e.root)
    (notChild : ∀ c, e.child = some c → i ≠ c.slot) :
    (h.dispatchHistory p o pr cur fr).live i = h.live i ∧ (h.dispatchHistory p o pr cur fr).installed i = h.installed i ∧
      (h.dispatchHistory p o pr cur fr).related i = h.related i := by
  unfold dispatchHistory
  cases run : h.dispatchHistory? p o pr cur fr with
  | none => exact ⟨rfl, rfl, rfl⟩
  | some h' =>
    simp only [Option.getD_some]
    unfold dispatchHistory? at run
    simp only [bind, Option.bind_eq_some] at run
    obtain ⟨S, _, cl, _, e', he', run⟩ := run
    rw [he] at he'
    cases he'
    split at run
    · simp only [consumedHistory, Option.some.injEq] at run
      subst run
      split
      · rename_i c hc
        obtain ⟨a1, b1, c1⟩ := set_other (h := h.retire e.root) (a := none) (notChild c hc)
        obtain ⟨a2, b2, c2⟩ := set_other (h := h) (a := none) notRoot
        exact ⟨a1.trans a2, b1.trans b2, c1.trans c2⟩
      · exact set_other notRoot
    · unfold keptHistory at run
      simp only [bind, Option.bind_eq_some, pure] at run
      obtain ⟨root, _, object, _, run⟩ := run
      split at run
      · rename_i c _ hc
        simp only [Option.bind_eq_some, Option.some.injEq] at run
        obtain ⟨⟨proj, _⟩, _, rfl⟩ := run
        have nc := notChild c hc
        refine ⟨?_, ?_, ?_⟩ <;> simp [withPrefix, withRelated, fresh, set, retire, withObject, nc, notRoot]
      · simp only [Option.bind_eq_some, Option.some.injEq] at run
        obtain ⟨_, _, rfl⟩ := run
        refine ⟨?_, ?_, ?_⟩ <;> simp [withPrefix, withObject, notRoot]
      · rename_i c _ hc
        simp only [Option.some.injEq] at run
        subst run
        have nc := notChild c hc
        refine ⟨?_, ?_, ?_⟩ <;> simp [set, retire, withObject, nc, notRoot]
      · simp only [Option.some.injEq] at run
        subst run
        refine ⟨?_, ?_, ?_⟩ <;> simp [withObject, notRoot]

-- The ordinal is the outcome of the resource transition, not its target PC.
-- Successful and failed allocation may legally share a CFG destination.
def afterEdge (h : AllocationHistory) (p : Program) (outcome : Nat) : Term → AllocationHistory
  | .create dst .. => if outcome = 0 then h.fresh dst else h
  | .createSized dst a key _ _ destination => if outcome = 0 then h.fresh dst (allocationEvidence p a key) destination else h
  | .replace old tmp .. => if outcome = 0 then (h.retire old).fresh tmp else h
  | .resize old tmp a key policy .. =>
    if outcome = 0 then (h.retire old).fresh tmp (allocationEvidence p a key) else
      if policy = .consume then h.retire old else h
  | .branchValue .. | .present .. | .edges .. | .ret .. | .impossible | .query .. | .compare .. => h
  | .createValue dst _ _ _ _ destination => if outcome = 0 then h.fresh dst none destination else h
  | .resizeChild c t _ _ _ _ _ =>
    -- M3: success retires the child lifetime, makes `t`'s fresh, and records the pending replacement.
    if outcome = 0 then
      (((h.retire c).fresh t).withPending (do
        let e ← p.entryRecord
        let root ← h.live e.root
        let old ← h.live c
        return ⟨root.identity, c, old.identity, .created h.next, e.inst⟩)).withPrefix
        -- M4: under R5 the replacement inherits the child's prefix evidence; otherwise it has none.
        (fun n => if n = .created h.next then (do
            let e ← p.entryRecord
            guard e.prefixPreserved
            let old ← h.live c
            h.prefixBounds old.identity) else h.prefixBounds n)
    else h
  | .dispatch _ _ provider _ current fresh _ _ _ => h.dispatchHistory p outcome provider current fresh
  | .call _ provider _ current fresh _ _ _ => h.dispatchHistory p outcome provider current fresh
  | .callNullable _ provider _ current fresh _ _ _ => h.nullableCallHistory p outcome provider current fresh

theorem afterEffect_bounded (prior : h.Bounded) (op : Effect) : (h.afterEffect op).Bounded := by
  cases op
  all_goals try cases ‹Bool›
  all_goals first
    | exact prior
    | exact fresh_bounded prior
    | exact retire_bounded prior
    | exact move_bounded prior
    | exact forget_bounded prior

theorem withPending_bounded {q} (prior : h.Bounded) : (h.withPending q).Bounded := prior
theorem withPrefix_bounded {b} (prior : h.Bounded) : (h.withPrefix b).Bounded := prior

theorem afterEdge_bounded (prior : h.Bounded) (t : Term) (i) : (h.afterEdge p i t).Bounded := by
  by_cases zero : i = 0 <;> cases t <;> simp only [afterEdge, zero, if_true, if_false]
  all_goals first | exact prior | exact dispatchHistory_bounded prior | exact nullableCallHistory_bounded prior |
    exact withPrefix_bounded (withPending_bounded (fresh_bounded (retire_bounded prior))) |
    apply fresh_bounded prior | apply fresh_bounded (retire_bounded prior) |
    split <;> first | exact prior | apply retire_bounded prior

-- M3: failure leaves the history exactly as it was.
theorem resizeChild_failure_history (h : AllocationHistory) (p c t a old new yes no) :
    h.afterEdge p 1 (.resizeChild c t a old new yes no) = h := by
  simp [afterEdge]

-- M3: success retires the child's lifetime and gives the temporary a fresh one (distinct from
-- every lifetime live before, the retired child's included), with no initialized object, and
-- records the pending replacement naming the receiver, the child, the retired and the
-- replacement lifetimes and the receiver's instance. Freshness is that of the lifetime supply,
-- independent of any numerical address.
theorem resizeChild_success_history {h : AllocationHistory} {p c t a old new yes no}
    (prior : h.Bounded) (ct : c ≠ t) :
    let h' := h.afterEdge p 0 (.resizeChild c t a old new yes no)
    h'.live c = none ∧ (∃ x, h'.live t = some x ∧ x.identity = .created h.next ∧ x.object = none) ∧
    (∀ i y, h.live i = some y → y.identity ≠ .created h.next) ∧ h'.next = h.next + 1 ∧
    (∀ pr, h'.pending = some pr → ∃ e root old, p.entryRecord = some e ∧ h.live e.root = some root ∧
      h.live c = some old ∧ pr = ⟨root.identity, c, old.identity, .created h.next, e.inst⟩) := by
  refine ⟨?_,?_,fun i y hy => fresh_distinct prior hy,?_,?_⟩
  · simp [afterEdge, withPending, withPrefix, fresh, retire, set, ct]
  · exact ⟨⟨.created h.next, none, none⟩, by simp [afterEdge, withPending, withPrefix, fresh, retire, set], rfl, rfl⟩
  · simp [afterEdge, withPending, withPrefix, fresh, retire, set]
  · intro pr hp
    simp only [afterEdge, if_true, withPending, withPrefix, bind, Option.bind_eq_some, pure, Option.some.injEq] at hp
    obtain ⟨e,he,root,hr,old,ho,rfl⟩ := hp
    exact ⟨e,root,old,he,hr,ho,rfl⟩

-- Every terminator but a child resize keeps the pending replacement.
theorem afterEdge_pending_other (h : AllocationHistory) (p : Program) (i : Nat) (t : Term)
    (other : ∀ c t' a o n y z, t ≠ .resizeChild c t' a o n y z) : (h.afterEdge p i t).pending = h.pending := by
  cases t
  case resizeChild => exact absurd rfl (other _ _ _ _ _ _ _)
  case dispatch => exact dispatchHistory_pending
  case callNullable => exact nullableCallHistory_pending
  all_goals by_cases zero : i = 0 <;> simp only [afterEdge, zero, if_true, if_false]
  all_goals (try split) <;> rfl

-- Every effect's history keeps the pending replacement; only a value store's bookkeeping
-- (the discharge) changes it.
theorem afterEffect_pending (h : AllocationHistory) (op : Effect) : (h.afterEffect op).pending = h.pending := by
  cases op <;> (try cases ‹Bool›) <;> rfl

-- M4: on success the replacement's prefix evidence is the child's under R5, and none otherwise;
-- every other lifetime's is unchanged. (On failure the history is unchanged: resizeChild_failure_history.)
theorem resizeChild_success_prefix (h : AllocationHistory) (p c t a old new yes no) (n : AllocationName) :
    (h.afterEdge p 0 (.resizeChild c t a old new yes no)).prefixBounds n =
      if n = .created h.next then (do
        let e ← p.entryRecord
        guard e.prefixPreserved
        let o ← h.live c
        h.prefixBounds o.identity) else h.prefixBounds n := by
  simp only [afterEdge, if_true, withPrefix]

end AllocationHistory

-- Project the actual successful transfer. Neither the store nor the allocator
-- outcome is supplied by a witness in place of executing the common rule.
def applyWithHistory (p : Program) (s : Store) (h : AllocationHistory) (op : Effect) :=
  match op with
  | .storeMember .. | .loadMember .. | .storePointer .. | .testPointer .. | .storeDescriptor .. | .loadDescriptor .. | .storeRoot .. | .loadRoot .. => none
  | _ => (apply p s op).map fun next => (next, h.afterEffect op)

def successorWithHistory (p : Program) (s : Store) (h : AllocationHistory) (t : Term) (i : Nat) := do
  let choices ← successors p s t
  let next ← choices[i]?
  return (next, h.afterEdge p i t)

structure FieldStamp where
  allocation : AllocationName
  contentEpoch : Nat
  place : ScalarPlace

def readStampedField (p : Program) (s : Store) (h : AllocationHistory)
    (arg : Slot) (place : ScalarPlace) (stamp : FieldStamp) : Option CInt.Val := do
  let some (.loan .shared backing) := s[arg]? | none
  let live ← h.live backing
  guard (stamp.allocation = live.identity ∧ stamp.contentEpoch = h.contentEpoch ∧ stamp.place = place)
  loadSharedField p s h.fieldEnv arg place

theorem readStampedField_exact {p s h arg place stamp value}
    (read : readStampedField p s h arg place stamp = some value) :
    ∃ b a, s[arg]? = some (.loan .shared b) ∧ h.live b = some a ∧
      stamp.allocation = a.identity ∧ stamp.contentEpoch = h.contentEpoch ∧ stamp.place = place ∧
      initializedField h.fieldEnv b place = some value ∧ apply p s (.access arg false) = some s := by
  unfold readStampedField at read
  split at read
  · rename_i backing found
    cases ha : h.live backing with
    | none => simp [ha] at read
    | some a =>
      simp [ha] at read
      by_cases equal : stamp.allocation = a.identity ∧ stamp.contentEpoch = h.contentEpoch ∧ stamp.place = place
      · simp [guard, equal] at read
        obtain ⟨b, loan, _, _, step, cell, _, _⟩ := sharedField_exact read
        have eq : backing = b := by simpa [found] using loan
        subst b
        exact ⟨backing, a, found, ha, equal.1, equal.2.1, equal.2.2, cell, step⟩
      · simp [guard, equal, failure, Option.bind] at read
  · contradiction

variable {h : AllocationHistory} {new : Option LiveAllocation} {stamp : FieldStamp}

def AllocationHistory.Unique (h : AllocationHistory) : Prop :=
  ∀ i j a b, h.live i = some a → h.live j = some b → a.identity = b.identity → i = j

theorem AllocationHistory.entry_unique (s fields) : (entry s fields).Unique := by
  intro i j a b hi hj same
  simp [entry] at hi hj
  obtain ⟨_,rfl⟩ := hi
  obtain ⟨_,rfl⟩ := hj
  exact AllocationName.incoming.inj same

private theorem AllocationHistory.unique_set (u : h.Unique)
    (apart : ∀ a i b, new = some a → i ≠ dst → h.live i = some b → a.identity ≠ b.identity) :
    (h.set dst new).Unique := by
  intro i j a b hi hj same
  by_cases ei : i = dst <;> by_cases ej : j = dst
  · exact ei.trans ej.symm
  · exact False.elim (apart a j b (by simpa [set,ei] using hi) ej
      (by simpa [set,ej] using hj) same)
  · exact False.elim (apart b i a (by simpa [set,ej] using hj) ei
      (by simpa [set,ei] using hi) same.symm)
  · exact u i j a b (by simpa [set,ei] using hi) (by simpa [set,ej] using hj) same

theorem AllocationHistory.unique_fresh (u : h.Unique) (bound : h.Bounded) : (h.fresh dst evidence destination).Unique := by
  apply unique_set u
  intro a i b equal _ live same
  injection equal with eq
  subst a
  exact fresh_distinct bound live same.symm

theorem AllocationHistory.unique_retire (u : h.Unique) : (h.retire dst).Unique :=
  unique_set u (by simp)

theorem AllocationHistory.unique_move (u : h.Unique) : (h.move src dst).Unique := by
  apply unique_set (unique_retire u)
  intro a i b prior _ other same
  by_cases eq : i = src
  · simp [retire,set,eq] at other
  · exact eq (u i src b a (by simpa [retire,set,eq] using other) prior same.symm)

theorem AllocationHistory.unique_forget (u : h.Unique) : h.forgetContents.Unique := by
  intro i j a b ha hb eq
  cases hi : h.live i <;> simp [forgetContents,hi] at ha
  cases hj : h.live j <;> simp [forgetContents,hj] at hb
  subst a
  subst b
  exact u i j _ _ hi hj eq

theorem AllocationHistory.unique_effect (u : h.Unique) (bound : h.Bounded) (op : Effect) :
    (h.afterEffect op).Unique := by
  cases op
  all_goals try cases ‹Bool›
  all_goals first
    | exact u
    | exact unique_fresh u bound
    | exact unique_retire u
    | exact unique_move u
    | exact unique_forget u

theorem AllocationHistory.withObject_unique {slot object} (u : h.Unique) : (h.withObject slot object).Unique := by
  intro i j a b hi hj same
  simp only [AllocationHistory.withObject] at hi hj
  cases hb1 : h.live i with
  | none => simp [hb1] at hi
  | some a' =>
  cases hb2 : h.live j with
  | none => simp [hb2] at hj
  | some b' =>
  simp only [hb1, hb2, Option.map_some', Option.some.injEq] at hi hj
  subst hi
  subst hj
  apply u i j a' b' hb1 hb2
  split at same <;> split at same <;> simpa using same

theorem AllocationHistory.dispatchHistory_unique {p o pr cur fr} (u : h.Unique) (bound : h.Bounded) :
    (h.dispatchHistory p o pr cur fr).Unique := by
  unfold AllocationHistory.dispatchHistory
  cases run : h.dispatchHistory? p o pr cur fr with
  | none => exact u
  | some h' =>
    unfold AllocationHistory.dispatchHistory? at run
    simp only [bind, Option.bind_eq_some] at run
    obtain ⟨S, _, cl, _, e, _, run⟩ := run
    split at run
    · simp only [AllocationHistory.consumedHistory, Option.some.injEq] at run
      subst run
      split
      · exact unique_retire (unique_retire u)
      · exact unique_retire u
    · unfold AllocationHistory.keptHistory at run
      simp only [bind, Option.bind_eq_some, pure] at run
      obtain ⟨root, _, object, _, run⟩ := run
      split at run
      · simp only [Option.bind_eq_some, Option.some.injEq] at run
        obtain ⟨⟨proj, _⟩, _, rfl⟩ := run
        exact unique_fresh (destination := some (e.root, proj)) (unique_retire (withObject_unique u))
          (retire_bounded (withObject_bounded bound))
      · simp only [Option.bind_eq_some, Option.some.injEq] at run
        obtain ⟨_, _, rfl⟩ := run
        exact withObject_unique u
      · simp only [Option.some.injEq] at run
        subst run
        exact unique_retire (withObject_unique u)
      · simp only [Option.some.injEq] at run
        subst run
        exact withObject_unique u

theorem AllocationHistory.dispatchHistoryWith?_unique {p o S0 cur fr h'} (u : h.Unique) (bound : h.Bounded)
    (run : h.dispatchHistoryWith? p o S0 cur fr = some h') : h'.Unique := by
  unfold AllocationHistory.dispatchHistoryWith? at run
  simp only [bind, Option.bind_eq_some] at run
  obtain ⟨cl, _, e, _, run⟩ := run
  split at run
  · simp only [AllocationHistory.consumedHistory, Option.some.injEq] at run
    subst run
    split
    · exact unique_retire (unique_retire u)
    · exact unique_retire u
  · unfold AllocationHistory.keptHistory at run
    simp only [bind, Option.bind_eq_some, pure] at run
    obtain ⟨root, _, object, _, run⟩ := run
    split at run
    · simp only [Option.bind_eq_some, Option.some.injEq] at run
      obtain ⟨⟨proj, _⟩, _, rfl⟩ := run
      exact unique_fresh (destination := some (e.root, proj)) (unique_retire (withObject_unique u))
        (retire_bounded (withObject_bounded bound))
    · simp only [Option.bind_eq_some, Option.some.injEq] at run
      obtain ⟨_, _, rfl⟩ := run
      exact withObject_unique u
    · simp only [Option.some.injEq] at run
      subst run
      exact unique_retire (withObject_unique u)
    · simp only [Option.some.injEq] at run
      subst run
      exact withObject_unique u

theorem AllocationHistory.nullableCallHistory_unique {p o pr cur fr} (u : h.Unique) (bound : h.Bounded) :
    (h.nullableCallHistory p o pr cur fr).Unique := by
  unfold AllocationHistory.nullableCallHistory
  split
  · split
    · exact u
    · cases run : h.dispatchHistoryWith? p o _ cur fr with
      | none => exact u
      | some h' =>
        have hu := AllocationHistory.dispatchHistoryWith?_unique u bound run
        exact hu
  · exact u

theorem AllocationHistory.unique_edge (u : h.Unique) (bound : h.Bounded) (t : Term) (i) :
    (h.afterEdge p i t).Unique := by
  by_cases zero : i = 0 <;> cases t <;> simp only [afterEdge, zero, if_true, if_false]
  all_goals first | exact u | exact unique_fresh u bound | exact dispatchHistory_unique u bound |
    exact nullableCallHistory_unique u bound |
    exact unique_fresh (unique_retire u) (retire_bounded bound) |
    exact (unique_fresh (unique_retire u) (retire_bounded bound) : ((h.retire _).fresh _ none none).Unique) |
    split <;> first | exact u | exact unique_retire u

-- Once a retired name is absent from every live slot, future creations
-- cannot reintroduce it. The supply for an invocation never rewinds.
def AllocationHistory.Retired (h : AllocationHistory) (name : AllocationName) : Prop :=
  (∀ i a, h.live i = some a → a.identity ≠ name) ∧
  (∀ n, name = .created n → n < h.next)

theorem AllocationHistory.retired_fresh (expired : h.Retired name) :
    (h.fresh dst evidence destination).Retired name := by
  constructor
  · intro i a found equal
    by_cases atDst : i = dst
    · simp [fresh, set, atDst] at found
      subst a
      exact Nat.lt_irrefl _ (expired.2 _ equal.symm)
    · exact expired.1 _ _ (by simpa [fresh, set, atDst] using found) equal
  · intro n eq
    exact Nat.lt_trans (expired.2 _ eq) (Nat.lt_succ_self _)

theorem AllocationHistory.retired_set (expired : h.Retired name)
    (safe : ∀ a, new = some a → a.identity ≠ name) :
    (h.set dst new).Retired name := by
  refine ⟨?_, expired.2⟩
  intro i a found
  by_cases eq : i = dst
  · exact safe _ (by simpa [set,eq] using found)
  · exact expired.1 _ _ (by simpa [set,eq] using found)

theorem AllocationHistory.retired_drop (expired : h.Retired name) :
    (h.retire dst).Retired name := retired_set expired (by simp)

theorem AllocationHistory.retired_move (expired : h.Retired name) :
    (h.move src dst).Retired name :=
  retired_set (retired_drop expired) (expired.1 src)

theorem AllocationHistory.retired_forget (expired : h.Retired name) :
    h.forgetContents.Retired name := by
  refine ⟨?_,expired.2⟩
  intro i a found
  cases hv : h.live i with
  | none => simp [forgetContents, hv] at found
  | some old =>
    simp [forgetContents, hv] at found
    subst a
    exact expired.1 i old hv

theorem AllocationHistory.retired_effect (expired : h.Retired name) (op : Effect) :
    (h.afterEffect op).Retired name := by
  cases op
  all_goals try cases ‹Bool›
  all_goals first
    | exact expired
    | exact retired_fresh expired
    | exact retired_drop expired
    | exact retired_move expired
    | exact retired_forget expired

theorem AllocationHistory.withObject_retired {slot object} (r : h.Retired name) : (h.withObject slot object).Retired name := by
  refine ⟨fun i a hl => ?_, r.2⟩
  simp only [AllocationHistory.withObject] at hl
  cases hb : h.live i with
  | none => simp [hb] at hl
  | some b =>
  simp only [hb, Option.map_some', Option.some.injEq] at hl
  subst hl
  split <;> exact r.1 i b hb

-- L3b: a dispatch's history keeps every live identity unique and every retired name retired.
theorem AllocationHistory.dispatchHistory_retired {p o pr cur fr} (expired : h.Retired name) :
    (h.dispatchHistory p o pr cur fr).Retired name := by
  unfold AllocationHistory.dispatchHistory
  cases run : h.dispatchHistory? p o pr cur fr with
  | none => exact expired
  | some h' =>
    unfold AllocationHistory.dispatchHistory? at run
    simp only [bind, Option.bind_eq_some] at run
    obtain ⟨S, _, cl, _, e, _, run⟩ := run
    split at run
    · simp only [AllocationHistory.consumedHistory, Option.some.injEq] at run
      subst run
      split
      · exact retired_drop (retired_drop expired)
      · exact retired_drop expired
    · unfold AllocationHistory.keptHistory at run
      simp only [bind, Option.bind_eq_some, pure] at run
      obtain ⟨root, _, object, _, run⟩ := run
      split at run
      · simp only [Option.bind_eq_some, Option.some.injEq] at run
        obtain ⟨⟨proj, _⟩, _, rfl⟩ := run
        exact retired_fresh (destination := some (e.root, proj)) (retired_drop (withObject_retired expired))
      · simp only [Option.bind_eq_some, Option.some.injEq] at run
        obtain ⟨_, _, rfl⟩ := run
        exact withObject_retired expired
      · simp only [Option.some.injEq] at run
        subst run
        exact retired_drop (withObject_retired expired)
      · simp only [Option.some.injEq] at run
        subst run
        exact withObject_retired expired

theorem AllocationHistory.dispatchHistoryWith?_retired {p o S0 cur fr h'} (expired : h.Retired name)
    (run : h.dispatchHistoryWith? p o S0 cur fr = some h') : h'.Retired name := by
  unfold AllocationHistory.dispatchHistoryWith? at run
  simp only [bind, Option.bind_eq_some] at run
  obtain ⟨cl, _, e, _, run⟩ := run
  split at run
  · simp only [AllocationHistory.consumedHistory, Option.some.injEq] at run
    subst run
    split
    · exact retired_drop (retired_drop expired)
    · exact retired_drop expired
  · unfold AllocationHistory.keptHistory at run
    simp only [bind, Option.bind_eq_some, pure] at run
    obtain ⟨root, _, object, _, run⟩ := run
    split at run
    · simp only [Option.bind_eq_some, Option.some.injEq] at run
      obtain ⟨⟨proj, _⟩, _, rfl⟩ := run
      exact retired_fresh (destination := some (e.root, proj)) (retired_drop (withObject_retired expired))
    · simp only [Option.bind_eq_some, Option.some.injEq] at run
      obtain ⟨_, _, rfl⟩ := run
      exact withObject_retired expired
    · simp only [Option.some.injEq] at run
      subst run
      exact retired_drop (withObject_retired expired)
    · simp only [Option.some.injEq] at run
      subst run
      exact withObject_retired expired

theorem AllocationHistory.nullableCallHistory_retired {p o pr cur fr} (expired : h.Retired name) :
    (h.nullableCallHistory p o pr cur fr).Retired name := by
  unfold AllocationHistory.nullableCallHistory
  split
  · split
    · exact expired
    · cases run : h.dispatchHistoryWith? p o _ cur fr with
      | none => exact expired
      | some h' =>
        have hr := AllocationHistory.dispatchHistoryWith?_retired expired run
        exact hr
  · exact expired

theorem AllocationHistory.retired_edge (expired : h.Retired name) (t : Term) (i) :
    (h.afterEdge p i t).Retired name := by
  by_cases zero : i = 0 <;> cases t <;> simp only [afterEdge, zero, if_true, if_false]
  all_goals first | exact expired | exact dispatchHistory_retired expired |
    exact nullableCallHistory_retired expired |
    exact (retired_fresh (retired_drop expired) : ((h.retire _).fresh _ none none).Retired _) |
    apply retired_fresh expired | apply retired_fresh (retired_drop expired) |
    split <;> first | exact expired | apply retired_drop expired

theorem AllocationHistory.retiring_unique {h : AllocationHistory} (bound : h.Bounded)
    (whereAt : h.live slot = some old)
    (unique : ∀ i a, h.live i = some a → a.identity = old.identity → i = slot) :
    (h.retire slot).Retired old.identity := by
  constructor
  · intro i a found equal
    by_cases eq : i = slot
    · simp [retire, set, eq] at found
    · exact eq (unique i a (by simpa [retire, set, eq] using found) equal)
  · intro n eq
    exact bound slot old n whereAt eq

theorem retired_cannot_read {p s h arg place stamp value}
    (expired : AllocationHistory.Retired h stamp.allocation) :
    readStampedField p s h arg place stamp ≠ some value := by
  intro ok
  obtain ⟨b,a,_,live,eq,_⟩ := readStampedField_exact ok
  exact expired.1 b a live eq.symm

-- Each invocation owns its definition environment. An operand indexes the
-- static instruction sequence; its observation carries the producing visit.
inductive DefinitionOrigin where
  | field (argument : Slot) (stamp : FieldStamp)
  | root (slot : Slot) (lifetime : AllocationName) (field : OwnedProjection)
  | callResult (provider : Nat) (arguments : List CallArgument) (calleeInvocation returnBlock : Nat)
  | expression (rhs : CInt.Expr)
  -- `member != NULL` evaluated on the pointer cell of one allocation lifetime.
  | pointerTest (argument : Slot) (lifetime : AllocationName) (record member : Nat)

structure ScalarDefinition where
  value : CInt.Val
  origin : DefinitionOrigin
  instruction : Nat
  visit : Nat
  pc : Nat
  invocation : Nat

abbrev Definitions := List (Nat × ScalarDefinition)

structure BlockValues where
  store : Store
  history : AllocationHistory
  definitions : Definitions
  cursor : Nat
  visit : Nat
  pc : Nat
  invocation : Nat

def executedOperand (f : BlockValues) (id : Nat) : Option ScalarDefinition := do
  let value ← f.definitions.lookup id
  guard (value.invocation == f.invocation && value.instruction == id)
  pure value

-- One member of the configured record in the live allocation at `slot`: the
-- allocation is byte storage of the record's family, its captured extent and
-- guaranteed alignment cover the complete record, and the layout is valid.
def checkedMember (p : Program) (f : BlockValues) (slot : Slot) (record member : Nat) :
    Option (LiveAllocation × IntegerRecordLayout × RecordMember) := do
  let layout ← p.integerRecord
  let some (.bytes (some allocator) _ _) := f.store[slot]? | none
  let live ← f.history.live slot
  guard ((match live.object with | some (.scalar _) => false | _ => true) : Bool)
  let allocation ← live.evidence
  guard (allocation.allocator == allocator)
  let alignment ← allocation.alignment
  let m ← layout.members[member]?
  guard (p.shape.all (·.parent == slot) && layout.declaration == record && layout.valid &&
    layout.bytes ≤ allocation.extent && alignment > 0 && alignment % layout.alignment == 0)
  return (live,layout,m)

def checkedRecord (p : Program) (f : BlockValues) (slot : Slot)
    (place : ScalarPlace) : Option (LiveAllocation × IntegerRecordLayout) := do
  let (live,layout,m) ← checkedMember p f slot place.record place.member
  guard (m.kind == .int place.ty)
  return (live,layout)

-- Only a direct exclusive loan designates its origin as a writable backing.
def writeBacking (s : Store) (arg : Slot) : Slot :=
  match s[arg]? with
  | some (.loan .exclusive backing) => backing
  | _ => arg

-- The record of the current lifetime with one cell replaced. A lifetime without
-- a record starts from all-uninitialized cells; cells never outlive it.
def updatedCells (live : LiveAllocation) (layout : IntegerRecordLayout) (record member : Nat)
    (value : CellValue) : Option ScalarRecord := do
  let cells ← match live.fields with
    | none => pure (List.replicate layout.members.length none)
    | some r => do
      guard (r.declaration == record && r.cells.length == layout.members.length)
      pure r.cells
  return ⟨record,cells.set member (some value)⟩

theorem updatedCells_frame (previous : live.fields = some old)
    (ok : updatedCells live layout record member value = some r) (apart : member ≠ j) :
    r.cells[j]? = old.cells[j]? := by
  unfold updatedCells at ok
  simp only [previous] at ok
  by_cases g : (old.declaration == record && old.cells.length == layout.members.length) = true
  · simp [g,guard] at ok
    cases ok
    exact List.getElem?_set_ne apart
  · simp [g,guard,failure,Option.bind] at ok

-- The stored cell is exactly the written value.
theorem updatedCells_written (ok : updatedCells live layout record member value = some r)
    (inside : member < layout.members.length) : r.cells[member]? = some (some value) := by
  unfold updatedCells at ok
  cases hf : live.fields with
  | none =>
    simp [hf] at ok
    cases ok
    simp [inside]
  | some old =>
    simp only [hf] at ok
    by_cases g : (old.declaration == record && old.cells.length == layout.members.length) = true
    · simp [g,guard] at ok
      cases ok
      simp at g
      simp [g.2,inside]
    · simp [g,guard,failure,Option.bind] at ok

def storeRecord (p : Program) (f : BlockValues) (slot : Slot) (place : ScalarPlace)
    (id : Nat) : Option ScalarRecord := do
  guard (canStore f.store slot)
  let (live,layout) ← checkedRecord p f (writeBacking f.store slot) place
  let rhs ← executedOperand f id
  -- A member store is value-preserving: the operand fits both its own type and
  -- the member's declared type (for a signed member this is the checked
  -- conversion; an unsigned wrap is refused rather than modelled).
  guard (CInt.fits rhs.value.ty rhs.value.z && CInt.fits place.ty rhs.value.z)
  let z ← CInt.convert place.ty rhs.value.z
  updatedCells live layout place.record place.member (.int ⟨place.ty,z⟩)

-- A retained sibling comes from the same checked allocation and layout.
-- The layout guard establishes ordered disjoint storage intervals for all
-- member ordinals before storeRecord can update the cell list.
private theorem storeRecord_frame
    (layoutOk : checkedRecord p f (writeBacking f.store slot) place = some (live,layout))
    (previous : live.fields = some old)
    (ok : storeRecord p f slot place rhs = some record) (apart : place.member ≠ j) :
    record.cells[j]? = old.cells[j]? := by
  unfold storeRecord at ok
  obtain ⟨_,_,rest⟩ := Option.bind_eq_some.mp ok
  simp only [layoutOk,bind,Option.some_bind] at rest
  obtain ⟨_,_,rest⟩ := Option.bind_eq_some.mp rest
  obtain ⟨_,_,rest⟩ := Option.bind_eq_some.mp rest
  obtain ⟨_,_,rest⟩ := Option.bind_eq_some.mp rest
  exact updatedCells_frame previous rest apart

-- A data-pointer store writes a representation constant into a pointer member.
-- It requires the same direct write authority as an integer member store.
def storePointerRecord (p : Program) (f : BlockValues) (slot : Slot) (record member : Nat)
    (value : PointerValue) : Option ScalarRecord := do
  guard (canStore f.store slot)
  let (live,layout,m) ← checkedMember p f (writeBacking f.store slot) record member
  guard (m.kind == .dataPointer)
  updatedCells live layout record member (.pointer value)

theorem storePointerRecord_frame
    (memberOk : checkedMember p f (writeBacking f.store slot) record member = some (live,layout,m))
    (previous : live.fields = some old)
    (ok : storePointerRecord p f slot record member value = some r) (apart : member ≠ j) :
    r.cells[j]? = old.cells[j]? := by
  unfold storePointerRecord at ok
  obtain ⟨_,_,rest⟩ := Option.bind_eq_some.mp ok
  simp only [memberOk,bind,Option.some_bind] at rest
  obtain ⟨_,_,rest⟩ := Option.bind_eq_some.mp rest
  exact updatedCells_frame previous rest apart

-- A descriptor store records which descriptor storage the member now points
-- to. It requires the same direct write authority as any member store and an
-- allocator slot as the stored reference.
def storeDescriptorRecord (p : Program) (f : BlockValues) (slot : Slot) (record member : Nat)
    (storage : Slot) : Option ScalarRecord := do
  guard (canStore f.store slot && p.slots[storage]? == some .allocator)
  let (live,layout,m) ← checkedMember p f (writeBacking f.store slot) record member
  guard (m.kind == .descriptor)
  updatedCells live layout record member (.descriptor storage)

theorem storeDescriptorRecord_frame
    (memberOk : checkedMember p f (writeBacking f.store slot) record member = some (live,layout,m))
    (previous : live.fields = some old)
    (ok : storeDescriptorRecord p f slot record member storage = some r) (apart : member ≠ j) :
    r.cells[j]? = old.cells[j]? := by
  unfold storeDescriptorRecord at ok
  obtain ⟨_,_,rest⟩ := Option.bind_eq_some.mp ok
  simp only [memberOk,bind,Option.some_bind] at rest
  obtain ⟨_,_,rest⟩ := Option.bind_eq_some.mp rest
  exact updatedCells_frame previous rest apart

-- Exported-record construction: a value store writes the symbol a scalar local
-- denotes into an unsigned size member; a function store writes a designator
-- into a function member. Both need the same direct write authority.
def storeValueRecord (p : Program) (f : BlockValues) (slot : Slot) (record member : Nat) (v : Slot) :
    Option (ScalarRecord × Slot) := do
  guard (canStore f.store slot && p.slots[v]? == some .extent &&
         (p.exitRecord.isSome || p.entryRecord.any fun e => !e.scalars.isEmpty))
  let k ← localSymbol p f.store v
  let (live,layout,m) ← checkedMember p f (writeBacking f.store slot) record member
  let sizeMember : Bool := match m.kind with | .int ty => !ty.signed && p.sizeBits == some ty.bits | _ => false
  guard sizeMember
  let r ← updatedCells live layout record member (.symbol k)
  return (r,k)

def storeFunctionRecord (p : Program) (f : BlockValues) (slot : Slot) (record member id : Nat) :
    Option ScalarRecord := do
  guard (canStore f.store slot && p.exitRecord.isSome)
  let (live,layout,m) ← checkedMember p f (writeBacking f.store slot) record member
  guard (m.kind == .function)
  updatedCells live layout record member (.function id)

-- A descriptor load through a shared loan succeeds only if the member of the
-- current lifetime holds exactly a reference to the claimed storage.
def checkDescriptorLoad (p : Program) (f : BlockValues) (arg : Slot) (record member : Nat)
    (storage : Slot) : Option Unit := do
  let some (.loan .shared backing) := f.store[arg]? | none
  guard (permitted f.store backing true && permitted f.store arg true)
  let (live,_,m) ← checkedMember p f backing record member
  guard (m.kind == .descriptor)
  let object ← live.fields
  guard (object.declaration == record && object.cells[member]? == some (some (.descriptor storage)))

-- A value load (M2b): through a shared loan of the record, at an unsigned size-width
-- member that holds exactly the claimed symbol.
def checkValueLoad (p : Program) (f : BlockValues) (arg : Slot) (record member : Nat)
    (symbol : Slot) : Option Unit := do
  let some (.loan .shared backing) := f.store[arg]? | none
  guard (permitted f.store backing true && permitted f.store arg true)
  let (live,_,m) ← checkedMember p f backing record member
  let sized : Bool := match m.kind with | .int ty => !ty.signed && p.sizeBits == some ty.bits | _ => false
  guard sized
  let object ← live.fields
  guard (object.declaration == record && decide (object.cells[member]? = some (some (.symbol symbol))))

-- A checked value load (M2b): through a shared loan of the record, whose member holds exactly
-- the claimed symbol. A load never invents a value: the local denotes what the cell holds.
theorem checkValueLoad_claim {p : Program} {f : BlockValues} {arg : Slot} {record member : Nat} {k : Slot}
    (ok : checkValueLoad p f arg record member k = some ()) :
    ∃ backing live layout m object, f.store[arg]? = some (.loan .shared backing) ∧
      checkedMember p f backing record member = some (live, layout, m) ∧ live.fields = some object ∧
      object.declaration = record ∧ object.cells[member]? = some (some (.symbol k)) := by
  unfold checkValueLoad at ok
  split at ok
  · rename_i backing hb
    simp only [bind, Option.bind, guard, failure, pure] at ok
    split at ok
    · exact absurd ok (by simp only [reduceCtorEq, not_false_eq_true])
    rename_i u hu
    split at ok
    · exact absurd ok (by simp only [reduceCtorEq, not_false_eq_true])
    rename_i triple hm
    obtain ⟨live, layout, m⟩ := triple
    simp only at ok
    split at ok
    · exact absurd ok (by simp only [reduceCtorEq, not_false_eq_true])
    split at ok
    · exact absurd ok (by simp only [reduceCtorEq, not_false_eq_true])
    rename_i object hobj
    simp only at ok
    split at ok
    · rename_i h
      simp only [Bool.and_eq_true, beq_iff_eq, decide_eq_true_eq] at h
      exact ⟨backing, live, layout, m, object, hb, hm, hobj, h.1, h.2⟩
    · exact absurd ok (by simp only [reduceCtorEq, not_false_eq_true])
  · exact absurd ok (by simp only [reduceCtorEq, not_false_eq_true])

def installObject (h : AllocationHistory) (slot : Slot) (object : TypedObject) :=
  {h with contentEpoch := h.contentEpoch + 1, live := fun i =>
    (h.live i).map fun (a : LiveAllocation) => if i = slot then {a with object := some object} else a}

abbrev installRecord (h : AllocationHistory) (slot : Slot) (record : ScalarRecord) :=
  installObject h slot (.record record)

-- A member store installs the record and ends every entry relation that names
-- the written member of that record lifetime. Every other history field is
-- exactly that of `installRecord`.
def storeHistory (h : AllocationHistory) (slot : Slot) (member : Nat) (record : ScalarRecord) : AllocationHistory :=
  {installRecord h slot record with related := fun i => match h.related i, h.live slot with
    | some (r,m), some a => if r = a.identity ∧ m = member then none else some (r,m)
    | x, _ => x}

-- Relation establishment: storing symbol `k` into the declared extent member of
-- an owned field relates that field's child to this record lifetime and member,
-- but only when the child is installed in this lifetime through its declared
-- projection and was captured with exactly the symbol `k`.
def relatesTo (p : Program) (s : Store) (h : AllocationHistory) (parent : LiveAllocation) (record member : Nat)
    (k : Slot) (i : Slot) : Bool :=
  p.ownedExtents.any (fun (c,r,m) => c == i && r == record && m == member) &&
  (match s[i]? with | some (.bytes (some _) k' _) => k' == k | _ => false) &&
  (match h.installed i, h.live i with
   | some (rid,proj,cid), some child =>
     decide (rid = parent.identity ∧ proj.record = record ∧ cid = child.identity) &&
     p.ownedProjections.any (fun (f,d) => d == i && f == proj)
   | _, _ => false)

def relateExtent (p : Program) (s : Store) (h : AllocationHistory) (backing : Slot) (record member : Nat)
    (k : Slot) : AllocationHistory :=
  match h.live backing with
  | none => h
  | some parent => {h with related := (fun i =>
      if relatesTo p s h parent record member k i then some (parent.identity, member) else h.related i)}

private def checkedRoot (p : Program) (f : BlockValues) (slot receiver : Slot)
    (field : OwnedProjection) (ty : CInt.Ty) (alignment : Nat) : Option LiveAllocation := do
  let sig ← p.scalarSignature
  let some (.bytes (some allocator) _ _) := f.store[slot]? | none
  let live ← f.history.live slot
  let parent ← f.history.live receiver
  let allocation ← live.evidence
  let guaranteed ← allocation.alignment
  guard (p.localStorage && p.integerRecord.isNone && sig.result == ty &&
    ty.signed && ty.rank == 3 && [16,32,64].contains ty.bits &&
    p.shape.any (fun g => g.parent == receiver && g.children.contains slot) &&
    (f.store[receiver]?).any owner && canStore f.store receiver && canStore f.store slot &&
    f.history.installed slot == some (parent.identity,field,live.identity) &&
    allocation.allocator == allocator && alignment > 0 && guaranteed > 0 &&
    guaranteed % alignment == 0 && (ty.bits/8) % alignment == 0 && allocation.extent ≥ ty.bits/8)
  match live.object with
  | none => pure ()
  | some (.scalar old) => guard (old.ty == ty)
  | some (.record _) => failure
  return live

private def rootStoreValue (p : Program) (f : BlockValues) (slot receiver : Slot)
    (field : OwnedProjection) (ty : CInt.Ty) (alignment rhs : Nat) : Option CInt.Val := do
  let _ ← checkedRoot p f slot receiver field ty alignment
  let value ← executedOperand f rhs
  guard (value.value.ty == ty && CInt.fits ty value.value.z)
  return ⟨ty,← CInt.convert ty value.value.z⟩

def scalarResult (p : Program) (frame : BlockValues)
    (op : Effect) : Option (Option ScalarDefinition) :=
  match op with
    | .defineScalar expr => do
      let v ← CInt.eval (fun id => (executedOperand frame id).map (·.value)) expr
      pure (some ⟨v,.expression expr,frame.cursor,frame.visit,frame.pc,frame.invocation⟩)
    | .loadRoot slot receiver field ty align => do
      let live ← checkedRoot p frame slot receiver field ty align
      let some (.scalar value) := live.object | none
      guard (value.ty == ty && CInt.fits ty value.z)
      return some ⟨value,.root slot live.identity field,frame.cursor,frame.visit,frame.pc,frame.invocation⟩
    | .loadMember arg place => do
      let some (.loan .shared backing) := frame.store[arg]? | none
      guard (permitted frame.store backing true && permitted frame.store arg true)
      let (live,_) ← checkedRecord p frame backing place
      let v ← initializedField frame.history.fieldEnv backing place
      guard (v.ty == place.ty && CInt.fits v.ty v.z)
      let stamp := ⟨live.identity,frame.history.contentEpoch,place⟩
      pure (some ⟨v,.field arg stamp,frame.cursor,frame.visit,frame.pc,frame.invocation⟩)
    | .testPointer arg record member => do
      let some (.loan .shared backing) := frame.store[arg]? | none
      guard (permitted frame.store backing true && permitted frame.store arg true)
      let (live,_,m) ← checkedMember p frame backing record member
      guard (m.kind == .dataPointer)
      let sig ← p.scalarSignature
      guard (sig.result.signed && sig.result.rank == 3)
      let object ← live.fields
      guard (object.declaration == record)
      let some (.pointer v) := (← object.cells[member]?) | none
      let value : CInt.Val := ⟨sig.result,if v == .null then 0 else 1⟩
      pure (some ⟨value,.pointerTest arg live.identity record member,frame.cursor,frame.visit,frame.pc,frame.invocation⟩)
    | .readField arg place => do
      let some (.loan .shared backing) := frame.store[arg]? | none
      let live ← frame.history.live backing
      let stamp := ⟨live.identity, frame.history.contentEpoch, place⟩
      let v ← readStampedField p frame.store frame.history arg place stamp
      pure (some ⟨v,.field arg stamp,frame.cursor,frame.visit,frame.pc,frame.invocation⟩)
    | _ => pure none

-- The resource transition has access to the executed operands in this frame.
-- Its store projection is the historical ownership rule, under stronger premises.
private def checkReleaseSize (p : Program) (frame : BlockValues) (src allocator id : Nat) : Option Unit := do
  let value ← executedOperand frame id
  let live ← frame.history.live src
  let allocation ← live.evidence
  let width ← p.sizeBits
  guard (allocation.allocator == allocator && [32,64].contains width && allocation.extent < 2^width &&
    CInt.fits value.value.ty value.value.z && value.value.z == (allocation.extent : Int))

-- The released pointer is the captured base: its executed byte offset is zero.
private def checkBaseOffset (frame : BlockValues) (id : Nat) : Option Unit := do
  let offset ← executedOperand frame id
  guard (offset.value.z == 0)

-- A member-sized release: the size is the owning record's extent member, valid
-- only while the entry relation still names this live child, this record
-- lifetime and this member. The child's installed relation names the same record.
def checkRelatedRelease (p : Program) (f : BlockValues) (src : Slot) (record member : Nat) : Option Unit := do
  let g ← p.shape
  let layout ← p.integerRecord
  let parent ← f.history.live g.parent
  let child ← f.history.live src
  guard (decide (layout.declaration = record ∧ f.history.related src = some (parent.identity,member)) &&
    (f.history.installed src).any fun (r,proj,c) => decide (r = parent.identity ∧ proj.record = record ∧ c = child.identity))

private def checkBoundRelease (p : Program) (f : BlockValues) (src : Slot) (via : Family) : Option Unit := do
  let some b := p.boundChild | return ()
  let parent ← f.history.live b.receiver
  let child ← f.history.live src
  guard (src == b.child && parent.identity == b.receiverLifetime &&
    f.history.installed src == some (parent.identity,b.projection,child.identity) &&
    child.identity == b.childLifetime && child.evidence == some b.allocation &&
    hasProjectedRelease p f.store src via)

-- M3: a value store's relation, installation and pending entries. With no replacement pending,
-- those of `h` unchanged. With one pending, only its discharge: the install (a plain move) has put
-- exactly the replacement lifetime, from exactly the recorded instance, into the child member's
-- slot, and its captured extent is stored into the receiver's extent member. The discharge records
-- that installation and relation and clears the pending replacement.
def storeValueBookkeeping (p : Program) (f : BlockValues) (h : AllocationHistory) (backing member k : Slot) :
    Option ((Slot → Option (AllocationName × Nat)) ×
            (Slot → Option (AllocationName × OwnedProjection × AllocationName)) × Option PendingReplacement) :=
  match f.history.pending with
  | none => some (h.related, h.installed, h.pending)
  | some pr => do
    let e ← p.entryRecord
    let c ← e.child
    let live ← f.history.live pr.child
    let (proj,_) ← p.ownedProjections.find? (·.2 == pr.child)
    let some (.bytes (some i) key _) := f.store[pr.child]? | none
    guard (c.slot == pr.child && member == c.cap && backing == e.root && key == k &&
           decide (live.identity = pr.replacement) && i == pr.inst)
    return (fun j => if j = pr.child then some (pr.receiver, member) else h.related j,
            fun j => if j = pr.child then some (pr.receiver, proj, pr.replacement) else h.installed j,
            none)

-- M4: the discharge adds the replacement's captured extent `k` to its prefix evidence (the first
-- min(S ∪ {k}) bytes); with no replacement pending, the evidence is unchanged.
def dischargePrefix (f : BlockValues) (h : AllocationHistory) (k : Slot) : AllocationName → Option (List Slot) :=
  match f.history.pending with
  | none => h.prefixBounds
  | some pr => fun n => if n = pr.replacement then (h.prefixBounds n).map (· ++ [k]) else h.prefixBounds n

-- M4: the discharge adds the replacement's captured extent to its evidence and changes no other.
theorem dischargePrefix_pending {f h k pr} (pending : f.history.pending = some pr) (n : AllocationName) :
    dischargePrefix f h k n = if n = pr.replacement then (h.prefixBounds n).map (· ++ [k]) else h.prefixBounds n := by
  simp [dischargePrefix, pending]

theorem dischargePrefix_idle {f h k} (idle : f.history.pending = none) : dischargePrefix f h k = h.prefixBounds := by
  simp [dischargePrefix, idle]

-- M4: rows for the current value of a scalar member of the receiver record (its symbol, or a
-- constant), and for a symbol.
def symbolRow (p : Program) (k : Slot) : GraphArithmetic.Row :=
  match p.literals.lookup k with
  | some n => rowConst p n
  | none => rowUnit p k

def memberRow (p : Program) (f : BlockValues) (e : EntryRecord) (m : Nat) : Option GraphArithmetic.Row := do
  let root ← f.history.live e.root
  let fields ← root.fields
  match fields.cells[m]? with
  | some (some (.symbol k)) => some (symbolRow p k)
  | some (some (.int v)) => some (rowConst p v.z)
  | _ => none

-- The path facts at a return.
def exitFacts (p : Program) (f : BlockValues) : Option (List GraphArithmetic.Row) := do
  let fs ← p.factsSlot
  let some (.facts rows) := f.store[fs]? | none
  return rows

-- M5: the obligations of `memcpy(child + off, src, n)` with `end` the checked `off + n`, over the
-- path facts at that point, and the child's prefix evidence after it.
--   * the source: a declared readable region of at least the declared length formal's value
--     (`n ≤ L`), declared disjoint from the receiver's record and child, and unshared;
--   * `end = off + n` (both directions; `end` is the checked sum's symbol, so `off + n` is
--     representable);
--   * the destination: the child's current lifetime, with its capacity (its captured extent: a
--     replacement's captured symbol, or the entry child's related extent member), `end ≤ cap`;
--   * no gap: `off ≤ s` for every prefix bound of the child's lifetime (nonempty), and for a
--     replacement `off ≤` its captured extent;
-- After it, the first `end` bytes are initialized: the evidence stays the old one when `end` is
-- entailed at most every old bound (stronger), and otherwise becomes `[end]`.
-- M5: the capacity of the copy's destination, the child's current lifetime: a replacement's captured
-- extent (which is also its own prefix bound), or the entry child's extent member, to which it is
-- related.
def copyCapacity (p : Program) (f : BlockValues) (e : EntryRecord) (ch : EntryChild) (c : Slot) :
    Option (GraphArithmetic.Row × List GraphArithmetic.Row) :=
  match f.store[c]? with
  | some (.bytes (some _) kc _) => some (symbolRow p kc, [symbolRow p kc])
  | some (.owner (some _)) => do
    let root ← f.history.live e.root
    guard (decide (f.history.related c = some (root.identity, ch.cap)))
    let rc ← memberRow p f e ch.cap
    some (rc, [])
  | _ => none

-- M5: the copy's entailments: `end = off + n`; `n ≤ L` (the declared source length); `end ≤ cap`;
-- `off ≤ b` for every prefix bound `b` (no gap).
def copyChecks (ctx : GraphArithmetic.Context) (ro rn re cap lb : GraphArithmetic.Row)
    (bs : List GraphArithmetic.Row) : Bool :=
  pathEntails ctx (rowSub re (rowAdd ro rn)) && pathEntails ctx (rowSub (rowAdd ro rn) re) &&
  pathEntails ctx (rowSub rn lb) && pathEntails ctx (rowSub re cap) && bs.all fun b => pathEntails ctx (rowSub ro b)

def copyObligations (p : Program) (f : BlockValues) (c off n endv : Slot) (src : Nat) :
    Option (AllocationName → Option (List Slot)) := do
  let e ← p.entryRecord
  let ch ← e.child
  let rows ← exitFacts p f
  let lenOrd ← p.sourceRegions.lookup src
  guard (p.sourceDisjoint.contains src && p.sourceUnshared.contains src && ch.slot == c &&
         f.history.pending.isNone)
  let (_, _, lsym) ← p.inputValues.find? (·.1 == lenOrd)
  let ro ← operandRow p f.store (.value off)
  let rn ← operandRow p f.store (.value n)
  let re ← operandRow p f.store (.value endv)
  let k ← localSymbol p f.store endv
  let live ← f.history.live c
  let bounds ← f.history.prefixBounds live.identity
  guard (!bounds.isEmpty)
  let (cap, own) ← copyCapacity p f e ch c
  let ctx := pathContext p f.store rows
  let bs := bounds.map (symbolRow p) ++ own
  guard (copyChecks ctx ro rn re cap (rowUnit p lsym) bs)
  let stronger := bs.all fun b => pathEntails ctx (rowSub re b)
  return fun name => if name = live.identity then (if stronger then some bounds else some [k])
                     else f.history.prefixBounds name

def executionHistory (p : Program) (f : BlockValues) (op : Effect) : Option AllocationHistory :=
  match op with
  | .storeRoot slot receiver field ty align rhs =>
    (rootStoreValue p f slot receiver field ty align rhs).map fun v => installObject f.history slot (.scalar v)
  | .storeMember slot place rhs =>
    (storeRecord p f slot place rhs).map (storeHistory f.history (writeBacking f.store slot) place.member)
  | .storePointer slot record member value =>
    (storePointerRecord p f slot record member value).map (installRecord f.history (writeBacking f.store slot))
  | .storeDescriptor slot record member storage =>
    (storeDescriptorRecord p f slot record member storage).map (installRecord f.history (writeBacking f.store slot))
  | .loadDescriptor arg record member storage => do
    checkDescriptorLoad p f arg record member storage
    return f.history
  | .loadValue _ loan record member k => do
    checkValueLoad p f loan record member k
    return f.history
  | .storeValue slot record member v => do
    let (r,k) ← storeValueRecord p f slot record member v
    let backing := writeBacking f.store slot
    let h := relateExtent p f.store (storeHistory f.history backing member r) backing record member k
    let (rel, inst, pend) ← storeValueBookkeeping p f h backing member k
    return {h with related := rel, installed := inst, pending := pend, prefixBounds := dischargePrefix f h k}
  | .storeFunction slot record member id =>
    (storeFunctionRecord p f slot record member id).map (installRecord f.history (writeBacking f.store slot))
  | .destroy src via => do
    checkBoundRelease p f src via
    return f.history.afterEffect op
  | .destroySized src allocator id => do
    checkBoundRelease p f src (some allocator)
    checkReleaseSize p f src allocator id
    return f.history.afterEffect op
  | .releaseSized src descriptor size offset => do
    let i ← designated p f.store descriptor
    checkBoundRelease p f src (some i)
    checkReleaseSize p f src i size
    checkBaseOffset f offset
    return f.history.afterEffect op
  | .releaseMember src _ record member offset => do
    checkRelatedRelease p f src record member
    checkBaseOffset f offset
    return f.history.afterEffect op
  | _ => some (f.history.afterEffect op)

@[simp] private theorem readField_history (p f src place) :
    executionHistory p f (.readField src place) = some f.history := rfl

-- M5: a copy's history: its obligations (`copyObligations`) and the child's prefix evidence after it.
-- Kept apart from `executionHistory`, whose meaning (and the axioms of theorems stating it) is unchanged.
def copyTransition (p : Program) (f : BlockValues) (op : Effect) (h : AllocationHistory) : Option AllocationHistory :=
  match op with
  | .copyBytes c off n endv src => do
    let pre ← copyObligations p f c off n endv src
    return {h with prefixBounds := pre}
  | _ => some h

def resourceTransition (p : Program) (frame : BlockValues) (op : Effect) := do
  let next ← apply p frame.store op
  let history ← executionHistory p frame op
  let history ← copyTransition p frame op history
  return (next,history)

theorem sizedRelease_uses_executed_operand {id : Nat}
    (ran : resourceTransition p f (.destroySized src allocator id) = some next) :
    ∃ value live allocation width, executedOperand f id = some value ∧
      f.history.live src = some live ∧ live.evidence = some allocation ∧
      allocation.allocator = allocator ∧ p.sizeBits = some width ∧
      allocation.extent < 2^width ∧ value.value.z = (allocation.extent : Int) := by
  obtain ⟨_,_,rest⟩ := Option.bind_eq_some.mp ran
  obtain ⟨_,checked,_⟩ := Option.bind_eq_some.mp rest
  obtain ⟨_,_,checked⟩ := Option.bind_eq_some.mp checked
  obtain ⟨_,checked,_⟩ := Option.bind_eq_some.mp checked
  unfold checkReleaseSize at checked
  obtain ⟨v,hv,rest⟩ := Option.bind_eq_some.mp checked
  obtain ⟨live,hl,rest⟩ := Option.bind_eq_some.mp rest
  obtain ⟨a,ha,rest⟩ := Option.bind_eq_some.mp rest
  obtain ⟨width,hw,good⟩ := Option.bind_eq_some.mp rest
  by_cases family : a.allocator = allocator
  · by_cases size : a.extent < 2^width
    · by_cases eq : v.value.z = (a.extent : Int)
      · exact ⟨v,live,a,width,hv,hl,ha,family,hw,size,eq⟩
      · simp [eq,guard] at good
    · simp [size,guard] at good
  · simp [family,guard] at good

-- A successful descriptor release names the instance captured at acquisition,
-- the captured extent and the allocation base, all from executed operands.
theorem releaseSized_uses_captured_instance {id off : Nat}
    (ran : resourceTransition p f (.releaseSized src d id off) = some next) :
    ∃ i value live allocation width base, designated p f.store d = some i ∧
      executedOperand f id = some value ∧ f.history.live src = some live ∧
      live.evidence = some allocation ∧ allocation.allocator = i ∧ p.sizeBits = some width ∧
      allocation.extent < 2^width ∧ value.value.z = (allocation.extent : Int) ∧
      executedOperand f off = some base ∧ base.value.z = 0 := by
  obtain ⟨_,_,rest⟩ := Option.bind_eq_some.mp ran
  obtain ⟨_,hist,_⟩ := Option.bind_eq_some.mp rest
  obtain ⟨i,hi,r1⟩ := Option.bind_eq_some.mp hist
  obtain ⟨_,_,r2⟩ := Option.bind_eq_some.mp r1
  obtain ⟨_,sized,r3⟩ := Option.bind_eq_some.mp r2
  obtain ⟨_,based,_⟩ := Option.bind_eq_some.mp r3
  unfold checkReleaseSize at sized
  obtain ⟨v,hv,rest⟩ := Option.bind_eq_some.mp sized
  obtain ⟨live,hl,rest⟩ := Option.bind_eq_some.mp rest
  obtain ⟨a,ha,rest⟩ := Option.bind_eq_some.mp rest
  obtain ⟨width,hw,good⟩ := Option.bind_eq_some.mp rest
  unfold checkBaseOffset at based
  obtain ⟨o,ho,zero⟩ := Option.bind_eq_some.mp based
  have hz : o.value.z = 0 := by
    by_cases z : o.value.z = 0
    · exact z
    · simp [z,guard] at zero
  by_cases family : a.allocator = i
  · by_cases size : a.extent < 2^width
    · by_cases eq : v.value.z = (a.extent : Int)
      · exact ⟨i,v,live,a,width,o,hi,hv,hl,ha,family,hw,size,eq,ho,hz⟩
      · simp [eq,guard] at good
    · simp [size,guard] at good
  · simp [family,guard] at good

-- The ownership projection is independent of the memory result. For writes,
-- the latter must be computed from the actual RHS in the executing frame.
private def memoryOutcome (f : BlockValues) (op : Effect) (h : AllocationHistory) : Prop :=
  match op with
  | .storeRoot slot .. => ∃ v, h = installObject f.history slot (.scalar v)
  | .storeMember slot place _ => ∃ record, h = storeHistory f.history (writeBacking f.store slot) place.member record
  | .storePointer slot .. => ∃ record, h = installRecord f.history (writeBacking f.store slot) record
  | .storeDescriptor slot .. => ∃ record, h = installRecord f.history (writeBacking f.store slot) record
  | .storeFunction slot .. => ∃ record, h = installRecord f.history (writeBacking f.store slot) record
  | .storeValue slot _ member _ =>
    ∃ record rel inst pend pre, h = {storeHistory f.history (writeBacking f.store slot) member record with
      related := rel, installed := inst, pending := pend, prefixBounds := pre}
  | .copyBytes .. => ∃ pre, h = {f.history with prefixBounds := pre}
  | other => h = f.history.afterEffect other

-- A value store's history is the member store's, with only the relation updated.
theorem relateExtent_form (p : Program) (s : Store) (h : AllocationHistory) (b : Slot) (r m : Nat) (k : Slot) :
    ∃ rel, relateExtent p s h b r m k = {h with related := rel} := by
  unfold relateExtent
  split
  · exact ⟨h.related, rfl⟩
  · exact ⟨_, rfl⟩

private theorem resourceTransition_projects (ran : resourceTransition p f e = some (s,h)) :
    apply p f.store e = some s ∧ memoryOutcome f e h := by
  obtain ⟨_,hs,rest⟩ := Option.bind_eq_some.mp ran
  obtain ⟨_,hist,rest2⟩ := Option.bind_eq_some.mp rest
  obtain ⟨_,copy,last⟩ := Option.bind_eq_some.mp rest2
  cases last
  refine ⟨hs,?_⟩
  cases e
  case copyBytes c o n d x =>
    simp only [executionHistory, AllocationHistory.afterEffect, Option.some.injEq] at hist
    subst hist
    simp only [copyTransition, bind, Option.bind_eq_some, pure, Option.some.injEq] at copy
    obtain ⟨pre,_,eq⟩ := copy
    exact ⟨pre, eq.symm⟩
  all_goals (simp only [copyTransition, Option.some.injEq] at copy; subst copy)
  case storeValue owner record member v =>
    simp only [executionHistory,bind,Option.bind_eq_some] at hist
    obtain ⟨⟨r,k⟩,_,rest⟩ := hist
    obtain ⟨⟨rel,inst,pend⟩,_,eq⟩ := rest
    obtain ⟨rel0,hrel⟩ := relateExtent_form p f.store (storeHistory f.history (writeBacking f.store owner) member r)
      (writeBacking f.store owner) record member k
    simp only [pure,Option.some.injEq] at eq
    exact ⟨r,rel,inst,pend,_,by rw [← eq, hrel]⟩
  all_goals simp [executionHistory] at hist
  all_goals first | exact hist.symm | exact ⟨hist.choose,hist.choose_spec.2.symm⟩ |
    obtain ⟨_,_,eq⟩ := Option.bind_eq_some.mp hist; exact (Option.some.inj eq).symm |
    obtain ⟨_,_,rest⟩ := Option.bind_eq_some.mp hist; obtain ⟨_,_,eq⟩ := Option.bind_eq_some.mp rest; exact (Option.some.inj eq).symm |
    obtain ⟨_,_,r1⟩ := Option.bind_eq_some.mp hist; obtain ⟨_,_,r2⟩ := Option.bind_eq_some.mp r1
    obtain ⟨_,_,eq⟩ := Option.bind_eq_some.mp r2; exact (Option.some.inj eq).symm |
    obtain ⟨_,_,r1⟩ := Option.bind_eq_some.mp hist; obtain ⟨_,_,r2⟩ := Option.bind_eq_some.mp r1
    obtain ⟨_,_,r3⟩ := Option.bind_eq_some.mp r2; obtain ⟨_,_,eq⟩ := Option.bind_eq_some.mp r3
    exact (Option.some.inj eq).symm

def executeInstruction (p : Program) (frame : BlockValues)
    (op : Effect) : Option BlockValues := do
  let definition ← scalarResult p frame op
  let (s,h) ← resourceTransition p frame op
  let defs := match definition with
    | some value => (frame.cursor,value) :: frame.definitions
    | none => frame.definitions
  return {frame with store := s, history := h, definitions := defs, cursor := frame.cursor + 1}

theorem executed_store_sibling {p f slot place rhs after j}
    (ran : executeInstruction p f (.storeMember slot place rhs) = some after)
    (layoutOk : checkedRecord p f (writeBacking f.store slot) place = some (live,layout))
    (previous : live.fields = some old) (atSlot : f.history.live (writeBacking f.store slot) = some live)
    (apart : place.member ≠ j) :
    ∃ updated, after.history.fieldEnv (writeBacking f.store slot) = some updated ∧ updated.cells[j]? = old.cells[j]? := by
  obtain ⟨⟨_,_⟩,transfer,last⟩ := Option.bind_eq_some.mp ran
  cases last
  obtain ⟨_,hist,last⟩ := Option.bind_eq_some.mp transfer
  cases last
  obtain ⟨record,stored,rfl⟩ := Option.map_eq_some'.mp hist
  exact ⟨record,by simp [AllocationHistory.fieldEnv,storeHistory,installRecord,installObject,LiveAllocation.fields,atSlot],
    storeRecord_frame layoutOk previous stored apart⟩

-- The content epoch changes on a write. The ownership store and freshness
-- supply are unchanged, and the complete live records outside the backing
-- allocation survive, including their initialized cells.
theorem executed_store_frame {p f slot place rhs after}
    (ran : executeInstruction p f (.storeMember slot place rhs) = some after) :
    after.store = f.store ∧ after.history.next = f.history.next ∧
    after.history.contentEpoch = f.history.contentEpoch + 1 ∧
    ∀ other, other ≠ writeBacking f.store slot → after.history.live other = f.history.live other := by
  obtain ⟨⟨_,_⟩,transfer,last⟩ := Option.bind_eq_some.mp ran
  cases last
  obtain ⟨history,hh,last⟩ := Option.bind_eq_some.mp transfer
  cases last
  obtain ⟨record,_,rfl⟩ := Option.map_eq_some'.mp hh
  refine ⟨rfl,rfl,rfl,?_⟩
  intro other apart
  cases h : f.history.live other <;> simp [storeHistory,installRecord,installObject,LiveAllocation.fields,h,apart]

-- Typed data-pointer members confer no authority: both operations have the
-- ownership projection of a no-op, so no binding, loan or permission changes.
theorem pointer_effects_confer_no_authority (p : Program) (s : Store) (a r m : Nat) (v : PointerValue) :
    apply p s (.storePointer a r m v) = some s ∧ apply p s (.testPointer a r m) = some s := ⟨rfl,rfl⟩

-- Typed-field operations never change ownership, borrowing or allocator
-- designation: their ownership projection is the identity on the whole store,
-- which holds every owner and loan binding and every `designates` entry.
theorem typed_effects_preserve_store (p : Program) (s : Store) (a r m k : Nat) (pl : ScalarPlace)
    (v : PointerValue) :
    apply p s (.storeMember a pl k) = some s ∧ apply p s (.loadMember a pl) = some s ∧
    apply p s (.storePointer a r m v) = some s ∧ apply p s (.testPointer a r m) = some s := ⟨rfl,rfl,rfl,rfl⟩

-- Descriptor members confer no ownership, borrowing or designation: storing or
-- loading one leaves every binding, loan and `designates` entry unchanged. The
-- designation used later is that of the referenced storage, under the existing
-- allocator semantics.
theorem descriptor_effects_preserve_store (p : Program) (s : Store) (a r m d : Nat) :
    apply p s (.storeDescriptor a r m d) = some s ∧ apply p s (.loadDescriptor a r m d) = some s := ⟨rfl,rfl⟩

-- A descriptor load leaves the allocation history unchanged.
theorem descriptor_load_preserves_history {p f a r m d h}
    (ok : executionHistory p f (.loadDescriptor a r m d) = some h) : h = f.history := by
  simp only [executionHistory,bind,Option.bind_eq_some] at ok
  obtain ⟨_,_,eq⟩ := ok
  exact (Option.some.inj eq).symm

-- A descriptor load succeeds only when the member of the current lifetime holds
-- exactly the claimed reference: uninitialized members, pointer or integer
-- cells, and other storage never yield one.
theorem descriptor_load_reads_reference {p f arg record member storage}
    (ok : checkDescriptorLoad p f arg record member storage = some ()) :
    ∃ backing, f.store[arg]? = some (.loan .shared backing) ∧
      ∃ live layout m, checkedMember p f backing record member = some (live,layout,m) ∧
        (m.kind == .descriptor) = true ∧
        ∃ object, live.fields = some object ∧
          (object.cells[member]? == some (some (.descriptor storage))) = true := by
  revert ok
  unfold checkDescriptorLoad
  intro ok
  split at ok <;> simp_all [Option.bind_eq_some,guard]
  obtain ⟨_,⟨lv,lay,mm⟩,hc,hk,obj,ho,w,hcell⟩ := ok
  exact ⟨_,_,_,obj,ho,w,hcell.1,hcell.2.2⟩

-- Only a descriptor store writes a descriptor cell, and it writes exactly the
-- stored reference; integer and pointer stores write cells of their own kind.
theorem stores_write_their_own_kind
    (inside : member < layout.members.length) :
    (updatedCells live layout record member (.descriptor storage) = some r →
      r.cells[member]? = some (some (.descriptor storage))) ∧
    (updatedCells live layout record member (.pointer v) = some r →
      r.cells[member]? = some (some (.pointer v))) := by
  exact ⟨fun ok => updatedCells_written ok inside,fun ok => updatedCells_written ok inside⟩

-- Installing a record creates, revives and retires no lifetime, and keeps the
-- identity and captured evidence (allocator, extent, alignment) of every one.
theorem installObject_preserves_allocation (h : AllocationHistory) (slot i : Slot) (object : TypedObject) :
    ((installObject h slot object).live i).map (fun a => (a.identity,a.evidence)) =
      (h.live i).map (fun a => (a.identity,a.evidence)) ∧
    (installObject h slot object).next = h.next := by
  refine ⟨?_,rfl⟩
  cases hl : h.live i with
  | none => simp [installObject,hl]
  | some a =>
    by_cases e : i = slot
    · subst e
      simp [installObject,hl]
    · simp [installObject,hl,e]

-- Field reads and pointer tests leave the allocation history unchanged.
theorem typed_reads_preserve_history (p : Program) (f : BlockValues) (a r m : Nat) (pl : ScalarPlace) :
    executionHistory p f (.loadMember a pl) = some f.history ∧
    executionHistory p f (.testPointer a r m) = some f.history := by
  simp [executionHistory,AllocationHistory.afterEffect]

-- Typed access requires the live allocation's captured evidence: an alignment
-- that is a multiple of the record alignment and an extent covering the record.
theorem checkedMember_requires_evidence
    (ok : checkedMember p f slot record member = some (live,layout,m)) :
    f.history.live slot = some live ∧ p.integerRecord = some layout ∧ layout.valid = true ∧
      ∃ allocation alignment, live.evidence = some allocation ∧ allocation.alignment = some alignment ∧
        layout.bytes ≤ allocation.extent ∧ alignment % layout.alignment = 0 := by
  revert ok
  unfold checkedMember
  intro ok
  split at ok <;> simp_all [Option.bind_eq_some,guard]
  · obtain ⟨lay,hl,lv,hlv,_,ev,hev,_,al,hal,mm,hm,cond,rfl,rfl,rfl⟩ := ok
    simp_all

theorem executed_pointer_sibling {p f slot record member value after j}
    (ran : executeInstruction p f (.storePointer slot record member value) = some after)
    (memberOk : checkedMember p f (writeBacking f.store slot) record member = some (live,layout,m))
    (previous : live.fields = some old) (atSlot : f.history.live (writeBacking f.store slot) = some live)
    (apart : member ≠ j) :
    ∃ updated, after.history.fieldEnv (writeBacking f.store slot) = some updated ∧ updated.cells[j]? = old.cells[j]? := by
  obtain ⟨⟨_,_⟩,transfer,last⟩ := Option.bind_eq_some.mp ran
  cases last
  obtain ⟨_,hist,last⟩ := Option.bind_eq_some.mp transfer
  cases last
  obtain ⟨record,stored,rfl⟩ := Option.map_eq_some'.mp hist
  exact ⟨record,by simp [AllocationHistory.fieldEnv,installRecord,installObject,LiveAllocation.fields,atSlot],
    storePointerRecord_frame memberOk previous stored apart⟩

-- A pointer store changes only the content of its own backing allocation.
theorem executed_pointer_frame {p f slot record member value after}
    (ran : executeInstruction p f (.storePointer slot record member value) = some after) :
    after.store = f.store ∧ after.history.next = f.history.next ∧
    after.history.contentEpoch = f.history.contentEpoch + 1 ∧
    ∀ other, other ≠ writeBacking f.store slot → after.history.live other = f.history.live other := by
  obtain ⟨⟨_,_⟩,transfer,last⟩ := Option.bind_eq_some.mp ran
  cases last
  obtain ⟨history,hh,last⟩ := Option.bind_eq_some.mp transfer
  cases last
  obtain ⟨record,_,rfl⟩ := Option.map_eq_some'.mp hh
  refine ⟨rfl,rfl,rfl,?_⟩
  intro other apart
  cases h : f.history.live other <;> simp [installRecord,installObject,LiveAllocation.fields,h,apart]

theorem observed_store {p before op after}
    (ran : executeInstruction p before op = some after) :
    apply p before.store op = some after.store := by
  unfold executeInstruction at ran
  obtain ⟨_,_,rest⟩ := Option.bind_eq_some.mp ran
  obtain ⟨pair,resource,doneStep⟩ := Option.bind_eq_some.mp rest
  cases pair with
  | mk s h =>
    cases doneStep
    exact (resourceTransition_projects resource).1

def returnEnvironment (parameters : List CInt.Val) (f : BlockValues) (i : Nat) : Option CInt.Val :=
  if i < parameters.length then parameters[i]? else
    (executedOperand f (i - parameters.length)).map (·.value)

structure ExecutionPoint where
  pc : Nat
  visit : Nat
  store : Store
  history : AllocationHistory
  definitions : Definitions
  invocation : Nat

def definitionBase (blocks : List Block) (pc : Nat) : Nat :=
  ((blocks.take pc).map (fun b => b.ops.length)).sum

-- M3: while a child replacement is pending, a block of a program that resizes its child may only
-- install it, re-relate the extent member, and compute scalars: no loan, load, other store,
-- release, move or call. A program that does not resize its child is evaluated exactly as before.
def pendingAllows : Effect → Bool
  | .move .. | .storeValue .. | .valueArith .. | .valueScale .. | .valueSet .. | .defineScalar _ => true
  | _ => false

def evaluateEffects (p : Program) (point : ExecutionPoint) (ops : List Effect) :=
  if p.resizesChild && point.history.pending.isSome && !ops.all pendingAllows then none else
  ops.foldlM (fun (frame : BlockValues) op =>
    executeInstruction p frame op)
    ⟨point.store,point.history,point.definitions.filter (fun defn => defn.2.pc != point.pc),
     definitionBase p.blocks point.pc,point.visit,point.pc,point.invocation⟩

theorem evaluateEffects_fold {p point ops f} (h : evaluateEffects p point ops = some f) :
    ops.foldlM (fun (frame : BlockValues) op => executeInstruction p frame op)
      ⟨point.store,point.history,point.definitions.filter (fun defn => defn.2.pc != point.pc),
       definitionBase p.blocks point.pc,point.visit,point.pc,point.invocation⟩ = some f := by
  unfold evaluateEffects at h
  split at h
  · exact Option.noConfusion h
  · exact h

private theorem observed_fold (p : Program) (ops : List Effect) (frame after : BlockValues)
    (ok : ops.foldlM (fun (f : BlockValues) op =>
      executeInstruction p f op) frame = some after) :
    ops.foldlM (apply p) frame.store = some after.store := by
  induction ops generalizing frame with
  | nil => simp [List.foldlM] at ok; cases ok; rfl
  | cons op rest ih =>
    cases h : executeInstruction p frame op with
    | none => simp [List.foldlM,h] at ok
    | some next =>
      simp [List.foldlM,h] at ok
      simpa [List.foldlM, observed_store h] using ih next ok

-- The resource-only projection admits both edges. Invocation execution narrows
-- this set using the actual definition in the current frame.
-- M3: the history conditions of a child resize. The child is the premised child of an exclusive
-- receiver, live, installed in the receiver's record lifetime at its member and related to the
-- extent member, no replacement is pending, and `old` denotes exactly the symbol that member holds:
-- the child's captured extent.
def resizeChildConditions (p : Program) (f : BlockValues) (c old : Slot) : Option Bool := do
    let e ← p.entryRecord
    let ch ← e.child
    let root ← f.history.live e.root
    let live ← f.history.live c
    let (proj,_) ← p.ownedProjections.find? (·.2 == c)
    let fields ← root.fields
    let kOld ← localSymbol p f.store old
    return (ch.slot == c && decide (p.receiver = some .exclusive) && f.history.pending.isNone &&
      decide (f.history.installed c = some (root.identity, proj, live.identity)) &&
      decide (f.history.related c = some (root.identity, ch.cap)) &&
      decide (fields.cells[ch.cap]? = some (some (.symbol kOld))))

def resizeChildAdmitted (p : Program) (f : BlockValues) (c old : Slot) : Bool :=
  (resizeChildConditions p f c old).getD false

-- L3a: slots of the declared table tile it exactly, one pointer-width slot after another.
def tiles (o n w : Nat) (ss : List (Nat × Nat)) : Bool :=
  w > 0 && ss.length * w == n && ss.zipIdx.all fun (x, k) => x.1 == o + k * w

-- The premised entry inventory of a consumed-record provider (E1-E7). The record
-- and its child are `.incoming` lifetimes. The record carries its premised
-- evidence (instance, extent, alignment) and its descriptor cell; a live child is
-- installed in its owned member and related to the extent member, and carries no
-- extent evidence of its own. A nullable child is replayed both null and live.
-- Nothing else is owned, and no other cell is initialized.
def entryRoot (e : EntryRecord) (layout : IntegerRecordLayout) : LiveAllocation :=
  let cells := List.replicate layout.members.length (none : Option CellValue)
  let cells := match e.descriptor with
    | some (m,st) => cells.set m (some (.descriptor st))
    | none => cells
  -- Symbolic scalar entry values (M2b): each declared member holds its entry symbol.
  let cells := e.scalars.foldl (fun cs (m,k) => cs.set m (some (.symbol k))) cells
  ⟨.incoming e.root, some (.record ⟨layout.declaration, cells⟩), some ⟨e.inst, layout.bytes, some e.alignment⟩⟩

-- M3: the receiver's owned child, by its current lifetime (not the entry lifetime): live from the
-- premised instance (an owner, or a resize's replacement carrying its captured extent), not lent,
-- installed in this record lifetime at its member, and related to the declared extent member.
def borrowChildCurrent (p : Program) (f : BlockValues) (e : EntryRecord) : Bool :=
  match e.child with
  | none => true
  | some c =>
    match f.store[c.slot]? with
    | some .null => c.nullable
    | some (.owner (some i)) | some (.bytes (some i) _ _) =>
      i == e.inst && permitted f.store c.slot false &&
      (match f.history.live c.slot, p.ownedProjections.find? (·.2 == c.slot) with
       | some child, some (proj,_) =>
         decide (f.history.installed c.slot = some (.incoming e.root, proj, child.identity)) &&
         decide (f.history.related c.slot = some (.incoming e.root, c.cap))
       | _, _ => false)
    | _ => false

-- Definitions used by provider closure (L1), interface identity (L3a) and dispatch admission (L3b), placed
-- before the step semantics that uses them; their theorems are in their own sections.
def memberOffset (l : IntegerRecordLayout) (m : Nat) : Option Nat := (l.members[m]?).map (·.offset)

-- The configured offset of the owned member whose child slot is `s`.
def ownedOffset (p : Program) (s : Slot) : Option Nat :=
  (p.ownedProjections.find? (·.2 == s)).bind fun (proj,_) => p.integerRecord.bind fun l => memberOffset l proj.member

-- The prefix bounds of the receiver's current child: its current lifetime's evidence S (a nonempty
-- list: at least the first min(S) bytes are initialized; no list, or an empty one, is no evidence),
-- and for a replacement also its captured extent.
def childBounds (p : Program) (f : BlockValues) (c : EntryChild) : Option (List GraphArithmetic.Row) := do
  let live ← f.history.live c.slot
  let bounds ← f.history.prefixBounds live.identity
  guard (!bounds.isEmpty)
  let own := match f.store[c.slot]? with
    | some (.bytes (some _) k _) => [symbolRow p k]
    | _ => []
  return bounds.map (symbolRow p) ++ own

-- The member of layout `lp` at the offset of `lc`'s member `m`, with the same kind.
def layoutMember (lp lc : IntegerRecordLayout) (m : Nat) : Option Nat := do
  let mc ← lc.members[m]?
  lp.members.findIdx? (fun x => x.offset == mc.offset && decide (x.kind = mc.kind))

-- The producer's record: a factory's exported root, or a borrowed provider's lent receiver;
-- and the slot of its owned child.
def producerRoot (p : Program) : Option Slot :=
  match p.exitRecord, p.entryRecord with
  | some e, _ => some e.root
  | none, some e => some e.root
  | none, none => none

def producerChild (p : Program) : Option Slot :=
  match p.exitRecord, p.entryRecord with
  | some e, _ => e.child.map (·.1)
  | none, some e => e.child.map (·.slot)
  | none, none => none

-- The value row, at the producer's return `f`, of the consumer's member `m` (consumer ordinal).
def closureRow (p c : Program) (f : BlockValues) (m : Nat) : Option GraphArithmetic.Row := do
  let lp ← p.integerRecord
  let lc ← c.integerRecord
  let root ← producerRoot p
  let m' ← layoutMember lp lc m
  memberRow p f ⟨root, 0, 0, 0, none, none, [], [], [], none, false⟩ m'

-- The prefix bounds of the producer's current child (M4 evidence; `childBounds`).
def closureBounds (p : Program) (f : BlockValues) : Option (List GraphArithmetic.Row) := do
  let cs ← producerChild p
  childBounds p f ⟨cs, 0, false⟩

-- The facts and context of a return: its path facts (none recorded: no facts, which only
-- weakens what is assumed).
def closureFacts (p : Program) (f : BlockValues) : List GraphArithmetic.Row := (exitFacts p f).getD []

def sizeMax (c : Program) : Int := 2 ^ (c.sizeBits.getD 64) - 1

-- E8: every consumer scalar has a value at the return, within size_t.
def closureScalar (p c : Program) (f : BlockValues) (m : Nat) : Bool :=
  let ctx := pathContext p f.store (closureFacts p f)
  (do
    let r ← closureRow p c f m
    return pathEntails ctx (rowSub (rowConst p 0) r) && pathEntails ctx (rowSub r (rowConst p (sizeMax c)))).getD false

-- E9: one consumer entry relation over the members' values at the return.
def closureRelation (p c : Program) (f : BlockValues) : EntryRelation → Bool
  | .le a b =>
    let ctx := pathContext p f.store (closureFacts p f)
    (do
      let ra ← closureRow p c f a
      let rb ← closureRow p c f b
      return pathEntails ctx (rowSub ra rb)).getD false
  | .leIfPositive x a b =>
    let rows := closureFacts p f
    (do
      let rx ← closureRow p c f x
      let ra ← closureRow p c f a
      let rb ← closureRow p c f b
      return pathEntails (pathContext p f.store rows) rx ||
        pathEntails (pathContext p f.store (rowSub (rowConst p 1) rx :: rows)) (rowSub ra rb)).getD false

-- E10: the consumer's initialized member is at most 0 (no byte is claimed), or at most every
-- prefix bound of the producer's current child.
def closurePrefix (p c : Program) (f : BlockValues) (m : Nat) : Bool :=
  let ctx := pathContext p f.store (closureFacts p f)
  match closureRow p c f m with
  | none => false
  | some rl => pathEntails ctx rl || (match closureBounds p f with
    | some bs => bs.all fun b => pathEntails ctx (rowSub rl b)
    | none => false)

-- E5: a null child only where the consumer admits one; a live child's captured extent positive:
-- a factory's or a replacement's captured symbol, positive by its range or entailed `≥ 1`; or the
-- producer's own entry child, in its entry lifetime, whose extent is that entry's premised K > 0
-- (carried, not re-established).
def childPositive (p : Program) (f : BlockValues) (cs : Slot) (nullable : Bool) : Bool :=
  match f.store[cs]? with
  | some .null => nullable
  | some (.bytes (some _) k _) =>
    positiveKey p f.store k ||
      pathEntails (pathContext p f.store (closureFacts p f)) (rowSub (rowConst p 1) (symbolRow p k))
  | some (.owner (some _)) => p.exitRecord.isNone && (f.history.live cs).any (fun l => decide (l.identity = .incoming cs))
  | _ => false

def closureChild (p c : Program) (f : BlockValues) : Bool :=
  match c.entryRecord with
  | none => false
  | some e' => match e'.child, producerChild p with
    | none, none => true
    | some ch, some cs => childPositive p f cs ch.nullable
    | _, _ => false

-- The values premises of consumer `c` at the producer's return `f`.
def closureAt (p c : Program) (f : BlockValues) : Bool :=
  match c.entryRecord with
  | none => false
  | some e' =>
    e'.scalars.all (fun x => closureScalar p c f x.1) && e'.relations.all (closureRelation p c f) &&
    e'.initialized.all (closurePrefix p c f) && closureChild p c f

-- A borrowed producer's declarations agree with the consumer's: the same record size and
-- alignment, the producer's premised alignment a multiple of the consumer's, every member the
-- consumer models present at the same offset with the same kind, and the descriptor, owned and
-- extent members at the same offsets.
def entryMatchesEntry (p c : Program) : Bool :=
  match p.entryRecord, p.integerRecord, c.entryRecord, c.integerRecord with
  | some e, some lp, some e', some lc =>
    lp.bytes == lc.bytes && lp.alignment == lc.alignment && e'.alignment > 0 && e.alignment % e'.alignment == 0 &&
    lc.members.all (fun m => lp.members.any (fun m' => m'.offset == m.offset && decide (m'.kind = m.kind))) &&
    (match e'.descriptor with
     | none => true
     | some (m',_) => e.descriptor.any fun (m,_) => (memberOffset lp m).isSome && memberOffset lp m == memberOffset lc m') &&
    (match e'.child with
     | none => e.child.isNone
     | some c' => e.child.any fun ch =>
         (memberOffset lp ch.cap).isSome && memberOffset lp ch.cap == memberOffset lc c'.cap &&
         (ownedOffset p ch.slot).isSome && ownedOffset p ch.slot == ownedOffset c c'.slot)
  | _, _, _, _ => false

structure Interface where
  table : Nat × Nat
  slots : List (Nat × Nat)
  deriving DecidableEq, Repr

def entryInterfaceOf (p : Program) : Option Interface := do
  return ⟨← p.interfaceTable, ← p.entryInterface⟩

-- A member's configured byte span (offset, size): an integer member's width, otherwise a pointer.
def memberBytes (l : IntegerRecordLayout) (m : RecordMember) : Nat :=
  match m.kind with
  | .int ty => ty.bits / 8
  | _ => l.pointerBits / 8

-- The receiver's interface at a state: the premised entry interface, only while the receiver is live in
-- its entry lifetime.
def receiverInterface (p : Program) (f : BlockValues) : Option Interface :=
  match p.entryRecord with
  | none => none
  | some e => match f.history.live e.root with
    | none => none
    | some live => if live.identity = .incoming e.root then entryInterfaceOf p else none

-- The table members of the configured layout that hold a function designator at the state's record.
def tableSlot (l : IntegerRecordLayout) (object : ScalarRecord) (x : RecordMember × Nat) : Option (Nat × Nat) :=
  match x.1.kind, object.cells[x.2]? with
  | .function, some (some (.function id)) => if memberBytes l x.1 == l.pointerBits / 8 then some (x.1.offset, id) else none
  | _, _ => none

-- The interface a factory's export establishes: every member inside the table is a function member
-- holding a designator, and the slots tile the table.
def exportedInterface (p : Program) (f : BlockValues) : Option Interface :=
  match p.interfaceTable, p.exitRecord, p.integerRecord with
  | some (o, n), some e, some l =>
    match f.history.live e.root with
    | some live =>
      match live.fields with
      | some object =>
        let inTable := l.members.zipIdx.filter fun x => o ≤ x.1.offset && x.1.offset < o + n
        let slots := inTable.filterMap (tableSlot l object)
        if slots.length == inTable.length && tiles o n (l.pointerBits / 8) slots then some ⟨(o, n), slots⟩ else none
      | none => none
    | none => none
  | _, _, _ => none

-- The producer's interface at a return: established at a factory's export, or the borrowed receiver's.
def producerInterface (p : Program) (f : BlockValues) : Option Interface :=
  if p.exitRecord.isSome then exportedInterface p f else receiverInterface p f

-- Contract closure of interfaces: a consumer premising an interface at entry receives exactly it.
def interfaceClosure (p c : Program) (f : BlockValues) : Bool :=
  match c.entryInterface with
  | none => true
  | some _ => decide (entryInterfaceOf c = producerInterface p f) && (entryInterfaceOf c).isSome


-- L3b: the receiver at a dispatch point: in its entry lifetime and evidence, from the premised instance, unlent,
-- its descriptor designating the instance, its child current (installed, related), nothing pending. Other
-- resources the caller holds are not constrained.
def receiverReady (p : Program) (f : BlockValues) : Bool :=
  match p.entryRecord, p.integerRecord with
  | some e, some layout =>
    (match f.store[e.root]?, f.history.live e.root with
     | some (.bytes (some a) k _), some live =>
       a == e.inst && k == e.key && permitted f.store e.root false &&
       decide (live.identity = .incoming e.root) && decide (live.evidence = (entryRoot e layout).evidence) &&
       (match live.fields with
        | some object => object.declaration == layout.declaration &&
            e.descriptor.all (fun (m,st) => decide (object.cells[m]? = some (some (.descriptor st))) &&
              designated p f.store st == some e.inst)
        | none => false)
     | _, _ => false) &&
    borrowChildCurrent p f e && f.history.pending.isNone
  | _, _ => false

-- The consumer side of a dispatch: the provider's declarations and premises, as a program without blocks.
def dispatchStub (S : DispatchSummary) : Program :=
  { slots := [], shape := none, blocks := [], entryRecord := some S.entry, integerRecord := some S.layout,
    sizeBits := S.sizeBits, interfaceTable := S.table, entryInterface := S.iface, receiver := S.receiver,
    voidResult := S.void, providerInputs := S.inputs, sourceRegions := S.regions, sourceDisjoint := S.disjoint,
    sourceUnshared := S.unshared, ownedProjections := S.owned }

-- A fresh symbol's column is zero in every path fact.
def factsFree (s : Store) (fs k : Slot) : Bool :=
  match s[fs]? with
  | some (.facts rows) => rows.all fun r => r[k+1]?.getD 0 == 0
  | _ => false

-- One provider formal from the caller: a `size` formal by a scalar local; a byte source by the caller's own
-- byte-source formal carrying every premise the provider's declares, its region length entailed at least the
-- provider's length argument.
def argumentOk (p : Program) (f : BlockValues) (S : DispatchSummary) (args : List Nat) (rows : List GraphArithmetic.Row)
    (ord : Nat) (kind : String) (a : Nat) : Bool :=
  if kind == "size" then (localSymbol p f.store a).isSome && p.slots[a]? == some .extent
  else if kind == "byte_source" then (do
    guard (p.providerInputs.contains (a, "byte_source"))
    guard (!(S.disjoint.contains ord) || p.sourceDisjoint.contains a)
    guard (!(S.unshared.contains ord) || p.sourceUnshared.contains a)
    match S.regions.lookup ord with
    | none => return true
    | some lenOrd => do
      let la ← args[lenOrd - 1]?
      let k ← localSymbol p f.store la
      let lc ← p.sourceRegions.lookup a
      let (_, _, sym) ← p.inputValues.find? (fun (x : Nat × Slot × Slot) => x.1 == lc)
      return pathEntails (pathContext p f.store rows) (rowSub (slotRow p k) (rowUnit p sym))).getD false
  else false

-- L3b: a dispatch is admitted when
--   * target identity: the receiver's own interface (its entry lifetime's) binds the slot to this provider, and
--     the provider premises exactly that interface;
--   * receiver identity and permission: the receiver is the caller's entry record, ready (above), and an
--     exclusive provider is dispatched from an exclusive receiver;
--   * the provider's entry premises hold here: its declarations match (E1-E7 offsets), E5 and E8-E10 over the
--     caller's path facts (`closureAt`, the caller as producer), its interface;
--   * the claimed current symbols are the members' current symbols, and every fresh symbol is unused;
--   * every argument meets its formal (`argumentOk`); a void provider has no result test.
def permissionOk (p : Program) (S : DispatchSummary) : Bool :=
  if S.consumes then p.receiver.isNone else S.receiver != some ReceiverMode.exclusive || p.receiver != some ReceiverMode.shared

def claimsOk (S : DispatchSummary) (object : ScalarRecord) (current fresh : List Slot) : Bool :=
  current.length == S.entry.scalars.length && fresh.length == S.entry.scalars.length &&
  (S.entry.scalars.zip current).all fun (x : (Nat × Slot) × Slot) => decide (object.cells[x.1.1]? = some (some (CellValue.symbol x.2)))

def freshOk (p : Program) (f : BlockValues) (fs : Slot) (current fresh : List Slot) : Bool :=
  fresh.eraseDups.length == fresh.length && fresh.all fun k =>
    decide (f.store[k]? = some Binding.empty) && p.slots[k]? == some Kind.symbol && !current.contains k &&
    -- a fresh symbol is never an extent literal (whose rows read it as its constant)
    (p.literals.lookup k).isNone &&
    factsFree f.store fs k

def dispatchAdmitted (p : Program) (f : BlockValues) (slot recv provider : Nat) (args : List Nat)
    (current fresh : List Slot) (test : Option (Cmp × Int)) : Bool :=
  match p.dispatchTargets.lookup provider, p.entryRecord, p.integerRecord, receiverInterface p f, p.factsSlot with
  | some S, some e, some layout, some I, some fs =>
    match f.store[fs]?, f.history.live e.root with
    | some (.facts rows), some root =>
      match root.fields with
      | some object =>
        -- receiver identity and permission
        e.root == recv && receiverReady p f && permissionOk p S &&
        layout.members == S.layout.members && layout.bytes == S.layout.bytes &&
        -- target identity: the receiver's own interface binds the slot to this provider, which premises it
        I.slots.lookup slot == some provider && S.table == some I.table && S.iface == some I.slots &&
        -- the provider's entry premises here
        entryMatchesEntry p (dispatchStub S) && closureAt p (dispatchStub S) f && interfaceClosure p (dispatchStub S) f &&
        -- claims, fresh symbols, result handling, arguments
        claimsOk S object current fresh && freshOk p f fs current fresh && (test.isNone || !S.void) &&
        args.length == S.inputs.length &&
        (S.inputs.zip args).all (fun (x : (Nat × String) × Nat) => argumentOk p f S args rows x.1.1 x.1.2 x.2) &&
        -- E1: the caller's store and history agree on its owned child (null exactly when no child lifetime is live),
        -- whatever the number of inputs (a separate conjunct; formerly parsed inside the per-argument `fun`, so it
        -- was not checked for a provider without inputs)
        (S.consumes || childNullIn p f.store == childNullAt p f.history)
      | none => false
    | _, _ => false
  | _, _, _, _, _ => false

-- M1 (increment 1): contract application, factored out of dispatchAdmitted (whose definition is unchanged).
def applicationAdmitted (p : Program) (f : BlockValues) (S : DispatchSummary) (recv : Nat) (args : List Nat)
    (current fresh : List Slot) (test : Option (Cmp × Int)) : Bool :=
  match p.entryRecord, p.integerRecord, p.factsSlot with
  | some e, some layout, some fs =>
    match f.store[fs]?, f.history.live e.root with
    | some (.facts rows), some root =>
      match root.fields with
      | some object =>
        e.root == recv && receiverReady p f && permissionOk p S &&
        layout.members == S.layout.members && layout.bytes == S.layout.bytes &&
        entryMatchesEntry p (dispatchStub S) && closureAt p (dispatchStub S) f && interfaceClosure p (dispatchStub S) f &&
        claimsOk S object current fresh && freshOk p f fs current fresh && (test.isNone || !S.void) &&
        args.length == S.inputs.length &&
        (S.inputs.zip args).all (fun (x : (Nat × String) × Nat) => argumentOk p f S args rows x.1.1 x.1.2 x.2) &&
        -- E1: the child-state agreement, a separate conjunct (the corrected baseline)
        (S.consumes || childNullIn p f.store == childNullAt p f.history)
      | none => false
    | _, _ => false
  | _, _, _ => false

-- Indirect target resolution: the receiver's interface binds the slot to the provider, whose summary premises it.
def indirectResolves (p : Program) (f : BlockValues) (slot provider : Nat) (S : DispatchSummary) : Bool :=
  match receiverInterface p f with
  | some I => I.slots.lookup slot == some provider && S.table == some I.table && S.iface == some I.slots
  | none => false

-- M1: direct target resolution: the id is a qualified direct target of this program.
def directResolves (p : Program) (provider : Nat) : Bool := p.directTargets.contains provider

-- M1: a direct call is admitted exactly when its target resolves directly and the common application is admitted.
def callAdmitted (p : Program) (f : BlockValues) (recv pr : Nat) (args : List Nat) (current fresh : List Slot)
    (test : Option (Cmp × Int)) : Bool :=
  match p.dispatchTargets.lookup pr with
  | some S => directResolves p pr && applicationAdmitted p f S recv args current fresh test
  | none => false

-- M1.2: the receiver is null here: the caller's root slot holds null and no lifetime of the root is live (the
-- caller's null alternative: never a live record with a null child).
def receiverNullAt (p : Program) (f : BlockValues) (recv : Nat) : Bool :=
  match p.entryRecord with
  | some e => e.root == recv && f.store[recv]? == some .null && (f.history.live e.root).isNone
  | none => false

-- M1.2: the null-receiver application: the existing permission, result-test, arity and argument checks; no claim on
-- a record (there is none); the fresh symbols reserved but never bound.
def nullApplicationAdmitted (p : Program) (f : BlockValues) (N : NullableSummary) (recv : Nat) (args : List Nat)
    (fresh : List Slot) (test : Option (Cmp × Int)) : Bool :=
  match p.factsSlot with
  | some fs =>
    match f.store[fs]? with
    | some (.facts rows) =>
      receiverNullAt p f recv && permissionOk p N.live && (test.isNone || !N.live.void) &&
      fresh.length == N.live.entry.scalars.length && args.length == N.live.inputs.length &&
      (N.live.inputs.zip args).all (fun (x : (Nat × String) × Nat) => argumentOk p f N.live args rows x.1.1 x.1.2 x.2)
    | _ => false
  | none => false

-- M1.2: a nullable direct call is admitted exactly when its target resolves directly to a nullable target and either
-- the null-receiver application or the common (live) application of its live summary is admitted.
def nullableCallAdmitted (p : Program) (f : BlockValues) (recv pr : Nat) (args : List Nat) (current fresh : List Slot)
    (test : Option (Cmp × Int)) : Bool :=
  match p.nullableTargets.lookup pr with
  | some N => directResolves p pr &&
      (nullApplicationAdmitted p f N recv args fresh test || applicationAdmitted p f N.live recv args current fresh test)
  | none => false

theorem receiverNullAt_spec {p : Program} {f : BlockValues} {recv : Nat} (h : receiverNullAt p f recv = true) :
    ∃ e, p.entryRecord = some e ∧ e.root = recv ∧ f.store[recv]? = some .null ∧ f.history.live e.root = none := by
  unfold receiverNullAt at h
  split at h
  · rename_i e he
    simp only [Bool.and_eq_true, beq_iff_eq, Option.isNone_iff_eq_none] at h
    exact ⟨e, he, h.1.1, h.1.2, h.2⟩
  · cases h

theorem nullApplication_receiverNull {p f N recv args fr test}
    (h : nullApplicationAdmitted p f N recv args fr test = true) : receiverNullAt p f recv = true := by
  unfold nullApplicationAdmitted at h
  split at h
  · split at h
    · simp only [Bool.and_eq_true] at h; exact h.1.1.1.1.1
    · cases h
  · cases h

def frameTargets (p : Program) (f : BlockValues) : Term → Option (List Fact)
  | .branchValue id yes no => do
    let sig ← p.scalarSignature
    let d ← executedOperand f id
    guard (d.value.ty == sig.result && CInt.fits sig.result d.value.z)
    return [⟨if d.value.z == 0 then no else yes,f.store⟩]
  | .resizeChild c t a old new yes no =>
    if resizeChildAdmitted p f c old then successors p f.store (.resizeChild c t a old new yes no) else none
  | .dispatch slot recv pr args cur fr test yes no =>
    if dispatchAdmitted p f slot recv pr args cur fr test then
      successors p f.store (.dispatch slot recv pr args cur fr test yes no) else none
  | .call recv pr args cur fr test yes no =>
    if callAdmitted p f recv pr args cur fr test then
      successors p f.store (.call recv pr args cur fr test yes no) else none
  | .callNullable recv pr args cur fr test yes no =>
    if nullableCallAdmitted p f recv pr args cur fr test then
      successors p f.store (.callNullable recv pr args cur fr test yes no) else none
  | t => successors p f.store t

private theorem frameTargets_project {p f t ns n} (ok : frameTargets p f t = some ns)
    (member : n ∈ ns) : ∃ targets, successors p f.store t = some targets ∧ n ∈ targets := by
  cases t with
  | branchValue id yes no =>
    simp only [frameTargets,bind,Option.bind_eq_some] at ok
    obtain ⟨_,_,d,_,_,_,out⟩ := ok
    cases out
    simp only [List.mem_singleton] at member
    subst n
    by_cases h : d.value.z = 0 <;> simp [successors,h]
  | resizeChild c t a old new yes no =>
    by_cases adm : resizeChildAdmitted p f c old = true
    · simp only [frameTargets, adm, if_true] at ok
      exact ⟨_,ok,member⟩
    · simp [frameTargets, adm] at ok
  | dispatch slot recv pr args cur fr test yes no =>
    by_cases adm : dispatchAdmitted p f slot recv pr args cur fr test = true
    · simp only [frameTargets, adm, if_true] at ok
      exact ⟨_,ok,member⟩
    · simp [frameTargets, adm] at ok
  | call recv pr args cur fr test yes no =>
    by_cases adm : callAdmitted p f recv pr args cur fr test = true
    · simp only [frameTargets, adm, if_true] at ok
      exact ⟨_,ok,member⟩
    · simp [frameTargets, adm] at ok
  | callNullable recv pr args cur fr test yes no =>
    by_cases adm : nullableCallAdmitted p f recv pr args cur fr test = true
    · simp only [frameTargets, adm, if_true] at ok
      exact ⟨_,ok,member⟩
    · simp [frameTargets, adm] at ok
  | _ => exact ⟨_,ok,member⟩


-- M3 (receiver child reallocation): the store, frame, window and discharge guarantees.
theorem resizeChild_outcomes {p s c t a old new fresh failed}
    (run : resizeChildStores p s c t a old new = some (fresh,failed)) :
    ∃ i k fs rows rk, ownerInstance s[c]? = some i ∧ designated p s a = some i ∧
      localSymbol p s new = some k ∧ c ≠ t ∧ (s[t]?).any vacant = true ∧
      permitted s c false = true ∧ permitted s t false = true ∧
      p.slots[old]? = some .extent ∧ p.slots[t]? = some .owner ∧
      p.factsSlot = some fs ∧ s[fs]? = some (.facts rows) ∧ operandRow p s (.value new) = some rk ∧
      pathEntails (pathContext p s rows) (rowSub (rowConst p 1) rk) = true ∧
      fresh = ((relocate s c none).set c .empty).set t (.bytes (some i) k 0) ∧ failed = s.set t .null := by
  unfold resizeChildStores at run
  simp only [bind,Option.bind_eq_some] at run
  obtain ⟨i,hc,run⟩ := run
  · obtain ⟨fs,hfs,rest⟩ := run
    split at rest
    · rename_i rows hrows
      simp only [Option.bind_eq_some] at rest
      obtain ⟨k,hk,rk,hrk,_,g,done⟩ := rest
      simp only [guard,failure] at g
      split at g
      · rename_i cond
        simp only [Bool.and_eq_true, beq_iff_eq, bne_iff_ne, ne_eq] at cond
        obtain ⟨⟨⟨⟨⟨⟨⟨da,ct⟩,vt⟩,pc⟩,pt⟩,so⟩,st⟩,pe⟩ := cond
        simp only [pure,Option.some.injEq,Prod.mk.injEq] at done
        exact ⟨i,k,fs,rows,rk,hc,da,hk,ct,vt,pc,pt,so,st,hfs,hrows,hrk,pe,done.1.symm,done.2.symm⟩
      · simp at g
    · simp at rest

-- Failure leaves every binding other than the temporary exactly as it was.
theorem resizeChild_failure_preserves {p s c t a old new fresh failed}
    (run : resizeChildStores p s c t a old new = some (fresh,failed)) (j : Slot) (other : j ≠ t) :
    failed[j]? = s[j]? := by
  obtain ⟨_,_,_,_,_,_,_,_,_,_,_,_,_,_,_,_,_,_,_,eq⟩ := resizeChild_outcomes run
  subst eq
  exact List.getElem?_set_ne (Ne.symm other)

-- The frame admits a child resize only under its history conditions, then as the store does.
theorem resizeChild_frame {p f c t a old new yes no fs}
    (ok : frameTargets p f (.resizeChild c t a old new yes no) = some fs) :
    resizeChildAdmitted p f c old = true ∧ successors p f.store (.resizeChild c t a old new yes no) = some fs := by
  by_cases adm : resizeChildAdmitted p f c old = true
  · simp only [frameTargets, adm, if_true] at ok
    exact ⟨adm, ok⟩
  · simp [frameTargets, adm] at ok

-- What admission establishes: an exclusive receiver's premised child, no replacement pending, the
-- child's current lifetime installed at its member and related to the extent member, and `old`
-- denoting exactly the symbol that extent member holds (the child's captured extent).
theorem resizeChild_admitted {p f c old} (adm : resizeChildAdmitted p f c old = true) :
    ∃ e ch root live proj fields kOld, p.entryRecord = some e ∧ e.child = some ch ∧ ch.slot = c ∧
      p.receiver = some .exclusive ∧ f.history.pending = none ∧
      f.history.live e.root = some root ∧ f.history.live c = some live ∧
      (∃ z, p.ownedProjections.find? (·.2 == c) = some (proj,z)) ∧
      root.fields = some fields ∧ localSymbol p f.store old = some kOld ∧
      f.history.installed c = some (root.identity, proj, live.identity) ∧
      f.history.related c = some (root.identity, ch.cap) ∧
      fields.cells[ch.cap]? = some (some (.symbol kOld)) := by
  unfold resizeChildAdmitted resizeChildConditions at adm
  cases he : p.entryRecord with
  | none => simp [he] at adm
  | some e =>
  cases hc : e.child with
  | none => simp [he,hc] at adm
  | some ch =>
  cases hr : f.history.live e.root with
  | none => simp [he,hc,hr] at adm
  | some root =>
  cases hl : f.history.live c with
  | none => simp [he,hc,hr,hl] at adm
  | some live =>
  cases hp : p.ownedProjections.find? (·.2 == c) with
  | none => simp [he,hc,hr,hl,hp] at adm
  | some pz =>
  obtain ⟨proj,z⟩ := pz
  cases hf : root.fields with
  | none => simp [he,hc,hr,hl,hp,hf] at adm
  | some fields =>
  cases hk : localSymbol p f.store old with
  | none => simp [he,hc,hr,hl,hp,hf,hk] at adm
  | some kOld =>
  simp [he,hc,hr,hl,hp,hf,hk,Option.isNone_iff_eq_none] at adm
  obtain ⟨⟨⟨⟨⟨h1,h2⟩,h3⟩,h4⟩,h5⟩,h6⟩ := adm
  refine ⟨e,ch,root,live,proj,fields,kOld,?_,?_,?_,?_,?_,?_,?_,⟨z,?_⟩,?_,?_,?_,?_,?_⟩
  all_goals first | rfl | assumption

-- While a replacement is pending, a block containing any effect other than a move, a value store
-- or a scalar computation is not executed.
theorem pending_window {p point ops} (resizes : p.resizesChild = true) (pend : point.history.pending.isSome = true)
    (op : Effect) (mem : op ∈ ops) (outside : pendingAllows op = false) :
    evaluateEffects p point ops = none := by
  unfold evaluateEffects
  have : ops.all pendingAllows = false := by
    cases h : ops.all pendingAllows
    · rfl
    · have := (List.all_eq_true.mp h) op mem
      rw [outside] at this
      exact Bool.noConfusion this
  simp [resizes,pend,this]

-- The discharge: with a replacement pending, a value store's bookkeeping succeeds only for its
-- captured extent stored into the receiver's extent member while the child member's slot holds
-- exactly the replacement lifetime from exactly the recorded instance; it then records the
-- installation and the relation, and clears the pending replacement.
theorem discharge {p f h backing member k rel inst pend pr}
    (pending : f.history.pending = some pr)
    (ok : storeValueBookkeeping p f h backing member k = some (rel,inst,pend)) :
    pend = none ∧ ∃ e c live proj z i n, p.entryRecord = some e ∧ e.child = some c ∧ c.slot = pr.child ∧
      member = c.cap ∧ backing = e.root ∧ f.history.live pr.child = some live ∧
      live.identity = pr.replacement ∧ p.ownedProjections.find? (·.2 == pr.child) = some (proj,z) ∧
      f.store[pr.child]? = some (.bytes (some i) k n) ∧ i = pr.inst ∧
      rel pr.child = some (pr.receiver, member) ∧ inst pr.child = some (pr.receiver, proj, pr.replacement) ∧
      (∀ j, j ≠ pr.child → rel j = h.related j ∧ inst j = h.installed j) := by
  unfold storeValueBookkeeping at ok
  rw [pending] at ok
  simp only [bind,Option.bind_eq_some] at ok
  obtain ⟨e,he,c,hc,live,hl,⟨proj,z⟩,hp,rest⟩ := ok
  split at rest
  · rename_i i key n hs
    simp only [Option.bind_eq_some] at rest
    obtain ⟨_,g,done⟩ := rest
    simp only [guard,failure] at g
    split at g
    · rename_i cond
      simp only [Bool.and_eq_true, beq_iff_eq, decide_eq_true_eq] at cond
      obtain ⟨⟨⟨⟨⟨h1,h2⟩,h3⟩,h4⟩,h5⟩,h6⟩ := cond
      subst h4
      simp only [pure,Option.some.injEq,Prod.mk.injEq] at done
      obtain ⟨r1,r2,r3⟩ := done
      subst r1 r2 r3
      refine ⟨rfl,e,c,live,proj,z,i,n,he,hc,h1,h2,h3,hl,h5,hp,hs,h6,by simp,by simp,?_⟩
      intro j ne; simp [ne]
    · simp at g
  · simp at rest

-- With no replacement pending, a value store's relation and installation are as before M3.
theorem bookkeeping_idle {p f h backing member k} (idle : f.history.pending = none) :
    storeValueBookkeeping p f h backing member k = some (h.related, h.installed, h.pending) := by
  simp [storeValueBookkeeping, idle]

-- The positive request: the path facts entail `new ≥ 1` at the resize.
theorem resizeChild_positive {p s c t a old new fresh failed}
    (run : resizeChildStores p s c t a old new = some (fresh,failed)) :
    ∃ fs rows rk, p.factsSlot = some fs ∧ s[fs]? = some (.facts rows) ∧
      operandRow p s (.value new) = some rk ∧ pathEntails (pathContext p s rows) (rowSub (rowConst p 1) rk) = true := by
  obtain ⟨_,_,fs,rows,rk,_,_,_,_,_,_,_,_,_,hfs,hrows,hrk,pe,_⟩ := resizeChild_outcomes run
  exact ⟨fs,rows,rk,hfs,hrows,hrk,pe⟩

def nextPoint (p : Program) (point : ExecutionPoint) (outcome : Nat) : Option ExecutionPoint := do
  let block ← p.blocks[point.pc]?
  let f ← evaluateEffects p point block.ops
  let choices ← frameTargets p f block.term
  let next ← choices[outcome]?
  return ⟨next.pc,point.visit+1,next.store,f.history.afterEdge p outcome block.term,f.definitions,point.invocation⟩

inductive InvocationReach (p : Program) (s : Store) (incoming : AllocationHistory) : ExecutionPoint → Prop
  | start : InvocationReach p s incoming ⟨0,0,s,incoming,[],0⟩
  | edge : InvocationReach p s incoming before → nextPoint p before outcome = some after →
      InvocationReach p s incoming after

theorem nextPoint_resource_edge {p point i after}
    (ok : nextPoint p point i = some after) (policy : Store → Exit → Bool) :
    ∃ targets, execute p ⟨point.pc,point.store⟩ policy = some (.next targets) ∧
      (⟨after.pc,after.store⟩ : Fact) ∈ targets := by
  cases hb : p.blocks[point.pc]? with
  | none => simp [nextPoint, hb] at ok
  | some block =>
    cases hf : evaluateEffects p point block.ops with
    | none => simp [nextPoint, hb, hf] at ok
    | some f =>
      have effects := observed_fold p block.ops _ _ (evaluateEffects_fold hf)
      cases ht : frameTargets p f block.term with
      | none => simp [nextPoint, hb, hf, successorWithHistory, ht] at ok
      | some targets =>
        cases hn : targets[i]? with
        | none => simp [nextPoint, hb, hf, successorWithHistory, ht, hn] at ok
        | some n =>
          simp [nextPoint, hb, hf, successorWithHistory, ht, hn] at ok
          subst after
          obtain ⟨all,hall,member⟩ := frameTargets_project ht (List.mem_of_getElem? hn)
          refine ⟨all, ?_, member⟩
          cases term : block.term <;> simp [execute,hb,effects,term] <;> simp_all [successors]
          -- M1: a call's successor arm carries the fresh symbols' non-literal guard inline
          all_goals (intro x hx y hy; exact hall.1 x hx x y hy rfl)

theorem InvocationReach.erase {p s incoming point} (reach : InvocationReach p s incoming point)
    (exitCheck : Store → Store → Exit → Bool) :
    FromEntry p s exitCheck ⟨point.pc,point.store⟩ := by
  induction reach with
  | start => exact .start
  | edge _ ok ih =>
    obtain ⟨_,ran,member⟩ := nextPoint_resource_edge ok (exitCheck s)
    exact .edge ih ran member

-- The origin of a dynamic value is invocation-local. A definition cannot
-- resolve to a prior visit of this block. Returned values remain snapshots
-- even when the memory from which they were read later changes.
inductive ScalarOrigin
  | parameter (ordinal : Nat)
  | instruction (definition : ScalarDefinition)

def CInt.Expr.inputs : CInt.Expr → List Nat
  | .literal .. => []
  | .input _ i => [i]
  | .cast _ e | .one _ _ e => e.inputs
  | .two _ _ l r => l.inputs ++ r.inputs

structure ReturnEvidence where
  expression : CInt.Expr
  origins : List ScalarOrigin
  value : CInt.Val

def returnFromFrame (sig : ScalarSignature) (parameters : List CInt.Val)
    (expression : CInt.Expr) (f : BlockValues) : Option (BlockValues × ReturnEvidence) := do
  guard (parameters.length = sig.parameters.length)
  guard ((sig.parameters.map Prod.fst).Nodup)
  guard ((parameters.zip sig.parameters).all fun (v,_,t) => v.ty == t && CInt.fits t v.z)
  let v ← CInt.eval (returnEnvironment parameters f) expression
  guard (v.ty = sig.result)
  let origins ← expression.inputs.mapM fun i => do
    if i < sig.parameters.length then
      return ScalarOrigin.parameter (← sig.parameters[i]?).1
    let load ← executedOperand f (i - sig.parameters.length)
    return ScalarOrigin.instruction load
  return (f,⟨expression,origins,v⟩)

def evaluateReturnAt (p : Program) (point : ExecutionPoint)
    (parameters : List CInt.Val) : Option (BlockValues × ReturnEvidence) := do
  let sig ← p.scalarSignature
  let block ← p.blocks[point.pc]?
  let .ret (.scalar expression) := block.term | none
  let f ← evaluateEffects p point block.ops
  returnFromFrame sig parameters expression f

-- A complete function judgment must cover all outcomes and show totality.
-- This relation describes *one* executed return and its actual outgoing
-- frame. Reachability, entry resources and the frame checked at exit refer to
-- the same invocation; a point manufactured from an unreachable PC is insufficient.
def InvocationReturns (p : Program) (s : Store)
    (incoming : AllocationHistory) (parameters : List CInt.Val) (result : ReturnEvidence)
    (post : Store → AllocationHistory → Store → AllocationHistory → ReturnEvidence → Prop) : Prop :=
  ∃ point f, InvocationReach p s incoming point ∧ evaluateReturnAt p point parameters = some (f,result) ∧
    post s (incoming) f.store f.history result


-- Finite execution evidence. Each nonterminal case checks the
-- *entire* successor list of the underlying resource terminator.
def frameSuccessors (p : Program) (point : ExecutionPoint) (t : Term) (f : BlockValues) : Option (List ExecutionPoint) := do
  let choices ← frameTargets p f t
  return choices.zipIdx.map fun (n,i) =>
    ⟨n.pc,point.visit+1,n.store,f.history.afterEdge p i t,f.definitions,point.invocation⟩

def allNextPoints (p : Program) (point : ExecutionPoint) : Option (List ExecutionPoint) := do
  let b ← p.blocks[point.pc]?
  let f ← evaluateEffects p point b.ops
  frameSuccessors p point b.term f

theorem next_in_all {p q i n} (run : nextPoint p q i = some n) :
    ∃ ns, allNextPoints p q = some ns ∧ n ∈ ns := by
  cases hb : p.blocks[q.pc]? with
  | none => simp [nextPoint,hb] at run
  | some b =>
    cases hf : evaluateEffects p q b.ops with
    | none => simp [nextPoint,hb,hf] at run
    | some f =>
      cases hs : frameTargets p f b.term with
      | none => simp [nextPoint,hb,hf,successorWithHistory,hs] at run
      | some targets =>
        cases hi : targets[i]? with
        | none => simp [nextPoint,hb,hf,successorWithHistory,hs,hi] at run
        | some t =>
          simp [nextPoint,hb,hf,successorWithHistory,hs,hi] at run
          subst n
          simp [allNextPoints,frameSuccessors,hb,hf,hs, List.mem_map]
          exact ⟨t,i,List.mk_mem_zipIdx_iff_getElem?.mpr hi,rfl,rfl,rfl⟩

-- The certificate ends at a real return and verifies the frame and value
-- postcondition on that return. No path may stop at an invalid operation.
inductive ReturnKind | scalar | void deriving DecidableEq, BEq, Repr

def resultKind (p : Program) (entry : Nat) : ReturnKind :=
  if p.voidEntries.contains entry then .void else .scalar

def ReturnKind.Evidence : ReturnKind → Type
  | .scalar => ReturnEvidence
  | .void => Unit

def evaluateOutcomeAt (kind : ReturnKind) (p : Program) (point : ExecutionPoint)
    (parameters : List CInt.Val) : Option (BlockValues × kind.Evidence) :=
  match kind with
  | .scalar => evaluateReturnAt p point parameters
  | .void => do
    guard parameters.isEmpty  -- local scalar arguments have already been bound
    let block ← p.blocks[point.pc]?
    let .ret .plain := block.term | none
    return (← evaluateEffects p point block.ops, ())

inductive OutcomePath (kind : ReturnKind) (p : Program) (parameters : List CInt.Val)
    (allowed : ExecutionPoint → Prop) (post : BlockValues → kind.Evidence → Prop) : ExecutionPoint → Prop where
  | done : allowed point → evaluateOutcomeAt kind p point parameters = some (frame,result) →
      post frame result → allNextPoints p point = none → OutcomePath kind p parameters allowed post point
  | step : allowed point → allNextPoints p point = some [next] → OutcomePath kind p parameters allowed post next →
      OutcomePath kind p parameters allowed post point

  | branches : allowed point → allNextPoints p point = some (first :: rest) →
      (∀ next ∈ first :: rest, OutcomePath kind p parameters allowed post next) →
      OutcomePath kind p parameters allowed post point

abbrev CheckedPath := OutcomePath .scalar

namespace CheckedPath
export OutcomePath (step branches)

theorem done {p params allowed post point frame result}
    (here : allowed point) (run : evaluateReturnAt p point params = some (frame,result))
    (ok : post frame result) (terminal : allNextPoints p point = none) :
    CheckedPath p params allowed post point := OutcomePath.done here run ok terminal
end CheckedPath

theorem CheckedPath.successor {p params allowed post q n}
    (path : CheckedPath p params allowed post q) (run : nextPoint p q i = some n) :
    CheckedPath p params allowed post n := by
  obtain ⟨_,all,member⟩ := next_in_all run
  cases path with
  | done _ _ _ terminal => simp [terminal] at all
  | step _ step tail =>
    simp [step] at all
    subst_vars
    simpa using List.mem_singleton.mp member ▸ tail

  | branches _ steps covered =>
    simp [steps] at all
    subst_vars
    exact covered _ member

def sharedReturnPost (spec : SharedFormal) (s : Store) (h : AllocationHistory)
    (argument : FieldArgument) (f : BlockValues) (r : ReturnEvidence) : Prop :=
  f.store = s ∧ f.history = h ∧ match argument with
    | .absent => r.expression = .literal spec.field.ty spec.onNull ∧
        r.origins = [] ∧ r.value = ⟨spec.field.ty,spec.onNull⟩
    | .present backing value => ∃ load alloc,
        r.origins = [.instruction load] ∧ h.live backing = some alloc ∧
        load.origin = .field spec.slot ⟨alloc.identity,h.contentEpoch,spec.field⟩ ∧
        r.expression = .input spec.field.ty load.instruction ∧ r.value = value

def sharedReadFootprint (p : Program) (spec : SharedFormal) (argument : FieldArgument)
    (point : ExecutionPoint) : Prop :=
  ∃ block, p.blocks[point.pc]? = some block ∧ match argument with
    | .absent => block.ops = []
    | .present .. => block.ops.all fun op =>
        match op with
        | .readField slot place => slot == spec.slot && place == spec.field
        | _ => false

-- Arguments include any resource bindings used in the contract. The entry
-- premise relates them to the actual store and history. Each feasible return
-- is checked against that same incoming state.
structure ProviderContract (Args : Type) where
  parameters : Args → List CInt.Val
  requires : Store → AllocationHistory → Args → Prop
  footprint : Args → ExecutionPoint → Prop
  ensures : Store → AllocationHistory → Args → BlockValues → ReturnEvidence → Prop

def ProviderAt (p : Program) (entry : Nat) (contract : ProviderContract Args)
    (s : Store) (h : AllocationHistory) (args : Args) (invocation : Nat) : Prop :=
  CheckedPath p (contract.parameters args) (contract.footprint args)
    (contract.ensures s h args) ⟨entry,0,s,h,[],invocation⟩

def SatisfiesProvider (p : Program) (contract : ProviderContract Args) : Prop :=
  ∀ s h args invocation, contract.requires s h args →
    ProviderAt p 0 contract s h args invocation

def sharedProviderContract (p : Program) (spec : SharedFormal) : ProviderContract FieldArgument :=
  { parameters := fun _ => []
    requires := fun s h => SatisfiesField p s h.fieldEnv spec.slot ⟨spec.parameter,spec.field,spec.onNull⟩
    footprint := sharedReadFootprint p spec
    ensures := sharedReturnPost spec }

def SatisfiesSharedReturn (p : Program) (spec : SharedFormal) : Prop :=
  p.sharedFormal = some spec ∧ p.scalarSignature = some ⟨[],spec.field.ty⟩ ∧
    ∀ s h arg invocation,
      SatisfiesField p s h.fieldEnv spec.slot ⟨spec.parameter,spec.field,spec.onNull⟩ arg →
      CheckedPath p [] (sharedReadFootprint p spec arg) (sharedReturnPost spec s h arg) ⟨0,0,s,h,[],invocation⟩

-- Keep the syntactic goal of historical proof scripts stable.
theorem sharedReturn_as_provider (p : Program) (spec : SharedFormal) :
    SatisfiesSharedReturn p spec ↔
      p.sharedFormal = some spec ∧ p.scalarSignature = some ⟨[],spec.field.ty⟩ ∧
        SatisfiesProvider p (sharedProviderContract p spec) := Iff.rfl


theorem CheckedPath.reachable {p s h point params allowed post}
    (proof : CheckedPath p params allowed post ⟨0,0,s,h,[],0⟩)
    (reach : InvocationReach p s h point) : CheckedPath p params allowed post point := by
  induction reach with
  | start => exact proof
  | edge _ run ih => exact ih.successor run

theorem all_member_next {p q ns n} (run : allNextPoints p q = some ns) (mem : n ∈ ns) :
    ∃ i, nextPoint p q i = some n := by
  cases hb : p.blocks[q.pc]? with
  | none => simp [allNextPoints,frameSuccessors,hb] at run
  | some b =>
    cases hf : evaluateEffects p q b.ops with
    | none => simp [allNextPoints,frameSuccessors,hb,hf] at run
    | some f =>
      cases hs : frameTargets p f b.term with
      | none => simp [allNextPoints,frameSuccessors,hb,hf,hs] at run
      | some targets =>
        simp [allNextPoints,frameSuccessors,hb,hf,hs] at run
        subst ns
        obtain ⟨⟨t,i⟩,member,rfl⟩ := List.mem_map.mp mem
        exact ⟨i, by simp [nextPoint,hb,hf,successorWithHistory,hs,
          List.mk_mem_zipIdx_iff_getElem?.mp member]⟩

theorem CheckedPath.progress {p s h point params allowed post}
    (proof : CheckedPath p params allowed post ⟨0,0,s,h,[],0⟩)
    (reach : InvocationReach p s h point) :
    allowed point ∧ ((∃ f r, evaluateReturnAt p point params = some (f,r) ∧ post f r) ∨
      ∃ i n, nextPoint p point i = some n) := by
  cases proof.reachable reach with
  | done ok run ensures _ => exact ⟨ok,.inl ⟨_,_,run,ensures⟩⟩
  | step ok steps _ =>
    obtain ⟨i,run⟩ := all_member_next steps List.mem_cons_self
    exact ⟨ok,.inr ⟨i,_,run⟩⟩

  | branches ok steps _ =>
    obtain ⟨i,run⟩ := all_member_next steps List.mem_cons_self
    exact ⟨ok,.inr ⟨i,_,run⟩⟩

-- Extract a reachable return from a checked callee, using its original
-- transitions and scalar evaluator. The continuation receives the frame and
-- result of one execution under the same argument binding.
theorem CheckedPath.return_witness {p params allowed post q s h}
    (proof : CheckedPath p params allowed post q) (entry : InvocationReach p s h q) :
    ∃ exit frame result, InvocationReach p s h exit ∧
      evaluateReturnAt p exit params = some (frame,result) ∧ post frame result := by
  induction proof with
  | done _ eval ensures _ => exact ⟨_,_,_,entry,eval,ensures⟩
  | step _ edge _ ih =>
    obtain ⟨_,run⟩ := all_member_next edge List.mem_cons_self
    exact ih (.edge entry run)

  | branches _ edge _ ih =>
    obtain ⟨_,run⟩ := all_member_next edge List.mem_cons_self
    exact ih _ List.mem_cons_self (.edge entry run)

def AllocationHistory.Valid (h : AllocationHistory) := h.Bounded ∧ h.Unique

theorem AllocationHistory.entry_valid (s fields) : (AllocationHistory.entry s fields).Valid :=
  ⟨entry_bounded s fields,entry_unique s fields⟩

private theorem observed_memory {p before op after}
    (ran : executeInstruction p before op = some after) :
    memoryOutcome before op after.history := by
  unfold executeInstruction at ran
  obtain ⟨_,_,rest⟩ := Option.bind_eq_some.mp ran
  obtain ⟨pair,resource,doneStep⟩ := Option.bind_eq_some.mp rest
  cases pair with
  | mk s h =>
    cases doneStep
    exact (resourceTransition_projects resource).2

-- A typed store keeps the identity and captured evidence of every allocation,
-- the fresh-name supply and the ownership store.
theorem executed_typed_store_preserves_evidence {p f op after}
    (store : (∃ s pl k, op = .storeMember s pl k) ∨ (∃ s r m v, op = .storePointer s r m v) ∨
      (∃ s r m d, op = .storeDescriptor s r m d))
    (ran : executeInstruction p f op = some after) (i : Slot) :
    (after.history.live i).map (fun a => (a.identity,a.evidence)) =
      (f.history.live i).map (fun a => (a.identity,a.evidence)) ∧
    after.history.next = f.history.next ∧ after.store = f.store := by
  have mem := observed_memory ran
  have st := observed_store ran
  rcases store with ⟨s,pl,k,rfl⟩ | ⟨s,r,m,v,rfl⟩ | ⟨s,r,m,d,rfl⟩
  · obtain ⟨record,eq⟩ := mem
    rw [eq]
    have keep := installObject_preserves_allocation f.history (writeBacking f.store s) i (.record record)
    exact ⟨keep.1,keep.2,
      Option.some.inj (st.symm.trans (typed_effects_preserve_store p f.store s 0 0 k pl .null).1)⟩
  · obtain ⟨record,eq⟩ := mem
    rw [eq]
    exact ⟨(installObject_preserves_allocation _ _ i _).1,(installObject_preserves_allocation _ _ i _).2,
      Option.some.inj (st.symm.trans (typed_effects_preserve_store p f.store s r m 0 ⟨0,0,⟨true,32,3⟩⟩ v).2.2.1)⟩
  · obtain ⟨record,eq⟩ := mem
    rw [eq]
    exact ⟨(installObject_preserves_allocation _ _ i _).1,(installObject_preserves_allocation _ _ i _).2,
      Option.some.inj (st.symm.trans (descriptor_effects_preserve_store p f.store s r m d).1)⟩

theorem observed_legacy_history {p before op after}
    (legacy : ∀ slot place rhs, op ≠ .storeMember slot place rhs)
    (root : ∀ s r f t a v, op ≠ .storeRoot s r f t a v)
    (pointer : ∀ s r m v, op ≠ .storePointer s r m v)
    (descriptor : ∀ s r m d, op ≠ .storeDescriptor s r m d)
    (value : ∀ s r m v, op ≠ .storeValue s r m v) (function : ∀ s r m i, op ≠ .storeFunction s r m i)
    (copy : ∀ c o n d x, op ≠ .copyBytes c o n d x)
    (ran : executeInstruction p before op = some after) :
    after.history = before.history.afterEffect op := by
  have observed := observed_memory ran
  cases op <;> first | exact observed | exact False.elim (legacy _ _ _ rfl) | exact False.elim (root _ _ _ _ _ _ rfl) |
    exact False.elim (pointer _ _ _ _ rfl) | exact False.elim (descriptor _ _ _ _ rfl) |
    exact False.elim (value _ _ _ _ rfl) | exact False.elim (function _ _ _ _ rfl) |
    exact False.elim (copy _ _ _ _ _ rfl)

private theorem updates_preserved (p : Program) (ops : List Effect) (frame after : BlockValues)
    (inv : AllocationHistory → Prop)
    (step : ∀ f e s h, resourceTransition p f e = some (s,h) → inv f.history → inv h) (initial : inv frame.history)
    (ok : ops.foldlM (fun (f : BlockValues) op =>
      executeInstruction p f op) frame = some after) :
    inv after.history := by
  induction ops generalizing frame with
  | nil => simp [List.foldlM] at ok; cases ok; exact initial
  | cons op rest ih =>
    cases h : executeInstruction p frame op with
    | none => simp [List.foldlM,h] at ok
    | some next =>
      simp [List.foldlM,h] at ok
      have transition : resourceTransition p frame op = some (next.store,next.history) := by
        unfold executeInstruction at h
        obtain ⟨_,_,rest⟩ := Option.bind_eq_some.mp h
        obtain ⟨⟨_,_⟩,transfer,doneStep⟩ := Option.bind_eq_some.mp rest
        cases doneStep
        exact transfer
      exact ih next (step _ op _ _ transition initial) ok

theorem nextPoint_history {p point i after} (inv : AllocationHistory → Prop)
    (onEffect : ∀ f e s h, resourceTransition p f e = some (s,h) → inv f.history → inv h)
    (onEdge : ∀ h t i, inv h → inv (h.afterEdge p i t))
    (initial : inv point.history) (ok : nextPoint p point i = some after) : inv after.history := by
  unfold nextPoint at ok
  simp only [bind,Option.bind_eq_some] at ok
  obtain ⟨b,_,fr,run,_,_,_,_,last⟩ := ok
  cases last
  exact onEdge _ _ _ (updates_preserved p b.ops _ _ inv onEffect initial (evaluateEffects_fold run))


private theorem install_live (got : (installObject h slot object).live i = some a) :
    ∃ b, h.live i = some b ∧ b.identity = a.identity := by
  cases hb : h.live i with
  | none => simp [installRecord,installObject,LiveAllocation.fields,hb] at got
  | some b =>
    refine ⟨b,rfl,?_⟩
    by_cases atSlot : i = slot
    · subst slot; simp [installRecord,installObject,LiveAllocation.fields,hb] at got; subst a; rfl
    · simp [installRecord,installObject,LiveAllocation.fields,hb,atSlot] at got; subst a; rfl

private theorem install_valid (ok : h.Valid) : (installObject h slot object).Valid := by
  constructor
  · intro i a n live name
    obtain ⟨b,hb,eq⟩ := install_live live
    exact ok.1 i b n hb (eq.trans name)
  · intro i j a b ha hb eq
    obtain ⟨x,hx,ex⟩ := install_live ha
    obtain ⟨y,hy,ey⟩ := install_live hb
    exact ok.2 i j x y hx hy (ex.trans (eq.trans ey.symm))

private theorem install_retired (old : h.Retired name) : (installObject h slot object).Retired name := by
  refine ⟨?_,old.2⟩
  intro i a live eq
  obtain ⟨b,hb,same⟩ := install_live live
  exact old.1 i b hb (same.trans eq)

theorem resource_valid {p f op s h}
    (ran : resourceTransition p f op = some (s,h)) (v : f.history.Valid) : h.Valid := by
  have out := (resourceTransition_projects ran).2
  have legacy := And.intro (AllocationHistory.afterEffect_bounded v.1 op)
    (AllocationHistory.unique_effect v.2 v.1 op)
  cases op <;> first | exact out.symm ▸ legacy | obtain ⟨_,rfl⟩ := out; exact install_valid v |
    obtain ⟨_,_,rfl⟩ := out; exact install_valid v | obtain ⟨_,_,_,_,_,rfl⟩ := out; exact install_valid v |
    obtain ⟨_,rfl⟩ := out; exact v

-- M3: the history a resource transition records, and that no history but a value store's changes
-- the pending replacement (constructive: no `Exists.choose`).
theorem executionHistory_pending {p f e h} (ran : executionHistory p f e = some h)
    (other : ∀ a b c d, e ≠ .storeValue a b c d) : h.pending = f.history.pending := by
  cases e
  case storeValue a b c d => exact False.elim (other a b c d rfl)
  all_goals simp only [executionHistory, Option.map_eq_some', bind, Option.bind_eq_some, pure,
    Option.some.injEq] at ran
  all_goals first
    | (subst ran; first | rfl | exact AllocationHistory.afterEffect_pending _ _)
    | (obtain ⟨_,_,rfl⟩ := ran; rfl)
    | (obtain ⟨_,_,rfl⟩ := ran; exact AllocationHistory.afterEffect_pending _ _)
    | (obtain ⟨_,_,_,_,rfl⟩ := ran; exact AllocationHistory.afterEffect_pending _ _)
    | (obtain ⟨_,_,_,_,_,_,rfl⟩ := ran; exact AllocationHistory.afterEffect_pending _ _)
    | (obtain ⟨_,_,_,_,_,_,_,_,rfl⟩ := ran; exact AllocationHistory.afterEffect_pending _ _)
    | (rw [← ran]; exact AllocationHistory.afterEffect_pending _ _)

theorem transition_history {p f e s h} (ran : resourceTransition p f e = some (s,h)) :
    ∃ w, executionHistory p f e = some w ∧ copyTransition p f e w = some h := by
  unfold resourceTransition at ran
  simp only [bind, Option.bind_eq_some, pure, Option.some.injEq, Prod.mk.injEq] at ran
  obtain ⟨_, _, w, hw, h2, hc, _, rfl⟩ := ran
  exact ⟨w, hw, hc⟩

-- M5: a copy changes only the prefix evidence.
theorem copyTransition_pending {p f e w h} (ok : copyTransition p f e w = some h) : h.pending = w.pending := by
  unfold copyTransition at ok
  split at ok
  · simp only [bind, Option.bind_eq_some, pure, Option.some.injEq] at ok
    obtain ⟨_, _, rfl⟩ := ok
    rfl
  · cases ok; rfl

-- M3: no effect but a value store changes the pending replacement.
theorem resource_pending {p f e s h} (ran : resourceTransition p f e = some (s,h))
    (other : ∀ a b c d, e ≠ .storeValue a b c d) : h.pending = f.history.pending := by
  obtain ⟨w, hist, copy⟩ := transition_history ran
  exact (copyTransition_pending copy).trans (executionHistory_pending hist other)

-- M3, legacy preservation: with no replacement pending, an effect leaves none pending.
theorem resource_idle {p f e s h} (ran : resourceTransition p f e = some (s,h))
    (idle : f.history.pending = none) : h.pending = none := by
  obtain ⟨w, hist, copy⟩ := transition_history ran
  rw [copyTransition_pending copy]
  clear copy
  cases e
  case storeValue a b c d =>
    simp only [executionHistory,bind,Option.bind_eq_some] at hist
    obtain ⟨⟨r,k⟩,_,rest⟩ := hist
    obtain ⟨⟨rel,inst,pend⟩,bk,eq⟩ := rest
    rw [bookkeeping_idle idle] at bk
    simp only [Option.some.injEq, Prod.mk.injEq] at bk
    obtain ⟨_,_,rfl⟩ := bk
    simp only [pure,Option.some.injEq] at eq
    rw [← eq]
    obtain ⟨rel0,hrel⟩ := relateExtent_form p f.store (storeHistory f.history (writeBacking f.store a) c r)
      (writeBacking f.store a) b c k
    rw [hrel]
    exact idle
  all_goals exact (executionHistory_pending hist (fun _ _ _ _ h => Effect.noConfusion h)).trans idle

-- A program that does not resize its child never has a replacement pending on any edge from a
-- point with none pending: the window guard and the discharge are inert for it.
theorem legacy_idle_edge {p point i after} (legacy : p.resizesChild = false)
    (idle : point.history.pending = none) (ok : nextPoint p point i = some after) :
    after.history.pending = none := by
  unfold nextPoint at ok
  simp only [bind,Option.bind_eq_some] at ok
  obtain ⟨b,hb,fr,run,_,_,_,_,last⟩ := ok
  cases last
  have mid : fr.history.pending = none :=
    updates_preserved p b.ops _ _ (fun h => h.pending = none) (fun _ _ _ _ ran i => resource_idle ran i) idle
      (evaluateEffects_fold run)
  have other : ∀ c t a o n y z, b.term ≠ .resizeChild c t a o n y z := by
    intro c t a o n y z eq
    have : p.resizesChild = true := by
      unfold Program.resizesChild
      rw [List.any_eq_true]
      exact ⟨b, List.mem_of_getElem? hb, by simp [eq]⟩
    simp [this] at legacy
  show (fr.history.afterEdge p i b.term).pending = none
  rw [AllocationHistory.afterEdge_pending_other _ _ _ _ other]
  exact mid

theorem legacy_reach_idle {p s incoming point} (legacy : p.resizesChild = false)
    (idle : incoming.pending = none) (reach : InvocationReach p s incoming point) :
    point.history.pending = none := by
  induction reach with
  | start => exact idle
  | edge _ run ih => exact legacy_idle_edge legacy ih run

-- A program that does not resize its child has its effects evaluated exactly as before M3.
theorem evaluateEffects_legacy {p point ops} (legacy : p.resizesChild = false) :
    evaluateEffects p point ops = ops.foldlM (fun (frame : BlockValues) op => executeInstruction p frame op)
      ⟨point.store,point.history,point.definitions.filter (fun defn => defn.2.pc != point.pc),
       definitionBase p.blocks point.pc,point.visit,point.pc,point.invocation⟩ := by
  unfold evaluateEffects
  simp [legacy]

-- With none pending, a block's effects are evaluated exactly as before M3.
theorem evaluateEffects_idle {p point ops} (idle : point.history.pending = none) :
    evaluateEffects p point ops = ops.foldlM (fun (frame : BlockValues) op => executeInstruction p frame op)
      ⟨point.store,point.history,point.definitions.filter (fun defn => defn.2.pc != point.pc),
       definitionBase p.blocks point.pc,point.visit,point.pc,point.invocation⟩ := by
  unfold evaluateEffects
  simp [idle]

theorem instruction_valid {p f op out} (ran : executeInstruction p f op = some out)
    (v : f.history.Valid) : out.history.Valid := by
  unfold executeInstruction at ran
  obtain ⟨_,_,rest⟩ := Option.bind_eq_some.mp ran
  obtain ⟨⟨_,_⟩,resource,last⟩ := Option.bind_eq_some.mp rest
  cases last
  exact resource_valid resource v

theorem InvocationReach.valid_history {p s incoming point}
    (valid : AllocationHistory.Valid incoming) (reach : InvocationReach p s incoming point) :
    point.history.Valid := by
  induction reach with
  | start => exact valid
  | edge _ run ih =>
    exact nextPoint_history AllocationHistory.Valid
      (fun _ op _ _ ran v => resource_valid ran v)
      (fun _ t i v => ⟨AllocationHistory.afterEdge_bounded v.1 t i, AllocationHistory.unique_edge v.2 v.1 t i⟩)
      ih run

theorem nextPoint_stays_retired {p point i after name}
    (expired : AllocationHistory.Retired point.history name) (ok : nextPoint p point i = some after) :
    after.history.Retired name :=
  nextPoint_history (fun h => h.Retired name)
    (fun _ op _ _ ran old => by
      have out := (resourceTransition_projects ran).2
      have legacy := AllocationHistory.retired_effect old op
      cases op <;> first | exact out.symm ▸ legacy | obtain ⟨_,rfl⟩ := out; exact install_retired old |
        obtain ⟨_,_,rfl⟩ := out; exact install_retired old | obtain ⟨_,_,_,_,_,rfl⟩ := out; exact install_retired old |
        obtain ⟨_,rfl⟩ := out; exact old)
    (fun _ t j old => AllocationHistory.retired_edge old t j) expired ok


end ExecutionEvidence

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

-- These are consequences at concrete CFG program points. The caller must
-- independently bind the first view offset to the pre-increment C value.
theorem initialize_gap_rejected
    (vref : s[v]? = some (.view b w true)) (back : s[b]? = some (.bytes f k initialized))
    (gap : initialized < w.offset) : apply p s (.initialize v) = none := by
  simp [apply,vref,back,guard,show ¬w.offset ≤ initialized by omega]

theorem initialize_at_old_index
    (vref : s[v]? = some (.view b ⟨index,1,.exclusive⟩ true))
    (back : s[b]? = some (.bytes f k initialized))
    (literal : p.literals.lookup k = some capacity)
    (step : apply p s (.initialize v) = some next) :
    index ≤ initialized ∧ index + 1 ≤ capacity ∧
    next[b]? = some (.bytes f k (max initialized (index+1))) := by
  obtain ⟨_,adjoins,bound,rfl⟩ := initialize_preserves_allocation vref back step
  have inside := (List.getElem?_eq_some_iff.mp back).1
  exact ⟨adjoins,by simpa [bounded,back,allocationKey,literal] using bound,by simp [inside]⟩

-- A checked byte write inside a representable extent provides sufficient
-- headroom for the increment in the post-promotion C integer type.
theorem old_index_increment_defined {t : CInt.Ty} {index capacity : Nat}
    (rank : 3 ≤ t.rank) (unsigned : t.signed = false)
    (extent : CInt.fits t capacity = true) (inside : index + 1 ≤ capacity) :
    CInt.binary .add t ⟨t,index⟩ ⟨t,1⟩ = some ((index : Int) + 1) := by
  have limits : (capacity : Int) ≤ CInt.upper t := (of_decide_eq_true extent).2
  have low : CInt.lower t = 0 := by simp [CInt.lower,unsigned]
  have fits : CInt.fits t ((index : Int)+1) = true := by
    simp [CInt.fits,low]
    omega
  have self : (t == t) = true := by
    cases t with
    | mk sign width r =>
      change (sign == sign && (width == width && r == r)) = true
      simp
  simp [CInt.binary,rank,CInt.checked,fits,guard,Option.bind,self]

-- Two adjoining writes via successive exclusive views. Ending the first
-- view and binding the second are actual CFG transitions. The second write
-- must independently pass its capacity check. The initial storage can have
-- an initialized tail extending beyond the logical index.
theorem two_adjoining_byte_writes {p : Program} {s first ended bound final : Store}
    {v u b index initialized capacity k : Nat} {f : Family}
    (back : s[b]? = some (.bytes f k initialized))
    (literal : p.literals.lookup k = some capacity)
    (firstRef : s[v]? = some (.view b ⟨index,1,.exclusive⟩ true))
    (firstWrite : apply p s (.initialize v) = some first)
    (endFirst : apply p first (.finish v) = some ended)
    (secondWindow : p.windows.lookup u = some ⟨index+1,1,.exclusive⟩)
    (bindSecond : apply p ended (.bindView b u) = some bound)
    (secondWrite : apply p bound (.initialize u) = some final) :
    index ≤ initialized ∧ index + 2 ≤ capacity ∧
    final[b]? = some (.bytes f k (max initialized (index+2))) := by
  obtain ⟨adjoins,_,firstBack⟩ := initialize_at_old_index firstRef back literal firstWrite
  have vb : v ≠ b := by intro h; subst v; simp [back] at firstRef
  have firstV : first[v]? = s[v]? := by
    obtain ⟨_,_,_,rfl⟩ := initialize_preserves_allocation firstRef back firstWrite
    simp [Ne.symm vb]
  rw [firstRef] at firstV
  have endEq : ended = first.set v .empty := by
    cases allow : permitted first v false <;>
      simp [apply,firstV,allow,guard,Option.bind] at endFirst
    exact endFirst.symm
  have endBack : ended[b]? = some (.bytes f k (max initialized (index+1))) := by
    simpa [endEq,vb] using firstBack
  obtain ⟨w,decl,_,_,boundEq⟩ := bind_requires_bounds bindSecond
  rw [secondWindow] at decl
  cases decl
  have well : ended[u]? = some .empty := by
    by_cases h : ended[u]? = some .empty
    · exact h
    · simp [apply,secondWindow,h,guard,Option.bind] at bindSecond
  have ub : u ≠ b := by intro h; subst u; simp [endBack] at well
  have inside := (List.getElem?_eq_some_iff.mp well).1
  have curr : bound[b]? = some (.bytes f k (max initialized (index+1))) := by simpa [boundEq,ub] using endBack
  have view : bound[u]? = some (.view b ⟨index+1,1,.exclusive⟩ true) := by simp [boundEq,inside]
  obtain ⟨_,cap,post⟩ := initialize_at_old_index view curr literal secondWrite
  exact ⟨adjoins,cap,by simpa [Nat.max_assoc] using post⟩

theorem exported_initialization (shape : p.shape = some g)
    (closed : close p s (.package root) = true) (claim : (i,k,n) ∈ p.prefixes) :
    ∃ f initialized, s[i]? = some (.bytes f k initialized) ∧ n ≤ initialized := by
  simp only [close,shape,Bool.and_eq_true,List.all_eq_true] at closed
  have post := closed.2.1 _ claim
  simp only [establishedPrefix] at post
  split at post
  next f key initialized binding =>
    simp at post
    exact ⟨f,initialized,post.1 ▸ binding,post.2⟩
  next => contradiction

theorem exported_metadata_key (shape : p.shape = some g)
    (closed : close p s (.package root) = true) (claim : (i,k) ∈ p.metadataResults) :
    s[i]? = some (.extent k) := by
  simp only [close,shape,Bool.and_eq_true,List.all_eq_true] at closed
  exact of_decide_eq_true (closed.2.2.1 _ claim)

theorem exported_initialized_through_metadata (shape : p.shape = some g)
    (closed : close p s (.package root) = true) (claim : (ownerSlot,field) ∈ p.initializedThrough) :
    ∃ family extent initialized key value,
      s[ownerSlot]? = some (.bytes family extent initialized) ∧ s[field]? = some (.extent key) ∧
      p.literals.lookup key = some value ∧ value ≤ initialized := by
  simp only [close,shape,Bool.and_eq_true,List.all_eq_true] at closed
  have post := closed.2.2.2 _ claim
  simp only [initializedThroughField] at post
  split at post
  next f extent n key howner hfield =>
    cases hk : p.literals.lookup key with
    | none => simp [hk] at post
    | some value => exact ⟨f,extent,n,key,value,howner,hfield,hk,by simpa [hk] using post⟩
  next => contradiction

theorem retirement_erases_descriptor {s : Store} {v : Slot} (h : s[v]? = some (.view b w false)) :
    (relocate s b none)[v]? = some .empty := by simp [relocate,h]

theorem movement_tracks_descriptor {s : Store} {v : Slot} (h : s[v]? = some (.view b w false)) :
    (relocate s b (some dst))[v]? = some (.view dst w false) := by simp [relocate,h]

theorem shared_view_read_only (h : s[v]? = some (.view backing ⟨off,bytes,.shared⟩ true)) :
    apply p s (.access v true) = none := by simp [apply,accessResource,h,guard,Option.bind]

theorem parked_is_inaccessible (h : s[v]? = some (.view backing w false)) (write : Bool) :
    apply p s (.access v write) = none := by simp [apply,accessResource,h]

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

-- Byte-level facts intentionally omit machine addresses. The external
-- allocation contract supplies a fresh lifetime, including on address reuse.
def representsBytes (p : Program) (s : Store) (i : Slot) (o : AllocationObservation)
    (initialized : Nat) : Prop :=
  ∃ k, s[i]? = some (.bytes o.family k initialized) ∧ p.literals.lookup k = some o.bytes

theorem byte_resize_at_reused_address (input : s[old]? = some (.bytes (some a) prior initialized))
    (run : resizeBytes p s old tmp a key policy = some (fresh,failed))
    (represented : representsBytes p s old before initialized)
    (freshId : Rid) (unreused : freshId ≠ before.lifetime)
    (parked : s[v]? = some (.view old w false)) (vo : v ≠ old) (vt : v ≠ tmp) :
    apply p fresh (.resume v) = none ∧
    ∃ after, representsBytes p fresh tmp after (min initialized after.bytes) ∧
      after.address = before.address ∧ after.family = before.family ∧
      after.lifetime ≠ before.lifetime ∧ p.literals.lookup key = some after.bytes := by
  obtain ⟨size,amount,installed,_,_,_,_,views⟩ := resize_live_inventory input run
  obtain ⟨_,same,_⟩ := represented
  have via : before.family = some a := by rw [input] at same; simp_all
  exact ⟨retired_cannot_resume (views v w parked vo vt).1,
         ⟨freshId,before.address,some a,size⟩,⟨key,installed,amount⟩,rfl,via.symm,unreused,amount⟩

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
                else declaredMetadata p dst &&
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
  | "symbol" => some .symbol | "extent" => some .extent | "view" => some .view | "facts" => some .facts
  | _ => none
private def hasKind (p : Program) (i : Nat) (k : Kind) := p.slots[i]? == some k
private def parseEffect (p : Program) : List String → Option Effect
  | ["scalar_eval",term,loc] => do
    guard (location loc)
    return .scalarEval (← natural term)
  | ["scalar_slice_read",child,loan,off,len,index,loc] => do
    let c ← natural child
    let v ← natural loan
    guard (location loc && p.intent == .construct && p.shape.any (·.children.contains c) && hasKind p v .loan)
    return .sliceRead c v (← natural off) (← natural len) (← natural index)
  | ["scalar_slice",child,loan,off,len,loc] => do
    let c ← natural child
    let v ← natural loan
    guard (location loc && p.intent == .construct && p.shape.any (·.children.contains c) && hasKind p v .loan)
    return .slice c v (← natural off) (← natural len)
  | [op,child,off,stop,loc] => do
    guard (location loc && (op == "scalar_byte_read" || op == "scalar_byte_write"))
    let c ← natural child
    guard (p.intent == .construct && p.shape.any (·.children.contains c))
    return .byteAccess c (← natural off) (← natural stop) (op == "scalar_byte_write")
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
    | "set_null" => guard (hasKind p i .owner || (!p.localEntries.isEmpty && hasKind p i .loan)); return .setNull i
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
             (declaredMetadata p j || (p.shape.isNone && hasKind p i .symbol && (p.literals.lookup i).isSome)))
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

-- A constant operand spans the full unsigned 64-bit range, as the native reader's (M2c): any nonempty
-- run of decimal digits whose value is at most 2^64 − 1.
private def wideConstant (w : String) : Option Nat := do
  guard (!w.isEmpty && w.toList.all Char.isDigit)
  let n ← w.toNat?
  guard (n ≤ 18446744073709551615)
  return n

private def factoryOperand (s : String) : Option Operand :=
  match s.splitOn ":" with
  | ["v",n] => Operand.value <$> natural n
  | ["c",n] => Operand.const <$> wideConstant n
  | _ => none

private def factoryCmp : String → Option Cmp
  | "gt" => some .gt | "ge" => some .ge | "lt" => some .lt | "le" => some .le | "eq" => some .eq | "ne" => some .ne
  | _ => none


-- Exported-record construction terminators, kept out of the main term match.
private def factoryTerm (p : Program) (line : List String) : Option Term := do
  -- Comparisons are also a record provider's with path facts (M2c).
  guard (p.exitRecord.isSome || (p.factsSlot.isSome && line.head? == some "compare_branch"))
  match line.head? with
  | some "query" =>
    let [_, d, loc, yes, no] := line | none
    let a ← natural d
    guard (location loc && hasKind p a .allocator && p.allocatorInstances.contains a)
    return .query a (← natural yes) (← natural no)
  | some "compare_branch" =>
    let [_, op, l, r, loc, yes, no] := line | none
    let bits ← p.sizeBits
    let c ← factoryCmp op
    let a ← factoryOperand l
    let b ← factoryOperand r
    let ok (o : Operand) : Bool := match o with
      | .value v => hasKind p v .extent
      | .const n => decide (n < 2 ^ bits)
    guard (location loc && ok a && ok b)
    return .compare c a b (← natural yes) (← natural no)
  | _ => none

-- M1 / M1.2: the fields of a direct call (`call` and `call_nullable` share them): receiver, provider, arguments,
-- current and fresh symbols, result test, successors.
private def parseCallFields (p : Program) (recv provider args current fresh test loc yes no : String) :
    Option (Nat × Nat × List Nat × List Slot × List Slot × Option (Cmp × Int) × Nat × Nat) := do
  let list := fun (w : String) => if w == "-" then some [] else (w.splitOn ",").mapM natural
  let typed := fun (w : String) => if w == "-" then some [] else (w.splitOn ",").mapM fun x =>
    match x.splitOn ":" with
    | ["s", n] => natural n
    | ["v", n] => natural n
    | _ => none
  let t : Option (Option (Cmp × Int)) := match test.splitOn ":" with
    | ["none"] => some none
    | [op, k] => do
      let c ← match op with
        | "gt" => some Cmp.gt | "ge" => some Cmp.ge | "lt" => some Cmp.lt | "le" => some Cmp.le
        | "eq" => some Cmp.eq | "ne" => some Cmp.ne | _ => none
      return some (c, ← k.toInt?)
    | _ => none
  let r ← natural recv
  let cur ← list current
  let fr ← list fresh
  guard (location loc && hasKind p r .owner && (cur ++ fr).all (hasKind p · .symbol))
  return (r, ← natural provider, ← typed args, cur, fr, ← t, ← natural yes, ← natural no)

private def parseTerm (p : Program) : List String → Option Term
  | ["unreachable"] => some .impossible
  | ["return"] => some (.ret .plain)
  | "edges" :: a :: more => .edges <$> (a :: more).mapM natural
  | [op,src,loc,yes,no] => do
    guard (location loc)
    let a ← natural src
    guard (hasKind p a .owner || (op == "present" && hasKind p a .loan &&
      (p.sharedFormal.any (fun formal => formal.slot == a) || !p.localEntries.isEmpty)))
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
  | ["try_alloc_sized",src,via,bytes,"field",receiver,record,member,loc,yes,no] => do
    let i ← natural src
    let a ← natural via
    let k ← natural bytes
    let root ← natural receiver
    let g ← p.shape
    guard (p.intent == .construct && root == g.parent && i != root && g.children.contains i &&
      location loc && hasKind p root .owner && hasKind p i .owner && hasKind p a .allocator &&
      ((hasKind p k .symbol && (p.literals.lookup k).any (· > 0)) || (p.exitRecord.isSome && hasKind p k .extent)))
    if hasKind p k .extent then
      return .createValue i a k (← natural yes) (← natural no) (some (root,⟨← natural record, ← natural member⟩))
    return .createSized i a k (← natural yes) (← natural no)
      (some (root,⟨← natural record, ← natural member⟩))
  | ["try_alloc_sized",src,via,bytes,loc,yes,no] => do
    let i ← natural src
    let a ← natural via
    let k ← natural bytes
    guard (location loc && hasKind p i .owner && hasKind p a .allocator &&
           ((hasKind p k .symbol && (p.literals.lookup k).any (· > 0)) || (p.exitRecord.isSome && hasKind p k .extent)))
    if hasKind p k .extent then
      return .createValue i a k (← natural yes) (← natural no)
    return .createSized i a k (← natural yes) (← natural no)
  | ["try_resize",old,tmp,via,key,policy,loc,yes,no] => do
    let c ← natural old
    let t ← natural tmp
    let a ← natural via
    let k ← natural key
    let failure ← match policy with
      | "preserve" => some FailureEffect.preserve
      | "consume" => some FailureEffect.consume
      | _ => none
    guard (location loc && c != t && hasKind p c .owner && hasKind p t .owner &&
           hasKind p a .allocator && hasKind p k .symbol && positiveExtent p (some k) &&
           p.sizeBits.any ([32,64].contains ·) &&
           p.shape.all fun g => c != g.parent && !(members g).contains t)
    return .resize c t a k failure (← natural yes) (← natural no)
  | ["dispatch",slot,recv,provider,args,current,fresh,test,loc,yes,no] => do
    -- L3b: an indirect call through the receiver's interface (admitted per state by `dispatchAdmitted`).
    let list := fun (w : String) => if w == "-" then some [] else (w.splitOn ",").mapM natural
    -- arguments typed for correspondence: `s:N` a byte-source formal's ordinal, `v:N` a scalar local
    let typed := fun (w : String) => if w == "-" then some [] else (w.splitOn ",").mapM fun x =>
      match x.splitOn ":" with
      | ["s", n] => natural n
      | ["v", n] => natural n
      | _ => none
    let t : Option (Option (Cmp × Int)) := match test.splitOn ":" with
      | ["none"] => some none
      | [op, k] => do
        let c ← match op with
          | "gt" => some Cmp.gt | "ge" => some Cmp.ge | "lt" => some Cmp.lt | "le" => some Cmp.le
          | "eq" => some Cmp.eq | "ne" => some Cmp.ne | _ => none
        return some (c, ← k.toInt?)
      | _ => none
    let r ← natural recv
    let cur ← list current
    let fr ← list fresh
    guard (location loc && hasKind p r .owner && (cur ++ fr).all (hasKind p · .symbol))
    return .dispatch (← natural slot) r (← natural provider) (← typed args) cur fr (← t) (← natural yes) (← natural no)
  | ["call",recv,provider,args,current,fresh,test,loc,yes,no] => do
    -- M1: a direct call of a qualified provider (admitted per state by `callAdmitted`); the dispatch form's fields
    -- without the slot.
    let (r, pr, a, cur, fr, t, y, n) ← parseCallFields p recv provider args current fresh test loc yes no
    return .call r pr a cur fr t y n
  | ["call_nullable",recv,provider,args,current,fresh,test,loc,yes,no] => do
    -- M1.2: a direct call of a qualified nullable-entry provider (admitted per state by `nullableCallAdmitted`).
    let (r, pr, a, cur, fr, t, y, n) ← parseCallFields p recv provider args current fresh test loc yes no
    return .callNullable r pr a cur fr t y n
  | ["resize_child",ch,tmp,via,old,new,loc,yes,no] => do
    -- M3: a borrowed receiver's child resized through an allocator (validated by entryComposes).
    let [c,t,a,o,n] ← [ch,tmp,via,old,new].mapM natural | none
    guard (location loc && c != t && hasKind p c .owner && hasKind p t .owner && hasKind p a .allocator &&
           hasKind p o .extent && hasKind p n .extent)
    return .resizeChild c t a o n (← natural yes) (← natural no)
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
  | .alloc dst | .setNull dst => !rootOfOpen p dst
  | .move src dst => !rootOfOpen p src && !rootOfOpen p dst
  | .destroy src _ | .destroySized src .. => !(p.intent == .mutate && rootOfOpen p src)
  | _ => true

private def allowedTerm (p : Program) : Term → Bool
  | .create dst _ _ _ | .createSized dst _ _ _ _ _ => !rootOfOpen p dst
  | _ => true

private def isRequire : Effect → Bool
  | .allocatorRequire .. => true
  | _ => false

-- A closed invocation over declared allocator descriptors. Every acquisition
-- names a declared instance and its block ends with the descriptor check.
-- Typed records compose with instance allocations instead of excluding them:
-- the compatibility condition is that alignment evidence for typed access comes
-- only from a premise on a declared instance, captured at its acquisitions.
-- Owned record fields (D3c) compose the local-storage shape with a typed record.
-- Compatibility condition: the shape's parent holds the record, and its
-- children are exactly the declared `owned_field` slots, each bound to one
-- `owned` member of that record. An owned member therefore has one
-- representation, its child owner slot, and never a cell.
def ownedFieldsCompose (p : Program) : Bool :=
  match p.shape with
  | none => true
  | some g =>
    ((p.localStorage && p.intent == .construct) || (p.intent == .drop && p.entryRecord.isSome) ||
     (!p.localStorage && p.intent == .construct && p.exitRecord.isSome)) &&
    !g.children.contains g.parent &&
    p.integerRecord.any fun layout =>
      g.children.all (fun c => p.ownedProjections.any (·.2 == c)) &&
      p.ownedProjections.all fun (f,d) => g.children.contains d && f.record == layout.declaration &&
        (layout.members[f.member]?).any (·.kind == .owned)

-- A consumed-record provider (entry premises E1-E7) composes the consume-mode
-- shape with the typed record in the instance profile: the shape's root is the
-- premised record from the premised instance, whose captured extent symbol is the
-- record's size; the descriptor member references that instance's own storage;
-- the only child is the premised owned field, whose extent member is an unsigned
-- size-width integer. The provider acquires nothing.
def entryComposes (p : Program) : Bool :=
  match p.entryRecord, p.shape, p.integerRecord with
  | none, _, _ => !p.voidResult && p.providerInputs.isEmpty
  | some e, some g, some layout =>
    p.intent == .drop && g.parent == e.root && g.allocator == some e.inst &&
    p.allocatorInstances.contains e.inst && p.slots[e.root]? == some .owner &&
    p.slots[e.inst]? == some .allocator && p.slots[e.key]? == some .symbol &&
    p.literals.lookup e.key == some layout.bytes &&
    e.alignment > 0 && e.alignment % layout.alignment == 0 && (e.alignment &&& (e.alignment - 1)) == 0 &&
    p.relations.isEmpty && p.allocatorAlignments.isEmpty &&
    e.descriptor.all (fun (m,st) => st == e.inst && (layout.members[m]?).any (·.kind == .descriptor)) &&
    (match e.child with
     | none => g.children.isEmpty
     | some c => g.children == [c.slot] && p.ownedProjections.any (·.2 == c.slot) &&
         (layout.members[c.cap]?).any (fun m => match m.kind with
           | .int ty => !ty.signed && p.sizeBits == some ty.bits
           | _ => false)) &&
    p.blocks.all (fun b => match b.term with
      | .create .. | .createSized .. | .replace .. | .resize .. => false
      | _ => true) &&
    -- Symbolic scalar entry values (M2b): each an unsigned size-width member holding its own
    -- fresh symbol (a symbol slot that is no literal, token or record key); relations name
    -- declared scalars only, two distinct ones, without repetition.
    (let sizeMember (m : Nat) : Bool := (layout.members[m]?).any fun mm => match mm.kind with
        | .int ty => !ty.signed && p.sizeBits == some ty.bits
        | _ => false
     let declared (m : Nat) : Bool := e.scalars.any (·.1 == m)
     e.scalars.all (fun (m,k) => sizeMember m && p.slots[k]? == some .symbol && k != e.key &&
       (p.literals.lookup k).isNone && (p.tokens.lookup k).isNone) &&
     e.relations.all (fun r => match r with
       | .le a b => declared a && declared b && a != b
       | .leIfPositive x a b => declared x && declared a && declared b && a != b) &&
     e.relations.eraseDups.length == e.relations.length &&
     -- M4: exit relations over declared scalars, without repetition, with path facts; the
     -- initialized-prefix member a declared scalar of a record with a child; R5 only with a resize.
     e.exitRelations.all (fun r => match r with
       | .le a b => declared a && declared b && a != b
       | .leIfPositive x a b => declared x && declared a && declared b && a != b) &&
     e.exitRelations.eraseDups.length == e.exitRelations.length &&
     (e.exitRelations.isEmpty || p.factsSlot.isSome) &&
     e.initialized.all (fun m => declared m && e.child.isSome && p.factsSlot.isSome) &&
     (!e.prefixPreserved || p.resizesChild) &&
     -- M5: each declared source region's length is a `size` formal bound to a scalar local.
     p.sourceRegions.all (fun (_, b) => p.inputValues.any (·.1 == b)) &&
     -- Path arithmetic (M2c): one facts slot; each declared `size` formal bound once to a scalar
     -- local and a fresh symbol (no entry symbol, literal, token or record key); each checked
     -- result a symbol slot of its own, with scalar operands; comparisons only with path facts.
     (let symbolFree (k : Slot) : Bool := p.slots[k]? == some .symbol && k != e.key &&
         (p.literals.lookup k).isNone && (p.tokens.lookup k).isNone && !e.scalars.any (·.2 == k) &&
         !p.inputValues.any (·.2.2 == k)
      let operandOk (o : Operand) : Bool := match o with
        | .value w => p.slots[w]? == some .extent
        | .const n => decide (n < 2 ^ (p.sizeBits.getD 64))
      let results := p.blocks.flatMap fun b => b.ops.filterMap fun op => match op with
        | .valueArith _ _ _ _ d => some d
        | .valueScale _ _ _ _ d => some d
        | _ => none
      p.factsSlot.all (fun f => p.slots[f]? == some .facts) &&
      (p.inputValues.isEmpty || p.factsSlot.isSome) &&
      p.inputValues.all (fun (_,v,k) => p.slots[v]? == some .extent && p.slots[k]? == some .symbol && k != e.key &&
        (p.literals.lookup k).isNone && (p.tokens.lookup k).isNone && !e.scalars.any (·.2 == k)) &&
      (p.inputValues.map (·.2.2)).eraseDups.length == p.inputValues.length &&
      results.eraseDups.length == results.length &&
      p.blocks.all fun b =>
        (match b.term with
         | .compare _ l r _ _ => p.factsSlot.isSome && operandOk l && operandOk r
         | .resizeChild c t a old new _ _ =>
           -- M3: an exclusive receiver's premised child, through an allocator, into a local owner.
           p.receiver == some .exclusive && p.factsSlot.isSome && e.child.any (·.slot == c) && c != t &&
           p.slots[t]? == some .owner && p.slots[a]? == some .allocator &&
           p.slots[old]? == some .extent && p.slots[new]? == some .extent
         -- L3b: a dispatch from the receiver (its premises checked per state by dispatchAdmitted).
         | .dispatch _ recv .. => recv == e.root && p.factsSlot.isSome
         -- M1: a direct call from the receiver (its premises checked per state by callAdmitted)
         | .call recv .. => recv == e.root && p.factsSlot.isSome
         -- M1.2: a nullable direct call from the receiver (its null/live application checked per state)
         | .callNullable recv .. => recv == e.root && p.factsSlot.isSome
         -- M1.2: every other constructor named (no catch-all): a future term cannot bypass the receiver check
         | .impossible | .ret _ | .edges _ | .branchValue .. | .present .. | .create .. | .resize .. | .createSized ..
         | .replace .. | .query .. | .createValue .. => true) &&
        b.ops.all fun op => match op with
          | .valueArith _ v a b d => p.factsSlot.isSome && p.slots[v]? == some .extent && symbolFree d &&
              operandOk a && operandOk b
          | .valueScale _ v a k d => p.factsSlot.isSome && p.slots[v]? == some .extent && symbolFree d &&
              operandOk a && 0 < k && decide (k < 2 ^ (p.sizeBits.getD 64))
          | .valueSet v src => p.factsSlot.isSome && p.slots[v]? == some .extent && p.slots[src]? == some .extent &&
              v != src
          | _ => true) &&
     p.blocks.all fun b => b.ops.all fun op => match op with
       | .loadValue v _ record member k =>
         !e.scalars.isEmpty && record == layout.declaration && sizeMember member &&
         p.slots[v]? == some .extent && p.slots[k]? == some .symbol
       | .storeValue owner record member v =>
         !e.scalars.isEmpty && owner == e.root && record == layout.declaration && sizeMember member &&
         p.slots[v]? == some .extent
       | _ => true) &&
    -- A borrowed receiver is declared exactly when the shape is `aggregate_borrow`. A
    -- shared receiver admits loans, loads and pointer tests only: no write, release,
    -- move or descriptor write is within a shared borrow.
    p.borrowShape == p.receiver.isSome &&
    -- An int-result provider (M2a) returns integer literals only.
    p.blocks.all (fun b => match b.term with
      | .ret (.scalar (.literal ..)) => !p.voidResult
      | .ret (.scalar _) => false
      | _ => true) &&
    (p.receiver != some .shared || p.blocks.all fun b =>
      (match b.term with | .present .. | .edges _ | .ret .plain | .ret (.scalar (.literal ..)) | .compare .. => true
                         -- L3b: a dispatch (a shared receiver can grant only a shared provider: dispatchAdmitted)
                         | .dispatch .. | .call .. | .callNullable .. => true
                         | _ => false) &&
      b.ops.all fun op => match op with
        | .borrow .shared .. | .finish _ | .loadMember .. | .testPointer .. | .loadDescriptor .. | .defineScalar _
        | .loadValue .. | .valueArith .. | .valueScale .. | .valueSet .. => true
        | _ => false) &&
    -- An exclusive receiver's authority is also an operation list, never justified by the
    -- exit check alone: loans, loads, scalar literals and integer member stores; over the
    -- owned child only release through its member and nulling the member, and only when the
    -- entry admits a null child. The lent record is never released, moved, exported or
    -- re-pointed.
    (p.receiver != some .exclusive || p.blocks.all fun b =>
      b.ops.all fun op => match op with
        | .borrow .. | .finish _ | .loadMember .. | .testPointer .. | .loadDescriptor .. | .defineScalar _
        | .storeMember .. | .loadValue .. | .storeValue .. | .valueArith .. | .valueScale .. | .valueSet .. => true
        -- M5: a copy into the premised child from a byte source with all three declared premises.
        | .copyBytes c o n d x => e.child.any (·.slot == c) && p.factsSlot.isSome &&
          (p.sourceRegions.lookup x).isSome && p.sourceDisjoint.contains x && p.sourceUnshared.contains x &&
          p.slots[o]? == some .extent && p.slots[n]? == some .extent && p.slots[d]? == some .extent
        -- M3: only installing a resize's replacement (from its temporary) into the premised child member.
        | .move src dst => e.child.any (·.slot == dst) && p.blocks.any fun b' => match b'.term with
          | .resizeChild c t .. => c == dst && t == src
          | _ => false
        | .setNull d => e.child.any (·.slot == d)
        | .releaseMember src .. => e.child.any (fun c => c.slot == src && c.nullable)
        | _ => false)
  | some _, _, _ => false

-- An exported-record construction (factory route) composes the construct-mode
-- shape with the typed record in the instance profile: the shape's root is the
-- exported record from the premised instance with the record-sized extent symbol;
-- the descriptor member must reference that instance's storage; the only child is
-- the declared owned field whose declared extent member is an unsigned size-width
-- integer. Each input token is produced by exactly one conversion, control flow
-- is forward, and nothing of this route appears in any other program.
def exportComposes (p : Program) : Bool :=
  let sizeMember (layout : IntegerRecordLayout) (m : Nat) : Bool :=
    (layout.members[m]?).any fun x => match x.kind with
      | .int ty => !ty.signed && p.sizeBits == some ty.bits
      | _ => false
  match p.exitRecord, p.shape, p.integerRecord with
  | none, _, _ => !p.pointerResult && p.tokens.isEmpty && p.ownedExtents.isEmpty && p.designators.isEmpty &&
      p.blocks.all fun b =>
        (match b.term with
         | .compare .. => p.factsSlot.isSome
         | .query .. | .createValue .. | .ret (.exported _) => false
         | _ => true) &&
        b.ops.all fun op => match op with
          | .valueInput .. | .storeFunction .. => false
          | .valueSet .. => p.factsSlot.isSome  -- M2d: a record provider's reassigned scalar local
          | .storeValue .. | .loadValue .. => p.entryRecord.any fun e => !e.scalars.isEmpty
          | _ => true
  | some e, some g, some layout =>
    p.pointerResult && p.intent == .construct && !p.localStorage && p.entryRecord.isNone && !p.voidResult &&
    g.parent == e.root && g.allocator == some e.inst && p.allocatorInstances.contains e.inst &&
    p.slots[e.root]? == some .owner && p.slots[e.inst]? == some .allocator && p.slots[e.key]? == some .symbol &&
    p.literals.lookup e.key == some layout.bytes &&
    e.alignment > 0 && e.alignment % layout.alignment == 0 && (e.alignment &&& (e.alignment - 1)) == 0 &&
    p.relations.isEmpty &&
    e.descriptor.all (fun (m,st) => st == e.inst && (layout.members[m]?).any (·.kind == .descriptor)) &&
    (match e.child with
     | none => g.children.isEmpty
     | some (c,cap) => g.children == [c] && p.ownedProjections.any (·.2 == c) &&
         p.ownedExtents.contains (c, layout.declaration, cap) && sizeMember layout cap) &&
    p.ownedExtents.all (fun (c,r,m) => p.ownedProjections.any (·.2 == c) && r == layout.declaration && sizeMember layout m) &&
    p.tokens.all (fun (t,bits) => p.slots[t]? == some .symbol && p.sizeBits == some bits && (p.literals.lookup t).isNone &&
      ((p.blocks.flatMap (·.ops)).filter (fun op => match op with | .valueInput _ t' => t' == t | _ => false)).length == 1)
  | _, _, _ => false

def instanceProfile (p : Program) : Bool :=
  p.localEntries.isEmpty && ownedFieldsCompose p && p.sharedFormal.isNone &&
  p.projection.isNone && p.relations.isEmpty &&
  p.allocatorAlignments.all (fun (a,_) => p.allocatorInstances.contains a) &&
  p.allocatorInstances.all (fun d => p.slots[d]? == some .allocator) &&
  p.blocks.all fun b =>
    (b.ops.all fun op => match op with | .destroy .. | .destroySized .. => false | _ => true) &&
    match b.term with
    | .createSized _ a _ _ _ _ | .createValue _ a _ _ _ _ =>
      p.allocatorInstances.contains a && (b.ops.getLast?.any fun op => match op with
        | .allocatorRequire _ i => i == a | _ => false) && !(b.ops.dropLast.any isRequire)
    | _ => !(b.ops.any isRequire)


/-! ### D3c: owned record fields

Stated over the existing resource transitions; D3c adds no transition. An owned
member is represented only by its child owner slot. -/
section OwnedFields
variable {p : Program} {s s' : Store}
theorem foldl_set_length (l : List Nat) (s : Store) (v : Binding) :
    (l.foldl (fun t i => t.set i v) s).length = s.length := by
  induction l generalizing s with
  | nil => rfl
  | cons x xs ih => simp [List.foldl, ih]

theorem relocate_length (s : Store) (old : Slot) (d : Option Slot) : (relocate s old d).length = s.length := by
  simp [relocate]

theorem clearFields_length (p : Program) (s : Store) (a : Slot) : (clearFields p s a).length = s.length := by
  unfold clearFields clearMetadata
  cases p.shape with
  | none => rfl
  | some g =>
    simp only
    split <;> (try split) <;> simp [foldl_set_length]

theorem clearMetadata_length (p : Program) (s : Store) (a : Slot) : (clearMetadata p s a).length = s.length := by
  unfold clearMetadata
  split <;> simp [foldl_set_length]
theorem owned_move_transfers (ok : apply p s (.move src dst) = some s') :
    ∃ b, s[src]? = some b ∧ owner b = true ∧ (s[dst]?).any vacant = true ∧ src ≠ dst ∧
      s'[dst]? = some b ∧ s'[src]? = some .empty := by
  simp only [apply,bind,Option.bind_eq_some] at ok
  obtain ⟨b,hb,rest⟩ := ok
  simp [guard,failure] at rest
  obtain ⟨⟨own,_,_,ne,vac,_⟩,rfl⟩ := rest
  have dlen : dst < s.length := by
    cases h : s[dst]? with
    | none => simp [h] at vac
    | some _ => exact (List.getElem?_eq_some_iff.mp h).1
  have slen : src < s.length := (List.getElem?_eq_some_iff.mp hb).1
  have len : (relocate (clearMetadata p (clearFields p s src) dst) src (some dst)).length = s.length := by
    simp [relocate_length,clearMetadata_length,clearFields_length]
  refine ⟨b,hb,own,vac,ne,?_,?_⟩
  · rw [List.getElem?_set_self]
    simp [len,dlen]
  · rw [List.getElem?_set_ne (Ne.symm ne),List.getElem?_set_self]
    simp [len,slen]

-- No cell operation applies to an owned member: integer, pointer and
-- descriptor stores each require their own member kind.
theorem owned_member_has_no_cell
    (memberOk : checkedMember p f (writeBacking f.store slot) record member = some (live,layout,m))
    (owned : m.kind = .owned) :
    storePointerRecord p f slot record member v = none ∧
    storeDescriptorRecord p f slot record member storage = none ∧
    (∀ ty, checkedRecord p f (writeBacking f.store slot) ⟨record,member,ty⟩ = none) := by
  have np : (MemberKind.owned == .dataPointer) = false := rfl
  have nd : (MemberKind.owned == .descriptor) = false := rfl
  refine ⟨?_,?_,fun ty => ?_⟩
  · unfold storePointerRecord
    cases canStore f.store slot <;> simp [memberOk,owned,np,guard,failure]
  · unfold storeDescriptorRecord
    cases canStore f.store slot && p.slots[storage]? == some .allocator <;> simp [memberOk,owned,nd,guard,failure]
  · have ni : (MemberKind.owned == .int ty) = false := rfl
    unfold checkedRecord
    simp [memberOk,owned,ni,guard,failure]

-- Acquisition into an owned field: only a vacant field, only through the
-- shape's declared projection, and only under write authority to the record.
-- Success installs a fresh allocation; failure leaves an explicit null that
-- carries no ownership.
theorem owned_acquisition_outcomes
    (step : successors p s (.createSized c a k yes no (some (r,field))) = some targets) :
    (s[c]?).any vacant = true ∧ canStore s r = true ∧
    p.ownedProjections.lookup field = some c ∧
    targets = [⟨yes,s.set c (.bytes (some a) k 0)⟩, ⟨no,s.set c .null⟩] ∧ owner .null = false := by
  simp [successors,guard,failure] at step
  split at step
  · rename_i cond
    simp at step
    exact ⟨cond.1.1.1.1.2,cond.2.2,cond.2.1.2,step.symm,rfl⟩
  · simp at step

-- An occupied field refuses every installation: acquisition, move and null
-- assignment. A live child therefore cannot be overwritten without first
-- being discharged or extracted.
theorem occupied_field_refuses_installation (occupied : (s[c]?).any vacant = false) :
    successors p s (.createSized c a k yes no d) = none ∧
    apply p s (.move src c) = none ∧
    apply p s (.setNull c) = none := by
  refine ⟨?_,?_,?_⟩
  · simp [successors,occupied,guard,failure]
  · simp only [apply]
    cases s[src]? <;> simp [occupied,guard,failure]
  · simp [apply,occupied,guard,failure]

-- A record with an outstanding child cannot be released, and a successful
-- record release leaves every child field empty: neither ownership nor a stale
-- null field survives into a reacquired record.
theorem record_release_requires_discharged_children (shape : p.shape = some g) (child : c ∈ g.children)
    (live : (s[c]?).any vacant = false) : releaseResource p s g.parent via = none := by
  have : childrenVacant p s g.parent = false := by
    simp only [childrenVacant,shape,Option.all_some,bne_self_eq_false,Bool.false_or,List.all_eq_false]
    exact ⟨c,child,by simp [live]⟩
  simp [releaseResource,this,guard,failure]

-- Inside the composition every child is exactly one declared owned member of
-- the record: an owned member is never also a cell or an unrelated value.
theorem composed_children_are_owned_members (ok : ownedFieldsCompose p = true) (shape : p.shape = some g)
    (declared : (field,c) ∈ p.ownedProjections) :
    c ∈ g.children ∧ ∃ layout, p.integerRecord = some layout ∧ field.record = layout.declaration ∧
      ∃ m, layout.members[field.member]? = some m ∧ (m.kind == .owned) = true := by
  cases hl : p.integerRecord with
  | none => simp [ownedFieldsCompose,shape,hl] at ok
  | some layout =>
    simp [ownedFieldsCompose,shape,hl] at ok
    obtain ⟨⟨inside,rec⟩,kind⟩ := ok.2.2 field c declared
    cases hm : layout.members[field.member]? with
    | none => simp [hm] at kind
    | some m =>
      simp [hm] at kind
      exact ⟨inside,layout,rfl,rec,m,hm,kind⟩

theorem foldl_set_other (l : List Nat) (s : Store) (v : Binding) (c : Nat) (h : c ∉ l) :
    (l.foldl (fun t i => t.set i v) s)[c]? = s[c]? := by
  induction l generalizing s with
  | nil => rfl
  | cons x xs ih =>
    simp only [List.mem_cons,not_or] at h
    simp only [List.foldl]
    rw [ih _ h.2,List.getElem?_set_ne (Ne.symm h.1)]

theorem foldl_set_mem (l : List Nat) (s : Store) (v : Binding) (c : Nat) (mem : c ∈ l) (inside : c < s.length) :
    (l.foldl (fun t i => t.set i v) s)[c]? = some v := by
  induction l generalizing s with
  | nil => simp at mem
  | cons x xs ih =>
    simp only [List.foldl]
    by_cases h : c ∈ xs
    · exact ih _ h (by simpa using inside)
    · have e : c = x := by simpa [h] using mem
      subst e
      rw [foldl_set_other _ _ _ _ h]
      simp [inside]

-- A successful record release empties every child field: neither ownership
-- nor a null field state survives into a reacquired record.
theorem record_release_clears_children (shape : p.shape = some g) (child : c ∈ g.children)
    (other : c ≠ g.parent) (inside : c < s.length)
    (ok : releaseResource p s g.parent via = some s') : s'[c]? = some .empty := by
  simp only [releaseResource,bind,Option.bind_eq_some,guard,pure] at ok
  split at ok
  · obtain ⟨_,_,h⟩ := ok
    simp only [Option.some.injEq] at h
    subst h
    rw [List.getElem?_set_ne (Ne.symm other)]
    have meta : c < (clearMetadata p s g.parent).length := by simpa [clearMetadata_length] using inside
    have cleared : (clearFields p s g.parent)[c]? = some .empty := by
      simp only [clearFields,shape,beq_self_eq_true,if_true]
      exact foldl_set_mem _ _ _ _ child meta
    simp [relocate,List.getElem?_map,cleared]
  · simp [failure] at ok

-- Field access to a child requires its record to be owned and unlent; with no
-- declared callee-bound child (closed invocations), a lent record blocks
-- release, extraction and null assignment of its children.
theorem lent_record_blocks_children (shape : p.shape = some g) (child : c ∈ g.children)
    (lent : permitted s g.parent false = false) (unbound : p.boundChild = none) :
    releaseResource p s c via = none ∧ apply p s (.move c d) = none ∧ apply p s (.setNull c) = none := by
  have access : fieldAccess p s c = false := by
    simp [fieldAccess,shape,child,lent]
  have projected : hasProjectedRelease p s c via = false := by simp [hasProjectedRelease,unbound]
  refine ⟨?_,?_,?_⟩
  · simp [releaseResource,access,projected,guard,failure]
  · simp only [apply]
    cases s[c]? <;> simp [access,guard,failure]
  · simp [apply,access,guard,failure]

end OwnedFields

private def dests : Term → List Nat
  | .branchValue _ yes no => [yes,no]
  | .edges targets => targets
  | .resize _ _ _ _ _ yes no | .createSized _ _ _ yes no _ | .create _ _ yes no | .present _ yes no | .replace _ _ _ _ yes no => [yes,no]
  | .resizeChild _ _ _ _ _ yes no => [yes,no]
  | .dispatch _ _ _ _ _ _ _ yes no => [yes,no]
  | .call _ _ _ _ _ _ yes no => [yes,no]
  | .callNullable _ _ _ _ _ _ yes no => [yes,no]
  | .query _ yes no | .compare _ _ _ yes no | .createValue _ _ _ yes no _ => [yes,no]
  | .ret _ | .impossible => []

-- Every permitted resource outcome is included when arithmetic forgets the resource store.
theorem resource_successor_target {p s t fs f} (ok : successors p s t = some fs)
    (member : f ∈ fs) : f.pc ∈ dests t := by
  cases t with
  | ret | impossible => simp [successors] at ok
  | branchValue id yes no =>
    cases ok
    simp only [List.mem_cons,List.not_mem_nil,or_false] at member
    rcases member with rfl | rfl <;> simp [dests]
  | edges targets =>
    simp [successors] at ok
    cases ok
    obtain ⟨x,hx,rfl⟩ := List.mem_map.mp member
    exact hx
  | create dst fam yes no | createSized dst fam k yes no destination =>
    simp only [successors,bind,Option.bind_eq_some] at ok
    obtain ⟨_,_,heq⟩ := ok
    cases heq
    simpa [dests] using List.mem_map_of_mem (f := Fact.pc) member
  | resize c t a k failure yes no =>
    cases h : resizeBytes p s c t a k failure with
    | none => simp [successors,h] at ok
    | some pair =>
      rcases pair with ⟨a,b⟩
      simp [successors,h] at ok
      cases ok
      simpa [dests] using List.mem_map_of_mem (f := Fact.pc) member
  | replace c t a x yes no =>
    cases h : replacement p s c t a x with
    | none => simp [successors,h] at ok
    | some pair =>
      rcases pair with ⟨a,b⟩
      simp [successors,h] at ok
      cases ok
      simpa [dests] using List.mem_map_of_mem (f := Fact.pc) member
  | resizeChild c t a old new yes no =>
    cases h : resizeChildStores p s c t a old new with
    | none => simp [successors,h] at ok
    | some pair =>
      rcases pair with ⟨a,b⟩
      simp [successors,h] at ok
      cases ok
      simpa [dests] using List.mem_map_of_mem (f := Fact.pc) member
  | dispatch slot recv pr args cur fr test yes no =>
    simp only [successors] at ok
    rcases dispatchStores_pc ok member with h | h <;> simp [dests, h]
  | call recv pr args cur fr test yes no =>
    simp only [successors] at ok
    split at ok
    · rcases dispatchStores_pc ok member with h | h <;> simp [dests, h]
    · cases ok
  | callNullable recv pr args cur fr test yes no =>
    simp only [successors] at ok
    rcases nullableSuccessors_pc ok member with h | h <;> simp [dests, h]
  | present src yes no =>
    cases h : s[src]? with
    | none => simp [successors,h,bind,Option.bind_eq_some] at ok
    | some v =>
      cases v <;> simp [successors,h,bind,Option.bind_eq_some] at ok
      all_goals obtain ⟨_,_,rfl⟩ := ok
      all_goals simp_all [dests]
  | query d yes no =>
    simp only [successors,bind,Option.bind_eq_some] at ok
    obtain ⟨_,_,heq⟩ := ok
    cases heq
    simpa [dests] using List.mem_map_of_mem (f := Fact.pc) member
  | compare op l r yes no =>
    rcases compareTargets_pc ok member with h | h <;> simp [dests,h]
  | createValue dst a v yes no destination =>
    simp only [successors,bind,Option.bind_eq_some] at ok
    obtain ⟨_,_,k,_,_,_,heq⟩ := ok
    cases heq
    simpa [dests] using List.mem_map_of_mem (f := Fact.pc) member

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

private def decodedDefinition (p : Program) (revOps : List Effect) (pc k : Nat) : Option Nat := do
  let ops ← if pc == p.blocks.length then pure revOps.reverse else (p.blocks[pc]?).map (·.ops)
  let op ← ops[k]?
  guard (match op with | .callLocal entry _ => !p.voidEntries.contains entry | .argumentInt _ | .readField .. | .loadMember .. | .testPointer .. | .loadRoot .. | .defineScalar _ => true | _ => false : Bool)
  return definitionBase p.blocks pc + k

private def projectionTy (name : String) (bits : Nat) : Option CInt.Ty := do
  guard ([16,32,64].contains bits)
  let rank ← match name with
    | "int" | "uint" => some 3
    | "long" | "ulong" => some 4
    | "llong" | "ullong" => some 5
    | _ => none
  return ⟨!name.startsWith "u",bits,rank⟩

private def typedFormals : List String → Option (List FormalArgument)
  | [] => some []
  | "int" :: tail => return none :: (← typedFormals tail)
  | kind :: n :: tail => do
    let use ← match kind with
      | "place" => some FormalUse.place
      | "shared" => some .shared
      | "nullable_shared" => some .nullableShared
      | "exclusive" => some .exclusive
      | _ => none
    return some (use,← natural n) :: (← typedFormals tail)
  | _ => none

private def typedArguments (p : Program) (ops : List Effect) : List String → Option (List CallArgument)
  | [] => some []
  | "int" :: pc :: idx :: tail => do
    return .scalar (← decodedDefinition p ops (← natural pc) (← natural idx)) :: (← typedArguments p ops tail)
  | "place" :: n :: tail => return .place (← natural n) :: (← typedArguments p ops tail)
  | _ => none

private def recordMember (pointerBits : Nat) (token : String) : Option RecordMember := do
  let [kind,bits,offset,alignment] := token.splitOn ":" | none
  let width ← natural bits
  let member : RecordMember := ⟨← natural offset,← natural alignment,.dataPointer⟩
  if kind == "ptr" then
    guard (width == pointerBits)
    return member
  if kind == "desc" then
    guard (width == pointerBits)
    return {member with kind := .descriptor}
  if kind == "own" then
    guard (width == pointerBits)
    return {member with kind := .owned}
  if kind == "fn" then
    guard (width == pointerBits)
    return {member with kind := .function}
  return {member with kind := .int (← projectionTy kind width)}

private def recordHeader (p : Program) (line : List String) : Option Program := do
  guard (p.slots.isEmpty && p.blocks.isEmpty && p.sharedFormal.isNone)
  match line with
  | "integer_record" :: recId :: bytes :: align :: intAlign :: offsets =>
    let sig ← p.scalarSignature
    guard (p.integerRecord.isNone && !offsets.isEmpty && offsets.length ≤ 128)
    let intAlignment ← natural intAlign
    let r := IntegerRecordLayout.uniform (← natural recId) (← natural bytes) (← natural align)
      intAlignment sig.result (← offsets.mapM natural)
    guard (intAlignment > 0 && r.valid)
    return {p with integerRecord := some r}
  | "typed_record" :: recId :: bytes :: align :: pointerWidth :: members =>
    guard (p.scalarSignature.isSome && p.integerRecord.isNone && !members.isEmpty && members.length ≤ 128)
    let pointerBits ← natural pointerWidth
    let r : IntegerRecordLayout := ⟨← natural recId,← natural bytes,← natural align,pointerBits,
      ← members.mapM (recordMember pointerBits)⟩
    guard r.valid
    return {p with integerRecord := some r}
  | ["allocator_alignment",via,guarantee] =>
    let a ← natural via
    let n ← natural guarantee
    guard ((p.integerRecord.isSome || p.localStorage) && n > 0 && (p.allocatorAlignments.lookup a).isNone)
    return {p with allocatorAlignments := p.allocatorAlignments ++ [(a,n)]}
  | _ => none

private def pointerInstruction (p : Program) (r : IntegerRecordLayout) (op slot recId ordinal : String)
    (tail : List String) : Option Effect := do
  let bitOffset :: rest := tail | none
  let member ← natural ordinal
  let m ← r.members[member]?
  let record ← natural recId
  let arg ← natural slot
  guard (record == r.declaration && (← sizeNumber bitOffset) == m.offset*8)
  match op,rest with
  | "store_descriptor",[storage,loc] =>
    let d ← natural storage
    guard (m.kind == .descriptor && location loc && (hasKind p arg .owner || hasKind p arg .loan) &&
      hasKind p d .allocator)
    return .storeDescriptor arg record member d
  | "load_descriptor",[storage,loc] =>
    let d ← natural storage
    guard (m.kind == .descriptor && location loc && hasKind p arg .loan && hasKind p d .allocator)
    return .loadDescriptor arg record member d
  | "store_pointer",[value,loc] =>
    guard (m.kind == .dataPointer && location loc && (hasKind p arg .owner || hasKind p arg .loan))
    let v ← match value with | "null" => some PointerValue.null | "nonnull" => some .nonnull | _ => none
    return .storePointer arg record member v
  | "test_pointer",[loc] =>
    guard (m.kind == .dataPointer && location loc && hasKind p arg .loan)
    return .testPointer arg record member
  | _,_ => none

private def recordInstruction (p : Program) (ops : List Effect) (line : List String) : Option Effect := do
  let r ← p.integerRecord
  match line with
  | op :: slot :: recId :: ordinal :: kind :: bits :: bitOffset :: tail =>
    if op == "store_pointer" || op == "test_pointer" || op == "store_descriptor" || op == "load_descriptor" then pointerInstruction p r op slot recId ordinal (kind :: bits :: bitOffset :: tail) else
    guard (op == "store_member" || op == "load_member")
    let [member,record,width,arg] ← [ordinal,recId,bits,slot].mapM natural | none
    let m ← r.members[member]?
    let place : ScalarPlace := ⟨record,member,← projectionTy kind width⟩
    guard (place.record == r.declaration && m.kind == .int place.ty && (← sizeNumber bitOffset) == m.offset*8)
    match op,tail with
    | "store_member",[block,index,loc] =>
      guard (location loc && (hasKind p arg .owner || hasKind p arg .loan))
      let [b,i] ← [block,index].mapM natural | none
      return .storeMember arg place (← decodedDefinition p ops b i)
    | "load_member",[loc] =>
      guard (location loc && hasKind p arg .loan)
      return .loadMember arg place
    | _,_ => none
  | op :: slot :: recId :: ordinal :: tail => pointerInstruction p r op slot recId ordinal tail
  | _ => none

-- `release_sized OWNER DESC member REC MEMBER TYPE BITS BITOFF OB OI @L`: the size
-- operand is the record's extent member; only the premised entry child.
private def decodeMemberRelease (p : Program) (ops : List Effect) (line : List String) : Option Effect := do
  let [_,owner,via,kw,rec,mem,ty,width,bitoff,ob,oi,loc] := line | none
  let [src,d,record,member,bits,offsetBits,block,index] ← [owner,via,rec,mem,width,bitoff,ob,oi].mapM natural | none
  let e ← p.entryRecord
  let c ← e.child
  let layout ← p.integerRecord
  let mty ← projectionTy ty bits
  let m ← layout.members[member]?
  guard (kw == "member" && !p.allocatorInstances.isEmpty && src == c.slot && hasKind p d .allocator &&
         location loc && record == layout.declaration && m.kind == .int mty && !mty.signed &&
         p.sizeBits == some mty.bits && offsetBits == m.offset * 8)
  let offset ← decodedDefinition p ops block index
  return .releaseMember src d record member offset

-- Exported-record construction headers, kept out of the main decoder match.
private def factoryHeader (p : Program) (line : List String) : Option Program := do
  guard (p.slots.isEmpty && p.blocks.isEmpty)
  match line.head? with
  | some "exit_record" =>
    let [_, root, inst, key, align] := line | none
    guard (p.shape.isSome && p.intent == .construct && !p.localStorage && p.exitRecord.isNone)
    return {p with exitRecord := some ⟨← natural root, ← natural inst, ← natural key, ← natural align, none, none⟩}
  | some "exit_descriptor" =>
    let [_, member, storage] := line | none
    let e ← p.exitRecord
    guard e.descriptor.isNone
    return {p with exitRecord := some {e with descriptor := some (← natural member, ← natural storage)}}
  | some "exit_child" =>
    let [_, child, cap] := line | none
    let e ← p.exitRecord
    guard e.child.isNone
    return {p with exitRecord := some {e with child := some (← natural child, ← natural cap)}}
  | some "token" =>
    let [_, slot, width] := line | none
    let t ← natural slot
    guard ((p.tokens.lookup t).isNone && (width == "32" || width == "64"))
    return {p with tokens := p.tokens ++ [(t, ← natural width)]}
  | some "designator" =>
    let [_, id, name] := line | none
    let n ← natural id
    guard (identifier name && (p.designators.lookup n).isNone && !(p.designators.any (·.2 == name)))
    return {p with designators := p.designators ++ [(n, name)]}
  | some "owned_extent" =>
    let [_, child, record, member] := line | none
    let c ← natural child
    guard !(p.ownedExtents.any (·.1 == c))
    return {p with ownedExtents := p.ownedExtents ++ [(c, ← natural record, ← natural member)]}
  | _ => none

-- Exported-record construction instructions, kept out of the main decoder match.
private def factoryExport (p : Program) (line : List String) : Option Exit := do
  let e ← p.exitRecord
  let [_, s, loc] := line | none
  let id ← natural s
  guard (id == e.root && location loc)
  return .exported id

private def factoryInstruction (p : Program) (line : List String) : Option Effect := do
  let e ← p.exitRecord
  match line.head? with
  | some "value_input" =>
    let [_, v, t, loc] := line | none
    let a ← natural v
    let b ← natural t
    guard (location loc && hasKind p a .extent && (p.tokens.lookup b).isSome)
    return .valueInput a b
  | some "value_set" =>
    let [_, v, src, loc] := line | none
    let a ← natural v
    let b ← natural src
    guard (location loc && hasKind p a .extent && a != b && (p.tokens.lookup b).isNone &&
           (hasKind p b .extent || (hasKind p b .symbol && (p.literals.lookup b).isSome)))
    return .valueSet a b
  | some op =>
    guard (op == "store_value" || op == "store_function")
    let [_, owner, rec, mem, bitoff, operand, loc] := line | none
    let r ← p.integerRecord
    let [arg,record,member,o] ← [owner,rec,mem,operand].mapM natural | none
    let m ← r.members[member]?
    guard (location loc && arg == e.root && hasKind p arg .owner && record == r.declaration &&
           (← sizeNumber bitoff) == m.offset * 8)
    if op == "store_value" then
      let sized : Bool := match m.kind with
        | .int ty => !ty.signed && p.sizeBits == some ty.bits
        | _ => false
      guard (hasKind p o .extent && sized)
      return .storeValue arg record member o
    guard (m.kind == .function && (p.designators.lookup o).isSome)
    return .storeFunction arg record member o
  | none => none

-- Record-provider value loads and stores (M2b), kept out of the main decoder match.
private def entryValueInstruction (p : Program) (line : List String) : Option Effect := do
  let e ← p.entryRecord
  let r ← p.integerRecord
  match line with
  | ["load_value", loan, rec, mem, bitoff, v, sym, loc] => do
    let [l,record,member,a,k] ← [loan,rec,mem,v,sym].mapM natural | none
    let m ← r.members[member]?
    guard (location loc && hasKind p l .loan && record == r.declaration &&
           (← sizeNumber bitoff) == m.offset * 8 && hasKind p a .extent && hasKind p k .symbol)
    return .loadValue a l record member k
  | ["value_set", v, src, loc] => do
    -- M2d: a record provider's reassigned scalar local (only with path facts).
    let [a,b] ← [v,src].mapM natural | none
    guard (location loc && p.factsSlot.isSome && hasKind p a .extent && hasKind p b .extent && a != b)
    return .valueSet a b
  | [op, v, a, b, d, loc] => do
    guard (location loc && (op == "value_add" || op == "value_sub" || op == "value_mul" || op == "value_div"))
    let [w,k] ← [v,d].mapM natural | none
    if op == "value_mul" || op == "value_div" then
      -- M2d: the second operand is the constant factor or divisor.
      let .const c ← factoryOperand b | none
      return .valueScale (op == "value_mul") w (← factoryOperand a) c k
    return .valueArith (op == "value_add") w (← factoryOperand a) (← factoryOperand b) k
  | ["copy_bytes", child, off, n, endv, src, loc] => do
    -- M5: memcpy(CHILD + OFF, SRC, N), END the checked OFF + N (validated by entryComposes).
    let [c,o,k,d,x] ← [child,off,n,endv,src].mapM natural | none
    guard (location loc && hasKind p c .owner && hasKind p o .extent && hasKind p k .extent && hasKind p d .extent)
    return .copyBytes c o k d x
  | ["store_value", owner, rec, mem, bitoff, v, loc] => do
    let [arg,record,member,a] ← [owner,rec,mem,v].mapM natural | none
    let m ← r.members[member]?
    guard (location loc && arg == e.root && hasKind p arg .owner && record == r.declaration &&
           (← sizeNumber bitoff) == m.offset * 8 && hasKind p a .extent)
    return .storeValue arg record member a
  | _ => none

-- The decoder state between lines. The decoder is a fold of `decodeLine` over the
-- rows, followed by whole-program validation (`finishProgram`). Each line kind
-- is decoded by its own helper; a helper that fails rejects the whole graph.
private structure DecodeState where
  p : Program
  inBlock : Bool
  ops : List Effect
  exported : Option Exit

-- `local_entry` / `formal_entry`: a local function entry and its formals.
private def decodeEntry (functionBoundary : Bool) (s : DecodeState) (line : List String) : Option Program := do
  let p := s.p
  let _ :: entry :: formals := line | none
  let pc ← natural entry
  guard (functionBoundary && !s.inBlock && p.slots.isEmpty && p.blocks.isEmpty && ((pc == 0) == (line.head? == some "formal_entry")) &&
         p.scalarSignature.isSome && p.sharedFormal.isNone && (p.localEntries.lookup pc).isNone)
  let isVoid := formals.head? == some "void"
  let signature ← match formals with
    | "void" :: "params" :: tail => typedFormals tail
    | "params" :: tail => typedFormals tail
    | old => (old.mapM natural).map fun slots => none :: slots.map (fun s => some (.place,s))
  return {p with localEntries := (pc,signature) :: p.localEntries,
                 voidEntries := if isVoid then pc :: p.voidEntries else p.voidEntries}

private def decodeConsumeChild (functionBoundary : Bool) (s : DecodeState) (line : List String) : Option Program := do
  let p := s.p
  let ["consume_child",entry,ordinal,r,m,slot,via] := line | none
  let [pc,o,record,member,child,descriptor] ← [entry,ordinal,r,m,slot,via].mapM natural | none
  guard (functionBoundary && !s.inBlock && p.slots.isEmpty && p.blocks.isEmpty &&
    (p.localEntries.lookup pc).isSome && p.consumedChildren.isEmpty)
  return {p with consumedChildren := [(pc,⟨o,⟨record,member⟩,child,descriptor⟩)]}

private def decodeCall (functionBoundary : Bool) (s : DecodeState) (line : List String) : Option Effect := do
  let p := s.p
  guard (functionBoundary && s.inBlock && s.exported.isNone && !p.localEntries.isEmpty)
  match line with
  | ["argument_int",loc] => guard (location loc); return .argumentInt 0
  | ["argument_int",ordinal,loc] => guard (location loc); return .argumentInt (← natural ordinal)
  | "call_local" :: entry :: "args" :: tail =>
    guard ((tail.getLast?).any location)
    return .callLocal (← natural entry) (← typedArguments p s.ops tail.dropLast)
  | "call_local" :: entry :: block :: idx :: tail =>
    guard ((tail.getLast?).any location)
    let [e,b,k] ← [entry,block,idx].mapM natural | none
    return .callLocal e (.scalar (← decodedDefinition p s.ops b k) ::
      (← tail.dropLast.mapM natural).map CallArgument.place)
  | _ => none

private def decodeRoot (functionBoundary : Bool) (s : DecodeState) (line : List String) : Option Effect := do
  let p := s.p
  guard (functionBoundary && s.inBlock && s.exported.isNone && p.localStorage && p.integerRecord.isNone)
  let op :: child :: parent :: recId :: index :: "int" :: bits :: alignment :: tail := line | none
  let sig ← p.scalarSignature
  let g ← p.shape
  let [slot,receiver,width,align,record,member] ← [child,parent,bits,alignment,recId,index].mapM natural | none
  let ty ← projectionTy "int" width
  let field : OwnedProjection := ⟨record,member⟩
  guard (hasKind p slot .owner && g.parent == receiver && g.children.contains slot &&
    ty == sig.result && align > 0 && (ty.bits/8) % align == 0)
  match op,tail with
  | "store_root",[pc,k,loc] => do
    guard (location loc)
    let [b,i] ← [pc,k].mapM natural | none
    pure (.storeRoot slot receiver field ty align (← decodedDefinition p s.ops b i))
  | "load_root",[loc] => do
    guard (location loc)
    pure (.loadRoot slot receiver field ty align)
  | _,_ => none

-- Program headers before the first block (other than `block` itself).
private def headerScalar (functionBoundary : Bool) (p : Program) (line : List String) : Option Program := do
  match line with
  | ["scalar_function",result,width] => do
    let bits ← natural width
    guard (functionBoundary && p.scalarSignature.isNone && p.slots.isEmpty && p.blocks.isEmpty &&
           [16,32,64].contains bits && (result == "int" || result == "void" || result == "pointer"))
    return {p with scalarSignature := some ⟨[],⟨true,bits,3⟩⟩, voidResult := result == "void",
                   pointerResult := result == "pointer"}
  | ["nullable_shared", param, slot, record, member, kind, width, offset, fallback] =>
    guard (functionBoundary && p.scalarSignature.isNone && p.slots.isEmpty && p.blocks.isEmpty)
    let [bits,r,m,a,sl] ← [width,record,member,param,slot].mapM natural | none
    let ty ← projectionTy kind bits
    let z ← fallback.toInt?
    guard (CInt.fits ty z)
    let place : ScalarPlace := ⟨r,m,ty⟩
    let formal : SharedFormal := ⟨a,sl,place,← sizeNumber offset,z⟩
    return {p with sharedFormal := some formal, scalarSignature := some ⟨[],ty⟩}
  | ["allocator_instance", descriptor] =>
    let d ← natural descriptor
    guard (functionBoundary && p.scalarSignature.isSome && p.sharedFormal.isNone && p.slots.isEmpty &&
           p.blocks.isEmpty && !p.allocatorInstances.contains d && p.allocatorInstances.length < 128)
    return {p with allocatorInstances := p.allocatorInstances ++ [d]}
  | ["size_bits", width] =>
    guard (p.sizeBits.isNone && p.slots.isEmpty && p.blocks.isEmpty && (width == "32" || width == "64"))
    return {p with sizeBits := some (← natural width)}
  | _ => none

private def headerEntry (p : Program) (line : List String) : Option Program := do
  match line with
  | ["entry_record", root, inst, key, align] => do
    guard (p.shape.isSome && p.intent == .drop && p.entryRecord.isNone && p.slots.isEmpty && p.blocks.isEmpty)
    let [r,i,k,a] ← [root,inst,key,align].mapM natural | none
    return {p with entryRecord := some {root := r, inst := i, key := k, alignment := a}}
  | ["entry_descriptor", member, storage] => do
    let e ← p.entryRecord
    guard (e.descriptor.isNone && p.slots.isEmpty && p.blocks.isEmpty)
    let [m,st] ← [member,storage].mapM natural | none
    return {p with entryRecord := some {e with descriptor := some (m, st)}}
  | ["entry_child", child, cap, mode] => do
    let e ← p.entryRecord
    guard (e.child.isNone && p.slots.isEmpty && p.blocks.isEmpty && (mode == "live" || mode == "nullable"))
    let [c,k] ← [child,cap].mapM natural | none
    return {p with entryRecord := some {e with child := some ⟨c, k, mode == "nullable"⟩}}
  | ["receiver", mode] => do
    guard (p.borrowShape && p.receiver.isNone && p.entryRecord.isSome && p.slots.isEmpty && p.blocks.isEmpty &&
           (mode == "shared" || mode == "exclusive"))
    return {p with receiver := some (if mode == "shared" then .shared else .exclusive)}
  | ["entry_root_nullable"] => do
    guard (p.receiver.isSome && !p.entryRootNullable && p.slots.isEmpty && p.blocks.isEmpty)
    return {p with entryRootNullable := true}
  | ["entry_scalar", member, symbol] => do
    let e ← p.entryRecord
    guard (p.slots.isEmpty && p.blocks.isEmpty)
    let [m,k] ← [member,symbol].mapM natural | none
    guard (e.scalars.all fun (m',k') => m' != m && k' != k)
    return {p with entryRecord := some {e with scalars := e.scalars ++ [(m,k)]}}
  | ["entry_relation", "le", a, b] => do
    let e ← p.entryRecord
    guard (p.slots.isEmpty && p.blocks.isEmpty)
    let [x,y] ← [a,b].mapM natural | none
    return {p with entryRecord := some {e with relations := e.relations ++ [.le x y]}}
  | ["entry_relation", "le_if_positive", c, a, b] => do
    let e ← p.entryRecord
    guard (p.slots.isEmpty && p.blocks.isEmpty)
    let [z,x,y] ← [c,a,b].mapM natural | none
    return {p with entryRecord := some {e with relations := e.relations ++ [.leIfPositive z x y]}}
  | ["exit_relation", "le", a, b] => do
    let e ← p.entryRecord
    guard (p.slots.isEmpty && p.blocks.isEmpty)
    let [x,y] ← [a,b].mapM natural | none
    return {p with entryRecord := some {e with exitRelations := e.exitRelations ++ [.le x y]}}
  | ["exit_relation", "le_if_positive", c, a, b] => do
    let e ← p.entryRecord
    guard (p.slots.isEmpty && p.blocks.isEmpty)
    let [z,x,y] ← [c,a,b].mapM natural | none
    return {p with entryRecord := some {e with exitRelations := e.exitRelations ++ [.leIfPositive z x y]}}
  | ["entry_initialized", member] => do
    let e ← p.entryRecord
    guard (p.slots.isEmpty && p.blocks.isEmpty && e.initialized.isNone && e.child.isSome)
    return {p with entryRecord := some {e with initialized := some (← natural member)}}
  | ["resize_preserves_prefix"] => do
    let e ← p.entryRecord
    guard (p.slots.isEmpty && p.blocks.isEmpty && !e.prefixPreserved)
    return {p with entryRecord := some {e with prefixPreserved := true}}
  | ["source_region", src, len] => do
    guard (p.entryRecord.isSome && p.slots.isEmpty && p.blocks.isEmpty)
    let [a,b] ← [src,len].mapM natural | none
    guard (p.providerInputs.contains (a, "byte_source") && p.providerInputs.contains (b, "size") &&
           (p.sourceRegions.lookup a).isNone)
    return {p with sourceRegions := p.sourceRegions ++ [(a,b)]}
  | ["source_disjoint", src] => do
    guard (p.entryRecord.isSome && p.slots.isEmpty && p.blocks.isEmpty)
    let a ← natural src
    guard (p.providerInputs.contains (a, "byte_source") && !p.sourceDisjoint.contains a)
    return {p with sourceDisjoint := p.sourceDisjoint ++ [a]}
  | ["source_unshared", src] => do
    guard (p.entryRecord.isSome && p.slots.isEmpty && p.blocks.isEmpty)
    let a ← natural src
    guard (p.providerInputs.contains (a, "byte_source") && !p.sourceUnshared.contains a)
    return {p with sourceUnshared := p.sourceUnshared ++ [a]}
  | ["path_facts", slot] => do
    guard (p.entryRecord.isSome && p.factsSlot.isNone && p.slots.isEmpty && p.blocks.isEmpty)
    return {p with factsSlot := some (← natural slot)}
  | ["input_value", ordinal, scalarLocal, symbol] => do
    guard (p.entryRecord.isSome && p.slots.isEmpty && p.blocks.isEmpty)
    let [o,v,k] ← [ordinal,scalarLocal,symbol].mapM natural | none
    guard (p.providerInputs.contains (o, "size") && p.inputValues.all fun (o',_,_) => o' != o)
    return {p with inputValues := p.inputValues ++ [(o,v,k)]}
  | ["provider_input", ordinal, kind] => do
    guard (p.entryRecord.isSome && p.slots.isEmpty && p.blocks.isEmpty && (kind == "size" || kind == "byte_source"))
    let n ← natural ordinal
    guard (n == p.providerInputs.length + 1)
    return {p with providerInputs := p.providerInputs ++ [(n, kind)]}
  | _ => none


private def interfaceSlot (s : String) : Option (Nat × Nat) :=
  match s.splitOn ":" with
  | [o, d] => do return (← natural o, ← natural d)
  | _ => none

private def headerInterface (p : Program) (line : List String) : Option Program := do
  guard (p.slots.isEmpty && p.blocks.isEmpty)
  match line with
  | ["interface_table", off, size] =>
    let l ← p.integerRecord
    guard p.interfaceTable.isNone
    let o ← natural off
    let n ← natural size
    guard (n > 0 && o + n ≤ l.bytes)
    return {p with interfaceTable := some (o, n)}
  | "entry_interface" :: slots =>
    let (o, n) ← p.interfaceTable
    let l ← p.integerRecord
    guard (p.entryRecord.isSome && p.entryInterface.isNone && !slots.isEmpty && slots.length ≤ 64)
    let ss ← slots.mapM interfaceSlot
    guard (tiles o n (l.pointerBits / 8) ss)
    return {p with entryInterface := some ss}
  | _ => none

private def headerLists (p : Program) (line : List String) : Option Program := do
  match line with
  | ["first_member", origin, member, interface, "0"] =>
    guard (p.shape.isSome && p.firstMember.isNone && p.slots.isEmpty && p.blocks.isEmpty &&
           identifier origin && identifier member && identifier interface &&
           origin != interface)
    return {p with firstMember := some (origin,member,interface)}
  | ["initialized_through", ownerSlot, field] =>
    guard (p.initializedThrough.length < 128 && p.shape.isSome && p.intent == .construct && p.slots.isEmpty && p.blocks.isEmpty)
    let [o,f] ← [ownerSlot,field].mapM natural | none
    return {p with initializedThrough := p.initializedThrough ++ [(o, f)]}
  | ["resize_size", pc, field] =>
    guard (p.resizeSizes.length < 128 && p.slots.isEmpty && p.blocks.isEmpty)
    let [b,f] ← [pc,field].mapM natural | none
    return {p with resizeSizes := p.resizeSizes ++ [(b, f)]}
  | ["view_index", view, field] =>
    guard (p.viewIndices.length < 128 && p.slots.isEmpty && p.blocks.isEmpty)
    let [v,f] ← [view,field].mapM natural | none
    return {p with viewIndices := p.viewIndices ++ [(v, f)]}
  | ["metadata_result", field, key] =>
    guard (p.metadataResults.length < 128 && p.shape.isSome && p.intent == .construct && p.slots.isEmpty && p.blocks.isEmpty)
    let [f,k] ← [field,key].mapM natural | none
    return {p with metadataResults := p.metadataResults ++ [(f, k)]}
  | ["prefix_result", ownerSlot, key, required] =>
    guard (p.shape.isSome && p.intent == .construct && p.slots.isEmpty && p.blocks.isEmpty)
    let [o,k] ← [ownerSlot,key].mapM natural | none
    return {p with prefixes := p.prefixes ++ [(o, k, ← sizeNumber required)]}
  | ["extent_literal", k, n] =>
    guard (p.slots.isEmpty && p.blocks.isEmpty)
    return {p with literals := p.literals ++ [(← natural k, ← sizeNumber n)]}
  | ["view_range", v, o, l, mode] =>
    guard (p.slots.isEmpty && p.blocks.isEmpty && (mode == "exclusive" || mode == "shared"))
    let w : Window := ⟨← sizeNumber o, ← sizeNumber l, if mode == "shared" then .shared else .exclusive⟩
    return {p with windows := p.windows ++ [(← natural v, w)]}
  | ["owned_field", child, record, member] =>
    guard (p.shape.isSome && (p.localStorage || p.intent == .drop || p.intent == .construct) &&
           p.slots.isEmpty && p.blocks.isEmpty && p.ownedProjections.length < 128)
    let [r,m,slot] ← [record,member,child].mapM natural | none
    let field : OwnedProjection := ⟨r, m⟩
    guard (p.ownedProjections.all fun (other,dst) => other.record == field.record && other != field && dst != slot)
    return {p with ownedProjections := (field,slot) :: p.ownedProjections}
  | _ => none

private def headerShape (p : Program) (op root via : String) (cs : List String) : Option Program := do
  if op == "aggregate_storage" || op == "aggregate_result" || op == "aggregate_mut" || op == "aggregate_drop" ||
     op == "aggregate_borrow" then
    guard (p.shape.isNone && p.projection.isNone && p.slots.isEmpty && p.blocks.isEmpty && !cs.isEmpty)
    let intent := if op == "aggregate_result" || op == "aggregate_storage" then .construct else if op == "aggregate_mut" then .mutate else .drop
    return {p with shape := some ⟨← natural root, ← family via, ← cs.mapM natural⟩, intent := intent,
                   localStorage := op == "aggregate_storage", borrowShape := op == "aggregate_borrow"}
  else if op == "interface_result" then
    let [interface] := cs | none
    guard (p.shape.isNone && p.projection.isNone && p.slots.isEmpty && p.blocks.isEmpty &&
           identifier root && identifier via && identifier interface && root != interface)
    return {p with projection := some (root,via,interface)}
  else if op == "extent_relation" then
    let [initial] := cs | none
    guard (p.shape.isSome && p.slots.isEmpty && p.blocks.isEmpty)
    let [c,m,i] ← [root,via,initial].mapM natural | none
    return {p with relations := p.relations ++ [⟨c, m, i⟩]}
  else if op == "slot" && cs.isEmpty then
    guard (p.blocks.isEmpty && p.slots.length < 128 && (← natural root) == p.slots.length)
    return {p with slots := p.slots ++ [← parseKind via]}
  else none

-- Every line before the first block that is not handled by a dedicated header decoder.
private def decodeHeader (functionBoundary : Bool) (s : DecodeState) (line : List String) : Option DecodeState := do
  let p := s.p
  match line with
  | ["block",n] =>
    guard (p.blocks.length < 8192 && (← natural n) == p.blocks.length)
    return {s with inBlock := true, ops := [], exported := none}
  | _ =>
    let head := line.head?
    let p' ← if head == some "scalar_function" || head == some "nullable_shared" ||
                 head == some "allocator_instance" || head == some "size_bits" then headerScalar functionBoundary p line
      else if head == some "entry_record" || head == some "entry_descriptor" || head == some "entry_child" ||
              head == some "receiver" || head == some "entry_root_nullable" || head == some "provider_input" ||
              head == some "entry_scalar" ||
              head == some "entry_relation" || head == some "path_facts" || head == some "input_value" ||
              head == some "exit_relation" || head == some "entry_initialized" ||
              head == some "resize_preserves_prefix" || head == some "source_region" ||
              head == some "source_disjoint" || head == some "source_unshared" then
        headerEntry p line
      else if head == some "interface_table" || head == some "entry_interface" then headerInterface p line
      else if head == some "first_member" || head == some "initialized_through" || head == some "resize_size" ||
              head == some "view_index" || head == some "metadata_result" || head == some "prefix_result" ||
              head == some "extent_literal" || head == some "view_range" || head == some "owned_field" then
        headerLists p line
      else match line with
        | op :: root :: via :: cs => headerShape p op root via cs
        | _ => none
    return {s with p := p'}

private def closeBlock (s : DecodeState) (t : Term) : DecodeState :=
  {s with p := {s.p with blocks := s.p.blocks ++ [⟨s.ops.reverse,t⟩]}, inBlock := false}

private def decodeBranchValue (functionBoundary : Bool) (s : DecodeState) (line : List String) : Option DecodeState := do
  let p := s.p
  let [_,pc,k,yes,no] := line | none
  guard (functionBoundary && s.exported.isNone && !p.localEntries.isEmpty && p.sharedFormal.isNone)
  let [b,i,y,n] ← [pc,k,yes,no].mapM natural | none
  let id ← decodedDefinition p s.ops b i
  return closeBlock s (.branchValue id y n)

private def decodeReturn (s : DecodeState) (line : List String) : Option DecodeState := do
  let p := s.p
  let sig ← p.scalarSignature
  guard (s.exported.isNone && !p.voidResult)
  let expr ← match line with
    | ["return_int", literal] => do
      let z ← literal.toInt?
      guard (CInt.fits sig.result z)
      pure (CInt.Expr.literal sig.result z)
    | ["return_value", definingBlock, index] => do
      let [pc,k] ← [definingBlock,index].mapM natural | none
      let id ← decodedDefinition p s.ops pc k
      pure (.input sig.result (sig.parameters.length + id))
    | _ => none
  return closeBlock s (.ret (.scalar expr))

-- An owned record field named by an acquisition must agree with the declared projections.
private def projectAcquisition (p : Program) (t : Term) : Option Program := do
  let projected := match t with
    | .createSized slot _ _ _ _ (some (_,field)) | .createValue slot _ _ _ _ (some (_,field)) => some (slot,field)
    | _ => none
  let some (slot,field) := projected | return p
  guard (p.ownedProjections.all fun (other,dst) =>
    other.record == field.record && ((other == field) == (dst == slot)))
  -- Owned record fields are declared up front; an acquisition cannot add one.
  guard (p.integerRecord.isNone || p.ownedProjections.contains (field,slot))
  return if !(p.ownedProjections.contains (field,slot)) then {p with ownedProjections := (field,slot)::p.ownedProjections} else p

private def decodeTermLine (s : DecodeState) (term : Term) : Option DecodeState := do
  guard (allowedTerm s.p term)
  let t ← match term,s.exported with
    | .ret _, some e => pure (.ret e)
    | _, none => pure term
    | _, _ => none
  let p ← projectAcquisition s.p t
  let ops ← match p.resizeSizes.lookup p.blocks.length with
    | some field => do
      let .resize _ _ _ key _ _ _ := t | none
      pure (.checkMetadata field key :: s.ops)
    | none => pure s.ops
  return closeBlock {s with p := p, ops := ops} t

-- Effects in a block that have no dedicated decoder.
private def decodeScalarEffect (functionBoundary : Bool) (s : DecodeState) (line : List String) : Option Effect := do
  let p := s.p
  match line with
  | ["not_equal_int",ab,ai,bb,bi,loc] => do
    let sig ← p.scalarSignature
    guard (functionBoundary && p.sharedFormal.isNone && location loc)
    let [x,y,z,w] ← [ab,ai,bb,bi].mapM natural | none
    let a ← decodedDefinition p s.ops x y
    let b ← decodedDefinition p s.ops z w
    return .defineScalar (.two .ne sig.result (.input sig.result a) (.input sig.result b))
  | ["define_int",literal,loc] => do
    let signature ← p.scalarSignature
    let value ← literal.toInt?
    guard (location loc && CInt.fits signature.result value)
    return .defineScalar (.literal signature.result value)
  | ["read_field", slot, record, member, kind, width, offset, loc] =>
    let f ← p.sharedFormal
    let [arg,r,m,bits] ← [slot,record,member,width].mapM natural | none
    let field : ScalarPlace := ⟨r, m, ← projectionTy kind bits⟩
    guard (location loc && hasKind p arg .loan && arg = f.slot && field = f.field &&
      (← sizeNumber offset) = f.offsetBits)
    return .readField arg field
  | _ => none

private def decodeAllocatorEffect (functionBoundary : Bool) (s : DecodeState) (line : List String) : Option Effect := do
  let p := s.p
  match line with
  | ["destroy_sized_value",owner,via,block,index,loc] => do
    let [src,allocator,b,i] ← [owner,via,block,index].mapM natural | none
    guard (p.scalarSignature.isSome && hasKind p src .owner && hasKind p allocator .allocator &&
           location loc && p.sizeBits.isSome && !p.literals.isEmpty)
    let id ← decodedDefinition p s.ops b i
    return .destroySized src allocator id
  | ["release_sized",owner,via,sb,si,ob,oi,loc] => do
    let [src,d,x,y,z,w] ← [owner,via,sb,si,ob,oi].mapM natural | none
    guard (functionBoundary && !p.allocatorInstances.isEmpty && hasKind p src .owner &&
           hasKind p d .allocator && location loc && p.sizeBits.isSome && !p.literals.isEmpty)
    let size ← decodedDefinition p s.ops x y
    let offset ← decodedDefinition p s.ops z w
    return .releaseSized src d size offset
  | ["allocator_copy",a,b,loc] => do
    let [src,dst] ← [a,b].mapM natural | none
    guard (functionBoundary && !p.allocatorInstances.isEmpty && src != dst && location loc &&
           hasKind p src .allocator && hasKind p dst .allocator)
    return .allocatorCopy src dst
  | ["allocator_require",a,b,loc] => do
    let [d,i] ← [a,b].mapM natural | none
    guard (functionBoundary && p.allocatorInstances.contains i && location loc &&
           hasKind p d .allocator && hasKind p i .allocator)
    return .allocatorRequire d i
  | ["allocator_invalidate",a,loc] => do
    let d ← natural a
    guard (functionBoundary && !p.allocatorInstances.isEmpty && location loc && hasKind p d .allocator)
    return .allocatorInvalidate d
  | _ => none

private def decodeExport (s : DecodeState) (line : List String) : Option Exit := do
  let p := s.p
  match line with
  | ["export_null",loc] =>
    guard (!p.localStorage && (p.shape.isSome || p.projection.isSome) && p.intent == .construct && location loc)
    return .null
  | ["export",x,loc] =>
    let id ← natural x
    guard (p.projection.isSome && hasKind p id .owner && location loc)
    return .projected id none
  | ["export_with",x,a,loc] =>
    let [id,via] ← [x,a].mapM natural | none
    guard (p.projection.isSome && hasKind p id .owner && hasKind p via .allocator && location loc)
    return .projected id (some via)
  | ["export_aggregate",x,loc] =>
    let id ← natural x
    guard (!p.localStorage && p.shape.any (·.parent == id) && p.intent != .drop && location loc)
    return .package id
  | _ => none

private def pushOp (s : DecodeState) (op : Effect) : DecodeState := {s with ops := op :: s.ops}

private def decodeBlockLine (functionBoundary : Bool) (s : DecodeState) (line : List String) : Option DecodeState := do
  guard s.exported.isNone
  let head := line.head?
  if head == some "not_equal_int" || head == some "define_int" || head == some "read_field" then
    pushOp s <$> decodeScalarEffect functionBoundary s line
  else if head == some "destroy_sized_value" || head == some "release_sized" || head == some "allocator_copy" ||
          head == some "allocator_require" || head == some "allocator_invalidate" then
    pushOp s <$> decodeAllocatorEffect functionBoundary s line
  else if head == some "export_null" || head == some "export" || head == some "export_with" ||
          head == some "export_aggregate" then
    (fun e => {s with exported := some e}) <$> decodeExport s line
  else do
    let subject ← parseEffect s.p line
    guard (allowedEffect s.p subject)
    return pushOp s subject

private def decodeLine (functionBoundary : Bool) (s : DecodeState) (line : List String) : Option DecodeState :=
  let head := line.head?
  if head == some "local_entry" || head == some "formal_entry" then
    (fun p => {s with p := p}) <$> decodeEntry functionBoundary s line
  else if head == some "consume_child" then
    (fun p => {s with p := p}) <$> decodeConsumeChild functionBoundary s line
  else if head == some "call_local" || head == some "argument_int" then
    pushOp s <$> decodeCall functionBoundary s line
  else if head == some "integer_record" || head == some "typed_record" || head == some "allocator_alignment" then
    if functionBoundary && !s.inBlock then (fun p => {s with p := p}) <$> recordHeader s.p line else none
  else if !s.inBlock && (head == some "exit_record" || head == some "exit_descriptor" ||
      head == some "exit_child" || head == some "token" || head == some "owned_extent" ||
      head == some "designator") then
    (fun p => {s with p := p}) <$> factoryHeader s.p line
  else if s.inBlock && head == some "export_record" then
    if s.exported.isNone then (fun e => {s with exported := some e}) <$> factoryExport s.p line else none
  else if s.inBlock && (head == some "load_value" || head == some "value_add" || head == some "value_sub" ||
      head == some "value_mul" || head == some "value_div" || head == some "copy_bytes" ||
      ((head == some "store_value" || head == some "value_set") && s.p.entryRecord.isSome)) then
    pushOp s <$> entryValueInstruction s.p line
  else if s.inBlock && (head == some "value_input" || head == some "value_set" ||
      head == some "store_value" || head == some "store_function") then
    if s.exported.isNone then pushOp s <$> factoryInstruction s.p line else none
  else if head == some "store_root" || head == some "load_root" then
    pushOp s <$> decodeRoot functionBoundary s line
  else if head == some "store_member" || head == some "load_member" ||
      head == some "store_pointer" || head == some "test_pointer" ||
      head == some "store_descriptor" || head == some "load_descriptor" then
    if functionBoundary && s.inBlock && s.exported.isNone then pushOp s <$> recordInstruction s.p s.ops line else none
  else if !s.inBlock then
    decodeHeader functionBoundary s line
  else if head == some "branch_value" then
    decodeBranchValue functionBoundary s line
  else if head == some "return_int" || head == some "return_value" then
    decodeReturn s line
  else if let some term := (if head == some "query" || head == some "compare_branch"
      then factoryTerm s.p line else parseTerm s.p line) then
    decodeTermLine s term
  else if head == some "release_sized" && line.length == 12 then
    if s.exported.isNone && functionBoundary then pushOp s <$> decodeMemberRelease s.p s.ops line else none
  else
    decodeBlockLine functionBoundary s line

-- Whole-program conditions, checked once every line is decoded.
private def finishStructure (p : Program) : Bool :=
  !p.blocks.isEmpty && p.blocks.all (fun b => (dests b.term).all (· < p.blocks.length)) &&
  (p.allocatorInstances.isEmpty || instanceProfile p) && entryComposes p && exportComposes p &&
  -- M3: a child resize only in an exclusive borrowed receiver (its premises checked by entryComposes).
  (!(p.blocks.any fun b => match b.term with | .resizeChild .. => true | _ => false) ||
    (p.receiver == some .exclusive && p.entryRecord.isSome)) &&
  (p.exitRecord.isNone || p.blocks.zipIdx.all fun (b,pc) => (dests b.term).all (pc < ·)) &&
  (!p.localStorage ||
    (p.intent == .construct && p.relations.isEmpty && p.prefixes.isEmpty &&
      p.metadataResults.isEmpty && p.initializedThrough.isEmpty && p.resizeSizes.isEmpty &&
      p.firstMember.isNone && p.projection.isNone && p.sharedFormal.isNone &&
      (p.integerRecord.isNone || (!p.allocatorInstances.isEmpty && ownedFieldsCompose p))))

private def finishOwned (p : Program) : Bool :=
  p.ownedProjections.isEmpty ||
  match p.shape with
  | none => false
  | some g =>
    (p.scalarSignature.isNone || p.localStorage || p.entryRecord.isSome || p.exitRecord.isSome) && (p.localEntries.isEmpty ||
      (p.localStorage && p.localEntries.all (fun e => e.1 > 0 && (p.consumedChildren.lookup e.1).isSome))) && p.blocks.zipIdx.all
      fun (b,pc) => (dests b.term).all (pc < ·) &&
        (b.ops.all fun op => match op with
          | .destroy _ (some _) | .borrow .. | .finish _ => true
          | .defineScalar .. => p.localStorage || p.entryRecord.isSome || p.exitRecord.isSome
          | .callLocal .. | .storeRoot .. | .loadRoot .. => p.localStorage
          -- Owned record fields: the invocation filter admits these individually.
          | _ => (p.localStorage || p.entryRecord.isSome || p.exitRecord.isSome) && p.integerRecord.isSome) &&
        match b.term with
        | .create .. | .replace .. | .resize .. => false
        | .createSized dst _ _ _ _ none | .createValue dst _ _ _ _ none => !g.children.contains dst
        | _ => true

private def finishExports (p : Program) : Bool :=
  let exports := p.blocks.filterMap fun b => match b.term with
    | .ret (.projected _ via) => some via
    | _ => none
  exports.all fun via => exports.head? == some via

private def finishShape (p : Program) : Bool :=
  match p.shape with
  | none => true
  | some g =>
    decide (members g).Nodup && (members g).all (fun id => hasKind p id .owner) &&
    g.allocator.all (fun id => hasKind p id .allocator) &&
    decide p.initializedThrough.Nodup &&
    p.initializedThrough.all (fun (i,m) => g.children.contains i &&
      p.prefixes.any (·.1 == i) && hasKind p m .extent && !p.relations.any (·.metadata == m)) &&
    decide (p.metadataResults.map Prod.fst).Nodup &&
    p.metadataResults.all (fun (i,k) => hasKind p i .extent && hasKind p k .symbol &&
      (p.literals.lookup k).isSome && !p.relations.any (·.metadata == i)) &&
    decide (p.prefixes.map Prod.fst).Nodup &&
    p.prefixes.all (fun (i,k,n) => (members g).contains i && hasKind p k .symbol &&
      (p.literals.lookup k).any (fun bytes => bytes > 0 && n ≤ bytes)) &&
    decide (p.relations.map (·.child)).Nodup && decide (p.relations.map (·.metadata)).Nodup &&
    p.relations.all fun r => g.children.contains r.child && hasKind p r.metadata .extent &&
      hasKind p r.initialToken .symbol &&
      (p.intent != .construct || p.prefixes.any (fun (i,k,_) => i == r.child && k == r.initialToken))

private def finishWindows (p : Program) : Bool :=
  (p.literals.isEmpty && p.windows.isEmpty) ||
  match p.sizeBits with
  | none => false
  | some width =>
    let lim := 2 ^ width
    decide (p.literals.map Prod.fst).Nodup && decide (p.windows.map Prod.fst).Nodup &&
    p.literals.all (fun (i,n) => hasKind p i .symbol && n < lim) &&
    p.windows.all (fun (i,w) => hasKind p i .view && w.bytes > 0 && CInt.within w.offset w.bytes (lim - 1))

private def finishIndices (p : Program) : Bool :=
  decide (p.resizeSizes.map Prod.fst).Nodup &&
  p.resizeSizes.all (fun (pc,m) => pc < p.blocks.length && hasKind p m .extent &&
    (p.shape.isNone || declaredMetadata p m)) &&
  decide (p.viewIndices.map Prod.fst).Nodup &&
  p.viewIndices.all (fun (v,m) => hasKind p v .view && hasKind p m .extent &&
    (p.windows.lookup v).isSome && (p.shape.isNone || independentMetadata p m)) &&
  p.slots.zipIdx.all fun (k,i) => k != .view || (p.windows.lookup i).isSome

private def parseProgramCore (source : String) (functionBoundary := false) : Option Program := do
  let ["crust-ir","1"] :: lines ← rows source | none
  let s ← lines.foldlM (decodeLine functionBoundary) ⟨{slots := [], shape := none, blocks := []}, false, [], none⟩
  guard (!s.inBlock && finishStructure s.p && finishOwned s.p && finishExports s.p &&
         finishShape s.p && finishWindows s.p && finishIndices s.p)
  return s.p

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
  | .designates i => s!"d{i}"
  | .range lo hi => s!"r{lo}:{hi}" | .value k => s!"l{k}" | .facts rows => s!"f{rows.length}"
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

-- Bind conditional primitive policy even when one input-state case is unreachable.
def resizeHeader (p : Program) : List (List String) :=
  p.blocks.zipIdx.filterMap fun (b,pc) => match b.term with
    | .resize c t a k failure yes no => some ["resize_effect",toString pc,toString c,toString t,
        toString a,toString k,if failure = .consume then "consume" else "preserve",toString yes,toString no]
    | _ => none

def metadataHeader (p : Program) : List (List String) :=
  (p.metadataResults.map fun (field,key) => ["metadata_result",toString field,toString key]) ++
  (p.viewIndices.map fun (view,field) => ["view_index",toString view,toString field]) ++
  (p.resizeSizes.map fun (pc,field) => ["resize_size",toString pc,toString field]) ++
  (p.initializedThrough.map fun (ownerSlot,field) => ["initialized_through",toString ownerSlot,toString field])

def witnessHeader (p : Program) := layoutHeader p ++ metadataHeader p ++ arithmeticHeader p ++ resizeHeader p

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


end CInt

-- Both components of a supplied program use precisely this retained-edge list.
def maskedTargets (mask : String) (yes no : α) : List α :=
  (if mask == "false" then [] else [yes]) ++ (if mask == "true" then [] else [no])

namespace GraphArithmetic
open CInt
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
  rooms : List (Nat × Nat × Nat) := [] -- child, offset field, required bytes
  initializedFields : List (Nat × Nat) := []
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
           (g.expected.lookup f).isNone && !g.results.any (·.2.1 == f) &&
           (!(g.rooms.any (·.2.1 == f) || g.initializedFields.any (·.2 == f)) || t == g.size))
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
  | ["scalar_room",child,field,width] => do
    let c ← natural child
    let f ← natural field
    let w ← natural width
    guard (p.intent == .construct && (g.results.lookup c).isSome && p.shape.any (·.children.contains c) &&
           f < 128 && w ≤ 2^20 && g.rooms.length < 128 &&
           !g.rooms.any (fun (ch,k,_) => ch == c && k == f) &&
           (g.expected.lookup f).all (fun (t,_) => t == g.size))
    return {g with rooms := (c,f,w) :: g.rooms}
  | ["scalar_initialized",child,field] => do
    let c ← natural child
    let f ← natural field
    guard (p.intent == .construct && (g.results.lookup c).any (·.2 == 1) &&
           f < 128 && g.initializedFields.length < 128 && !(g.initializedFields.lookup c).isSome &&
           (g.expected.lookup f).all (fun (t,_) => t == g.size))
    return {g with initializedFields := (c,f) :: g.initializedFields}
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
  case h_6 => obtain ⟨_,_,_,_,_,_,_,_,rfl⟩ := accepted; exact old
  case h_7 => obtain ⟨_,_,_,_,_,_,rfl⟩ := accepted; exact old
  case h_8 => contradiction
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

-- Captured prefix endpoints are value identities within an allocation's lifetime.
private def setAt (table : Slot → α) (slot : Slot) (v : α) (atSlot : Slot) : α :=
  if atSlot = slot then v else table atSlot

private def moveAt (zero : α) (table : Slot → α) (src dst : Slot) :=
  setAt (setAt table src zero) dst (table src)

private structure Snapshot where
  store : Store
  -- Byte-request terms follow live allocations across moves. Field-write
  -- terms are meaningful only within the present root allocation's lifetime.
  sizes : List (Slot × Nat) := []
  fields : List (Nat × Nat) := []
  initialized : Slot → Option Nat := fun _ => none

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
  derived : expr g ctx id = some row
  valid : ∀ env, Holds ctx env → concreteExpr g env id = some ⟨g.size,value row env⟩

private def sizeTerm (g : Graph) (ctx : Context) (id : Nat) : Option (SizeTerm g ctx id) := do
  let ⟨r,h⟩ ← observe (expr g ctx id)
  if ty : (g.terms[id]?).map (·.ty) = some g.size then
    return ⟨r,h,fun env ok => by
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
  | .branchValue .. | .resize .. | .createSized .. | .impossible | .query .. | .compare .. | .createValue ..
  | .resizeChild .. | .dispatch .. | .call .. | .callNullable .. => False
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
  | .branchValue .. | .resize .. | .createSized .. | .impossible | .query .. | .compare .. | .createValue ..
  | .resizeChild .. | .dispatch .. | .call .. | .callNullable .. => none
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
  if g.results.any (·.2.1 == field) || g.rooms.any (·.2.1 == field) || g.initializedFields.any (·.2 == field) then some g.size else (g.expected.lookup field).map Prod.fst

-- This inequality is a proof obligation over already evaluated values. It
-- introduces no C addition and needs no wrapping endpoint computation.
private def roomOK (ctx : Context) (offset extent : Row) (width : Nat) : Bool :=
  !offset.isEmpty && offset.length == extent.length &&
  entails ctx (offset.map Neg.neg) &&
  entails ctx (adjust (combine 1 offset (-1) extent) width)

theorem roomOK_sound (checked : roomOK ctx offset extent width = true)
    (sat : Holds ctx env) :
    0 ≤ value offset env ∧ value offset env + (width:Int) ≤ value extent env := by
  obtain ⟨t,hi⟩ := Bool.and_eq_true_iff.mp checked
  obtain ⟨u,lo⟩ := Bool.and_eq_true_iff.mp t
  obtain ⟨nonempty,length⟩ := Bool.and_eq_true_iff.mp u
  have non : offset ≠ [] := by simpa using nonempty
  have dims : offset.length = extent.length := by simpa using length
  have diff : combine 1 offset (-1) extent ≠ [] := by
    intro z
    have := congrArg List.length z
    simp [combine,dims] at this
    simp_all
  have low := entails_sound (by simpa using non : offset.map Neg.neg ≠ []) lo sat
  have positive : adjust (combine 1 offset (-1) extent) width ≠ [] := by
    cases row : combine 1 offset (-1) extent with
    | nil => exact False.elim (diff row)
    | cons => simp [adjust]
  have high := entails_sound positive hi sat
  rw [adjusted_value diff] at high
  simp [value,dot_neg,dot_combine _ _ _ _ _ dims] at low high ⊢
  omega

-- Compare concrete expressions through affine path entailment only. A
-- one-byte store can either preserve an existing prefix or extend it at its
-- boundary. Failure to establish which case applies is conservative refusal.
private def byteMode (ctx : Context) (off stop cap prior : Row) (write : Bool) : Option Bool := do
  guard (roomOK ctx off cap 1 && equalRows ctx (adjust off 1) stop)
  if roomOK ctx off prior 1 then return false
  guard (write && equalRows ctx off prior)
  return true

private theorem byteMode_sound (tested : byteMode ctx off stop cap prior write = some extend)
    (sat : Holds ctx env) :
    0 ≤ value off env ∧ value stop env = value off env + 1 ∧ value stop env ≤ value cap env ∧
    (if extend then write = true ∧ value off env = value prior env else value stop env ≤ value prior env) := by
  by_cases a : roomOK ctx off cap 1 = true ∧ equalRows ctx (adjust off 1) stop = true
  · have size := roomOK_sound a.1 sat
    have n : off ≠ [] := by intro nil; simp [roomOK,nil] at a
    have eq := (equalRows_sound a.2 sat).symm.trans (adjusted_value n 1 env)
    refine ⟨size.1,eq,by simpa [eq] using size.2,?_⟩
    cases small : roomOK ctx off prior 1 with
    | true =>
      simp [byteMode,guard,Option.bind,a,small] at tested
      subst extend
      simpa [eq] using (roomOK_sound small sat).2
    | false =>
      by_cases boundary : write = true ∧ equalRows ctx off prior = true
      · simp [byteMode,guard,Option.bind,a,small,boundary] at tested
        subst extend
        exact ⟨boundary.1,equalRows_sound boundary.2 sat⟩
      · simp [byteMode,guard,Option.bind,failure,a,small,boundary] at tested
  · simp [byteMode,guard,Option.bind,failure,a] at tested

private def priorRow (g : Graph) (ctx : Context) : Option Nat → Option Row
  | none => some (constant g.atoms.length 0)
  | some id => expr g ctx id

private def symbolicByte (g : Graph) (ctx : Context) (s : Snapshot)
    (child off stop : Nat) (write : Bool) : Option Bool := do
  let size ← s.sizes.lookup child
  let o ← expr g ctx off
  let e ← expr g ctx stop
  let c ← expr g ctx size
  let old ← priorRow g ctx (s.initialized child)
  byteMode ctx o e c old write

-- Half-open byte ranges over immutable typed term IDs. Addition here is
-- proof arithmetic: no machine endpoint is evaluated before it is bounded.
private def endWithin (ctx : Context) (offset length limit : Row) : Bool :=
  offset.length == length.length && roomOK ctx (combine 1 offset 1 length) limit 0

theorem endWithin_sound (checked : endWithin ctx offset length limit = true)
    (sat : Holds ctx env) : value offset env + value length env ≤ value limit env := by
  obtain ⟨dims,room⟩ := Bool.and_eq_true_iff.mp checked
  have dims' : offset.length = length.length := by simpa using dims
  have hi := (roomOK_sound room sat).2
  simpa [value,dot_combine _ _ _ _ _ dims'] using hi

-- The resource caller supplies captured extent and (for reads) initialized
-- prefix IDs, both selected from its currently live backing allocation.
def RangeValues (g : Graph) (env : Nat → Int) (offset length limit : Nat) : Prop :=
  ∃ off len extent,
    concreteExpr g env offset = some ⟨g.size,off⟩ ∧
    concreteExpr g env length = some ⟨g.size,len⟩ ∧
    concreteExpr g env limit = some ⟨g.size,extent⟩ ∧
    0 ≤ off ∧ 0 < len ∧ len ≤ extent - off ∧ extent ≤ upper g.size

private def checkCapturedRange (g : Graph) (ctx : Context) (offset length limit : Nat) :
    Option (Evidence (∀ env, Holds ctx env → RangeValues g env offset length limit)) := do
  let off ← sizeTerm g ctx offset
  let len ← sizeTerm g ctx length
  let extent ← sizeTerm g ctx limit
  if h : g.size.signed = false ∧ creationOK ctx g.size false off.row ∧
      creationOK ctx g.size true len.row ∧ creationOK ctx g.size false extent.row ∧
      endWithin ctx off.row len.row extent.row then
    return ⟨fun env sat => by
      have lo := (creationOK_values h.2.1 sat).1
      have lenPos := (creationOK_values h.2.2.1 sat).2.2 rfl
      have upperBound := (creationOK_values h.2.2.2.1 sat).2.1
      have bounded := endWithin_sound h.2.2.2.2 sat
      refine ⟨_,_,_,off.valid env sat,len.valid env sat,extent.valid env sat,?_,lenPos,?_,upperBound⟩
      · simpa [lower,h.1] using lo
      · omega⟩
  else none

-- This numerical certificate is useful only after the permission checker
-- establishes the backing identity and pins the same lifetime for both views.
def DisjointValues (g : Graph) (env : Nat → Int) (a alen b blen : Nat) : Prop :=
  ∃ x n y m,
    concreteExpr g env a = some ⟨g.size,x⟩ ∧ concreteExpr g env alen = some ⟨g.size,n⟩ ∧
    concreteExpr g env b = some ⟨g.size,y⟩ ∧ concreteExpr g env blen = some ⟨g.size,m⟩ ∧
    (x + n ≤ y ∨ y + m ≤ x)

private def checkCapturedDisjoint (g : Graph) (ctx : Context) (a alen b blen : Nat) :
    Option (Evidence (∀ env, Holds ctx env → DisjointValues g env a alen b blen)) := do
  let x ← sizeTerm g ctx a
  let n ← sizeTerm g ctx alen
  let y ← sizeTerm g ctx b
  let m ← sizeTerm g ctx blen
  if left : endWithin ctx x.row n.row y.row then
    return ⟨fun env sat => ⟨_,_,_,_,x.valid env sat,n.valid env sat,y.valid env sat,m.valid env sat,
      Or.inl (endWithin_sound left sat)⟩⟩
  else if right : endWithin ctx y.row m.row x.row then
    return ⟨fun env sat => ⟨_,_,_,_,x.valid env sat,n.valid env sat,y.valid env sat,m.valid env sat,
      Or.inr (endWithin_sound right sat)⟩⟩
  else none

-- Proof-discovery regression over an input atom, with no specialization of
-- its value. IDs 0..3 denote n, 0, 1, n+1 respectively (1 ≤ n ≤ 100).
section
private def rangeExample : Graph :=
  let t : Ty := ⟨false,32,3⟩
  { size := t, ptrBytes := 4, atoms := [0],
    terms := #[⟨t,"param",0,[]⟩,⟨t,"lit",0,[]⟩,⟨t,"lit",1,[]⟩,⟨t,"add",0,[0,2]⟩] }
private def rangePremises : Context := [[1,-1],[-100,1]]
#guard (checkCapturedRange rangeExample rangePremises 0 2 3).isSome
#guard !(checkCapturedRange rangeExample rangePremises 0 3 3).isSome
#guard (checkCapturedDisjoint rangeExample rangePremises 1 0 0 2).isSome
#guard !(checkCapturedDisjoint rangeExample rangePremises 1 3 0 2).isSome
#guard !(checkCapturedRange rangeExample [[1,-1]] 0 2 3).isSome
end

-- Resolve both boundaries from the live backing at the borrow site.
private def sliceBounds (g : Graph) (ctx : Context) (s : Snapshot) (child off len : Nat) :
    Option Unit := do
  let cap ← s.sizes.lookup child
  let some initializedId := s.initialized child | none
  let _ ← checkCapturedRange g ctx off len cap
  let _ ← checkCapturedRange g ctx off len initializedId
  pure ()

private def sliceIndex (g : Graph) (ctx : Context) (len index : Nat) : Option Unit := do
  let i ← sizeTerm g ctx index
  let n ← sizeTerm g ctx len
  guard (roomOK ctx i.row n.row 1)

private def recordEffect (p : Program) (g : Graph) (ctx : Context)
    (s : Snapshot) (e : Effect) : Option Snapshot := do
  let next ← apply p s.store e
  let root ← p.shape
  let mut result := {s with store := next}
  match e with
  | .sliceRead c _ off len index =>
    sliceBounds g ctx s c off len
    sliceIndex g ctx len index
  | .slice c _ off len => sliceBounds g ctx s c off len
  | .byteAccess c off stop write =>
    let extend ← symbolicByte g ctx s c off stop write
    result := {result with initialized := if extend then setAt s.initialized c (some stop) else s.initialized}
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
    result := {result with initialized := moveAt none s.initialized src dst, sizes := (dst,size) :: s.sizes.filter (fun v => v.1 != src && v.1 != dst)}
  | .destroy src _ =>
    result := {result with
      initialized := setAt s.initialized src none
      sizes := s.sizes.filter (·.1 != src)
      fields := if src == root.parent then [] else s.fields}
  | .scalarEval _ | .borrow .. | .finish _ | .access .. => pure ()
  | .argumentInt _ | .callLocal .. | .storeMember .. | .loadMember .. | .storePointer .. | .testPointer .. | .storeDescriptor .. | .loadDescriptor .. | .storeRoot .. | .loadRoot .. | .defineScalar _ | .destroySized .. | .readField .. | .checkMetadata .. | .setNull _ | .alloc _ | .initialize _ | .setExtent .. | .bindView .. | .park _ | .resume _ => none
  | .allocatorCopy .. | .allocatorRequire .. | .allocatorInvalidate _ | .releaseSized .. | .releaseMember .. | .valueInput .. | .valueSet .. | .storeValue .. | .storeFunction .. | .loadValue .. | .valueArith .. | .valueScale .. | .copyBytes .. => none
  return result

private def roomAt (g : Graph) (ctx : Context) (s : Snapshot) (claim : Nat × Nat × Nat) : Bool :=
  match s.fields.lookup claim.2.1, s.sizes.lookup claim.1 with
  | some off, some bytes =>
    match expr g ctx off, expr g ctx bytes with
    | some n, some cap => (g.terms[off]?).map Node.ty == some g.size &&
                          (g.terms[bytes]?).map Node.ty == some g.size && roomOK ctx n cap claim.2.2
    | _,_ => false
  | _,_ => false

private def checkInventory (g : Graph) (ctx : Context) (s : Snapshot) : Option Unit := do
  for (child,f,width) in g.results do
    let n ← expr g ctx (← s.fields.lookup f)
    let bytes ← expr g ctx (← s.sizes.lookup child)
    guard (equalRows ctx (n.map ((width:Int)*·)) bytes)
  for (f,_,v) in g.expected do
    let actual ← expr g ctx (← s.fields.lookup f)
    guard (equalRows ctx actual (constant g.atoms.length v))

private def initializedFieldOK (g : Graph) (ctx : Context) (s : Snapshot) (claim : Nat × Nat) : Bool :=
  match s.sizes.lookup claim.1, s.fields.lookup claim.2 with
  | some _, some id =>
    match expr g ctx id, priorRow g ctx (s.initialized claim.1) with
    | some field, some initialized =>
      (g.terms[id]?).map Node.ty == some g.size && roomOK ctx field initialized 0
    | _,_ => false
  | _,_ => false

private def checkSeal (g : Graph) (ctx : Context) (s : Snapshot) : Option Unit := do
  guard (g.rooms.all (roomAt g ctx s) && g.initializedFields.all (initializedFieldOK g ctx s))
  checkInventory g ctx s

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
    let yes := {s with store := success.store, initialized := setAt s.initialized dst none, sizes := (dst,id)::old}
    let no := {s with store := failure.store, initialized := setAt s.initialized dst none, sizes := old}
    return [(success.pc,ctx,prior,some yes),(failure.pc,ctx,prior,some no)]
  | .present .. =>
    return (← successors p s.store term).map
      (fun f => (f.pc,ctx,prior,some {s with store := f.store}))
  | .branchValue .. | .impossible | .resize .. | .createSized .. | .replace .. | .edges _ | .query .. | .compare .. | .createValue ..
  | .resizeChild .. | .dispatch .. | .call .. | .callNullable .. => none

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
  case h_6 => obtain ⟨_,_,_,_,_,_,_,_,rfl⟩ := accepted; exact old
  case h_7 => obtain ⟨_,_,_,_,_,_,rfl⟩ := accepted; exact old
  case h_8 => contradiction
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
    | .argumentInt _ | .callLocal .. | .storeMember .. | .loadMember .. | .storePointer .. | .testPointer .. | .storeDescriptor .. | .loadDescriptor .. | .storeRoot .. | .loadRoot .. | .defineScalar _ | .destroySized .. | .readField .. | .checkMetadata .. | .setNull _ => return false
    | .access src _ | .borrow _ src _ =>
      if p.blocks.any (fun block => block.ops.any (fun op => match op with
        | .slice _ loan _ _ => loan == src
        | _ => false)) then return false
    | .sliceRead c loan off len idx =>
      if !sliceOrigin p c loan off len || !(g.results.lookup c).any (·.2 == 1) ||
          [off,len,idx].any (fun term => (g.terms[term]?).map Node.ty != some g.size) then return false
    | .slice c _ off len =>
      if p.intent != .construct || !(g.results.lookup c).any (·.2 == 1) ||
          (g.terms[off]?).map Node.ty != some g.size || (g.terms[len]?).map Node.ty != some g.size then return false
    | .byteAccess c off stop _ =>
      if p.intent != .construct || !(g.results.lookup c).any (·.2 == 1) ||
          (g.terms[off]?).map Node.ty != some g.size || (g.terms[stop]?).map Node.ty != some g.size then return false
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
  | .branchValue .. | .create _ none .. | .edges _ | .resize .. | .createSized .. => return false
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
  initialized : Slot → Int := fun _ => 0

inductive TableRep (d : Nat → Option Int) : List (Nat × Nat) → List (Nat × Int) → Prop
  | nil : TableRep d [] []
  | cons {x y xs ys} : (x.1 = y.1 ∧ d x.2 = some y.2) →
      TableRep d xs ys → TableRep d (x::xs) (y::ys)

private def prefixVal (d : Nat → Option Int) : Option Nat → Option Int
  | none => some 0
  | some id => d id

private def PrefixRep (d : Nat → Option Int) (a : Slot → Option Nat) (b : Slot → Int) :=
  ∀ c, prefixVal d (a c) = some (b c)

private theorem prefix_set (rep : PrefixRep d a b) (val : prefixVal d key = some z) :
    PrefixRep d (setAt a c key) (setAt b c z) := by
  intro i
  by_cases h : i = c
  · subst i; simp [setAt,val]
  · simpa [setAt,h] using rep i

private theorem prefix_move (rep : PrefixRep d a b) :
    PrefixRep d (moveAt none a c dst) (moveAt 0 b c dst) :=
  prefix_set (prefix_set rep rfl) (rep c)

def SnapshotRep (d : Nat → Option Int) (s : Snapshot) (c : NumericSnapshot) :=
  s.store = c.store ∧ TableRep d s.sizes c.sizes ∧ TableRep d s.fields c.fields ∧ PrefixRep d s.initialized c.initialized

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

-- Concrete bounds consume the captured numeric request. No symbolic row or
-- decision supplied by the analyzer is read by this definition.
private def concreteByte (d : Nat → Option Int) (c : NumericSnapshot)
    (child off stop : Nat) (write : Bool) : Option Bool := do
  let bytes ← c.sizes.lookup child
  let o ← d off
  let e ← d stop
  guard (0 ≤ o && e == o + 1 && e ≤ bytes)
  if e ≤ c.initialized child then return false
  guard (write && o == c.initialized child)
  return true

private theorem priorRow_denotes (rep : PrefixRep d a b)
    (rhs : ∀ id row, expr g ctx id = some row → d id = some (value row env))
    (ok : priorRow g ctx (a child) = some prior) : b child = value prior env := by
  have actual := rep child
  cases key : a child with
  | none =>
    simp [priorRow,key] at ok
    subst prior
    simp [key,prefixVal] at actual
    simpa [value_constant] using actual.symm
  | some k =>
    have row : expr g ctx k = some prior := by simpa [priorRow,key] using ok
    simp only [key,prefixVal] at actual
    exact Option.some.inj (actual.symm.trans (rhs _ _ row))

private theorem byte_refines (rep : SnapshotRep d s c) (sat : Holds ctx env)
    (rhs : ∀ id row, expr g ctx id = some row → d id = some (value row env))
    (checked : symbolicByte g ctx s child off stop write = some extend) :
    ∃ endValue, d stop = some endValue ∧ concreteByte d c child off stop write = some extend := by
  simp only [symbolicByte,bind,Option.bind_eq_some] at checked
  obtain ⟨id,alloc,o,offOk,e,endOk,cap,capOk,prior,priorOk,mode⟩ := checked
  obtain ⟨bytes,found,denote⟩ := table_lookup rep.2.1 alloc
  have capacity := Option.some.inj (denote.symm.trans (rhs _ _ capOk))
  have priorValue := priorRow_denotes rep.2.2.2 rhs priorOk
  obtain ⟨nonnegative,endpoint,inside,test⟩ := byteMode_sound mode sat
  refine ⟨_,rhs _ _ endOk,?_⟩
  cases extend with
  | false =>
    simp [concreteByte,found,rhs _ _ offOk,rhs _ _ endOk,capacity,priorValue,nonnegative,endpoint,inside,
      guard,Option.bind,show value o env + 1 ≤ value prior env by simpa [endpoint] using test,
      show value o env + 1 ≤ value cap env by simpa [endpoint] using inside]
  | true =>
    obtain ⟨wr,same⟩ := test
    have gt : ¬value e env ≤ value prior env := by omega
    simp [concreteByte,found,rhs _ _ offOk,rhs _ _ endOk,capacity,priorValue,wr,same,nonnegative,endpoint,inside,
      guard,Option.bind,gt,show 0 ≤ value prior env by omega,show value prior env + 1 ≤ value cap env by omega] <;> omega

private def concreteSlice (d : Nat → Option Int) (s : NumericSnapshot) (child off len : Nat) : Option Unit := do
  let o ← d off
  let n ← d len
  let cap ← s.sizes.lookup child
  guard (0 ≤ o && 0 < n && n ≤ cap - o && n ≤ s.initialized child - o)

private theorem checkedRange_values {g ctx off len lim} {d : Nat → Option Int} (sat : Holds ctx env)
    (rhs : ∀ id row, expr g ctx id = some row → d id = some (value row env))
    (h : (checkCapturedRange g ctx off len lim).isSome) :
    ∃ o n k, d off = some o ∧ d len = some n ∧ d lim = some k ∧ 0 ≤ o ∧ 0 < n ∧ n ≤ k-o := by
  obtain ⟨cert,hc⟩ := Option.isSome_iff_exists.mp h
  obtain ⟨o,n,k,ho,hn,hk,positive,pos,inside,_⟩ := cert.proof env sat
  have numerical (id z) (v : concreteExpr g env id = some ⟨g.size,z⟩)
      (existsRow : (sizeTerm g ctx id).isSome) : d id = some z := by
    obtain ⟨term,t⟩ := Option.isSome_iff_exists.mp existsRow
    have eq := congrArg Val.z (Option.some.inj ((term.valid env sat).symm.trans v))
    exact (rhs _ _ term.derived).trans (congrArg some eq)
  simp only [checkCapturedRange,bind,Option.bind_eq_some] at hc
  obtain ⟨_,ot,_,lt,_,ct,_⟩ := hc
  exact ⟨o,n,k,numerical _ _ ho (Option.isSome_iff_exists.mpr ⟨_,ot⟩),
    numerical _ _ hn (Option.isSome_iff_exists.mpr ⟨_,lt⟩),
    numerical _ _ hk (Option.isSome_iff_exists.mpr ⟨_,ct⟩),positive,pos,inside⟩

private theorem slice_refines (rep : SnapshotRep d s c) (sat : Holds ctx env)
    (rhs : ∀ id row, expr g ctx id = some row → d id = some (value row env))
    (checked : sliceBounds g ctx s child off len = some ()) :
    concreteSlice d c child off len = some () := by
  cases pk : s.initialized child with
  | none => simp [sliceBounds,pk] at checked
  | some pref =>
    simp only [sliceBounds,pk,bind,Option.bind_eq_some] at checked
    obtain ⟨cap,atCap,_,hcap,_,hpref,_⟩ := checked
    obtain ⟨o,n,k,ho,hn,hk,low,pos,hi⟩ := checkedRange_values sat rhs (Option.isSome_iff_exists.mpr ⟨_,hcap⟩)
    obtain ⟨o',n',k',ho',hn',hk',_,_,hi'⟩ := checkedRange_values sat rhs (Option.isSome_iff_exists.mpr ⟨_,hpref⟩)
    obtain ⟨_,found,same⟩ := table_lookup rep.2.1 atCap
    have pin := rep.2.2.2 child
    simp [prefixVal,pk,hk'] at pin
    simp_all [concreteSlice,guard,Option.bind]

-- The resolved byte index is offset + index in the backing, not index itself.
-- The surrounding concreteSlice check pins both bounds to the same live child.
private def concreteIndex (d : Nat → Option Int) (len index : Nat) : Option Unit := do
  let n ← d len
  let i ← d index
  guard (0 ≤ i && i < n)

theorem slice_index_absolute_bounds {off len i capacity initialized : Int}
    (start : 0 ≤ off) (extent : len ≤ capacity - off) (inPrefix : len ≤ initialized - off)
    (low : 0 ≤ i) (hi : i < len) :
    0 ≤ off + i ∧ off + i < capacity ∧ off + i < initialized := by omega

-- Recover the absolute byte from successful concrete transitions. Neither
-- range bound nor definedness of a relative index is an input premise.
theorem concrete_slice_read_byte
    (window : concreteSlice d s child off len = some ())
    (indexOK : concreteIndex d len index = some ()) :
    ∃ o n i cap, d off = some o ∧ d len = some n ∧ d index = some i ∧
      s.sizes.lookup child = some cap ∧ 0 ≤ o+i ∧ o+i < cap ∧ o+i < s.initialized child := by
  simp only [concreteSlice,bind,Option.bind_eq_some] at window
  obtain ⟨o,ho,n,hn,cap,hcap,h⟩ := window
  simp [concreteIndex,hn,bind,Option.bind_eq_some] at indexOK
  obtain ⟨i,hi,bounds⟩ := indexOK
  have within : 0 ≤ o ∧ 0 < n ∧ n ≤ cap-o ∧ n ≤ s.initialized child-o := by
    simpa [guard,Option.bind,and_assoc] using h
  have relative : 0 ≤ i ∧ i < n := by simpa [guard,Option.bind] using bounds
  exact ⟨o,n,i,cap,ho,hn,hi,hcap,slice_index_absolute_bounds within.1 within.2.2.1 within.2.2.2 relative.1 relative.2⟩

private theorem index_refines (sat : Holds ctx env)
    (rhs : ∀ id row, expr g ctx id = some row → d id = some (value row env))
    (checked : sliceIndex g ctx len index = some ()) :
    concreteIndex d len index = some () := by
  simp only [sliceIndex,bind,Option.bind_eq_some] at checked
  obtain ⟨i,hi,n,hn,bounded⟩ := checked
  have valid : roomOK ctx i.row n.row 1 = true := by
    simpa [guard,Option.bind,pure] using bounded
  obtain ⟨low,high⟩ := roomOK_sound valid sat
  have less : value i.row env < value n.row env := by omega
  simp [concreteIndex,rhs _ _ i.derived,rhs _ _ n.derived,low,less,guard]

-- An undefined RHS or a stale field load makes this concrete evaluation fail.
def concreteEffect (p : Program) (d : Nat → Option Int) (s : NumericSnapshot)
    (e : Effect) : Option NumericSnapshot := do
  let next ← apply p s.store e
  let root ← p.shape
  let mut r := {s with store := next}
  match e with
  | .sliceRead child _ off len index =>
    concreteSlice d s child off len
    concreteIndex d len index
  | .slice child _ off len => concreteSlice d s child off len
  | .byteAccess c off stop write =>
    let extend ← concreteByte d s c off stop write
    let val ← d stop
    r := {r with initialized := if extend then setAt s.initialized c val else s.initialized}
  | .scalarLoad f id =>
    let actual ← s.fields.lookup f
    let expected ← d id
    guard (actual == expected)
  | .scalarStore f id =>
    let val ← d id
    r := {r with fields := (f,val) :: s.fields.filter (·.1 != f)}
  | .move src dst =>
    let bytes ← s.sizes.lookup src
    r := {r with initialized := moveAt 0 s.initialized src dst, sizes := (dst,bytes) :: s.sizes.filter (fun t => t.1 != src && t.1 != dst)}
  | .destroy src _ =>
    r := {r with initialized := setAt s.initialized src 0, sizes := s.sizes.filter (·.1 != src),
                 fields := if src == root.parent then [] else s.fields}
  | .argumentInt _ | .callLocal .. | .storeMember .. | .loadMember .. | .storePointer .. | .testPointer .. | .storeDescriptor .. | .loadDescriptor .. | .storeRoot .. | .loadRoot .. | .defineScalar _ | .destroySized .. | .readField .. => none
  | .scalarEval _ | .borrow .. | .finish _ | .access .. => pure ()
  | _ => none
  return r

theorem entry_snapshot_rep (d : Nat → Option Int) :
    SnapshotRep d {store := initialStore p} {store := initialStore p} :=
  ⟨rfl,.nil,.nil,fun _ => rfl⟩

-- The expression lemma is a separate premise here. It must establish definedness
-- for all represented inputs before this local refinement can be used end to end.
theorem recordEffect_simulates {p g ctx s c e next} (rep : SnapshotRep d s c)
    (sat : Holds ctx env) (rhs : ∀ id row, expr g ctx id = some row → d id = some (value row env))
    (checked : recordEffect p g ctx s e = some next) :
    ∃ out, concreteEffect p d c e = some out ∧ SnapshotRep d next out := by
  obtain ⟨stores,sizes,fields,init⟩ := rep
  cases prim : apply p s.store e with
  | none => simp [recordEffect,prim] at checked
  | some t =>
    cases shape : p.shape with
    | none => simp [recordEffect,prim,shape] at checked
    | some root =>
      cases e <;> try (solve | simp [recordEffect,prim,shape] at checked)
      all_goals try (solve | simp [recordEffect,prim,shape] at checked
                             subst next
                             exact ⟨{c with store := t},by simp [concreteEffect,← stores,prim,shape],rfl,sizes,fields,init⟩)
      case sliceRead child loan off len index =>
        cases cap : sliceBounds g ctx s child off len with
        | none => simp [recordEffect,prim,shape,cap] at checked
        | some u =>
          cases u
          cases idx : sliceIndex g ctx len index with
          | none => simp [recordEffect,prim,shape,cap,idx] at checked
          | some v =>
            cases v
            have safe := slice_refines ⟨stores,sizes,fields,init⟩ sat rhs cap
            have bounded := index_refines sat rhs idx
            simp [recordEffect,prim,shape,cap,idx] at checked
            subst next
            exact ⟨{c with store := t},by simp [concreteEffect,← stores,prim,shape,safe,bounded],rfl,sizes,fields,init⟩
      case slice child loan off len =>
        cases chk : sliceBounds g ctx s child off len with
        | none => simp [recordEffect,prim,shape,chk] at checked
        | some u =>
          cases u
          have valid := slice_refines ⟨stores,sizes,fields,init⟩ sat rhs chk
          simp [recordEffect,prim,shape,chk] at checked
          subst next
          exact ⟨{c with store := t},by simp [concreteEffect,← stores,prim,shape,valid],rfl,sizes,fields,init⟩
      case byteAccess child off stop write =>
        cases checkedMode : symbolicByte g ctx s child off stop write with
        | none => simp [recordEffect,prim,shape,checkedMode] at checked
        | some extend =>
          obtain ⟨endValue,endOk,mode⟩ := byte_refines ⟨stores,sizes,fields,init⟩ sat rhs checkedMode
          simp [recordEffect,prim,shape,checkedMode] at checked
          subst next
          refine ⟨{c with store := t, initialized := if extend then setAt c.initialized child endValue else c.initialized},
                  by simp [concreteEffect,← stores,prim,shape,mode,endOk],rfl,sizes,fields,?_⟩
          cases extend with
          | false => exact init
          | true => exact prefix_set init endOk
      case move src dst =>
        by_cases allowed : src ≠ root.parent ∧ dst ≠ root.parent
        · cases lookup : s.sizes.lookup src with
          | none => simp [recordEffect,guard,failure,Option.bind,prim,shape,allowed,lookup] at checked
          | some id =>
            obtain ⟨v,hv,hd⟩ := table_lookup sizes lookup
            simp [recordEffect,guard,failure,Option.bind,prim,shape,allowed,lookup] at checked
            subst next
            refine ⟨{c with store := t, initialized := moveAt 0 c.initialized src dst, sizes := (dst,v) :: c.sizes.filter (fun x => x.1 != src && x.1 != dst)},by simp [concreteEffect,← stores,prim,shape,hv],rfl,?_,fields,prefix_move init⟩
            exact .cons ⟨rfl,hd⟩ (table_filter sizes (fun k => k != src && k != dst))
        · simp [recordEffect,guard,failure,Option.bind,prim,shape,allowed] at checked
      case destroy src via =>
        simp [recordEffect,prim,shape] at checked
        subst next
        refine ⟨{store := t, initialized := setAt c.initialized src 0, sizes := c.sizes.filter (·.1 != src), fields := if src == root.parent then [] else c.fields},by simp [concreteEffect,← stores,prim,shape],rfl,table_filter sizes (· != src),?_,prefix_set init rfl⟩
        by_cases h : src = root.parent
        · simpa [h] using (TableRep.nil (d := d))
        · simpa [h] using fields
      case scalarLoad f id =>
        by_cases test : s.fields.lookup f = some id
        · obtain ⟨z,actual,val⟩ := table_lookup fields test
          simp [recordEffect,guard,failure,Option.bind,prim,shape,test] at checked
          subst next
          exact ⟨{c with store := t},by simp [concreteEffect,guard,← stores,prim,shape,actual,val],rfl,sizes,fields,init⟩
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
                obtain ⟨z,defined⟩ := (show ∃ z, d id = some z from ⟨_,rhs id row h4⟩)
                simp [recordEffect,guard,failure,Option.bind,prim,shape,h1,h2,h3,h4] at checked
                subst next
                refine ⟨{c with store := t, fields := (f,z) :: c.fields.filter (·.1 != f)},by simp [concreteEffect,← stores,prim,shape,defined],rfl,sizes,?_,init⟩
                exact .cons ⟨rfl,defined⟩ (table_filter fields (· != f))
            · simp [recordEffect,guard,failure,Option.bind,prim,shape,h1,h2,h3] at checked

theorem recordEffects_simulates {p g ctx s c next} {ops : List Effect} (rep : SnapshotRep d s c)
    (sat : Holds ctx env) (rhs : ∀ id row, expr g ctx id = some row → d id = some (value row env))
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
      obtain ⟨c',effect,rel⟩ := recordEffect_simulates rep sat rhs h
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
def InventorySeal (g : Graph) (c : NumericSnapshot) : Prop :=
  (∀ ch f width, (ch,f,width) ∈ g.results →
    ∃ n bytes, c.fields.lookup f = some n ∧ c.sizes.lookup ch = some bytes ∧
               bytes = (width:Int) * n) ∧
  (∀ f ty z, (f,ty,z) ∈ g.expected → c.fields.lookup f = some z)

private theorem inventorySeal_simulates (rep : SnapshotRep d s c) (envOK : Holds ctx env)
    (rhs : ∀ id row, expr g ctx id = some row → d id = some (value row env))
    (ok : checkInventory g ctx s = some ()) : InventorySeal g c := by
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
    obtain ⟨v,hv,hd⟩ := table_lookup rep.2.2.1 hi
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
    obtain ⟨v,hv,hd⟩ := table_lookup rep.2.2.1 hj
    have hv' := rhs j r hr
    rw [hd] at hv'
    simpa [Option.some.inj hv',equalRows_sound eq envOK,value_constant] using hv

def RoomSeal (g : Graph) (c : NumericSnapshot) : Prop :=
  ∀ child field width, (child,field,width) ∈ g.rooms →
    ∃ offset extent, c.fields.lookup field = some offset ∧ c.sizes.lookup child = some extent ∧
      0 ≤ offset ∧ offset + (width:Int) ≤ extent

def InitializedSeal (g : Graph) (c : NumericSnapshot) : Prop :=
  ∀ child field, (child,field) ∈ g.initializedFields →
    ∃ offset extent, c.fields.lookup field = some offset ∧ c.sizes.lookup child = some extent ∧
                    0 ≤ offset ∧ offset ≤ c.initialized child

def NumericSeal (g : Graph) (c : NumericSnapshot) : Prop :=
  InventorySeal g c ∧ RoomSeal g c ∧ InitializedSeal g c

-- Instantiate the numerical part of a public range on a particular receiver
-- snapshot. Caller term IDs are evaluated in the caller's graph. Only machine
-- values cross the boundary. The receiver's field ordinal is provider-local.
-- Outer none denotes an invalid instantiation; inner none denotes a null return.
def publicRangeResult (caller : Graph) (env : Nat → Int) (s : NumericSnapshot)
    (field off len : Nat) : Option (Option (Int × Int)) := do
  let limit ← s.fields.lookup field
  let o ← concreteExpr caller env off
  let n ← concreteExpr caller env len
  guard (o.ty = caller.size ∧ n.ty = caller.size)
  if 0 ≤ o.z ∧ o.z ≤ limit ∧ 0 < n.z ∧ n.z ≤ limit - o.z then
    return some (o.z,n.z)
  return none

-- Both resource predicates must belong to this child's current package seal.
-- A call returning null supplies no range. No assertion about a mutable exit
-- or pointer provenance follows solely from this numerical substitution lemma.
theorem public_range_from_seal (sealed : NumericSeal provider s)
    (capacity : (child,field,0) ∈ provider.rooms)
    (initialized : (child,field) ∈ provider.initializedFields)
    (actual : publicRangeResult caller env s field off len = some (some (o,n))) :
    concreteExpr caller env off = some ⟨caller.size,o⟩ ∧
    concreteExpr caller env len = some ⟨caller.size,n⟩ ∧
    ∃ bytes, s.sizes.lookup child = some bytes ∧
      0 ≤ o ∧ 0 < n ∧ n ≤ bytes-o ∧ n ≤ s.initialized child-o := by
  obtain ⟨limit,bytes,hfield,hbytes,_,room⟩ := sealed.2.1 child field 0 capacity
  obtain ⟨z,_,hz,_,_,prefixBound⟩ := sealed.2.2 child field initialized
  have equal := Option.some.inj (hz.symm.trans hfield)
  subst z
  cases ho : concreteExpr caller env off with
  | none => simp [publicRangeResult,hfield,ho] at actual
  | some ov =>
    cases hn : concreteExpr caller env len with
    | none => simp [publicRangeResult,hfield,ho,hn] at actual
    | some nv =>
      rcases ov with ⟨ot,ov⟩
      rcases nv with ⟨nt,nv⟩
      by_cases types : ot = caller.size ∧ nt = caller.size
      · by_cases inside : 0 ≤ ov ∧ ov ≤ limit ∧ 0 < nv ∧ nv ≤ limit-ov
        · simp [publicRangeResult,hfield,ho,hn,types,inside,guard,Option.bind,pure,failure] at actual
          rcases actual with ⟨rfl,rfl⟩
          rcases types with ⟨rfl,rfl⟩
          exact ⟨rfl,rfl,bytes,hbytes,inside.1,inside.2.2.1,by omega,by omega⟩
        · simp [publicRangeResult,hfield,ho,hn,types,inside,guard,Option.bind,pure,failure] at actual
      · simp [publicRangeResult,hfield,ho,hn,types,guard,Option.bind,pure,failure] at actual

private theorem initializedField_sound (rep : SnapshotRep d s c) (envOK : Holds ctx env)
    (rhs : ∀ id row, expr g ctx id = some row → d id = some (value row env))
    (all : g.initializedFields.all (initializedFieldOK g ctx s) = true) : InitializedSeal g c := by
  intro child field member
  have checked := List.all_eq_true.mp all _ member
  cases size : s.sizes.lookup child with
  | none => simp [initializedFieldOK,size] at checked
  | some cap =>
    cases get : s.fields.lookup field with
    | none => simp [initializedFieldOK,size,get] at checked
    | some id =>
      cases ofield : expr g ctx id with
      | none => simp [initializedFieldOK,size,get,ofield] at checked
      | some o =>
        cases pr : priorRow g ctx (s.initialized child) with
        | none => simp [initializedFieldOK,size,get,ofield,pr] at checked
        | some row =>
          simp only [initializedFieldOK,size,get,ofield,pr,Bool.and_eq_true] at checked
          obtain ⟨z,hz,val⟩ := table_lookup rep.2.2.1 get
          obtain ⟨n,hn,_⟩ := table_lookup rep.2.1 size
          have oz := Option.some.inj (val.symm.trans (rhs _ _ ofield))
          have prefixVal' := priorRow_denotes rep.2.2.2 rhs pr
          exact ⟨z,n,hz,hn,by simpa [oz,prefixVal'] using roomOK_sound checked.2 envOK⟩

theorem seal_simulates (rep : SnapshotRep d s c) (envOK : Holds ctx env)
    (rhs : ∀ id row, expr g ctx id = some row → d id = some (value row env))
    (ok : checkSeal g ctx s = some ()) : NumericSeal g c := by
  cases h : g.rooms.all (roomAt g ctx s) && g.initializedFields.all (initializedFieldOK g ctx s) with
  | false => simp [checkSeal,h,guard,Option.bind,failure] at ok
  | true =>
    obtain ⟨rooms,post⟩ := Bool.and_eq_true_iff.mp h
    refine ⟨inventorySeal_simulates rep envOK rhs (by simpa [checkSeal,rooms,post] using ok),?_,
            initializedField_sound rep envOK rhs post⟩
    intro child field width member
    have checked := List.all_eq_true.mp rooms _ member
    cases o : s.fields.lookup field with
    | none => simp [roomAt,o] at checked
    | some oi =>
      cases b : s.sizes.lookup child with
      | none => simp [roomAt,o,b] at checked
      | some bi =>
        cases oe : expr g ctx oi with
        | none => simp [roomAt,o,b,oe] at checked
        | some offset =>
          cases be : expr g ctx bi with
          | none => simp [roomAt,o,b,oe,be] at checked
          | some cap =>
            simp only [roomAt,o,b,oe,be,Bool.and_eq_true] at checked
            obtain ⟨x,ox,dx⟩ := table_lookup rep.2.2.1 o
            obtain ⟨y,by',dy⟩ := table_lookup rep.2.1 b
            have eqx := Option.some.inj (dx.symm.trans (rhs _ _ oe))
            have eqy := Option.some.inj (dy.symm.trans (rhs _ _ be))
            exact ⟨x,y,ox,by',by simpa [eqx,eqy] using roomOK_sound checked.2 envOK⟩

def concreteDests (p : Program) (d : Nat → Option Int) (pc : Nat)
    (c : NumericSnapshot) (term : Term) : Option (List (Nat × NumericSnapshot)) := do
  match term with
  | .ret r => guard (CRust.ResourceCFG.close p c.store r); return []
  | .create dst .. =>
    let (id,_) ← p.scalarCreations.lookup pc
    let bytes ← d id
    let [yes,no] ← successors p c.store term | none
    let retained := c.sizes.filter (·.1 != dst)
    return [(yes.pc,{c with store := yes.store,initialized := setAt c.initialized dst 0,sizes := (dst,bytes)::retained}),
            (no.pc,{c with store := no.store,initialized := setAt c.initialized dst 0,sizes := retained})]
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
  obtain ⟨store,sizes,fields,init⟩ := rep
  cases term <;> try (solve | simp [constructDests] at h)
  case ret e =>
    by_cases closed : CRust.ResourceCFG.close p s.store e
    · constructor
      · intro parent same
        cases same
        have ran : checkSeal g ctx s = some () := by
          cases closedResult : checkSeal g ctx s <;> simp_all [constructDests,closed,guard]
        exact seal_simulates ⟨store,sizes,fields,init⟩ envOK rhs ran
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
        refine ⟨by simp,[(a.pc,{c with store := a.store, initialized := setAt c.initialized dst 0, sizes := (dst,z)::c.sizes.filter (·.1 != dst)}),(b.pc,{c with store := b.store,initialized := setAt c.initialized dst 0,sizes := c.sizes.filter (·.1 != dst)})],?_,?_⟩
        · simp [concreteDests,← store,inf,hd,sh]
        · intro y mem
          simp only [List.mem_cons,List.not_mem_nil,or_false] at mem
          rcases mem with rfl | rfl
          · refine ⟨_,List.Mem.head _,rfl,?_,fields,prefix_set init rfl⟩
            exact .cons ⟨rfl,hd⟩ (table_filter sizes (· != dst))
          · exact ⟨_,List.Mem.tail _ (List.Mem.head _),rfl,table_filter sizes (· != dst),fields,prefix_set init rfl⟩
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
        exact ⟨_,List.mem_map.mpr ⟨fact,hf,rfl⟩,rfl,sizes,fields,init⟩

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
      obtain ⟨cc,concrete,sim⟩ := recordEffects_simulates state sat
        (fun _ _ h => machineValue_of_expr h sat) folded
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

-- An allocation in an admitted constructor captures the evaluated machine value
-- in its success frame. Failure has no entry for the destination. Both outcomes
-- are obtained from checker progress, even when they share one destination PC.
theorem constructor_allocation_capture
    (accepted : verify p = some ()) (parsed : parse p = some g)
    (admitted : AdmittedInputs g env) (reached : MachineReach p g env (pc,some entry))
    (block : p.blocks[pc]? = some b) (term : b.term = .create dst fam yes no) :
    ∃ id positive bytes post success failure,
      p.scalarCreations.lookup pc = some (id,positive) ∧
      concreteExpr g env id = some ⟨g.size,bytes⟩ ∧
      (positive = true → 0 < bytes) ∧ bytes ≤ upper g.size ∧
      machineStep p g env (pc,some entry) =
        some (some post,[(yes,some success),(no,some failure)]) ∧
      success.sizes.lookup dst = some bytes ∧ failure.sizes.lookup dst = none := by
  obtain ⟨_,hg,paths⟩ := verified_finite_prefixes accepted
  cases Option.some.inj (hg.symm.trans parsed)
  obtain ⟨numbers,post,ys,run,_⟩ := paths env admitted _ reached
  have obligation := (numbers _ block).2.2
  rw [term] at obligation
  obtain ⟨id,positive,bytes,request,eval,_,bound,strict⟩ := obligation
  change p.scalarCreations.lookup pc = some (id,positive) at request
  have scalar : p.scalarBranches.lookup pc = none := by
    cases row : p.scalarBranches.lookup pc with
    | none => rfl
    | some row =>
      obtain ⟨_,_,_,edges,_⟩ := concrete_target_retained accepted parsed admitted reached block row
      simp [term] at edges
  cases ops : b.ops.foldlM (concreteEffect p (machineValue g env)) entry with
  | none => simp [machineStep,block,ops] at run
  | some frame =>
    by_cases valid : (((rootOfOpen p dst = false ∧ frame.store[dst]?.any vacant = true) ∧
                         fieldAccess p frame.store dst = true) ∧ permitted frame.store dst false = true)
    · let kept := frame.sizes.filter (·.1 != dst)
      let success : NumericSnapshot := {frame with store := frame.store.set dst (.owner fam), initialized := setAt frame.initialized dst 0, sizes := (dst,bytes)::kept}
      let failure : NumericSnapshot := {frame with store := frame.store.set dst .null, initialized := setAt frame.initialized dst 0, sizes := kept}
      refine ⟨id,positive,bytes,frame,success,failure,request,eval,strict,bound,?_,by simp [success],?_⟩
      · simp [machineStep,machineDests,concreteDests,block,ops,scalar,term,request,
              machineValue,eval,successors,guard,Option.bind,valid,success,failure,kept]
      · apply List.lookup_eq_none_iff.mpr
        intro x mem
        exact bne_iff_ne.mpr (Ne.symm (bne_iff_ne.mp (List.mem_filter.mp mem).2))
    · simp [machineStep,machineDests,concreteDests,block,ops,scalar,term,request,
            machineValue,eval,successors,guard,Option.bind,valid] at run

-- A subsequent assignment to *any* field cannot retrospectively change
-- the byte request captured for a live allocation, including when that field
-- supplied the original request expression.
theorem assignment_preserves_captured_sizes {id : Nat}
    (run : concreteEffect p d s (.scalarStore field id) = some next) :
    next.sizes = s.sizes ∧ ∃ value, d id = some value ∧ next.fields.lookup field = some value := by
  cases op : apply p s.store (.scalarStore field id) with
  | none => simp [concreteEffect,op] at run
  | some store =>
    cases shape : p.shape with
    | none => simp [concreteEffect,op,shape] at run
    | some g =>
      cases rhs : d id with
      | none => simp [concreteEffect,op,shape,rhs] at run
      | some z =>
        simp [concreteEffect,op,shape,rhs] at run
        subst next
        exact ⟨rfl,z,rfl,by simp⟩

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
  | sliceRead _ _ _ _ _ | byteAccess _ _ _ _ =>
    simp [apply,guard,Option.bind,failure] at run
    split at run <;> simp_all
  | checkMetadata field key =>
    unfold apply at run
    split at run <;> simp_all
  | alloc i | setNull i =>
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
  | destroy src fam | destroySized src fam _ =>
    obtain ⟨_,_,hq⟩ := Option.bind_eq_some.mp run
    obtain rfl := Option.some.inj hq
    exact known_set (known_relocate (known_clearFields ok)) (by simp [KnownBinding,bindingKey])
  | releaseSized src descriptor _ _ | releaseMember src descriptor _ _ _ =>
    obtain ⟨_,_,rel⟩ := Option.bind_eq_some.mp run
    obtain ⟨_,_,hq⟩ := Option.bind_eq_some.mp rel
    obtain rfl := Option.some.inj hq
    exact known_set (known_relocate (known_clearFields ok)) (by simp [KnownBinding,bindingKey])
  | allocatorCopy src dst =>
    obtain ⟨_,_,hq⟩ := Option.bind_eq_some.mp run
    obtain rfl := Option.some.inj hq
    exact known_set ok (by cases designated p s src <;> simp [KnownBinding,bindingKey])
  | allocatorInvalidate descriptor =>
    obtain ⟨_,_,hq⟩ := Option.bind_eq_some.mp run
    obtain rfl := Option.some.inj hq
    exact known_set ok (by simp [KnownBinding,bindingKey])
  | allocatorRequire descriptor i =>
    obtain ⟨_,_,hq⟩ := Option.bind_eq_some.mp run
    obtain rfl := Option.some.inj hq
    exact ok
  | slice src dst off len =>
    obtain ⟨_,_,hq⟩ := Option.bind_eq_some.mp run
    obtain rfl := Option.some.inj hq
    exact known_set ok (by simp [KnownBinding,bindingKey])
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
  | access src _ | readField src _ =>
    obtain ⟨obj,atobj,last⟩ := Option.bind_eq_some.mp run
    clear atobj
    cases obj <;> try (solve | obtain ⟨_,_,endEq⟩ := Option.bind_eq_some.mp last; cases endEq; exact ok)
    case view bk w active => cases active <;> obtain ⟨_,_,endEq⟩ := Option.bind_eq_some.mp last <;> cases endEq <;> exact ok
  | argumentInt _ | callLocal _ _ => cases run
  | storeRoot _ _ _ _ _ _ | loadRoot _ _ _ _ _ | storeMember _ _ _ | loadMember _ _ | storePointer _ _ _ _ | testPointer _ _ _ | storeDescriptor _ _ _ _ | loadDescriptor _ _ _ _ | defineScalar _ | scalarEval _ | storeValue _ _ _ _ | storeFunction _ _ _ _ => cases run; exact ok
  | valueInput v t =>
    -- A produced token and the local naming it carry no arithmetic key.
    simp only [apply] at run
    obtain ⟨_,_,rest⟩ := Option.bind_eq_some.mp run
    obtain ⟨_,_,last⟩ := Option.bind_eq_some.mp rest
    cases last
    exact known_set (known_set ok (by simp [KnownBinding,bindingKey])) (by simp [KnownBinding,bindingKey])
  | valueSet v src =>
    simp only [apply] at run
    obtain ⟨_,_,rest⟩ := Option.bind_eq_some.mp run
    obtain ⟨_,_,last⟩ := Option.bind_eq_some.mp rest
    cases last
    exact known_set ok (by simp [KnownBinding,bindingKey])
  | valueArith add v a b d =>
    -- A checked result names a fresh ranged symbol; its local and the path facts carry no key.
    obtain ⟨_, _, _, _, _, _, _, _, _, _, _, rfl⟩ := valueArith_store run
    exact known_set (known_set (known_set ok (by simp [KnownBinding,bindingKey]))
      (by simp [KnownBinding,bindingKey])) (by simp [KnownBinding,bindingKey])
  | valueScale mul v a k d =>
    obtain ⟨_, _, _, _, _, _, _, _, _, _, _, rfl⟩ := valueScale_store run
    exact known_set (known_set (known_set ok (by simp [KnownBinding,bindingKey]))
      (by simp [KnownBinding,bindingKey])) (by simp [KnownBinding,bindingKey])
  | copyBytes c o n d x =>
    -- A copy changes no binding (its effect is on the history's prefix evidence).
    have same : next = s := copyBytes_store run
    subst same
    exact ok
  | loadValue v loan record member k =>
    -- A loaded value names an entry symbol: the local carries no arithmetic key.
    simp only [apply] at run
    obtain ⟨_,_,last⟩ := Option.bind_eq_some.mp run
    cases last
    exact known_set ok (by simp [KnownBinding,bindingKey])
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
  | branchValue => exact False.elim arithmetic
  | createSized | resize => exact False.elim arithmetic
  | query | compare | createValue | resizeChild | dispatch | call | callNullable => exact False.elim arithmetic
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
  block : Option Nat := none
  startedSlots : Bool := false

private def collectScalar (s : ScalarInput) (row : List String) : Option ScalarInput := do
  let op :: _ := row | none
  if ["scalar_target","scalar_term","scalar_field","scalar_extent","scalar_result","scalar_value","scalar_room","scalar_initialized"].contains op then
    guard (!s.startedSlots && s.block.isNone && s.decls.length < 256)
    return {s with decls := row :: s.decls}
  if ["scalar_eval","scalar_store","scalar_load","scalar_byte_write","scalar_byte_read","scalar_slice","scalar_slice_read"].contains op then
    guard (!s.decls.isEmpty && s.block.isSome)
    return {s with graph := row :: s.graph}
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
                       "try_replace","try_resize","unreachable"].contains op then none else s.block)
  return {s with graph := row :: s.graph, block, startedSlots := s.startedSlots || op == "slot"}

private def compatibleMetadataProfile (p : Program) (i : ScalarInput) : Option Program := do
  guard (!p.localStorage || i.decls.isEmpty)
  for row in i.decls do
    if let ["scalar_extent",slot,_] := row then
      guard ((p.literals.lookup (← natural slot)).isNone)
  guard (i.decls.isEmpty || (p.metadataResults.isEmpty && p.viewIndices.isEmpty && p.resizeSizes.isEmpty && p.initializedThrough.isEmpty))
  return p

-- Parse boundary operands with the common block decoder. Legacy witness modes
-- keep their closed entry policy. Successful decoding alone proves no contract.
-- Forward-only closed scalar replay visits at most this many block occurrences.
-- Count both outcomes even if they target the same block.
private def withinInvocationBudget (p : Program) : Bool := Id.run do
  let mut costs := Array.replicate p.blocks.length (0,0)
  for (b,pc) in p.blocks.zipIdx.reverse do
    let mut suffix := 0
    let mut leaves := 0
    let single := match b.term with | .branchValue .. | .present .. => true | _ => false
    for target in dests b.term do
      if target ≤ pc || target ≥ p.blocks.length then return false
      let (work,returns) := costs[target]!
      suffix := if single then max suffix work else min 8193 (suffix+work)
      leaves := if single then max leaves returns else min 8193 (leaves+returns)
    let mut cost := min 8193 (suffix+1)
    leaves := max 1 leaves
    for op in b.ops.reverse do
      if let .callLocal entry .. := op then
        if entry ≤ pc || entry ≥ p.blocks.length then return false
        let (work,returns) := costs[entry]!
        cost := min 8193 (1+work+returns*cost)
        leaves := min 8193 (leaves*returns)
    costs := costs.set! pc (cost,leaves)
  return costs[0]!.1 ≤ 8192

-- Within a single module, allocation families and extent symbols denote
-- immutable declarations. Only owner/loan places are instantiated at a call.
private def enclosingEntry (p : Program) (pc : Nat) : Nat :=
  p.localEntries.foldl (fun found e => if e.1 ≤ pc then max found e.1 else found) 0

private def instantiateOp (places : List (Slot × Slot)) (values : Nat → Option CInt.Val)
    (families : List (Slot × Slot) := []) : Effect → Option Effect
  | .argumentInt n => do
    let value ← values n
    return .defineScalar (.literal value.ty value.z)
  | .defineScalar e => some (.defineScalar e)
  | .destroy src (some via) => return .destroy (← places.lookup src) (some ((families.lookup via).getD via))
  | .destroySized src via id => return .destroySized (← places.lookup src) ((families.lookup via).getD via) id
  | .borrow .shared src dst => return .borrow .shared (← places.lookup src) (← places.lookup dst)
  | .finish loan => return .finish (← places.lookup loan)
  | .storeMember src field id => return .storeMember (← places.lookup src) field id
  | .loadMember src field => return .loadMember (← places.lookup src) field
  | _ => none

private def instantiateTerm (places : List (Slot × Slot)) : Term → Option Term
  | .createSized dst a k yes no destination => do
    guard destination.isNone
    return .createSized (← places.lookup dst) a k yes no
  | .resize src tmp a k policy yes no =>
    return .resize (← places.lookup src) (← places.lookup tmp) a k policy yes no
  | .present src yes no => return .present (← places.lookup src) yes no
  | t@(.edges _) | t@(.ret (.scalar _)) | t@(.ret .plain) => some t
  | _ => none

private def localBinding (p : Program) (entry : Nat) (actual : List CallArgument) (caller : Program := p) : Option (List (Slot × Slot)) := do
  let formal ← p.localEntries.lookup entry
  guard (actual.length == formal.length)
  let mut places : List (Slot × Slot) := []
  for (param,arg) in formal.zip actual do
    match param,arg with
    | none,.scalar _ => pure ()
    | some (_,src),.place dst =>
      guard ((hasKind p src .owner && hasKind caller dst .owner) || (hasKind p src .loan && hasKind caller dst .loan))
      guard (!(places.any fun pair => pair.2 == dst))
      places := (src,dst) :: places
    | _,_ => failure
  return places

def instantiateProvider (p : Program) (entry : Nat) (binding : List (Slot × Slot))
    (values : List (Option CInt.Val)) (families : List (Slot × Slot) := []) : Option Program := do
  let blocks ← p.blocks.zipIdx.mapM fun (b,pc) => do
    if enclosingEntry p pc != entry then return b
    return ⟨← b.ops.mapM (instantiateOp binding (fun n => (values[n]?).join) families), ← instantiateTerm binding b.term⟩
  return {p with blocks := blocks}

-- Resolve through the caller's ownership shape and the evaluated receiver.
-- This profile has one shape and one release family shared between the
-- same-program declarations. A caller never supplies a child pointer argument.
def resolveOwnedChild (caller : Program) (formal : ChildFormal)
    (args : List CallArgument) (f : BlockValues) : Option ChildBinding := do
  let g ← caller.shape
  let .place loan ← args[formal.receiverOrdinal]? | none
  let some (.loan .exclusive root) := f.store[loan]? | none
  guard (hasKind caller loan .loan && hasKind caller root .owner && g.parent == root &&
    canStore f.store loan && (f.store[root]?).any owner)
  let fields := caller.ownedProjections
  guard ((fields.map Prod.fst).Nodup && (fields.map Prod.snd).Nodup && g.children.Nodup &&
    !g.children.contains root && fields.length == g.children.length &&
    fields.all (fun (decl,slot) => decl.record == formal.projection.record &&
      g.children.contains slot && hasKind caller slot .owner))
  let child ← fields.lookup formal.projection
  guard ((f.store[child]?).any (hasFamily (some formal.releaseFamily)) &&
    hasKind caller formal.releaseFamily .allocator && childrenVacant caller f.store child &&
    g.children.all (fun c => permitted f.store c false))
  let parent ← f.history.live root
  let parentAllocation ← parent.evidence
  guard ((f.store[root]?).any (hasFamily (some parentAllocation.allocator)))
  let live ← f.history.live child
  let allocation ← live.evidence
  guard (f.history.installed child == some (parent.identity,formal.projection,live.identity) &&
    parent.identity != live.identity && allocation.allocator == formal.releaseFamily)
  return ⟨loan,root,parent.identity,child,live.identity,formal.projection,allocation⟩

def prepareProvider (p : Program) (entry : Nat) (args : List CallArgument) (frame : BlockValues)
    (caller : Program := p) :
    Option Program := do
  let binding ← localBinding p entry args caller
  let sig ← p.scalarSignature
  let signature ← p.localEntries.lookup entry
  let values ← (signature.zip args).mapM fun (formal,arg) => do
    match formal,arg with
    | some (use,_),.place slot =>
      if use != .place then
        match ← frame.store[slot]? with
        | .null => guard (use == .nullableShared)
        | .loan mode backing =>
          guard (mode == (if use == .exclusive then .exclusive else .shared) &&
            (frame.store[backing]?).any owner && (frame.history.live backing).isSome &&
            permitted frame.store slot false && (use != .exclusive || canStore frame.store slot))
        | _ => failure
      pure none
    | none,.scalar id =>
      let actual ← executedOperand frame id
      guard (actual.value.ty == sig.result && CInt.fits sig.result actual.value.z)
      pure (some actual.value)
    | _,_ => failure
  if let some formal := p.consumedChildren.lookup entry then
    -- Initially admit only a leaf release at the checked projected operand.
    -- This also prevents applying the implicit binding to move, load or export.
    let some (some (.exclusive,_)) := signature[formal.receiverOrdinal]? | none
    let mut actualFormal := formal
    if p != caller then
      -- Both independently decoded images must describe the sole direct
      -- internal provider. Source correspondence binds the record and ISO
      -- allocator declarations across the two configured parses of that TU.
      let [(pc,imported)] := caller.consumedChildren | none
      let g ← caller.shape
      let [(some (.exclusive,_))] ← caller.localEntries.lookup pc | none
      guard (entry == 0 && pc > 0 && p.shape.isNone && caller.localStorage &&
        caller.localEntries.length == 1 && pc+2 == caller.blocks.length &&
        resultKind caller pc == .void && caller.scalarSignature == p.scalarSignature &&
        imported.receiverOrdinal == formal.receiverOrdinal && imported.projection == formal.projection &&
        hasKind caller imported.operandSlot .owner && hasKind caller imported.releaseFamily .allocator &&
        g.allocator == some imported.releaseFamily && !g.children.contains imported.operandSlot &&
        imported.operandSlot != g.parent &&
        caller.blocks[pc]? == some ⟨[.destroy imported.operandSlot (some imported.releaseFamily)],.ret .plain⟩ &&
        caller.blocks[pc+1]? == some ⟨[],.ret .plain⟩)
      actualFormal := imported
    guard ((p.consumedChildren.map Prod.fst).Nodup && hasKind p formal.operandSlot .owner && hasKind p formal.releaseFamily .allocator &&
      !(binding.any fun (src,_) => src == formal.operandSlot) &&
      resultKind p entry == .void && p.boundChild.isNone && caller.boundChild.isNone &&
      p.blocks.zipIdx.all (fun (block,pc) => enclosingEntry p pc != entry ||
        ((block.ops == [.destroy formal.operandSlot (some formal.releaseFamily)] ||
          (pc == entry+1 && block.ops.isEmpty)) && block.term == .ret .plain)))
    let b ← resolveOwnedChild caller actualFormal args frame
    guard (!(binding.any fun (_,dst) => dst == b.child))
    let code ← instantiateProvider p entry ((formal.operandSlot,b.child)::binding) values [(formal.releaseFamily,actualFormal.releaseFamily)]
    return {code with shape := caller.shape, ownedProjections := caller.ownedProjections, boundChild := some b}
  instantiateProvider p entry binding values

private def localForms (p : Program) : Bool := Id.run do
  for (entry,formal) in p.localEntries do
    if entry ≥ p.blocks.length || !(((formal.filterMap id).map Prod.snd).Nodup) ||
       !((formal.filterMap id).all fun (use,s) => (use == .place && hasKind p s .owner) || hasKind p s .loan) then return false
  for (b,pc) in p.blocks.zipIdx do
    let entry := enclosingEntry p pc
    let first := definitionBase p.blocks entry
    if !(b.ops.all fun op => match op with
      | .defineScalar e => e.inputs.all (first ≤ ·)
      | .destroySized _ _ id | .storeMember _ _ id => first ≤ id
      | .callLocal _ args => args.all fun a => match a with | .scalar i => first ≤ i | .place _ => true
      | _ => true) then return false
    if let .branchValue _ .. := b.term then
      if entry != 0 then return false
    if let .ret (.scalar e) := b.term then
      if p.voidEntries.contains entry || !(e.inputs.all (first ≤ ·)) then return false
    if !(dests b.term).all (fun d => enclosingEntry p d == entry) then return false
    if (p.localEntries.lookup entry).isSome then
      let some formal := p.localEntries.lookup entry | return false
      let places := (formal.filterMap id).map Prod.snd
      let operands := places ++ ((p.consumedChildren.lookup entry).map ChildFormal.operandSlot).toList
      let id := operands.zip operands
      let hasScalar := fun n => if formal[n]? == some none then some (⟨⟨true,32,3⟩,0⟩ : CInt.Val) else none
      if !(instantiateTerm id b.term).isSome ||
         !(b.ops.all fun op => (instantiateOp id hasScalar [] op).isSome) then return false
    else
      for op in b.ops do
        match op with
        | .callLocal dest actual => if (localBinding p dest actual).isNone then return false
        | .argumentInt _ => return false
        | _ => pure ()
  return true

private def decodeFunctionGraphForEntry (source : String) (parametric : Bool) : Option Program := do
  let p ← parseProgramCore source true
  let incoming := p.localEntries.lookup 0
  guard (incoming.isSome == parametric)
  if let some signature := incoming then
    if let some c := p.consumedChildren.lookup 0 then
      let [some (.exclusive,loan)] := signature | none
      guard (p.localEntries.length == 1 && p.slots.length == 3 && c.receiverOrdinal == 0 &&
        p.integerRecord.isNone && p.allocatorAlignments.isEmpty && p.voidEntries == [0] &&
        hasKind p loan .loan && hasKind p c.operandSlot .owner && hasKind p c.releaseFamily .allocator &&
        p.blocks.all (fun b => b.term == .ret .plain &&
          b.ops.all (· == .destroy c.operandSlot (some c.releaseFamily))))
    else
      guard (p.slots == [.loan] && p.localEntries.length == 1 && p.integerRecord.isSome &&
        signature.length == 2 && signature.contains none &&
        (signature.filterMap id).any (fun (use,_) => use == .exclusive) &&
        p.allocatorAlignments.isEmpty)
      guard (p.blocks.all fun b =>
        (match b.term with | .edges _ | .ret .. => true | _ => false) &&
        b.ops.all fun op => match op with
          | .argumentInt _ | .defineScalar (.literal ..) | .storeMember .. => true
          | _ => false)
  guard (p.sharedFormal.all (fun f => hasKind p f.slot .loan) && p.scalarSignature.isSome)
  guard (p.sharedFormal.isSome || withinInvocationBudget p)
  let sized := p.blocks.any fun b =>
    (match b.term with | .createSized .. | .createValue .. | .dispatch .. | .call .. | .callNullable .. => true | _ => false) ||
    b.ops.any (fun e => match e with | .destroySized .. | .releaseSized .. | .releaseMember .. => true | _ => false) ||
    p.receiver.isSome
  let instances := !p.allocatorInstances.isEmpty
  guard (!instances || (sized && !parametric && instanceProfile p))
  guard (p.integerRecord.isNone || ((sized || parametric) && p.sharedFormal.isNone &&
    p.allocatorAlignments.all (fun (a,_) => hasKind p a .allocator && p.blocks.any fun b =>
      match b.term with | .createSized _ via .. | .createValue _ via .. => via == a | _ => false)))
  guard (p.localEntries.isEmpty || (p.sharedFormal.isNone && localForms p))
  let admittedProgram : Program :=
    { slots := p.slots
      shape := if p.localStorage || p.entryRecord.isSome || p.exitRecord.isSome then p.shape else none
      localStorage := p.localStorage
      intent := if p.entryRecord.isSome then p.intent else .construct
      voidResult := p.voidResult
      entryRecord := p.entryRecord
      borrowShape := p.borrowShape
      receiver := p.receiver
      entryRootNullable := p.entryRootNullable
      providerInputs := p.providerInputs
      factsSlot := p.factsSlot
      inputValues := p.inputValues
      sourceRegions := p.sourceRegions
      sourceDisjoint := p.sourceDisjoint
      sourceUnshared := p.sourceUnshared
      interfaceTable := p.interfaceTable
      entryInterface := p.entryInterface
      pointerResult := p.pointerResult
      tokens := p.tokens
      ownedExtents := p.ownedExtents
      exitRecord := p.exitRecord
      designators := p.designators
      ownedProjections := if p.localStorage || p.entryRecord.isSome || p.exitRecord.isSome then p.ownedProjections else []
      blocks := p.blocks
      consumedChildren := if parametric || p.localStorage then p.consumedChildren else []
      voidEntries := p.voidEntries
      localEntries := p.localEntries
      sizeBits := if sized then p.sizeBits else none
      literals := if sized then p.literals else []
      integerRecord := p.integerRecord
      allocatorAlignments := p.allocatorAlignments
      allocatorInstances := p.allocatorInstances
      sharedFormal := p.sharedFormal
      scalarSignature := p.scalarSignature }
  guard (p = admittedProgram)
  for b in p.blocks do
    guard (b.ops.all fun op => match op with
      | .setNull s => (!p.localEntries.isEmpty && hasKind p s .loan) ||
          (instances && p.shape.any (·.children.contains s))
      -- Installation into, or extraction from, an owned field: exactly one
      -- endpoint is a child and the other lies outside the shape.
      | .move src dst => instances && p.shape.any fun g =>
          (g.children.contains src && !(members g).contains dst) ||
          (g.children.contains dst && !(members g).contains src)
      | .borrow .exclusive src _ => !p.localEntries.isEmpty && hasKind p src .owner
      | .callLocal .. | .argumentInt _ => !p.localEntries.isEmpty
      | .destroy _ (some _) => p.localStorage || p.integerRecord.isSome || !p.localEntries.isEmpty
      | .loadRoot .. | .storeRoot .. => p.localStorage && !p.ownedProjections.isEmpty
      | .finish _ => p.integerRecord.isSome || p.localStorage
      | .loadMember .. | .storeMember .. | .storePointer .. | .testPointer .. => p.integerRecord.isSome
      | .storeDescriptor .. | .loadDescriptor .. => p.integerRecord.isSome && instances
      | .borrow .shared src _ => p.integerRecord.isSome && hasKind p src .owner
      | .defineScalar _ | .readField .. | .destroySized .. => true
      | .releaseSized .. | .allocatorCopy .. | .allocatorRequire .. | .allocatorInvalidate _ => instances
      | .releaseMember .. => instances && p.entryRecord.isSome
      | .valueInput .. | .storeFunction .. => instances && p.exitRecord.isSome
      | .valueSet .. => instances && (p.exitRecord.isSome || p.factsSlot.isSome)
      | .storeValue .. => instances && (p.exitRecord.isSome || p.entryRecord.any fun e => !e.scalars.isEmpty)
      | .loadValue .. => instances && p.entryRecord.any fun e => !e.scalars.isEmpty
      | .valueArith .. | .valueScale .. => instances && p.factsSlot.isSome
      | .copyBytes .. => instances && p.factsSlot.isSome && p.entryRecord.isSome
      | _ => false)
    let admitted : Bool := match b.term with
      | .ret (.scalar _) | .ret .plain => true
      | .branchValue .. => !p.localEntries.isEmpty && p.sharedFormal.isNone
      | .edges targets => !targets.isEmpty
      | .present slot .. => p.sharedFormal.any (fun f => slot == f.slot) || (!p.localEntries.isEmpty && hasKind p slot .loan) || ((p.integerRecord.isSome || !p.localEntries.isEmpty || instances) && hasKind p slot .owner)
      | .createSized .. => sized
      | .compare .. => instances && (p.exitRecord.isSome || p.factsSlot.isSome)
      | .ret .null | .ret (.exported _) | .query .. | .createValue .. => instances && p.exitRecord.isSome
      | .resize .. => !p.localEntries.isEmpty && p.integerRecord.isNone && sized
      -- M3: a record provider's child resize (its premises checked by entryComposes).
      | .resizeChild .. => instances && p.factsSlot.isSome && p.entryRecord.isSome
      | .dispatch .. => instances && p.factsSlot.isSome && p.entryRecord.isSome
      | .call .. => instances && p.factsSlot.isSome && p.entryRecord.isSome
      | .callNullable .. => instances && p.factsSlot.isSome && p.entryRecord.isSome
      | _ => false
    guard admitted
  return p

-- Closed invocation replay and parametric provider replay have different entry obligations.
def decodeFunctionGraph (source : String) := decodeFunctionGraphForEntry source false

def decodeProviderGraph (source : String) := decodeFunctionGraphForEntry source true

-- Bounded proof discovery over the ordinary invocation transitions. A branch
-- is accepted only when every feasible continuation returns with a clean frame.
def cleanReturn (f : BlockValues) (_ : ReturnEvidence) : Bool := f.store.all vacant

private def atReturn (p : Program) (q : ExecutionPoint) : Bool :=
  (p.blocks[q.pc]?).any fun b => match b.term with | .ret _ => true | _ => false

private theorem terminal_has_no_successors (terminal : atReturn p q = true) :
    allNextPoints p q = none := by
  cases hb : p.blocks[q.pc]? with
  | none => simp [atReturn,hb] at terminal
  | some b =>
    cases ht : b.term <;> simp [atReturn,hb,ht] at terminal
    cases hf : evaluateEffects p q b.ops <;> simp [allNextPoints,frameSuccessors,frameTargets,hb,hf,ht,successors]

def checkOutcomes (kind : ReturnKind) (p : Program) (params : List CInt.Val)
    (resume : BlockValues → kind.Evidence → Bool) : Nat → ExecutionPoint → Bool
  | 0, _ => false
  | fuel+1, point =>
    if atReturn p point then
      (evaluateOutcomeAt kind p point params).any (fun (f,r) => resume f r)
    else (allNextPoints p point).any fun next =>
      !next.isEmpty && next.all (checkOutcomes kind p params resume fuel)

theorem checkOutcomes_sound {kind p params resume fuel q} (ok : checkOutcomes kind p params resume fuel q = true) :
    OutcomePath kind p params (fun _ => True) (fun f r => resume f r = true) q := by
  induction fuel generalizing q with
  | zero => simp [checkOutcomes] at ok
  | succ fuel ih =>
    cases terminal : atReturn p q with
    | true =>
      cases hr : evaluateOutcomeAt kind p q params with
      | none => simp [checkOutcomes,terminal,hr] at ok
      | some pair =>
        obtain ⟨f,r⟩ := pair
        exact .done trivial hr (by simpa [checkOutcomes,terminal,hr] using ok)
          (terminal_has_no_successors terminal)
    | false =>
      cases hs : allNextPoints p q with
      | none => simp [checkOutcomes,terminal,hs] at ok
      | some ns =>
        cases ns with
        | nil => simp [checkOutcomes,terminal,hs] at ok
        | cons n rest =>
          have all : (n::rest).all (checkOutcomes kind p params resume fuel) = true := by
            simpa [checkOutcomes,terminal,hs] using ok
          exact .branches trivial hs (fun v mem => ih ((List.all_eq_true.mp all) v mem))

abbrev checkContinuations := checkOutcomes .scalar
theorem checkContinuations_sound {p params resume fuel q}
    (ok : checkContinuations p params resume fuel q = true) :
    CheckedPath p params (fun _ => True) (fun f r => resume f r = true) q :=
  checkOutcomes_sound ok

-- Resume directly on the returned resource history. The caller's scalar
-- environment is restored and only the executed call site receives a new value.
def bindCallReturn (caller : BlockValues) (entry : Nat) (arg : List CallArgument)
    (s : Store) (h : AllocationHistory) (invocation pc : Nat) (value : CInt.Val) : BlockValues :=
  let d : ScalarDefinition := ⟨value,.callResult entry arg invocation pc,
    caller.cursor,caller.visit,caller.pc,caller.invocation⟩
  {caller with
    store := s, history := h, cursor := caller.cursor+1, definitions := (caller.cursor,d) :: caller.definitions}

def resumeReturn (caller : BlockValues) (entry : Nat) (arg : List CallArgument) (outgoing : BlockValues)
    (r : ReturnEvidence) : BlockValues :=
  bindCallReturn caller entry arg outgoing.store outgoing.history outgoing.invocation outgoing.pc r.value

def outcomeValue (kind : ReturnKind) : kind.Evidence → Option CInt.Val :=
  match kind with
  | .scalar => fun r => some r.value
  | .void => fun _ => none

def expectedValue (kind : ReturnKind) (v : CInt.Val) : Option CInt.Val :=
  match kind with
  | .scalar => some v
  | .void => none

def bindOutcome (caller : BlockValues) (entry : Nat) (args : List CallArgument)
    (s : Store) (h : AllocationHistory) (invocation pc : Nat) : Option CInt.Val → BlockValues
  | none => {caller with store := s, history := h, cursor := caller.cursor+1}
  | some value => bindCallReturn caller entry args s h invocation pc value

def resumeOutcome (kind : ReturnKind) (caller : BlockValues) (entry : Nat)
    (args : List CallArgument) (outgoing : BlockValues) (r : kind.Evidence) : BlockValues :=
  bindOutcome caller entry args outgoing.store outgoing.history outgoing.invocation outgoing.pc (outcomeValue kind r)

theorem local_return_frame (caller entry arg out r) :
    (resumeReturn caller entry arg out r).history = out.history ∧
    (resumeReturn caller entry arg out r).store = out.store ∧
    ((resumeReturn caller entry arg out r).definitions.lookup caller.cursor).map ScalarDefinition.value =
      some r.value := by simp [resumeReturn,bindCallReturn]

abbrev Invoke := Nat → List CallArgument → BlockValues → (BlockValues → Bool) → Bool

def invokeBody (p : Program) : Invoke := fun entry args f resume => Id.run do
  let some provider := prepareProvider p entry args f | return false
  let start : ExecutionPoint := ⟨entry,0,f.store,f.history,[],f.cursor+1⟩
  let kind := resultKind p entry
  return checkOutcomes kind provider [] (fun out r => resume (resumeOutcome kind f entry args out r)) (p.blocks.length+1) start

def checkInstructionsWith (invoke : Invoke) (p : Program) (finish : BlockValues → Bool) :
    List Effect → BlockValues → Bool
  | [],f => finish f
  | .callLocal entry args :: rest,f => invoke entry args f (checkInstructionsWith invoke p finish rest)
  | op :: rest,f => (executeInstruction p f op).any (checkInstructionsWith invoke p finish rest)

abbrev checkLocalInstructions (p : Program) := checkInstructionsWith (invokeBody p) p

theorem local_call_covers_provider {p finish entry arg rest f}
    (checked : checkLocalInstructions p finish (.callLocal entry arg :: rest) f = true) :
    ∃ provider, prepareProvider p entry arg f = some provider ∧
      OutcomePath (resultKind p entry) provider [] (fun _ => True) (fun out r =>
        checkLocalInstructions p finish rest (resumeOutcome (resultKind p entry) f entry arg out r) = true)
        ⟨entry,0,f.store,f.history,[],f.cursor+1⟩ := by
  cases hp : prepareProvider p entry arg f with
  | none => simp [Id.run,checkLocalInstructions,checkInstructionsWith,invokeBody,hp] at checked
  | some provider =>
    exact ⟨provider,rfl,checkOutcomes_sound (fuel := p.blocks.length+1)
      (by simpa [Id.run,checkLocalInstructions,checkInstructionsWith,invokeBody,hp] using checked)⟩

-- The binder supplies the receiver-to-child relationship. The release guard
-- still checks the current state when the provider instruction executes.
structure ChildReleaseEntry (p : Program) (s : Store) (h : AllocationHistory)
    (b : ChildBinding) : Prop where
  valid : h.Valid
  delegated : p.boundChild = some b
  ownership : hasProjectedRelease p s b.child (some b.allocation.allocator) = true
  storage : ∃ parent child, h.live b.receiver = some parent ∧ parent.identity = b.receiverLifetime ∧
    h.live b.child = some child ∧ child.identity = b.childLifetime ∧ child.evidence = some b.allocation ∧
    h.installed b.child = some (parent.identity,b.projection,child.identity)
  leaf : ∃ g, p.shape = some g ∧ (g.parent == b.child) = false
  family : (s[b.child]?).any (hasFamily (some b.allocation.allocator)) = true
  unlocked : permitted s b.child false = true

-- Each computational test is a premise of the ordinary release transition.
-- Proof fields erase; the executable test still consults the live caller frame.
def childEntryProof (p : Program) (s : Store) (h : AllocationHistory) (b : ChildBinding) :
    Option (PLift (h.Valid → ChildReleaseEntry p s h b)) := do
  match hg : p.shape, hp : h.live b.receiver, hc : h.live b.child with
  | some g,some parent,some child =>
    if ok : p.boundChild = some b ∧ hasProjectedRelease p s b.child (some b.allocation.allocator) = true ∧
        parent.identity = b.receiverLifetime ∧ child.identity = b.childLifetime ∧
        child.evidence = some b.allocation ∧ h.installed b.child = some (parent.identity,b.projection,child.identity) ∧
        (g.parent == b.child) = false ∧ (s[b.child]?).any (hasFamily (some b.allocation.allocator)) = true ∧
        permitted s b.child false = true then
      return ⟨fun valid => by
        obtain ⟨bound,ownership,parentId,childId,evidence,installed,leaf,family,permission⟩ := ok
        exact ⟨valid,bound,ownership,⟨parent,child,hp,parentId,hc,childId,evidence,installed⟩,
          ⟨g,hg,leaf⟩,family,permission⟩⟩
    else none
  | _,_,_ => none


def childReleasePost (s : Store) (h : AllocationHistory) (child invocation pc : Nat)
    (out : BlockValues) (_ : Unit) : Prop :=
  out.store = (relocate s child none).set child .empty ∧ out.history = h.retire child ∧
    out.invocation = invocation ∧ out.pc = pc

theorem childReleaseReturn {p s h b invocation pc}
    (entry : ChildReleaseEntry p s h b) (legacy : p.resizesChild = false)
    (body : p.blocks[pc]? = some ⟨[.destroy b.child (some b.allocation.allocator)],.ret .plain⟩) :
    OutcomePath .void p [] (fun _ => True) (childReleasePost s h b.child invocation pc)
      ⟨pc,0,s,h,[],invocation⟩ := by
  obtain ⟨_,bound,authority,⟨parent,child,parentLive,parentName,childLive,childName,allocation,installed⟩,
    ⟨g,shape,distinct⟩,family,unlocked⟩ := entry
  let q : ExecutionPoint := ⟨pc,0,s,h,[],invocation⟩
  let start : BlockValues := ⟨s,h,[],definitionBase p.blocks pc,0,pc,invocation⟩
  let op := Effect.destroy b.child (some b.allocation.allocator)
  let out : BlockValues := {start with
    store := (relocate s b.child none).set b.child .empty
    history := h.retire b.child
    cursor := start.cursor+1}
  have apart : g.parent ≠ b.child := by simpa using distinct
  have release : apply p start.store op = some out.store := by
    change apply p s op = some out.store
    simp [op,apply,releaseResource,authority,family,unlocked,childrenVacant,rootOfOpen,
      clearFields,shape,distinct,apart,out,guard]
  have nameSelf (n : AllocationName) : (n == n) = true := by
    cases n with
    | incoming i | created i => change (i == i) = true; simp
  have fieldSelf (d : OwnedProjection) : (d == d) = true := by
    change (d.record == d.record && d.member == d.member) = true
    simp
  have installedSelf : ((b.receiverLifetime,b.projection,b.childLifetime) ==
                        (b.receiverLifetime,b.projection,b.childLifetime)) = true := by
    change (_ && (_ && _)) = true
    simp [nameSelf,fieldSelf]
  have history : executionHistory p start op = some out.history := by
    simp [nameSelf,installedSelf,executionHistory,op,checkBoundRelease,start,bound,parentLive,childLive,installed,parentName,
      childName,allocation,authority,out,AllocationHistory.afterEffect,guard]
  have exec : executeInstruction p start op = some out := by
    have value : scalarResult p start op = some none := rfl
    simp only [executeInstruction,resourceTransition,copyTransition,value,release,history,bind,Option.some_bind,
      pure,Option.pure_def]
    rfl
  have run : evaluateEffects p q [op] = some out := by
    unfold evaluateEffects
    rw [if_neg (by simp [legacy])]
    change (executeInstruction p start op >>= pure) = some out
    simp [exec]
  apply OutcomePath.done (kind := .void) (frame := out) (result := ())
  · trivial
  · simp only [evaluateOutcomeAt,body,guard,List.isEmpty_nil,if_pos,decide_true,bind,Option.some_bind,pure,Option.pure_def]
    change (evaluateEffects p q [op] >>= _) = some _
    rw [run]
    rfl
  · exact ⟨rfl,rfl,rfl,rfl⟩
  · simp only [allNextPoints,q,body,bind,Option.some_bind]
    change (evaluateEffects p q [op] >>= _) = none
    rw [run]
    rfl

def checkBlocksWith (invoke : Invoke) (p : Program) (expected : Option Int) : Nat → ExecutionPoint → Bool
  | 0,_ => false
  | fuel+1,q => Id.run do
    let some block := p.blocks[q.pc]? | return false
    let some sig := p.scalarSignature | return false
    let start : BlockValues := ⟨q.store,q.history,q.definitions,definitionBase p.blocks q.pc,
                                q.visit,q.pc,q.invocation⟩
    return checkInstructionsWith invoke p (fun f => Id.run do
      match block.term with
      | .ret (.scalar expr) =>
        return (returnFromFrame sig [] expr f).any (fun (out,r) => cleanReturn out r && expected.all (· == r.value.z))
      | t =>
        let some ns := frameSuccessors p q t f | return false
        return !ns.isEmpty && ns.all (checkBlocksWith invoke p expected fuel))
      block.ops start


abbrev checkLocalBlocks (p : Program) := checkBlocksWith (invokeBody p) p

private theorem ty_refl (t : CInt.Ty) : (t == t) = true := by
  obtain ⟨s,b,r⟩ := t
  change (s == s && (b == b && r == r)) = true
  simp

structure WriteEntry (p : Program) (s : Store) (h : AllocationHistory)
    (arg backing : Slot) (place : ScalarPlace) (old : ScalarRecord) : Prop where
  valid : h.Valid
  permission : s[arg]? = some (.loan .exclusive backing)
  write : canStore s arg = true
  storage : ∃ live layout, checkedRecord p ⟨s,h,[],0,0,0,0⟩ backing place = some (live,layout) ∧
    live.fields = some old ∧ old.declaration = place.record ∧ old.cells.length = layout.members.length

def writeReturnExit (kind : ReturnKind) (ty : CInt.Ty) (id : Nat) : Exit :=
  match kind with
  | .scalar => .scalar (.input ty id)
  | .void => .plain

def writePost (kind : ReturnKind) (s : Store) (h : AllocationHistory) (backing : Slot)
    (place : ScalarPlace) (old : ScalarRecord) (v : CInt.Val) (invocation pc : Nat) (f : BlockValues) (r : kind.Evidence) : Prop :=
  f.store = s ∧ f.history = storeHistory h backing place.member
      ⟨place.record,old.cells.set place.member (some (.int v))⟩ ∧ outcomeValue kind r = expectedValue kind v ∧ f.invocation = invocation ∧ f.pc = pc

theorem scalarStoreReturn {kind : ReturnKind} {p : Program} {s h arg backing place old z invocation pc}
    (entry : WriteEntry p s h arg backing place old) (legacy : p.resizesChild = false)
    (fits : CInt.fits place.ty z = true)
    (sig : p.scalarSignature = some ⟨[],place.ty⟩)
    (body : p.blocks[pc]? = some ⟨[.defineScalar (.literal place.ty z),
      .storeMember arg place (definitionBase p.blocks pc)],
      .ret (writeReturnExit kind place.ty (definitionBase p.blocks pc))⟩) :
    OutcomePath kind p [] (fun _ => True) (writePost kind s h backing place old ⟨place.ty,z⟩ invocation pc)
      ⟨pc,0,s,h,[],invocation⟩ := by
  obtain ⟨_,permission,write,live,layout,storage,fields,decl,len⟩ := entry
  let k := definitionBase p.blocks pc
  let q : ExecutionPoint := ⟨pc,0,s,h,[],invocation⟩
  let start : BlockValues := ⟨s,h,[],k,0,pc,invocation⟩
  let expr := CInt.Expr.literal place.ty z
  let v : CInt.Val := ⟨place.ty,z⟩
  let d : ScalarDefinition := ⟨v,.expression expr,k,0,pc,invocation⟩
  let g : BlockValues := {start with definitions := [(k,d)],cursor := k+1}
  have first : executeInstruction p start (.defineScalar expr) = some g := by
    simp [executeInstruction,resourceTransition,copyTransition,scalarResult,executionHistory,apply,CInt.eval,
      CInt.checked,expr,d,v,g,start,fits,AllocationHistory.afterEffect]
  have atBacking : writeBacking s arg = backing := by simp [writeBacking,permission]
  have access : checkedRecord p g (writeBacking g.store arg) place = some (live,layout) := by
    change checkedRecord p g (writeBacking s arg) place = _
    rw [atBacking]
    exact storage
  let record : ScalarRecord := ⟨place.record,old.cells.set place.member (some (.int v))⟩
  have stored : storeRecord p g arg place k = some record := by
    unfold storeRecord
    have authority : canStore g.store arg = true := write
    simp [authority,access,executedOperand,g,d,start,v,record,List.lookup,fits,
      CInt.representable_cast fits,fields,decl,len,guard,updatedCells]
  let out : BlockValues := {g with history := storeHistory h backing place.member record, cursor := k+2}
  have second : executeInstruction p g (.storeMember arg place k) = some out := by
    simp [executeInstruction,scalarResult,resourceTransition,copyTransition,executionHistory,apply,stored,g,start,atBacking,out]
  have run : evaluateEffects p q [.defineScalar expr,.storeMember arg place k] = some out := by
    unfold evaluateEffects
    rw [if_neg (by simp [legacy])]
    simp only [List.foldlM]
    change (executeInstruction p start (.defineScalar expr) >>= _) = _
    rw [first]
    simp [second]
  have terminal : allNextPoints p q = none := by
    simp only [allNextPoints,q,body,bind,Option.some_bind]
    change (evaluateEffects p q [.defineScalar expr,.storeMember arg place k] >>= _) = none
    rw [run]
    cases kind <;> rfl
  cases kind with
  | void =>
    apply OutcomePath.done (kind := .void) (frame := out) (result := ())
    · trivial
    · simp only [evaluateOutcomeAt,body,writeReturnExit,guard,List.isEmpty_nil,if_pos,
          decide_true,bind,Option.some_bind,pure,Option.pure_def]
      change (evaluateEffects p q [.defineScalar expr,.storeMember arg place k] >>= _) = some _
      rw [run]
      rfl
    · exact ⟨rfl,rfl,rfl,rfl,rfl⟩
    · exact terminal
  | scalar =>
    let ret : ReturnEvidence := ⟨.input place.ty k,[.instruction d],v⟩
    apply CheckedPath.done (frame := out) (result := ret)
    · trivial
    · simp only [evaluateReturnAt,sig,body,writeReturnExit,Option.bind_some,bind,Option.some_bind]
      change (evaluateEffects p q [.defineScalar expr,.storeMember arg place k] >>= _) = some _
      rw [run]
      simp [returnFromFrame,returnEnvironment,out,g,start,executedOperand,d,v,fits,CInt.eval,
        CInt.Expr.inputs,ret,List.lookup,guard,k]
      simp [ty_refl,guard]
    · exact ⟨rfl,rfl,rfl,rfl,rfl⟩
    · exact terminal
-- Actual value/permission bindings are substituted by the ordinary call binder.
def SatisfiesWriteReturn (p : Program) (receiver scalar : Nat) (place : ScalarPlace) : Prop :=
  p.localEntries.lookup 0 = some (if scalar == 1 then [some (.exclusive,receiver),none]
    else [none,some (.exclusive,receiver)]) ∧ scalar < 2 ∧
  ∀ s h arg backing old z invocation,
    WriteEntry p s h arg backing place old → CInt.fits place.ty z = true →
    ∃ instantiated,
      instantiateProvider p 0 [(receiver,arg)]
        (if scalar == 1 then [none,some ⟨place.ty,z⟩] else [some ⟨place.ty,z⟩,none]) = some instantiated ∧
      OutcomePath (resultKind p 0) instantiated [] (fun _ => True) (writePost (resultKind p 0) s h backing place old ⟨place.ty,z⟩ invocation 0)
        ⟨0,0,s,h,[],invocation⟩

-- Closed single-function qualification is the clean-frame instance.
def safeInvocation (p : Program) := checkContinuations p [] cleanReturn

-- A void provider returns no scalar: the same outcome check with the void
-- return kind, and the same clean exit (every resource discharged).
def safeProviderInvocation (p : Program) := checkOutcomes .void p [] (fun f _ => f.store.all vacant)

theorem safeProviderInvocation_sound {p fuel q} (ok : safeProviderInvocation p fuel q = true) :
    OutcomePath .void p [] (fun _ => True) (fun f _ => f.store.all vacant = true) q :=
  checkOutcomes_sound ok

-- The scalar part of an entry state: each entry symbol (M2b) and each `size` formal's symbol (M2c)
-- ranges over size_t, the formal's local denotes its symbol, and the path facts start empty.
def entryRanged (p : Program) (e : EntryRecord) (st : Store) : Store :=
  let st := e.scalars.foldl (fun st (x : Nat × Slot) => st.set x.2 (.range 0 (2 ^ (p.sizeBits.getD 64) - 1))) st
  let st := p.inputValues.foldl (fun st (x : Nat × Slot × Slot) =>
    (st.set x.2.2 (.range 0 (2 ^ (p.sizeBits.getD 64) - 1))).set x.2.1 (.value x.2.2)) st
  match p.factsSlot with
  | some f => st.set f (.facts [])
  | none => st

def entryStarts (p : Program) : List ExecutionPoint :=
  match p.entryRecord, p.integerRecord with
  | some e, some layout =>
    let record := (List.replicate p.slots.length Binding.empty).set e.root (.bytes (some e.inst) e.key 0)
    -- Each entry symbol ranges over its member's type (size_t width) (M2b).
    let ranged := entryRanged p e
    let base : AllocationHistory :=
      ⟨0, 0, fun i => if i = e.root then some (entryRoot e layout) else none, fun _ => none, fun _ => none, none,
       fun _ => none⟩
    match e.child with
    | none => [⟨0,0,ranged record,base,[],0⟩]
    | some c =>
      let field := (p.ownedProjections.find? (·.2 == c.slot)).map (·.1)
      let installed : AllocationHistory := {base with
        live := fun i => if i = c.slot then some ⟨.incoming c.slot, none, none⟩ else base.live i
        installed := fun i => if i = c.slot then field.map (fun f => (.incoming e.root, f, .incoming c.slot)) else none
        related := fun i => if i = c.slot then some (.incoming e.root, c.cap) else none
        -- M4: the declared initialized-prefix premise: the first (entry value of that member) bytes.
        prefixBounds := fun n => if n = .incoming c.slot then
          (e.initialized.bind (e.scalars.lookup ·)).map ([·]) else none}
      let live : ExecutionPoint := ⟨0,0,ranged (record.set c.slot (.owner (some e.inst))),installed,[],0⟩
      if c.nullable then [live, ⟨0,0,ranged (record.set c.slot .null),base,[],0⟩] else [live]
  | _, _ => []

/-! ### Consumed-record providers (entry premises E1-E7)

D3c-baseline transitions are reused unchanged. These theorems cover the entry
inventory, the member-sized release and the life of the extent relation. -/
section ConsumedRecord
variable {p : Program} {s : Store}

-- A member-sized release has exactly the resource transition of a sized release:
-- the descriptor's designated instance must be the child's captured instance,
-- the record must be owned and unlent, and the child is vacated.
theorem releaseMember_resource (src d r m off size : Nat) :
    apply p s (.releaseMember src d r m off) = apply p s (.releaseSized src d size off) := rfl

-- A member-sized release succeeds only while the entry relation names this live
-- child, the live record lifetime of the shape's root and exactly this member,
-- and the child is installed in that record lifetime.
theorem releaseMember_requires_relation {f : BlockValues} {h : AllocationHistory}
    (ok : executionHistory p f (.releaseMember src d record member off) = some h) :
    ∃ g layout parent child, p.shape = some g ∧ p.integerRecord = some layout ∧
      f.history.live g.parent = some parent ∧ f.history.live src = some child ∧
      layout.declaration = record ∧ f.history.related src = some (parent.identity, member) ∧
      ((f.history.installed src).any fun (r,proj,c) =>
        decide (r = parent.identity ∧ proj.record = record ∧ c = child.identity)) = true := by
  simp only [executionHistory,bind,Option.bind_eq_some] at ok
  obtain ⟨_,checked,_⟩ := ok
  unfold checkRelatedRelease at checked
  simp only [bind,Option.bind_eq_some] at checked
  obtain ⟨g,hg,layout,hl,parent,hp,child,hc,good⟩ := checked
  simp only [guard] at good
  split at good
  · rename_i cond
    simp only [Bool.and_eq_true,decide_eq_true_eq] at cond
    exact ⟨g,layout,parent,child,hg,hl,hp,hc,cond.1.1,cond.1.2,cond.2⟩
  · simp [failure] at good

-- A write to a member ends every relation that names it in that record lifetime.
theorem dropRelated_ends (h : AllocationHistory) (record : AllocationName) (member i : Nat) :
    (h.dropRelated record member).related i ≠ some (record, member) := by
  show (match h.related i with
    | some (r,m) => if r = record ∧ m = member then none else some (r,m)
    | none => none) ≠ some (record, member)
  split
  · rename_i r m _
    by_cases e : r = record ∧ m = member
    · simp [e]
    · simp only [e,if_false]
      intro heq
      simp only [Option.some.injEq,Prod.mk.injEq] at heq
      exact e heq
  · simp

-- A moved or retired child leaves its relation: neither endpoint of a move
-- keeps one, so a relation never follows a child into another place.
theorem move_ends_relation (h : AllocationHistory) (src dst : Slot) :
    (h.move src dst).related src = none ∧ (h.move src dst).related dst = none := by
  constructor <;> by_cases e : src = dst <;>
    simp [AllocationHistory.move,AllocationHistory.retire,AllocationHistory.set,e]

theorem retire_ends_relation (h : AllocationHistory) (slot : Slot) :
    (h.retire slot).related slot = none := by
  simp [AllocationHistory.retire,AllocationHistory.set]

-- Entry symbol ranges (M2b) bind symbol slots only: they never make a slot an owner.
private theorem ranges_keep_owners (l : List (Nat × Slot)) (n : Nat) :
    ∀ (st : Store) (i : Slot),
      ((l.foldl (fun st (x : Nat × Slot) => st.set x.2 (.range 0 n)) st)[i]?).any owner = true →
      (st[i]?).any owner = true := by
  induction l with
  | nil => intro st i h; simpa using h
  | cons x xs ih =>
    intro st i h
    have h' := ih _ i h
    simp only [List.getElem?_set] at h'
    split at h'
    · split at h' <;> simp [owner] at h'
    · exact h'

-- A store update with a binding that is no owner makes no slot an owner.
private theorem set_keeps_owners {st : Store} {k i : Slot} {b : Binding} (nb : owner b = false)
    (h : ((st.set k b)[i]?).any owner = true) : (st[i]?).any owner = true := by
  simp only [List.getElem?_set] at h
  split at h
  · split at h <;> simp_all
  · exact h

private theorem inputs_keep_owners (l : List (Nat × Slot × Slot)) (n : Nat) :
    ∀ (st : Store) (i : Slot),
      ((l.foldl (fun st (x : Nat × Slot × Slot) => (st.set x.2.2 (.range 0 n)).set x.2.1 (.value x.2.2)) st)[i]?).any
        owner = true → (st[i]?).any owner = true := by
  induction l with
  | nil => intro st i h; simpa using h
  | cons x xs ih =>
    intro st i h
    exact set_keeps_owners (by simp [owner]) (set_keeps_owners (by simp [owner]) (ih _ i h))

theorem entryRanged_keeps_owners {p : Program} {e : EntryRecord} {st : Store} {i : Slot}
    (h : ((entryRanged p e st)[i]?).any owner = true) :
    (st[i]?).any owner = true := by
  unfold entryRanged at h
  have h' : ((p.inputValues.foldl (fun st (x : Nat × Slot × Slot) =>
      (st.set x.2.2 (.range 0 (2 ^ (p.sizeBits.getD 64) - 1))).set x.2.1 (.value x.2.2))
      (e.scalars.foldl (fun st (x : Nat × Slot) => st.set x.2 (.range 0 (2 ^ (p.sizeBits.getD 64) - 1))) st))[i]?).any
      owner = true := by
    split at h
    · exact set_keeps_owners (by simp [owner]) h
    · exact h
  exact ranges_keep_owners _ _ _ _ (inputs_keep_owners _ _ _ _ h')

-- The entry inventory owns only what the contract transfers: the premised record,
-- and, when present, its premised child. Every other slot starts empty, so no
-- ownership is manufactured by the entry premises.
theorem entry_inventory {q : ExecutionPoint} (start : q ∈ entryStarts p) (i : Slot)
    (owned : ((q.store)[i]?).any owner = true) :
    ∃ e, p.entryRecord = some e ∧ (i = e.root ∨ e.child.any (·.slot == i)) := by
  unfold entryStarts at start
  cases he : p.entryRecord with
  | none => simp [he] at start
  | some e =>
    cases hl : p.integerRecord with
    | none => simp [he,hl] at start
    | some layout =>
      refine ⟨e,rfl,?_⟩
      by_cases root : i = e.root
      · exact Or.inl root
      right
      have empty : ∀ n, (((List.replicate n Binding.empty)[i]?).any owner) = false := by
        intro n
        by_cases lt : i < n <;> simp [List.getElem?_replicate,lt,owner]
      cases hc : e.child with
      | none =>
        simp only [he,hl,hc,List.mem_singleton] at start
        subst start
        replace owned := entryRanged_keeps_owners owned
        rw [List.getElem?_set_ne (Ne.symm root),empty] at owned
        exact absurd owned (by decide)
      | some c =>
        simp only [Option.any_some,beq_iff_eq]
        by_cases other : c.slot = i
        · exact other
        have stays : ∀ b, ((((List.replicate p.slots.length Binding.empty).set e.root
            (.bytes (some e.inst) e.key 0)).set c.slot b)[i]?).any owner = false := by
          intro b
          rw [List.getElem?_set_ne other,List.getElem?_set_ne (Ne.symm root),empty]
        cases hn : c.nullable <;>
          simp only [he,hl,hc,hn,List.mem_cons,List.mem_singleton,List.not_mem_nil,or_false,if_true,
            Bool.false_eq_true,if_false] at start
        · subst start
          replace owned := entryRanged_keeps_owners owned
          rw [stays] at owned
          exact absurd owned (by decide)
        · rcases start with rfl | rfl <;>
            (replace owned := entryRanged_keeps_owners owned; rw [stays] at owned; exact absurd owned (by decide))

end ConsumedRecord

/-! ### Borrowed-receiver providers

A borrowed receiver is lent by the caller, which keeps its ownership. The provider
starts from the same premised entry inventory as a consumed-record provider (E1,
E2, E4-E7), and every return must give the record back: the same record lifetime
(`.incoming root`, so no other allocation can stand in for it), unlent, with its
entry evidence, its declaration, its descriptor cell still designating the
instance, and its owned child either installed in that lifetime and related to its
extent member, or (when the entry admits it) null. Nothing else may be live. A
shared receiver must also leave every cell exactly as it was at entry. This is a
check on the actual exit store and history; it is not assumed from the entry. -/

-- The owned child at a borrowed return: the entry's live child, still installed in
-- the record's entry lifetime through its projection, related to the extent member,
-- unlent and from the instance; or a null member when the entry admits one.
def borrowChild (p : Program) (f : BlockValues) (e : EntryRecord) : Bool :=
  match e.child with
  | none => true
  | some c =>
    match f.store[c.slot]? with
    | some .null => c.nullable
    | some (.owner (some i)) =>
      i == e.inst && permitted f.store c.slot false &&
      (match f.history.live c.slot, p.ownedProjections.find? (·.2 == c.slot) with
       | some child, some (proj,_) =>
         decide (child.identity = .incoming c.slot) &&
         decide (f.history.installed c.slot = some (.incoming e.root, proj, .incoming c.slot)) &&
         decide (f.history.related c.slot = some (.incoming e.root, c.cap))
       | _, _ => false)
    | _ => false

-- The legacy receiver exit invariant (M1-M2d), unchanged: the owned child is the entry child.
def borrowHoldsLegacy (p : Program) (f : BlockValues) : Bool :=
  match p.entryRecord, p.integerRecord, p.receiver with
  | some e, some layout, some mode =>
    let entry := entryRoot e layout
    (match f.store[e.root]?, f.history.live e.root with
     | some (.bytes (some a) k _), some live =>
       a == e.inst && k == e.key && permitted f.store e.root false &&
       decide (live.identity = entry.identity) && decide (live.evidence = entry.evidence) &&
       (match live.fields, entry.fields with
        | some object, some initial =>
          object.declaration == layout.declaration &&
          e.descriptor.all (fun (m,st) => decide (object.cells[m]? = some (some (.descriptor st))) &&
            designated p f.store st == some e.inst) &&
          (match mode with
           | .shared => decide (object.cells = initial.cells)
           | .exclusive => true)
        | _, _ => false)
     | _, _ => false) &&
    borrowChild p f e &&
    (let s := f.store.set e.root .empty
     (match e.child with | some c => s.set c.slot .empty | none => s).all vacant)
  | _, _, _ => false

-- The receiver exit invariant of a program that resizes its child (M3): as the legacy one, with
-- "the entry child" replaced by "the child's current lifetime, installed in this record lifetime
-- at its member and related to its extent member", and no replacement pending.
def borrowHoldsReplacing (p : Program) (f : BlockValues) : Bool :=
  match p.entryRecord, p.integerRecord, p.receiver with
  | some e, some layout, some mode =>
    let entry := entryRoot e layout
    (match f.store[e.root]?, f.history.live e.root with
     | some (.bytes (some a) k _), some live =>
       a == e.inst && k == e.key && permitted f.store e.root false &&
       decide (live.identity = entry.identity) && decide (live.evidence = entry.evidence) &&
       (match live.fields, entry.fields with
        | some object, some initial =>
          object.declaration == layout.declaration &&
          e.descriptor.all (fun (m,st) => decide (object.cells[m]? = some (some (.descriptor st))) &&
            designated p f.store st == some e.inst) &&
          (match mode with
           | .shared => decide (object.cells = initial.cells)
           | .exclusive => true)
        | _, _ => false)
     | _, _ => false) &&
    borrowChildCurrent p f e && f.history.pending.isNone &&
    (let s := f.store.set e.root .empty
     (match e.child with | some c => s.set c.slot .empty | none => s).all vacant)
  | _, _, _ => false

-- A declared exit relation over the members' current values, in the existing context of the path
-- facts (`pathContext`: ranges, entry relations, conditional ones when activated): `a ≤ b`
-- entailed; `x > 0 ⇒ a ≤ b` when `x ≤ 0` is entailed, or `a ≤ b` is entailed in the context of the
-- facts with `x ≥ 1` added (so conditional entry relations are activated under that assumption).
def exitRelationHolds (p : Program) (f : BlockValues) (e : EntryRecord) (rows : List GraphArithmetic.Row) :
    EntryRelation → Bool
  | .le a b => (do
      let ra ← memberRow p f e a
      let rb ← memberRow p f e b
      return pathEntails (pathContext p f.store rows) (rowSub ra rb)).getD false
  | .leIfPositive x a b => (do
      let rx ← memberRow p f e x
      let ra ← memberRow p f e a
      let rb ← memberRow p f e b
      return pathEntails (pathContext p f.store rows) rx ||
        pathEntails (pathContext p f.store (rowSub (rowConst p 1) rx :: rows)) (rowSub ra rb)).getD false

-- The declared initialized-prefix obligation: the member's current value is at most every bound of
-- the current child (so at most min(S)); with a null child, the member is entailed to be 0.
def prefixHolds (p : Program) (f : BlockValues) (e : EntryRecord) (rows : List GraphArithmetic.Row) : Bool :=
  let ctx := pathContext p f.store rows
  match e.initialized with
  | none => true
  | some m => (do
      let rl ← memberRow p f e m
      let c ← e.child
      match f.store[c.slot]? with
      | some .null => return pathEntails ctx rl
      | some (.owner (some _)) | some (.bytes (some _) _ _) =>
        let rows ← childBounds p f c
        return rows.all fun r => pathEntails ctx (rowSub rl r)
      | _ => none).getD false

-- Every bound is valid evidence of the child's current lifetime: its nonempty list, and for a
-- replacement its captured extent.
theorem childBounds_current {p f c bs} (h : childBounds p f c = some bs) :
    ∃ live S, f.history.live c.slot = some live ∧ f.history.prefixBounds live.identity = some S ∧ S ≠ [] ∧
      bs = S.map (symbolRow p) ++ (match f.store[c.slot]? with
        | some (.bytes (some _) k _) => [symbolRow p k]
        | _ => []) := by
  unfold childBounds at h
  simp only [bind, Option.bind_eq_some, pure, Option.some.injEq] at h
  obtain ⟨live, hl, S, hS, _, g, rfl⟩ := h
  refine ⟨live, S, hl, hS, ?_, rfl⟩
  intro empty
  subst empty
  simp [guard, failure] at g

def Program.declaresExit (p : Program) : Bool :=
  p.entryRecord.any fun e => !e.exitRelations.isEmpty || e.initialized.isSome

-- M4: the declared exit obligations at a return (none declared: true).
def exitObligations (p : Program) (f : BlockValues) : Bool :=
  match p.entryRecord with
  | none => true
  | some e =>
    if e.exitRelations.isEmpty && e.initialized.isNone then true else
    match exitFacts p f with
    | none => false
    | some rows => e.exitRelations.all (exitRelationHolds p f e rows) && prefixHolds p f e rows

-- The receiver exit invariant: the legacy invariant for every program that does not resize its
-- child (so each such program is judged exactly as before M3), and the generalized one for a
-- program that does.
def borrowHolds (p : Program) (f : BlockValues) : Bool :=
  if p.resizesChild then borrowHoldsReplacing p f else borrowHoldsLegacy p f

-- M4: the predicate checked at every return of a borrowed provider: the receiver exit invariant and
-- the declared exit obligations. Kept apart from `borrowHolds`, whose theorems (and their axioms)
-- are unchanged; for a program that declares no exit obligation it is `borrowHolds` itself.
def borrowedExit (p : Program) (f : BlockValues) : Bool :=
  borrowHolds p f && exitObligations p f

theorem exitObligations_undeclared {p f} (h : p.declaresExit = false) : exitObligations p f = true := by
  unfold exitObligations
  cases he : p.entryRecord with
  | none => rfl
  | some e =>
    simp only [Program.declaresExit, he, Option.any_some, Bool.or_eq_false_iff, Bool.not_eq_false'] at h
    have hi : e.initialized = none := by
      cases hh : e.initialized with
      | none => rfl
      | some _ => rw [hh] at h; exact Bool.noConfusion h.2
    simp [h.1, hi]

theorem borrowHolds_legacy {p f} (h : p.resizesChild = false) : borrowHolds p f = borrowHoldsLegacy p f := by
  simp [borrowHolds, h]

-- A program that declares no exit obligation is judged exactly by the M3 invariant.
theorem borrowedExit_undeclared {p f} (h : p.declaresExit = false) : borrowedExit p f = borrowHolds p f := by
  simp [borrowedExit, exitObligations_undeclared h]

theorem borrowedExit_holds {p f} (ok : borrowedExit p f = true) : borrowHolds p f = true :=
  (Bool.and_eq_true_iff.mp ok).1

theorem borrowedExit_obligations {p f} (ok : borrowedExit p f = true) : exitObligations p f = true :=
  (Bool.and_eq_true_iff.mp ok).2

-- M4 soundness: an entailed goal holds under every valuation satisfying the context, so each
-- declared exit relation and the prefix bound hold of the members' current values on that path.
theorem dot_rowSub (x y : List Int) (env : Nat → Int) (same : x.length = y.length) :
    CInt.Affine.dot (rowSub x y) env = CInt.Affine.dot x env - CInt.Affine.dot y env := by
  induction x generalizing y env with
  | nil => cases y with
    | nil => simp [rowSub, rowAdd, rowScale, CInt.Affine.dot]
    | cons _ _ => exact Nat.noConfusion same
  | cons a xs ih => cases y with
    | nil => exact Nat.noConfusion same
    | cons b ys =>
      simp only [List.length_cons, Nat.add_right_cancel_iff] at same
      have := ih ys (fun n => env (n+1)) same
      simp only [rowSub, rowAdd, rowScale] at this ⊢
      simp only [List.map_cons, List.zipWith_cons_cons, CInt.Affine.dot] at this ⊢
      rw [this]; simp only [Int.add_mul, Int.neg_mul, Int.one_mul]; omega

theorem dot_replicate_zero (n : Nat) (env : Nat → Int) : CInt.Affine.dot (List.replicate n 0) env = 0 := by
  induction n generalizing env with
  | zero => rfl
  | succ n ih => simp [List.replicate_succ, CInt.Affine.dot, ih]

theorem value_rowConst (p : Program) (c : Int) (env : Nat → Int) : GraphArithmetic.value (rowConst p c) env = c := by
  simp [GraphArithmetic.value, rowConst, CInt.Affine.dot, dot_replicate_zero]

theorem value_rowSub {x y : GraphArithmetic.Row} (env : Nat → Int) (same : x.length = y.length) :
    GraphArithmetic.value (rowSub x y) env = GraphArithmetic.value x env - GraphArithmetic.value y env := dot_rowSub x y _ same

theorem rowConst_length (p : Program) (c : Int) : (rowConst p c).length = p.slots.length + 1 := by
  simp [rowConst]
theorem rowUnit_length (p : Program) (k : Slot) : (rowUnit p k).length = p.slots.length + 1 := by
  simp [rowUnit]
theorem symbolRow_length (p : Program) (k : Slot) : (symbolRow p k).length = p.slots.length + 1 := by
  unfold symbolRow; split <;> simp [rowConst_length, rowUnit_length]

theorem memberRow_length {p f e m r} (h : memberRow p f e m = some r) : r.length = p.slots.length + 1 := by
  unfold memberRow at h
  simp only [bind, Option.bind_eq_some] at h
  obtain ⟨_,_,_,_,h⟩ := h
  split at h
  · cases h; exact symbolRow_length p _
  · cases h; exact rowConst_length p _
  · cases h

-- The premises a valuation must satisfy at a return: the path facts, the ranges and entry
-- relations, and each conditional entry relation as an implication (`pathContext_sound`).
def ExitPremises (p : Program) (s : Store) (rows : List GraphArithmetic.Row) (env : Nat → Int) : Prop :=
  GraphArithmetic.Holds (rows ++ rangeRows p s ++ relationRows p) env ∧
  ∀ cr ∈ conditionalRows p, GraphArithmetic.value cr.1 env ≤ 0 → GraphArithmetic.value cr.2 env ≤ 0

theorem exitRelation_le_sound {p f e rows a b} (ok : exitRelationHolds p f e rows (.le a b) = true) :
    ∃ ra rb, memberRow p f e a = some ra ∧ memberRow p f e b = some rb ∧
      ∀ env, ExitPremises p f.store rows env → GraphArithmetic.value ra env ≤ GraphArithmetic.value rb env := by
  unfold exitRelationHolds at ok
  cases ha : memberRow p f e a with
  | none => simp [ha] at ok
  | some ra =>
  cases hb : memberRow p f e b with
  | none => simp [ha, hb] at ok
  | some rb =>
  simp only [ha, hb, bind, Option.bind, pure, Option.getD] at ok
  refine ⟨ra, rb, rfl, rfl, fun env premises => ?_⟩
  have := pathEntails_sound ok (pathContext_sound premises.1 premises.2)
  rw [value_rowSub env ((memberRow_length ha).trans (memberRow_length hb).symm)] at this
  omega

theorem exitRelation_conditional_sound {p f e rows x a b}
    (ok : exitRelationHolds p f e rows (.leIfPositive x a b) = true) :
    ∃ rx ra rb, memberRow p f e x = some rx ∧ memberRow p f e a = some ra ∧ memberRow p f e b = some rb ∧
      ∀ env, ExitPremises p f.store rows env → 1 ≤ GraphArithmetic.value rx env →
        GraphArithmetic.value ra env ≤ GraphArithmetic.value rb env := by
  unfold exitRelationHolds at ok
  cases hx : memberRow p f e x with
  | none => simp [hx] at ok
  | some rx =>
  cases ha : memberRow p f e a with
  | none => simp [hx, ha] at ok
  | some ra =>
  cases hb : memberRow p f e b with
  | none => simp [hx, ha, hb] at ok
  | some rb =>
  simp only [hx, ha, hb, bind, Option.bind, pure, Option.getD] at ok
  refine ⟨rx, ra, rb, rfl, rfl, rfl, fun env premises pos => ?_⟩
  rcases Bool.or_eq_true_iff.mp ok with nonpos | conditional
  · have := pathEntails_sound nonpos (pathContext_sound premises.1 premises.2); omega
  · have assume : GraphArithmetic.value (rowSub (rowConst p 1) rx) env ≤ 0 := by
      rw [value_rowSub env ((rowConst_length p 1).trans (memberRow_length hx).symm)]
      have := value_rowConst p 1 env
      omega
    have base : GraphArithmetic.Holds ((rowSub (rowConst p 1) rx :: rows) ++ rangeRows p f.store ++ relationRows p) env := by
      intro r mem
      simp only [List.cons_append, List.mem_cons] at mem
      rcases mem with rfl | inner
      · exact assume
      · exact premises.1 r inner
    have := pathEntails_sound conditional (pathContext_sound base premises.2)
    rw [value_rowSub env ((memberRow_length ha).trans (memberRow_length hb).symm)] at this
    omega

theorem prefix_sound {p f e rows m} (ok : prefixHolds p f e rows = true) (declared : e.initialized = some m) :
    ∃ rl c, memberRow p f e m = some rl ∧ e.child = some c ∧
      ((f.store[c.slot]? = some .null ∧ ∀ env, ExitPremises p f.store rows env → GraphArithmetic.value rl env ≤ 0) ∨
       ∃ bs, childBounds p f c = some bs ∧ ∀ r ∈ bs, ∀ env, ExitPremises p f.store rows env → GraphArithmetic.value rl env ≤ GraphArithmetic.value r env) := by
  unfold prefixHolds at ok
  rw [declared] at ok
  cases hl : memberRow p f e m with
  | none => simp [hl] at ok
  | some rl =>
  cases hc : e.child with
  | none => simp [hl, hc] at ok
  | some c =>
  simp only [hl, hc, bind, Option.bind] at ok
  refine ⟨rl, c, rfl, rfl, ?_⟩
  split at ok
  · rename_i hs
    simp only [pure, Option.getD] at ok
    exact .inl ⟨hs, fun env premises => pathEntails_sound ok (pathContext_sound premises.1 premises.2)⟩
  · rename_i i hs
    cases hb : childBounds p f c with
    | none => simp [hb] at ok
    | some bs =>
      simp only [hb, pure, Option.getD, List.all_eq_true] at ok
      refine .inr ⟨bs, rfl, fun r mem env premises => ?_⟩
      have := pathEntails_sound (ok r mem) (pathContext_sound premises.1 premises.2)
      have len : rl.length = r.length := by
        rw [memberRow_length hl]
        unfold childBounds at hb
        simp only [bind, Option.bind_eq_some, pure, Option.some.injEq] at hb
        obtain ⟨_,_,_,_,_,_,rfl⟩ := hb
        rcases List.mem_append.mp mem with h | h
        · obtain ⟨_,_,rfl⟩ := List.mem_map.mp h; exact (symbolRow_length p _).symm
        · split at h <;> simp at h
          subst h; exact (symbolRow_length p _).symm
      rw [value_rowSub env len] at this
      omega
  · rename_i i k n hs
    cases hb : childBounds p f c with
    | none => simp [hb] at ok
    | some bs =>
      simp only [hb, pure, Option.getD, List.all_eq_true] at ok
      refine .inr ⟨bs, rfl, fun r mem env premises => ?_⟩
      have := pathEntails_sound (ok r mem) (pathContext_sound premises.1 premises.2)
      have len : rl.length = r.length := by
        rw [memberRow_length hl]
        unfold childBounds at hb
        simp only [bind, Option.bind_eq_some, pure, Option.some.injEq] at hb
        obtain ⟨_,_,_,_,_,_,rfl⟩ := hb
        rcases List.mem_append.mp mem with h | h
        · obtain ⟨_,_,rfl⟩ := List.mem_map.mp h; exact (symbolRow_length p _).symm
        · split at h <;> simp at h
          subst h; exact (symbolRow_length p _).symm
      rw [value_rowSub env len] at this
      omega
  · simp at ok

-- What a declared program's accepted return establishes: a context of facts holding on the path
-- (`exitContext`), under which every declared exit relation and the prefix obligation hold.
theorem exitObligations_declared {p f e} (ok : exitObligations p f = true) (he : p.entryRecord = some e)
    (declared : p.declaresExit = true) :
    ∃ rows, exitFacts p f = some rows ∧ (∀ r ∈ e.exitRelations, exitRelationHolds p f e rows r = true) ∧
      prefixHolds p f e rows = true := by
  unfold exitObligations at ok
  rw [he] at ok
  simp only [Program.declaresExit, he, Option.any_some] at declared
  have nd : (e.exitRelations.isEmpty && e.initialized.isNone) = false := by
    cases h1 : e.exitRelations.isEmpty <;> cases h2 : e.initialized <;> simp_all
  dsimp only at ok
  rw [nd] at ok
  simp only [Bool.false_eq_true, if_false] at ok
  cases hc : exitFacts p f with
  | none => simp [hc] at ok
  | some rows =>
    simp only [hc, Bool.and_eq_true, List.all_eq_true] at ok
    exact ⟨rows, rfl, ok.1, ok.2⟩

-- M5: the copy's soundness.
theorem dot_rowAdd (x y : List Int) (env : Nat → Int) (same : x.length = y.length) :
    CInt.Affine.dot (rowAdd x y) env = CInt.Affine.dot x env + CInt.Affine.dot y env := by
  induction x generalizing y env with
  | nil => cases y with
    | nil => simp [rowAdd, CInt.Affine.dot]
    | cons _ _ => exact Nat.noConfusion same
  | cons a xs ih => cases y with
    | nil => exact Nat.noConfusion same
    | cons b ys =>
      simp only [List.length_cons, Nat.add_right_cancel_iff] at same
      have := ih ys (fun n => env (n+1)) same
      simp only [rowAdd] at this ⊢
      simp only [List.zipWith_cons_cons, CInt.Affine.dot] at this ⊢
      rw [this]; simp only [Int.add_mul]; omega

theorem rowAdd_length (x y : GraphArithmetic.Row) (same : x.length = y.length) : (rowAdd x y).length = x.length := by
  simp [rowAdd, List.length_zipWith, same]

theorem copyChecks_sound {ctx ro rn re cap lb bs env} (ok : copyChecks ctx ro rn re cap lb bs = true)
    (valid : GraphArithmetic.Holds ctx env) (w : Nat)
    (lo : ro.length = w) (ln : rn.length = w) (le : re.length = w) (lc : cap.length = w) (ll : lb.length = w)
    (lbs : ∀ b ∈ bs, b.length = w) :
    GraphArithmetic.value re env = GraphArithmetic.value ro env + GraphArithmetic.value rn env ∧
    GraphArithmetic.value rn env ≤ GraphArithmetic.value lb env ∧
    GraphArithmetic.value re env ≤ GraphArithmetic.value cap env ∧
    ∀ b ∈ bs, GraphArithmetic.value ro env ≤ GraphArithmetic.value b env := by
  unfold copyChecks at ok
  simp only [Bool.and_eq_true, List.all_eq_true] at ok
  obtain ⟨⟨⟨⟨h1, h2⟩, h3⟩, h4⟩, h5⟩ := ok
  have sumlen : (rowAdd ro rn).length = w := by rw [rowAdd_length ro rn (lo.trans ln.symm), lo]
  have vsum : GraphArithmetic.value (rowAdd ro rn) env = GraphArithmetic.value ro env + GraphArithmetic.value rn env :=
    dot_rowAdd ro rn _ (lo.trans ln.symm)
  have a := pathEntails_sound h1 valid
  have b := pathEntails_sound h2 valid
  have c := pathEntails_sound h3 valid
  have d := pathEntails_sound h4 valid
  rw [value_rowSub env (le.trans sumlen.symm), vsum] at a
  rw [value_rowSub env (sumlen.trans le.symm), vsum] at b
  rw [value_rowSub env (ln.trans ll.symm)] at c
  rw [value_rowSub env (le.trans lc.symm)] at d
  refine ⟨by omega, by omega, by omega, fun x mem => ?_⟩
  have e := pathEntails_sound (h5 x mem) valid
  rw [value_rowSub env (lo.trans (lbs x mem).symm)] at e
  omega
theorem operandRow_length {p s o r} (h : operandRow p s o = some r) : r.length = p.slots.length + 1 := by
  cases o with
  | const n => cases h; exact rowConst_length p _
  | value v =>
    simp only [operandRow, bind, Option.bind_eq_some, guard, failure, pure] at h
    obtain ⟨_, _, k, _, h⟩ := h
    split at h
    · cases h; exact rowConst_length p _
    · split at h
      · cases h; exact rowUnit_length p _
      · cases h


theorem copyCapacity_length {p f e ch c cap own} (h : copyCapacity p f e ch c = some (cap, own)) :
    cap.length = p.slots.length + 1 ∧ ∀ b ∈ own, b.length = p.slots.length + 1 := by
  unfold copyCapacity at h
  split at h
  · simp only [Option.some.injEq, Prod.mk.injEq] at h
    obtain ⟨rfl, rfl⟩ := h
    exact ⟨symbolRow_length p _, fun b mem => by simp at mem; subst mem; exact symbolRow_length p _⟩
  · simp only [bind, Option.bind_eq_some, Option.some.injEq, Prod.mk.injEq] at h
    obtain ⟨_, _, _, _, rc, hrc, rfl, rfl⟩ := h
    exact ⟨memberRow_length hrc, fun b mem => by simp at mem⟩
  · cases h

theorem copyObligations_parts {p f c off n endv src pre}
    (ok : copyObligations p f c off n endv src = some pre) :
    ∃ e ch rows lenOrd, ∃ v : Nat × Slot, ∃ lsym ro rn re k live bounds cap own,
      p.entryRecord = some e ∧ e.child = some ch ∧ exitFacts p f = some rows ∧
      p.sourceRegions.lookup src = some lenOrd ∧
      (p.sourceDisjoint.contains src && p.sourceUnshared.contains src && ch.slot == c &&
        f.history.pending.isNone) = true ∧
      p.inputValues.find? (·.1 == lenOrd) = some (v.1, v.2, lsym) ∧
      operandRow p f.store (.value off) = some ro ∧ operandRow p f.store (.value n) = some rn ∧
      operandRow p f.store (.value endv) = some re ∧ localSymbol p f.store endv = some k ∧
      f.history.live c = some live ∧ f.history.prefixBounds live.identity = some bounds ∧
      bounds.isEmpty = false ∧ copyCapacity p f e ch c = some (cap, own) ∧
      copyChecks (pathContext p f.store rows) ro rn re cap (rowUnit p lsym) (bounds.map (symbolRow p) ++ own) = true ∧
      pre = fun name => if name = live.identity then
        (if ((bounds.map (symbolRow p) ++ own).all fun b => pathEntails (pathContext p f.store rows) (rowSub re b))
         then some bounds else some [k]) else f.history.prefixBounds name := by
  unfold copyObligations at ok
  simp only [bind, Option.bind_eq_some, pure, Option.some.injEq, guard, failure] at ok
  have gt : ∀ {b : Bool} {x : Unit}, (if b = true then some () else none) = some x → b = true := by
    intro b x h; cases b
    · exact Option.noConfusion h
    · rfl
  obtain ⟨e, he, ch, hc, rows, hr, lenOrd, hl, _, g1, ⟨x, y, lsym⟩, hv, ro, hro, rn, hrn, re, hre, k, hk, live, hlive,
    bounds, hb, _, g2, ⟨cap, own⟩, hcap, _, g3, rfl⟩ := ok
  have ne : bounds.isEmpty = false := by
    have := gt g2; cases h : bounds.isEmpty <;> simp_all
  exact ⟨e, ch, rows, lenOrd, (x, y), lsym, ro, rn, re, k, live, bounds, cap, own, he, hc, hr, hl, gt g1, hv,
    hro, hrn, hre, hk, hlive, hb, ne, hcap, gt g3, rfl⟩

-- M5: an admitted copy, under every valuation satisfying the path premises at that point: `end = off + n`,
-- `n ≤ L` (the declared source length), `end ≤ cap` (the destination's capacity), and `off ≤ b` for every
-- prefix bound of the child's current lifetime (no gap). Its source premises are declared, no
-- replacement is pending, and the evidence afterwards is the old evidence or `[end]`.
theorem copy_sound {p f c off n endv src pre} (ok : copyObligations p f c off n endv src = some pre) :
    ∃ e ch rows lenOrd lsym ro rn re k live bounds cap own,
      p.entryRecord = some e ∧ e.child = some ch ∧ ch.slot = c ∧ f.history.pending = none ∧
      p.sourceRegions.lookup src = some lenOrd ∧ p.sourceDisjoint.contains src = true ∧
      p.sourceUnshared.contains src = true ∧ (lenOrd, lsym) ∈ p.inputValues.map (fun t => (t.1, t.2.2)) ∧
      exitFacts p f = some rows ∧ localSymbol p f.store endv = some k ∧
      f.history.live c = some live ∧ f.history.prefixBounds live.identity = some bounds ∧ bounds ≠ [] ∧
      copyCapacity p f e ch c = some (cap, own) ∧
      (∀ env, ExitPremises p f.store rows env →
        GraphArithmetic.value re env = GraphArithmetic.value ro env + GraphArithmetic.value rn env ∧
        GraphArithmetic.value rn env ≤ GraphArithmetic.value (rowUnit p lsym) env ∧
        GraphArithmetic.value re env ≤ GraphArithmetic.value cap env ∧
        ∀ b ∈ bounds.map (symbolRow p) ++ own, GraphArithmetic.value ro env ≤ GraphArithmetic.value b env) ∧
      operandRow p f.store (.value off) = some ro ∧ operandRow p f.store (.value n) = some rn ∧
      operandRow p f.store (.value endv) = some re ∧
      (pre live.identity = some bounds ∨ pre live.identity = some [k]) := by
  obtain ⟨e, ch, rows, lenOrd, v, lsym, ro, rn, re, k, live, bounds, cap, own, he, hc, hr, hl, g, hv, hro, hrn,
    hre, hk, hlive, hb, ne, hcap, checks, rfl⟩ := copyObligations_parts ok
  simp only [Bool.and_eq_true, beq_iff_eq, Option.isNone_iff_eq_none] at g
  obtain ⟨⟨⟨d, u⟩, slot⟩, pend⟩ := g
  have mem : (lenOrd, lsym) ∈ p.inputValues.map (fun t => (t.1, t.2.2)) := by
    have := List.mem_of_find?_eq_some hv
    have key := List.find?_some hv
    simp only [beq_iff_eq] at key
    exact List.mem_map.mpr ⟨_, this, by simp [key]⟩
  have w := p.slots.length + 1
  obtain ⟨lc, lown⟩ := copyCapacity_length hcap
  refine ⟨e, ch, rows, lenOrd, lsym, ro, rn, re, k, live, bounds, cap, own, he, hc, slot, pend, hl, d, u, mem,
    hr, hk, hlive, hb, fun h => by simp [h] at ne, hcap, fun env premises => ?_, hro, hrn, hre, ?_⟩
  have lbs : ∀ b ∈ bounds.map (symbolRow p) ++ own, b.length = p.slots.length + 1 := by
    intro b mem
    rcases List.mem_append.mp mem with h | h
    · obtain ⟨_, _, rfl⟩ := List.mem_map.mp h; exact symbolRow_length p _
    · exact lown b h
  · exact copyChecks_sound checks (pathContext_sound premises.1 premises.2) _ (operandRow_length hro)
      (operandRow_length hrn) (operandRow_length hre) lc (rowUnit_length p lsym) lbs
  · simp only [if_pos]
    split
    · exact .inl rfl
    · exact .inr rfl

-- A borrowed provider is checked from every premised entry state with this return.
def borrowedProviderInvocation (p : Program) := checkOutcomes .void p [] (fun f _ => borrowedExit p f)

-- An int-result borrowed provider (M2a): the same exit predicate at every return,
-- independent of the returned value.
def borrowedScalarProviderInvocation (p : Program) :=
  checkOutcomes .scalar p [] (fun f _ => borrowedExit p f)

theorem borrowedScalarProviderInvocation_sound {p fuel q}
    (ok : borrowedScalarProviderInvocation p fuel q = true) :
    OutcomePath .scalar p [] (fun _ => True) (fun f _ => borrowedExit p f = true) q :=
  checkOutcomes_sound ok

-- An int-result consumed-record provider (M2a): every return discharges everything.
def safeScalarProviderInvocation (p : Program) := checkOutcomes .scalar p [] (fun f _ => f.store.all vacant)

theorem safeScalarProviderInvocation_sound {p fuel q} (ok : safeScalarProviderInvocation p fuel q = true) :
    OutcomePath .scalar p [] (fun _ => True) (fun f _ => f.store.all vacant = true) q :=
  checkOutcomes_sound ok

-- L3d: the null alternative of a nullable entry root. The root slot holds null; no allocation, loan,
-- evidence or interface is premised: only the scalar inputs and the path facts start as for the live
-- alternative. Nothing is established by it: every operation on the root (a field access, a dispatch)
-- has no transition from null, and the null test takes its null successor.
def nullRootStarts (p : Program) : List ExecutionPoint :=
  match p.entryRecord, p.entryRootNullable with
  | some e, true =>
    let store := entryRanged p e ((List.replicate p.slots.length Binding.empty).set e.root .null)
    [⟨0,0,store,⟨0, 0, fun _ => none, fun _ => none, fun _ => none, none, fun _ => none⟩,[],0⟩]
  | _, _ => []

-- Its check: every path returns with nothing live and no loan (the consumed-record providers'
-- `safe…ProviderInvocation`), whatever the result.
def nullRootInvocation (p : Program) (fuel : Nat) (q : ExecutionPoint) : Bool :=
  if p.voidResult then safeProviderInvocation p fuel q else safeScalarProviderInvocation p fuel q

theorem nullRootStarts_empty {p : Program} (h : p.entryRootNullable = false) : nullRootStarts p = [] := by
  unfold nullRootStarts; cases p.entryRecord <;> simp [h]

-- The null start premises nothing: no live allocation and no pending operation.
theorem nullRootStarts_premise_nothing {p : Program} {q : ExecutionPoint} (start : q ∈ nullRootStarts p) :
    (∀ i, q.history.live i = none) ∧ q.history.pending = none := by
  unfold nullRootStarts at start
  split at start
  · simp only [List.mem_singleton] at start
    subst start
    exact ⟨fun _ => rfl, rfl⟩
  · simp at start

-- Its acceptance: every return from the null start leaves nothing live.
theorem nullRootInvocation_sound {p : Program} {fuel q} (ok : nullRootInvocation p fuel q = true) :
    (p.voidResult = true ∧ OutcomePath .void p [] (fun _ => True) (fun f _ => f.store.all vacant = true) q) ∨
    (p.voidResult = false ∧ OutcomePath .scalar p [] (fun _ => True) (fun f _ => f.store.all vacant = true) q) := by
  unfold nullRootInvocation at ok
  cases hv : p.voidResult
  · rw [hv] at ok; exact .inr ⟨rfl, safeScalarProviderInvocation_sound ok⟩
  · rw [hv] at ok; exact .inl ⟨rfl, safeProviderInvocation_sound ok⟩


-- Soundness: every path of a checked borrowed provider ends in a normal return whose
-- actual exit store and history satisfy `borrowHolds`.
theorem borrowedProviderInvocation_sound {p fuel q} (ok : borrowedProviderInvocation p fuel q = true) :
    OutcomePath .void p [] (fun _ => True) (fun f _ => borrowedExit p f = true) q :=
  checkOutcomes_sound ok

-- The legacy invariant (the pre-M3 statements, verbatim). What a borrowed return gives back: the record in its entry lifetime and evidence,
-- unlent, with its declaration and its descriptor designating the instance; the
-- child as `borrowChild` states; and nothing else live.
theorem borrowHoldsLegacy_receiver {f : BlockValues} (ok : borrowHoldsLegacy p f = true) :
    ∃ e layout mode a k z live object, p.entryRecord = some e ∧ p.integerRecord = some layout ∧
      p.receiver = some mode ∧ f.store[e.root]? = some (.bytes (some a) k z) ∧ a = e.inst ∧ k = e.key ∧
      f.history.live e.root = some live ∧ live.identity = .incoming e.root ∧
      live.evidence = (entryRoot e layout).evidence ∧ live.fields = some object ∧
      object.declaration = layout.declaration ∧ permitted f.store e.root false = true ∧
      borrowChild p f e = true := by
  unfold borrowHoldsLegacy at ok
  split at ok
  · rename_i e layout mode he hl hm
    simp only [Bool.and_eq_true] at ok
    obtain ⟨⟨root, child⟩, _⟩ := ok
    split at root
    · rename_i a k z live hs hlive
      simp only [Bool.and_eq_true, beq_iff_eq, decide_eq_true_eq] at root
      obtain ⟨⟨⟨⟨⟨ha, hk⟩, hperm⟩, hid⟩, hev⟩, rest⟩ := root
      split at rest
      · rename_i object initial hf hi
        simp only [Bool.and_eq_true, beq_iff_eq] at rest
        exact ⟨e, layout, mode, a, k, z, live, object, he, hl, hm, hs, ha, hk, hlive,
          by simpa [entryRoot] using hid, hev, hf, rest.1.1, hperm, child⟩
      · simp at rest
    · simp at root
  · simp at ok

-- A shared receiver is given back with every cell exactly as at entry.
theorem borrowHoldsLegacy_shared_unchanged {f : BlockValues} (ok : borrowHoldsLegacy p f = true)
    (shared : p.receiver = some .shared) :
    ∃ e layout live object initial, p.entryRecord = some e ∧ p.integerRecord = some layout ∧
      f.history.live e.root = some live ∧ live.fields = some object ∧
      (entryRoot e layout).fields = some initial ∧ object.cells = initial.cells := by
  unfold borrowHoldsLegacy at ok
  split at ok
  · rename_i e layout mode he hl hm
    rw [shared] at hm
    cases hm
    simp only [Bool.and_eq_true] at ok
    obtain ⟨⟨root, _⟩, _⟩ := ok
    split at root
    · rename_i a k z live hs hlive
      simp only [Bool.and_eq_true] at root
      obtain ⟨_, rest⟩ := root
      split at rest
      · rename_i object initial hf hi
        simp only [Bool.and_eq_true, decide_eq_true_eq] at rest
        exact ⟨e, layout, live, object, initial, he, hl, hlive, hf, hi, rest.2⟩
      · simp at rest
    · simp at root
  · simp at ok

-- The generalized invariant (M3): the same, with the child by its current lifetime. What a borrowed return gives back: the record in its entry lifetime and evidence,
-- unlent, with its declaration and its descriptor designating the instance; the
-- child as `borrowChild` states; and nothing else live.
theorem borrowHoldsReplacing_receiver {f : BlockValues} (ok : borrowHoldsReplacing p f = true) :
    ∃ e layout mode a k z live object, p.entryRecord = some e ∧ p.integerRecord = some layout ∧
      p.receiver = some mode ∧ f.store[e.root]? = some (.bytes (some a) k z) ∧ a = e.inst ∧ k = e.key ∧
      f.history.live e.root = some live ∧ live.identity = .incoming e.root ∧
      live.evidence = (entryRoot e layout).evidence ∧ live.fields = some object ∧
      object.declaration = layout.declaration ∧ permitted f.store e.root false = true ∧
      borrowChildCurrent p f e = true ∧ f.history.pending = none := by
  unfold borrowHoldsReplacing at ok
  split at ok
  · rename_i e layout mode he hl hm
    simp only [Bool.and_eq_true] at ok
    obtain ⟨⟨⟨root, child⟩, pend⟩, _⟩ := ok
    split at root
    · rename_i a k z live hs hlive
      simp only [Bool.and_eq_true, beq_iff_eq, decide_eq_true_eq] at root
      obtain ⟨⟨⟨⟨⟨ha, hk⟩, hperm⟩, hid⟩, hev⟩, rest⟩ := root
      split at rest
      · rename_i object initial hf hi
        simp only [Bool.and_eq_true, beq_iff_eq] at rest
        exact ⟨e, layout, mode, a, k, z, live, object, he, hl, hm, hs, ha, hk, hlive,
          by simpa [entryRoot] using hid, hev, hf, rest.1.1, hperm, child,
          by simpa [Option.isNone_iff_eq_none] using pend⟩
      · simp at rest
    · simp at root
  · simp at ok

-- A shared receiver is given back with every cell exactly as at entry.
theorem borrowHoldsReplacing_shared_unchanged {f : BlockValues} (ok : borrowHoldsReplacing p f = true)
    (shared : p.receiver = some .shared) :
    ∃ e layout live object initial, p.entryRecord = some e ∧ p.integerRecord = some layout ∧
      f.history.live e.root = some live ∧ live.fields = some object ∧
      (entryRoot e layout).fields = some initial ∧ object.cells = initial.cells := by
  unfold borrowHoldsReplacing at ok
  split at ok
  · rename_i e layout mode he hl hm
    rw [shared] at hm
    cases hm
    simp only [Bool.and_eq_true] at ok
    obtain ⟨⟨⟨root, _⟩, _⟩, _⟩ := ok
    split at root
    · rename_i a k z live hs hlive
      simp only [Bool.and_eq_true] at root
      obtain ⟨_, rest⟩ := root
      split at rest
      · rename_i object initial hf hi
        simp only [Bool.and_eq_true, decide_eq_true_eq] at rest
        exact ⟨e, layout, live, object, initial, he, hl, hlive, hf, hi, rest.2⟩
      · simp at rest
    · simp at root
  · simp at ok

-- The receiver exit invariant as checked (`borrowHolds`): the legacy conclusion for a program that
-- does not resize its child, the generalized one for a program that does.
theorem borrowHolds_receiver {f : BlockValues} (ok : borrowHolds p f = true) :
    ∃ e layout mode a k z live object, p.entryRecord = some e ∧ p.integerRecord = some layout ∧
      p.receiver = some mode ∧ f.store[e.root]? = some (.bytes (some a) k z) ∧ a = e.inst ∧ k = e.key ∧
      f.history.live e.root = some live ∧ live.identity = .incoming e.root ∧
      live.evidence = (entryRoot e layout).evidence ∧ live.fields = some object ∧
      object.declaration = layout.declaration ∧ permitted f.store e.root false = true ∧
      (if p.resizesChild then borrowChildCurrent p f e = true ∧ f.history.pending = none
       else borrowChild p f e = true) := by
  unfold borrowHolds at ok
  by_cases r : p.resizesChild = true
  · rw [if_pos r] at ok
    obtain ⟨e, layout, mode, a, k, z, live, object, h1, h2, h3, h4, h5, h6, h7, h8, h9, h10, h11, h12, h13⟩ :=
      borrowHoldsReplacing_receiver ok
    exact ⟨e, layout, mode, a, k, z, live, object, h1, h2, h3, h4, h5, h6, h7, h8, h9, h10, h11, h12, by simpa [r] using h13⟩
  · rw [if_neg r] at ok
    obtain ⟨e, layout, mode, a, k, z, live, object, h1, h2, h3, h4, h5, h6, h7, h8, h9, h10, h11, h12, h13⟩ :=
      borrowHoldsLegacy_receiver ok
    exact ⟨e, layout, mode, a, k, z, live, object, h1, h2, h3, h4, h5, h6, h7, h8, h9, h10, h11, h12, by simpa [r] using h13⟩

-- A shared receiver is given back with every cell exactly as at entry, under either invariant.
theorem borrowHolds_shared_unchanged {f : BlockValues} (ok : borrowHolds p f = true)
    (shared : p.receiver = some .shared) :
    ∃ e layout live object initial, p.entryRecord = some e ∧ p.integerRecord = some layout ∧
      f.history.live e.root = some live ∧ live.fields = some object ∧
      (entryRoot e layout).fields = some initial ∧ object.cells = initial.cells := by
  unfold borrowHolds at ok
  split at ok
  · exact borrowHoldsReplacing_shared_unchanged ok shared
  · exact borrowHoldsLegacy_shared_unchanged ok shared

-- No provider that resizes its child returns with a replacement pending.
theorem borrowHolds_no_pending {f : BlockValues} (ok : borrowHolds p f = true) (r : p.resizesChild = true) :
    f.history.pending = none := by
  obtain ⟨_, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, h⟩ := borrowHolds_receiver ok
  rw [if_pos r] at h
  exact h.2

/-! ### Exported-record construction (factory route)

A pointer-returning construction ends either in NULL with nothing live, or in
the export of one record from the premised instance together with its owned
child, where every premise a consumed-record provider takes at entry holds. -/

-- The checked successful exit (factory route). `exportRoot` is E1 without the
-- caller's view: the root is the premised record captured from the premised
-- instance with the record-sized extent symbol, evidence of exactly that extent and
-- an alignment guarantee that is a multiple of the premised alignment, unlent, with
-- a record object of the configured declaration.
def exportRoot (p : Program) (f : BlockValues) (e : ExitRecord) (layout : IntegerRecordLayout) :
    Option (LiveAllocation × ScalarRecord) :=
  match f.store[e.root]?, f.history.live e.root with
  | some (.bytes (some a) k _), some live =>
    match live.evidence, live.fields with
    | some ev, some object =>
      if a == e.inst && k == e.key && p.literals.lookup e.key == some layout.bytes && ev.allocator == e.inst &&
         ev.extent == layout.bytes && (ev.alignment.any fun al => al > 0 && al % e.alignment == 0) &&
         permitted f.store e.root false && object.declaration == layout.declaration
      then some (live, object) else none
    | _, _ => none
  | _, _ => none

-- E4: the descriptor member references the premised storage, which designates the instance.
def exportDescriptor (p : Program) (f : BlockValues) (e : ExitRecord) (object : ScalarRecord) : Bool :=
  e.descriptor.all fun (m,st) => decide (object.cells[m]? = some (some (.descriptor st))) &&
    designated p f.store st == some e.inst

-- E5/E6: the owned child is live from the instance, unlent, installed in this
-- record lifetime through its declared projection, related to the extent member,
-- which holds exactly the child's captured symbol, and that symbol is positive.
def exportChild (p : Program) (f : BlockValues) (e : ExitRecord) (live : LiveAllocation) (object : ScalarRecord) : Bool :=
  match e.child with
  | none => true
  | some (c,cap) =>
    match f.store[c]?, f.history.live c, p.ownedProjections.find? (·.2 == c) with
    | some (.bytes (some ca) ck _), some child, some (proj,_) =>
      ca == e.inst && permitted f.store c false &&
      decide (f.history.installed c = some (live.identity, proj, child.identity)) &&
      decide (f.history.related c = some (live.identity, cap)) &&
      decide (object.cells[cap]? = some (some (.symbol ck))) && positiveKey p f.store ck
    | _, _, _ => false

-- E3/E7: nothing but the record and its child is live, and neither is lent.
def exportRest (f : BlockValues) (e : ExitRecord) : Bool :=
  let s := f.store.set e.root .empty
  (match e.child with | some (c,_) => s.set c .empty | none => s).all vacant

def checkExport (p : Program) (f : BlockValues) (r : Slot) : Bool :=
  match p.exitRecord, p.integerRecord with
  | some e, some layout =>
    r == e.root && (match exportRoot p f e layout with
      | some (live, object) => exportDescriptor p f e object && exportChild p f e live object && exportRest f e
      | none => false)
  | _, _ => false

def exportHolds (p : Program) (f : BlockValues) : Exit → Bool
  | .null => f.store.all vacant
  | .exported r => checkExport p f r
  | _ => false

def factoryOutcome (p : Program) (point : ExecutionPoint) : Option (BlockValues × Exit) := do
  let block ← p.blocks[point.pc]?
  let .ret e := block.term | none
  return (← evaluateEffects p point block.ops, e)

def checkFactory (p : Program) : Nat → ExecutionPoint → Bool
  | 0, _ => false
  | fuel+1, point =>
    if atReturn p point then (factoryOutcome p point).any fun (f,e) => exportHolds p f e
    else (allNextPoints p point).any fun next => !next.isEmpty && next.all (checkFactory p fuel)

-- Every path from `point` reaches a return whose outcome satisfies `post`.
inductive FactoryPath (p : Program) (post : BlockValues → Exit → Prop) : ExecutionPoint → Prop where
  | done : factoryOutcome p point = some (f,e) → post f e → allNextPoints p point = none → FactoryPath p post point
  | branches : allNextPoints p point = some (first :: rest) →
      (∀ next ∈ first :: rest, FactoryPath p post next) → FactoryPath p post point

-- The factory's exit declarations agree with a consumed-record provider's entry
-- declarations: the same record size and alignment, an exit alignment that is a
-- multiple of the entry premise, every member the provider models present at the
-- same offset with the same kind, and the descriptor, owned and extent members at
-- the same offsets. A live exported child meets both a live and a nullable premise.
def exitMatchesEntry (f c : Program) : Bool :=
  match f.exitRecord, f.integerRecord, c.entryRecord, c.integerRecord with
  | some e, some lf, some e', some lc =>
    lf.bytes == lc.bytes && lf.alignment == lc.alignment && e'.alignment > 0 && e.alignment % e'.alignment == 0 &&
    lc.members.all (fun m => lf.members.any (fun m' => m'.offset == m.offset && decide (m'.kind = m.kind))) &&
    (match e'.descriptor with
     | none => true
     | some (m',_) => e.descriptor.any fun (m,_) => (memberOffset lf m).isSome && memberOffset lf m == memberOffset lc m') &&
    (match e'.child with
     | none => e.child.isNone
     | some c' => e.child.any fun (cs,cap) =>
         (memberOffset lf cap).isSome && memberOffset lf cap == memberOffset lc c'.cap &&
         (ownedOffset f cs).isSome && ownedOffset f cs == ownedOffset c c'.slot)
  | _, _, _, _ => false

theorem checkFactory_sound {p fuel q} (ok : checkFactory p fuel q = true) :
    FactoryPath p (fun f e => exportHolds p f e = true) q := by
  induction fuel generalizing q with
  | zero => simp [checkFactory] at ok
  | succ fuel ih =>
    cases terminal : atReturn p q with
    | true =>
      cases hr : factoryOutcome p q with
      | none => simp [checkFactory,terminal,hr] at ok
      | some pair =>
        obtain ⟨f,e⟩ := pair
        exact .done hr (by simpa [checkFactory,terminal,hr] using ok) (terminal_has_no_successors terminal)
    | false =>
      cases hs : allNextPoints p q with
      | none => simp [checkFactory,terminal,hs] at ok
      | some ns =>
        cases ns with
        | nil => simp [checkFactory,terminal,hs] at ok
        | cons n rest =>
          have all : (n::rest).all (checkFactory p fuel) = true := by
            simpa [checkFactory,terminal,hs] using ok
          exact .branches hs (fun v mem => ih ((List.all_eq_true.mp all) v mem))

/-! ### Factory exit meets the consumed-record entry -/
section ExportedRecord
variable {p c : Program} {f : BlockValues} {r : Slot} {e : ExitRecord} {layout : IntegerRecordLayout}

theorem checkExport_parts (ok : checkExport p f r = true) :
    ∃ e layout live object, p.exitRecord = some e ∧ p.integerRecord = some layout ∧ r = e.root ∧
      exportRoot p f e layout = some (live, object) ∧ exportDescriptor p f e object = true ∧
      exportChild p f e live object = true ∧ exportRest f e = true := by
  unfold checkExport at ok
  cases he : p.exitRecord with
  | none => simp [he] at ok
  | some e =>
    cases hl : p.integerRecord with
    | none => simp [he,hl] at ok
    | some layout =>
      cases hr : exportRoot p f e layout with
      | none => simp [he,hl,hr] at ok
      | some pair =>
        obtain ⟨live,object⟩ := pair
        simp only [he,hl,hr,Bool.and_eq_true,beq_iff_eq] at ok
        exact ⟨e,layout,live,object,rfl,rfl,ok.1,hr,ok.2.1.1,ok.2.1.2,ok.2.2⟩

theorem exportRoot_facts {live object} (h : exportRoot p f e layout = some (live, object)) :
    ∃ n ev al, f.store[e.root]? = some (.bytes (some e.inst) e.key n) ∧ f.history.live e.root = some live ∧
      live.evidence = some ev ∧ ev.allocator = e.inst ∧ ev.extent = layout.bytes ∧ ev.alignment = some al ∧
      0 < al ∧ al % e.alignment = 0 ∧ permitted f.store e.root false = true ∧ live.fields = some object ∧
      p.literals.lookup e.key = some layout.bytes := by
  unfold exportRoot at h
  split at h
  next a k n live' hs hl =>
    split at h
    next ev object' he hf =>
      split at h
      next cond =>
        simp only [Option.some.injEq, Prod.mk.injEq] at h
        obtain ⟨rfl,rfl⟩ := h
        cases hal : ev.alignment with
        | none => simp [hal] at cond
        | some al =>
          simp only [hal,Option.any_some,Bool.and_eq_true,beq_iff_eq,decide_eq_true_eq] at cond
          obtain ⟨⟨⟨⟨⟨⟨⟨rfl,rfl⟩,lit⟩,alloc⟩,ext⟩,pos,md⟩,perm⟩,_⟩ := cond
          exact ⟨n,ev,al,hs,hl,he,alloc,ext,hal,pos,md,perm,hf,lit⟩
      next => simp at h
    next => simp at h
  next => simp at h


theorem exportDescriptor_facts {object} (ok : exportDescriptor p f e object = true) {m st}
    (hd : e.descriptor = some (m,st)) :
    object.cells[m]? = some (some (.descriptor st)) ∧ designated p f.store st = some e.inst := by
  simp only [exportDescriptor,hd,Option.all_some,Bool.and_eq_true,beq_iff_eq,decide_eq_true_eq] at ok
  exact ok

theorem exportChild_facts {live object} (ok : exportChild p f e live object = true) {cs cap}
    (hc : e.child = some (cs,cap)) :
    ∃ ck n child proj, f.store[cs]? = some (.bytes (some e.inst) ck n) ∧ f.history.live cs = some child ∧
      p.ownedProjections.find? (·.2 == cs) = some (proj,cs) ∧
      f.history.installed cs = some (live.identity, proj, child.identity) ∧
      f.history.related cs = some (live.identity, cap) ∧
      object.cells[cap]? = some (some (.symbol ck)) ∧ positiveKey p f.store ck = true ∧
      permitted f.store cs false = true := by
  unfold exportChild at ok
  rw [hc] at ok
  simp only at ok
  split at ok
  next ca ck n child proj slot hs hl hf =>
    simp only [Bool.and_eq_true,beq_iff_eq,decide_eq_true_eq] at ok
    obtain ⟨⟨⟨⟨⟨rfl,perm⟩,inst⟩,rel⟩,cell⟩,pos⟩ := ok
    have same : slot = cs := by
      have := List.find?_some hf
      simpa using this
    subst same
    exact ⟨ck,n,child,proj,hs,hl,hf,inst,rel,cell,pos,perm⟩
  next => simp at ok

-- Nothing but the exported record and its child is live or lent at the exit.
theorem exportRest_facts (ok : exportRest f e = true) {i b} (at_ : f.store[i]? = some b) (root : i ≠ e.root)
    (child : ∀ cs cap, e.child = some (cs,cap) → i ≠ cs) : vacant b = true := by
  unfold exportRest at ok
  have keep : ∀ (t : Store) (j : Slot) (x : Binding), j ≠ i → (t.set j x)[i]? = t[i]? := fun t j x ne =>
    List.getElem?_set_ne ne
  cases hc : e.child with
  | none =>
    simp only [hc] at ok
    have := (List.all_eq_true.mp ok) b (List.mem_of_getElem? (by rw [keep _ _ _ (Ne.symm root)]; exact at_))
    exact this
  | some pair =>
    obtain ⟨cs,cap⟩ := pair
    simp only [hc] at ok
    have ne := child cs cap hc
    have := (List.all_eq_true.mp ok) b (List.mem_of_getElem? (by
      rw [keep _ _ _ (Ne.symm ne), keep _ _ _ (Ne.symm root)]; exact at_))
    exact this

-- The consumed-record provider `c`'s entry premises E1-E7, stated of the factory
-- `p`'s actual exit state `f` and exported root `r`: the very record lifetime,
-- evidence, cells, child lifetime, installation and extent relation of that state,
-- mapped member by member through the configured layouts.
def MeetsEntry (p c : Program) (f : BlockValues) (r : Slot) : Prop :=
  ∃ e e' lf lc live object ev al n,
    p.exitRecord = some e ∧ c.entryRecord = some e' ∧ p.integerRecord = some lf ∧ c.integerRecord = some lc ∧
    r = e.root ∧
    -- E1/E2: the exported value is the root: one live allocation from the premised
    -- instance, exactly the provider record's size, aligned to its premised alignment.
    f.store[e.root]? = some (.bytes (some e.inst) e.key n) ∧ f.history.live e.root = some live ∧
    live.evidence = some ev ∧ ev.allocator = e.inst ∧ ev.extent = lc.bytes ∧
    ev.alignment = some al ∧ 0 < al ∧ al % e'.alignment = 0 ∧ live.fields = some object ∧
    -- The provider's modeled members are the factory's, at the same offsets and kinds.
    (∀ m ∈ lc.members, ∃ m' ∈ lf.members, m'.offset = m.offset ∧ m'.kind = m.kind) ∧
    -- E3/E7: the record is unlent and nothing other than it and its child is live or lent.
    permitted f.store e.root false = true ∧
    (∀ i b, f.store[i]? = some b → i ≠ e.root → (∀ cs cap, e.child = some (cs,cap) → i ≠ cs) → vacant b = true) ∧
    -- E4: the descriptor member at the provider's descriptor offset references storage
    -- designating the instance that captured the record.
    (∀ m' st', e'.descriptor = some (m',st') → ∃ m st, e.descriptor = some (m,st) ∧
       (memberOffset lf m).isSome ∧ memberOffset lf m = memberOffset lc m' ∧
       object.cells[m]? = some (some (.descriptor st)) ∧ designated p f.store st = some ev.allocator) ∧
    -- E5/E6: the child at the provider's owned offset is live from the same instance,
    -- unlent, installed in this record lifetime, related to the member at the provider's
    -- extent offset, which holds exactly its captured symbol, and that extent is positive.
    (∀ ch, e'.child = some ch → ∃ cs cap ck k child proj,
       e.child = some (cs,cap) ∧ (memberOffset lf cap).isSome ∧ memberOffset lf cap = memberOffset lc ch.cap ∧
       (ownedOffset p cs).isSome ∧ ownedOffset p cs = ownedOffset c ch.slot ∧
       f.store[cs]? = some (.bytes (some ev.allocator) ck k) ∧ f.history.live cs = some child ∧
       p.ownedProjections.find? (·.2 == cs) = some (proj,cs) ∧
       f.history.installed cs = some (live.identity, proj, child.identity) ∧
       f.history.related cs = some (live.identity, cap) ∧
       object.cells[cap]? = some (some (.symbol ck)) ∧ positiveKey p f.store ck = true ∧
       permitted f.store cs false = true)

theorem meets_entry_of_parts {live object} (compat : exitMatchesEntry p c = true)
    (he : p.exitRecord = some e) (hl : p.integerRecord = some layout) (root : r = e.root)
    (rootOk : exportRoot p f e layout = some (live, object)) (desc : exportDescriptor p f e object = true)
    (child : exportChild p f e live object = true) (rest : exportRest f e = true) : MeetsEntry p c f r := by
  obtain ⟨n,ev,al,hs,hlive,hev,alloc,ext,hal,pos,md,perm,hf,_⟩ := exportRoot_facts rootOk
  unfold exitMatchesEntry at compat
  rw [he,hl] at compat
  cases he' : c.entryRecord with
  | none => simp [he'] at compat
  | some e' =>
    cases hlc : c.integerRecord with
    | none => simp [he',hlc] at compat
    | some lc =>
      simp only [he',hlc,Bool.and_eq_true] at compat
      obtain ⟨⟨⟨⟨⟨⟨bytes,_⟩,_⟩,dvd⟩,members⟩,dm⟩,cm⟩ := compat
      simp only [beq_iff_eq] at bytes
      simp only [beq_iff_eq] at dvd
      refine ⟨e,e',layout,lc,live,object,ev,al,n,he,he',hl,hlc,root,hs,hlive,hev,alloc,ext.trans bytes,hal,pos,?_,hf,?_,
        perm,fun i b at_ ri ci => exportRest_facts rest at_ ri ci,?_,?_⟩
      · exact Nat.mod_eq_zero_of_dvd (Nat.dvd_trans (Nat.dvd_of_mod_eq_zero dvd) (Nat.dvd_of_mod_eq_zero md))
      · intro m mem
        obtain ⟨m',mem',eqs⟩ := List.any_eq_true.mp (List.all_eq_true.mp members m mem)
        simp only [Bool.and_eq_true,beq_iff_eq,decide_eq_true_eq] at eqs
        exact ⟨m',mem',eqs.1,eqs.2⟩
      · intro m' st' hd'
        rw [hd'] at dm
        cases hd : e.descriptor with
        | none => simp [hd] at dm
        | some pair =>
          obtain ⟨m,st⟩ := pair
          simp only [hd,Option.any_some,Bool.and_eq_true,beq_iff_eq] at dm
          obtain ⟨d1,d2⟩ := exportDescriptor_facts desc hd
          exact ⟨m,st,rfl,dm.1,dm.2,d1,by rw [alloc]; exact d2⟩
      · intro ch hch
        rw [hch] at cm
        cases hc : e.child with
        | none => simp [hc] at cm
        | some pair =>
          obtain ⟨cs,cap⟩ := pair
          simp only [hc,Option.any_some,Bool.and_eq_true,beq_iff_eq] at cm
          obtain ⟨ck,k,chl,proj,f1,f2,f3,f4,f5,f6,f7,f8⟩ := exportChild_facts child hc
          obtain ⟨⟨⟨c1,c2⟩,c3⟩,c4⟩ := cm
          exact ⟨cs,cap,ck,k,chl,proj,rfl,c1,c2,c3,c4,by rw [alloc]; exact f1,f2,f3,f4,f5,f6,f7,f8⟩

theorem FactoryPath.mono {p} {post post' : BlockValues → Exit → Prop} (weaken : ∀ f x, post f x → post' f x) {q}
    (path : FactoryPath p post q) : FactoryPath p post' q := by
  induction path with
  | done hr ok term => exact .done hr (weaken _ _ ok) term
  | branches hs _ ih => exact .branches hs ih


-- Compatibility of a factory's successful exit with a consumed-record provider's
-- entry: every exit checked by `checkExport` meets the provider's E1-E7 premises
-- in that exit's own state (`MeetsEntry`). The only external premises are those
-- the checks rest on: the declared allocator alignment guarantee that supplies the
-- evidence alignment, and the declared allocator and descriptor contracts.
theorem factory_exit_meets_entry (compat : exitMatchesEntry p c = true) (ok : checkExport p f r = true) :
    MeetsEntry p c f r := by
  obtain ⟨e,layout,live,object,he,hl,root,rootOk,desc,child,rest⟩ := checkExport_parts ok
  exact meets_entry_of_parts compat he hl root rootOk desc child rest

-- Every outcome of a checked factory: NULL with nothing live (rejected input or
-- failed construction, every acquired obligation discharged and nothing exported),
-- or the export of a record that meets the provider's entry premises.
theorem factory_outcomes_meet_entry {fuel q} (run : checkFactory p fuel q = true) (compat : exitMatchesEntry p c = true) :
    FactoryPath p (fun f x => (x = .null ∧ f.store.all vacant = true) ∨ ∃ r, x = .exported r ∧ MeetsEntry p c f r) q := by
  refine (checkFactory_sound run).mono ?_
  intro f x ok
  cases x <;> simp only [exportHolds] at ok
  case null => exact .inl ⟨rfl, ok⟩
  case exported r => exact .inr ⟨r, rfl, factory_exit_meets_entry compat ok⟩
  all_goals simp at ok

end ExportedRecord

/-! ### Checked provider composition

A producer's successful exits are transported into a consumed-record provider's
slot and declaration space; the consumer is checked from each transported state
with its own checker. See docs/composition.md. -/
section Composition
variable {p c : Program} {f : BlockValues} {t : ExecutionPoint}

/-! ### Checked provider composition

A producer's successful exits are transported into a consumed-record provider's
slot and declaration space, and the consumer is checked from each transported
state with its own checker. -/

-- The consumer operations composition admits. Their observable state is listed in
-- docs/composition.md; the transport preserves all of it.
def consumerProfile (c : Program) : Bool :=
  c.voidResult && c.entryRecord.isSome && c.blocks.all fun b =>
    (b.ops.all fun op => match op with
      | .borrow .shared _ _ | .finish _ | .loadDescriptor .. | .defineScalar _ | .releaseSized .. | .releaseMember .. => true
      | _ => false) &&
    (match b.term with | .present .. | .edges _ | .ret .plain => true | _ => false)

-- The ordinal of the member at the same offset with the same kind in another layout.
def ordinalAt (src dst : IntegerRecordLayout) (i : Nat) : Option Nat := do
  let m ← src.members[i]?
  dst.members.findIdx? fun m' => m'.offset == m.offset && decide (m'.kind = m.kind)

-- Producer slot → consumer slot: the record, the instance, the record's extent
-- symbol and the child by declaration; every other producer symbol to a fresh
-- consumer slot past the consumer's own (so that tokens and their ranges travel).
def slotMap (p c : Program) (e : ExitRecord) (e' : EntryRecord) (child cchild : Slot) (k : Slot) : Option Slot :=
  if k = e.root then some e'.root
  else if k = e.inst then some e'.inst
  else if k = e.key then some e'.key
  else if k = child then some cchild
  else if p.slots[k]? = some .symbol then some (c.slots.length + k)
  else none

-- An owning binding of the record or child, renamed; nothing else is transported as an owner.
def transportOwner (σ : Slot → Option Slot) : Binding → Option Binding
  | .bytes (some a) k n => do return .bytes (some (← σ a)) (← σ k) n
  | .owner (some a) => do return .owner (some (← σ a))
  | _ => none

def transportCell (σ : Slot → Option Slot) : CellValue → Option CellValue
  | .int v => some (.int v)
  | .pointer v => some (.pointer v)
  | .descriptor st => .descriptor <$> σ st
  | .symbol k => .symbol <$> σ k
  | .function _ => none

def transportEvidence (σ : Slot → Option Slot) (ev : AllocationEvidence) : Option AllocationEvidence := do
  return {ev with allocator := ← σ ev.allocator}


-- Every producer slot other than the record and child carries no obligation, and
-- no other allocation is live.
def onlyExported (f : BlockValues) (root child : Slot) : Bool :=
  (List.range f.store.length).all fun i =>
    i == root || i == child || ((f.store[i]?).all vacant && (f.history.live i).isNone)

def transportStore (p c : Program) (f : BlockValues) (e : ExitRecord) (e' : EntryRecord) (child cchild : Slot)
    (rootB childB : Binding) : Store :=
  ((List.range c.slots.length).map fun i =>
    if i = e'.root then rootB else if i = cchild then childB else Binding.empty) ++
  ((List.range p.slots.length).map fun k =>
    if p.slots[k]? = some .symbol ∧ k ≠ e.key ∧ k ≠ e.root ∧ k ≠ child then (f.store[k]?).getD .empty else .empty)

def transportCells (σ : Slot → Option Slot) (lf lc : IntegerRecordLayout) (object : ScalarRecord) :
    Option (List (Option CellValue)) :=
  (List.range lc.members.length).mapM fun j =>
    match ordinalAt lc lf j with
    | none => none
    | some i => match object.cells[i]? with
      | some (some v) => (transportCell σ v).map some
      | _ => some none


def transportHistory (f : BlockValues) (e' : EntryRecord) (cchild ccap : Nat) (projC : OwnedProjection)
    (rootLive childLive : LiveAllocation) : AllocationHistory :=
  { next := f.history.next, contentEpoch := f.history.contentEpoch,
    live := fun i => if i = e'.root then some rootLive else if i = cchild then some childLive else none,
    installed := fun i => if i = cchild then some (rootLive.identity, projC, childLive.identity) else none,
    related := fun i => if i = cchild then some (rootLive.identity, ccap) else none }

-- The producer's child is installed in this record lifetime through the member the
-- consumer's projection names, and related to the member the consumer's extent names.
def childLinked (f : BlockValues) (lf lc : IntegerRecordLayout) (cs cap : Nat) (ccap : Nat)
    (projC : OwnedProjection) (live child : LiveAllocation) : Bool :=
  match f.history.installed cs, f.history.related cs with
  | some (rid, proj, cid), some (rr, rm) =>
    decide (rid = live.identity ∧ cid = child.identity ∧ rr = live.identity) && proj.record == lf.declaration &&
    projC.record == lc.declaration && ordinalAt lf lc proj.member == some projC.member &&
    ordinalAt lf lc rm == some ccap && rm == cap
  | _, _ => false

def transportChildEvidence (σ : Slot → Option Slot) (child : LiveAllocation) : Option (Option AllocationEvidence) :=
  match child.evidence with
  | none => some none
  | some v => (transportEvidence σ v).map some

def transportExit (p c : Program) (f : BlockValues) : Option ExecutionPoint :=
  match p.exitRecord, c.entryRecord, p.integerRecord, c.integerRecord with
  | some e, some e', some lf, some lc =>
    match e.child, e'.child with
    | some (cs, cap), some ch =>
      let σ := slotMap p c e e' cs ch.slot
      match f.store[e.root]?, f.store[cs]?, f.history.live e.root, f.history.live cs,
            c.ownedProjections.find? (·.2 == ch.slot) with
      | some rb, some cb, some live, some child, some (projC, _) =>
        match transportOwner σ rb, transportOwner σ cb, live.evidence, live.fields with
        | some rootB, some childB, some ev, some object =>
          match transportCells σ lf lc object, transportEvidence σ ev, transportChildEvidence σ child with
          | some cells, some ev', some childEv =>
            if exitMatchesEntry p c && consumerProfile c && onlyExported f e.root cs &&
               e'.root != ch.slot && e'.root < c.slots.length && ch.slot < c.slots.length &&
               f.store[e.inst]? == some .empty && c.allocatorInstances.contains e'.inst &&
               object.declaration == lf.declaration && childLinked f lf lc cs cap ch.cap projC live child then
              some ⟨0, 0, transportStore p c f e e' cs ch.slot rootB childB,
                transportHistory f e' ch.slot ch.cap projC
                  {live with object := some (.record ⟨lc.declaration, cells⟩), evidence := some ev'}
                  {child with evidence := childEv}, [], 0⟩
            else none
          | _, _, _ => none
        | _, _, _, _ => none
      | _, _, _, _, _ => none
    | _, _ => none
  | _, _, _, _ => none


theorem transportExit_spec (h : transportExit p c f = some t) :
    ∃ e e' lf lc cs cap ch live child projC rootB childB ev object cells ev' childEv,
      p.exitRecord = some e ∧ c.entryRecord = some e' ∧ p.integerRecord = some lf ∧ c.integerRecord = some lc ∧
      e.child = some (cs,cap) ∧ e'.child = some ch ∧
      (f.store[e.root]?).bind (transportOwner (slotMap p c e e' cs ch.slot)) = some rootB ∧
      (f.store[cs]?).bind (transportOwner (slotMap p c e e' cs ch.slot)) = some childB ∧
      f.history.live e.root = some live ∧ f.history.live cs = some child ∧
      (c.ownedProjections.find? (·.2 == ch.slot)).map Prod.fst = some projC ∧
      live.evidence = some ev ∧ live.fields = some object ∧
      transportCells (slotMap p c e e' cs ch.slot) lf lc object = some cells ∧
      transportEvidence (slotMap p c e e' cs ch.slot) ev = some ev' ∧
      transportChildEvidence (slotMap p c e e' cs ch.slot) child = some childEv ∧
      exitMatchesEntry p c = true ∧ consumerProfile c = true ∧ onlyExported f e.root cs = true ∧
      e'.root ≠ ch.slot ∧ e'.root < c.slots.length ∧ ch.slot < c.slots.length ∧
      f.store[e.inst]? = some .empty ∧ c.allocatorInstances.contains e'.inst = true ∧
      childLinked f lf lc cs cap ch.cap projC live child = true ∧
      t = ⟨0, 0, transportStore p c f e e' cs ch.slot rootB childB,
        transportHistory f e' ch.slot ch.cap projC
          {live with object := some (.record ⟨lc.declaration, cells⟩), evidence := some ev'}
          {child with evidence := childEv}, [], 0⟩ := by
  unfold transportExit at h
  split at h
  next e e' lf lc he he' hlf hlc =>
    split at h
    next cs cap ch hc hch =>
      split at h
      next rb cb live child projC x hs hcs hl hcl hp =>
        dsimp only at h
        split at h
        next rootB childB ev object hr hcb hev hob =>
          split at h
          next cells ev' childEv hcells hev' hce =>
            split at h
            next cond =>
              simp only [Bool.and_eq_true,beq_iff_eq,bne_iff_ne,ne_eq,decide_eq_true_eq] at cond
              obtain ⟨⟨⟨⟨⟨⟨⟨⟨⟨m1,m2⟩,m3⟩,r1⟩,r2⟩,r3⟩,m4⟩,m5⟩,m6⟩,m7⟩ := cond
              simp only [Option.some.injEq] at h
              refine ⟨e,e',lf,lc,cs,cap,ch,live,child,projC,rootB,childB,ev,object,cells,ev',childEv,
                he,he',hlf,hlc,hc,hch,by simp [hs,hr],by simp [hcs,hcb],hl,hcl,by simp [hp],hev,hob,hcells,hev',hce,
                m1,m2,m3,r1,r2,r3,m4,m5,m7,h.symm⟩
            next => simp at h
          next => simp at h
        next => simp at h
      next => simp at h
    next => simp at h
  next => simp at h

theorem transportOwner_owner {σ b b'} (h : transportOwner σ b = some b') : owner b' = true ∧ owner b = true := by
  unfold transportOwner at h
  split at h
  · simp only [bind,Option.bind_eq_some,pure,Option.some.injEq] at h
    obtain ⟨_,_,_,_,rfl⟩ := h; simp [owner]
  · simp only [bind,Option.bind_eq_some,pure,Option.some.injEq] at h
    obtain ⟨_,_,rfl⟩ := h; simp [owner]
  · simp at h

-- Transport creates, duplicates and discards no obligation: the producer's only
-- non-vacant bindings are its record and child, and the transported state's only
-- non-vacant bindings are the consumer's record and child, both owners.
theorem transport_obligations (h : transportExit p c f = some t) :
    ∃ e e' cs cap ch, p.exitRecord = some e ∧ c.entryRecord = some e' ∧ e.child = some (cs,cap) ∧
      e'.child = some ch ∧
      (∀ i b, f.store[i]? = some b → vacant b = false → i = e.root ∨ i = cs) ∧
      (∀ i b, t.store[i]? = some b → vacant b = false → i = e'.root ∨ i = ch.slot) ∧
      (t.store[e'.root]?).any owner = true ∧ (t.store[ch.slot]?).any owner = true ∧ e'.root ≠ ch.slot := by
  obtain ⟨e,e',lf,lc,cs,cap,ch,live,child,projC,rootB,childB,ev,object,cells,ev',childEv,
    he,he',_,_,hc,hch,hr,hcb,_,_,_,_,_,_,_,_,_,_,only,ne,rlt,clt,_,_,_,rfl⟩ := transportExit_spec h
  obtain ⟨rb,_,hrb⟩ := Option.bind_eq_some.mp hr
  obtain ⟨cb,_,hcbb⟩ := Option.bind_eq_some.mp hcb
  unfold onlyExported at only
  refine ⟨e,e',cs,cap,ch,he,he',hc,hch,?_,?_,?_,?_,ne⟩
  · intro i b at_ live'
    by_cases r0 : i = e.root
    · exact .inl r0
    · by_cases c0 : i = cs
      · exact .inr c0
      · have := List.all_eq_true.mp only i (List.mem_range.mpr (List.getElem?_eq_some_iff.mp at_).1)
        simp [r0,c0,at_,live'] at this
  · intro i b at_ live'
    simp only [transportStore,List.getElem?_append,List.length_map,List.length_range] at at_
    split at at_
    · rename_i lt
      simp only [List.getElem?_map,List.getElem?_range lt,Option.map_some',Option.some.injEq] at at_
      split at at_
      · left; assumption
      · split at at_
        · right; assumption
        · subst at_; simp [vacant] at live'
    · rename_i ge
      simp only [List.getElem?_map,Option.map_eq_some'] at at_
      obtain ⟨k,hk,rfl⟩ := at_
      have krange := (List.getElem?_eq_some_iff.mp hk).1
      simp only [List.length_range] at krange
      split at live'
      · rename_i cond
        obtain ⟨_,_,kr,kc⟩ := cond
        cases hfk : f.store[k]? with
        | none => simp [hfk,vacant] at live'
        | some bk =>
          have := List.all_eq_true.mp only k (List.mem_range.mpr (List.getElem?_eq_some_iff.mp hfk).1)
          simp [kr,kc,hfk] at this
          simp [hfk,this.1] at live'
      · simp [vacant] at live'
  · simp only [transportStore,List.getElem?_append,List.length_map,List.length_range,rlt,if_true,
      List.getElem?_map,List.getElem?_range rlt,Option.map_some',Option.any_some]
    exact (transportOwner_owner hrb).1
  · simp only [transportStore,List.getElem?_append,List.length_map,List.length_range,clt,if_true,
      List.getElem?_map,List.getElem?_range clt,Option.map_some',Option.any_some,Ne.symm ne,if_false]
    exact (transportOwner_owner hcbb).1

-- Transport keeps the record and child lifetimes and identities, the captured
-- evidence exactly (only the allocator slot is renamed), and the child's
-- installation and extent relation, re-indexed onto the consumer's members at the
-- same offsets. It adds no evidence the producer state does not have.
theorem transport_preserves (h : transportExit p c f = some t) :
    ∃ e e' lf lc cs cap ch live child projC ev ev' childEv,
      p.exitRecord = some e ∧ c.entryRecord = some e' ∧ p.integerRecord = some lf ∧ c.integerRecord = some lc ∧
      e.child = some (cs,cap) ∧ e'.child = some ch ∧
      f.history.live e.root = some live ∧ f.history.live cs = some child ∧
      (t.history.live e'.root).map (·.identity) = some live.identity ∧
      (t.history.live ch.slot).map (·.identity) = some child.identity ∧
      live.evidence = some ev ∧ (t.history.live e'.root).bind (·.evidence) = some ev' ∧
      ev'.extent = ev.extent ∧ ev'.alignment = ev.alignment ∧
      slotMap p c e e' cs ch.slot ev.allocator = some ev'.allocator ∧
      (t.history.live ch.slot).bind (·.evidence) = childEv ∧ (childEv.isSome ↔ child.evidence.isSome) ∧
      f.history.related cs = some (live.identity, cap) ∧ t.history.related ch.slot = some (live.identity, ch.cap) ∧
      ordinalAt lf lc cap = some ch.cap ∧
      t.history.installed ch.slot = some (live.identity, projC, child.identity) ∧
      (c.ownedProjections.find? (·.2 == ch.slot)).map Prod.fst = some projC ∧
      (∀ i, i ≠ e'.root → i ≠ ch.slot → t.history.live i = none) ∧ t.history.next = f.history.next := by
  obtain ⟨e,e',lf,lc,cs,cap,ch,live,child,projC,rootB,childB,ev,object,cells,ev',childEv,
    he,he',hlf,hlc,hc,hch,_,_,hl,hcl,hp,hev,_,_,hev',hce,_,_,_,ne,_,_,_,_,linked,rfl⟩ := transportExit_spec h
  unfold childLinked at linked
  cases hi : f.history.installed cs with
  | none => simp [hi] at linked
  | some ins =>
    cases hrel : f.history.related cs with
    | none => simp [hi,hrel] at linked
    | some rel =>
      obtain ⟨rid,proj,cid⟩ := ins
      obtain ⟨rr,rm⟩ := rel
      simp only [hi,hrel,Bool.and_eq_true,beq_iff_eq,decide_eq_true_eq] at linked
      obtain ⟨⟨⟨⟨⟨⟨rfl,rfl,rfl⟩,_⟩,_⟩,_⟩,ord⟩,rfl⟩ := linked
      unfold transportEvidence at hev'
      simp only [bind,Option.bind_eq_some,pure,Option.some.injEq] at hev'
      obtain ⟨a,ha,rfl⟩ := hev'
      refine ⟨e,e',lf,lc,cs,rm,ch,live,child,projC,ev,{ev with allocator := a},childEv,
        he,he',hlf,hlc,hc,hch,hl,hcl,?_,?_,hev,?_,rfl,rfl,ha,?_,?_,hrel,?_,ord,?_,hp,?_,rfl⟩
      · simp [transportHistory]
      · simp [transportHistory,ne.symm]
      · simp [transportHistory]
      · simp [transportHistory,ne.symm]
      · unfold transportChildEvidence at hce
        cases hv : child.evidence with
        | none => simp [hv] at hce; simp [hce]
        | some v =>
          simp only [hv,Option.map_eq_some'] at hce
          obtain ⟨_,_,rfl⟩ := hce
          simp
      · simp [transportHistory]
      · simp [transportHistory]
      · intro i r c'
        simp [transportHistory,r,c']

-- A producer's every path checked against an arbitrary outcome predicate.
def checkProducer (p : Program) (post : BlockValues → Exit → Bool) : Nat → ExecutionPoint → Bool
  | 0, _ => false
  | fuel+1, point =>
    if atReturn p point then (factoryOutcome p point).any fun (f,e) => post f e
    else (allNextPoints p point).any fun next => !next.isEmpty && next.all (checkProducer p post fuel)

theorem checkProducer_sound {post fuel q} (ok : checkProducer p post fuel q = true) :
    FactoryPath p (fun f e => post f e = true) q := by
  induction fuel generalizing q with
  | zero => simp [checkProducer] at ok
  | succ fuel ih =>
    cases terminal : atReturn p q with
    | true =>
      cases hr : factoryOutcome p q with
      | none => simp [checkProducer,terminal,hr] at ok
      | some pair =>
        obtain ⟨f,e⟩ := pair
        exact .done hr (by simpa [checkProducer,terminal,hr] using ok) (terminal_has_no_successors terminal)
    | false =>
      cases hs : allNextPoints p q with
      | none => simp [checkProducer,terminal,hs] at ok
      | some ns =>
        cases ns with
        | nil => simp [checkProducer,terminal,hs] at ok
        | cons n rest =>
          have all : (n::rest).all (checkProducer p post fuel) = true := by
            simpa [checkProducer,terminal,hs] using ok
          exact .branches hs (fun v mem => ih ((List.all_eq_true.mp all) v mem))

-- Rejected input and failed construction end with nothing live and never invoke the
-- consumer; a successful export must pass the producer's exit check, transport into
-- the consumer's space, and the consumer's own checker from that state.
def composedOutcome (p c : Program) (cfuel : Nat) (f : BlockValues) : Exit → Bool
  | .null => f.store.all vacant
  | .exported r => checkExport p f r && (match transportExit p c f with
      | some q => safeProviderInvocation c cfuel q
      | none => false)
  | _ => false

def checkComposition (p c : Program) (fuel cfuel : Nat) (q : ExecutionPoint) : Bool :=
  checkProducer p (composedOutcome p c cfuel) fuel q

-- Checked provider composition. Every outcome of the producer is NULL with nothing
-- live, or an export whose actual exit state passes the producer's exit check, meets
-- the consumer's entry premises, transports, and from whose transport every path of
-- the consumer ends with every binding vacant.
theorem composition_outcomes {fuel cfuel q} (run : checkComposition p c fuel cfuel q = true) :
    FactoryPath p (fun f x => (x = .null ∧ f.store.all vacant = true) ∨
      ∃ r t, x = .exported r ∧ checkExport p f r = true ∧ MeetsEntry p c f r ∧ transportExit p c f = some t ∧
        OutcomePath .void c [] (fun _ => True) (fun g _ => g.store.all vacant = true) t) q := by
  refine (checkProducer_sound run).mono ?_
  intro f x ok
  cases x <;> simp only [composedOutcome] at ok
  case null => exact .inl ⟨rfl, ok⟩
  case exported r =>
    simp only [Bool.and_eq_true] at ok
    obtain ⟨exp, rest⟩ := ok
    cases ht : transportExit p c f with
    | none => simp [ht] at rest
    | some t =>
      simp only [ht] at rest
      obtain ⟨_,_,_,_,_,_,_,_,_,_,_,_,_,_,_,_,_,_,_,_,_,_,_,_,_,_,_,_,_,_,_,_,_,compat,_⟩ := transportExit_spec ht
      exact .inr ⟨r, t, rfl, exp, factory_exit_meets_entry compat exp, rfl, safeProviderInvocation_sound rest⟩
  all_goals simp at ok

end Composition

/-! ### Interface identity (L3a)

A record's function-pointer table, at a configured byte range, is bound to the designators its slots
hold. An interface has two origins, kept distinct:
  * **established** at a verified factory's export, from the export state's function cells
    (`exportedInterface`); nothing else establishes one;
  * **premised** at a provider's entry (`entry_interface`), for the receiver's entry lifetime
    (`receiverInterface`): carried there by contract closure from an established one, or imported
    with provenance (L3d). A premise grants no ownership, permission or dispatch authority.

Identity is the record's lifetime (`AllocationName`), never a function-pointer value: the receiver's
interface exists only while the receiver is live in its entry lifetime. Slot immutability is not
inferred from the factory's initialization: a program carrying an interface is admitted only if every
record write's byte footprint, from the configured layout, is disjoint from the table
(`interfaceFootprintOk`), and operations whose footprint is not established are refused. -/
section InterfaceIdentity
variable {p c : Program} {f : BlockValues}



def memberSpan (p : Program) (member : Nat) : Option (Nat × Nat) := do
  let l ← p.integerRecord
  let m ← l.members[member]?
  return (m.offset, memberBytes l m)

def disjointSpan (a b : Nat × Nat) : Bool := a.1 + a.2 ≤ b.1 || b.1 + b.2 ≤ a.1

-- The record bytes an admitted effect writes: `some []` (none of the record's bytes: reads, scalar
-- locals, the owned child's bytes, releases, which end a lifetime), the written member spans, or `none`:
-- not admitted beside an interface, because its effect on the table is not established.
def recordWrites (p : Program) : Effect → Option (List (Nat × Nat))
  | .storeMember _ place _ => (memberSpan p place.member).map ([·])
  | .storePointer _ _ m _ | .storeDescriptor _ _ m _ | .storeValue _ _ m _ | .storeFunction _ _ m _ =>
    (memberSpan p m).map ([·])
  | .move _ dst | .setNull dst => match p.ownedProjections.find? (·.2 == dst) with
    | some (proj, _) => (memberSpan p proj.member).map ([·])
    | none => some []
  | .borrow .. | .finish _ | .loadMember .. | .testPointer .. | .loadDescriptor .. | .loadValue ..
  | .defineScalar _ | .valueArith .. | .valueScale .. | .valueSet .. | .valueInput .. | .copyBytes ..
  | .destroy .. | .destroySized .. | .releaseSized .. | .releaseMember .. | .allocatorCopy ..
  | .allocatorRequire .. => some []
  | _ => none

-- Terminators that write no record byte outside members established disjoint from the table. An acquisition
-- into a member, a whole-allocation resize or a replacement is refused beside an interface; a child resize
-- writes the child only; a dispatch writes what its provider writes, whose own admission established it disjoint
-- from the same table (the provider premises the receiver's interface, table included).
def termWritesNoRecord : Term → Bool
  | .impossible | .ret _ | .edges _ | .branchValue .. | .present .. | .compare .. | .query .. | .resizeChild ..
  | .dispatch .. | .call .. | .callNullable .. | .create .. | .createSized _ _ _ _ _ none | .createValue _ _ _ _ _ none => true
  | _ => false

-- The admission of a program carrying an entry interface (legacy programs: true).
def interfaceFootprintOk (p : Program) : Bool :=
  match p.interfaceTable, p.entryInterface with
  | some t, some _ => p.blocks.all fun b => termWritesNoRecord b.term &&
      b.ops.all fun op => (recordWrites p op).any (·.all (disjointSpan · t))
  | _, _ => true


/-! #### Soundness -/

-- S1 (established): every slot of an exported interface is a function member of the configured layout,
-- inside the table, whose cell in the export state's record holds that designator.
theorem exportedInterface_slots {I} (h : exportedInterface p f = some I) :
    ∃ o n e l live object, p.interfaceTable = some (o, n) ∧ p.exitRecord = some e ∧ p.integerRecord = some l ∧
      f.history.live e.root = some live ∧ live.fields = some object ∧ I.table = (o, n) ∧
      tiles o n (l.pointerBits / 8) I.slots = true ∧
      ∀ s ∈ I.slots, ∃ (m : RecordMember) (i : Nat), l.members[i]? = some m ∧ m.kind = .function ∧ m.offset = s.1 ∧
        o ≤ m.offset ∧ m.offset < o + n ∧ object.cells[i]? = some (some (.function s.2)) := by
  unfold exportedInterface at h
  cases ht : p.interfaceTable with
  | none => simp [ht] at h
  | some t =>
  obtain ⟨o, n⟩ := t
  cases he : p.exitRecord with
  | none => simp [ht, he] at h
  | some e =>
  cases hl : p.integerRecord with
  | none => simp [ht, he, hl] at h
  | some l =>
  simp only [ht, he, hl] at h
  cases hv : f.history.live e.root with
  | none => simp [hv] at h
  | some live =>
  simp only [hv] at h
  cases hf : live.fields with
  | none => simp [hf] at h
  | some object =>
  simp only [hf] at h
  split at h
  · rename_i ok
    simp only [Option.some.injEq] at h
    subst h
    simp only [Bool.and_eq_true] at ok
    refine ⟨o, n, e, l, live, object, rfl, rfl, rfl, hv, hf, rfl, ok.2, fun s mem => ?_⟩
    obtain ⟨⟨m, i⟩, inT, hs⟩ := List.mem_filterMap.mp mem
    obtain ⟨mem', range⟩ := List.mem_filter.mp inT
    simp only [Bool.and_eq_true, decide_eq_true_eq] at range
    have idx : l.members[i]? = some m := by
      obtain ⟨_, lt, eq⟩ := List.mem_zipIdx mem'
      have lt' : i < l.members.length := by simpa using lt
      rw [List.getElem?_eq_getElem lt']
      simp only [Nat.sub_zero] at eq
      exact congrArg some eq.symm
    unfold tableSlot at hs
    split at hs
    · rename_i id hk hc
      split at hs
      · simp only [Option.some.injEq] at hs
        subst hs
        exact ⟨m, i, idx, hk, rfl, range.1, range.2, hc⟩
      · cases hs
    · cases hs
  · cases h

-- S1 (premised): a receiver's interface is the declared entry interface, at a state where the receiver
-- is live in its entry lifetime. A retired receiver, or another lifetime at its slot, has none: address
-- reuse never restores an interface.
theorem receiverInterface_entry {I} (h : receiverInterface p f = some I) :
    ∃ e live, p.entryRecord = some e ∧ f.history.live e.root = some live ∧
      live.identity = .incoming e.root ∧ entryInterfaceOf p = some I := by
  unfold receiverInterface at h
  cases he : p.entryRecord with
  | none => simp [he] at h
  | some e =>
  cases hv : f.history.live e.root with
  | none => simp [he, hv] at h
  | some live =>
  simp only [he, hv] at h
  split at h
  · rename_i ok
    exact ⟨e, live, rfl, hv, ok, h⟩
  · cases h

theorem receiverInterface_retired {e} (he : p.entryRecord = some e) (gone : f.history.live e.root = none) :
    receiverInterface p f = none := by
  simp [receiverInterface, he, gone]

theorem receiverInterface_other_lifetime {e live} (he : p.entryRecord = some e)
    (hv : f.history.live e.root = some live) (other : live.identity ≠ .incoming e.root) :
    receiverInterface p f = none := by
  simp [receiverInterface, he, hv, other]

-- S2: in an admitted program carrying an interface, every effect's record-write footprint is established
-- and disjoint from the configured table, and every terminator writes no record byte.
theorem interfaceFootprint_disjoint {t} (ok : interfaceFootprintOk p = true) (ht : p.interfaceTable = some t)
    (carries : p.entryInterface.isSome = true) :
    ∀ b ∈ p.blocks, termWritesNoRecord b.term = true ∧
      ∀ op ∈ b.ops, ∃ ws, recordWrites p op = some ws ∧ ∀ w ∈ ws, disjointSpan w t = true := by
  intro b mem
  cases hi : p.entryInterface with
  | none => simp [hi] at carries
  | some ss =>
  simp only [interfaceFootprintOk, ht, hi, List.all_eq_true, Bool.and_eq_true] at ok
  obtain ⟨term, ops⟩ := ok b mem
  refine ⟨term, fun op m => ?_⟩
  have := ops op m
  cases hw : recordWrites p op with
  | none => simp [hw] at this
  | some ws =>
    simp only [hw, Option.any_some, List.all_eq_true] at this
    exact ⟨ws, rfl, this⟩

-- S2 (the footprint of a typed member store is exactly that member's configured span).
theorem recordWrites_storeValue {o r m v} : recordWrites p (.storeValue o r m v) = (memberSpan p m).map ([·]) := rfl
theorem recordWrites_storeFunction {o r m id} :
    recordWrites p (.storeFunction o r m id) = (memberSpan p m).map ([·]) := rfl

-- S6: at every return passing the borrowed exit check (after any child reallocation, install or copy),
-- the receiver is live in its entry lifetime, so its interface is exactly the premised one.
theorem borrowedExit_interface (ok : borrowedExit p f = true) : receiverInterface p f = entryInterfaceOf p := by
  obtain ⟨e, _, _, _, _, _, live, _, he, _, _, _, _, _, hv, hid, _⟩ := borrowHolds_receiver (borrowedExit_holds ok)
  simp [receiverInterface, he, hv, hid]

-- Interface closure: an accepted check gives the consumer exactly the interface it premises.
theorem interfaceClosure_sound {I} (ok : interfaceClosure p c f = true) (hc : entryInterfaceOf c = some I) :
    producerInterface p f = some I := by
  unfold interfaceClosure at ok
  cases hi : c.entryInterface with
  | none => simp [entryInterfaceOf, hi] at hc
  | some _ =>
    simp only [hi, Bool.and_eq_true, decide_eq_true_eq] at ok
    rw [← ok.1, hc]

-- S7 (legacy): a program without an entry interface is admitted exactly as before, and a consumer without
-- one adds no closure condition.
theorem interfaceFootprintOk_legacy (h : p.entryInterface = none) : interfaceFootprintOk p = true := by
  unfold interfaceFootprintOk
  split <;> simp_all

theorem interfaceClosure_legacy (h : c.entryInterface = none) : interfaceClosure p c f = true := by
  simp [interfaceClosure, h]

end InterfaceIdentity

/-! ### Contract closure (L1)

A provider's actual return states are compared with a provider's entry premises
(another's, or its own): the entry scalars (E8), the entry relations (E9), the
initialized prefix (E10), the owned child's nullability and positive extent (E5),
each over the producer's own path facts at that return, member by member through
the configured layouts. The structural premises (E1-E7) are the producer's own
exit check (`checkExport` of a factory, `borrowedExit` of a borrowed provider),
with the consumer's declarations at the same offsets. No resource transition,
effect, axiom or simulation theory is added; the consumer is not re-run.

This is abstract contract composition: that the C program makes the calls, with
the same receiver and nothing intervening, is not established. See
docs/contract-closure.md. -/
section ContractClosure
variable {p c : Program} {f : BlockValues}




-- At a borrowed producer's return: its own exit check and the consumer's values premises.
def borrowedClosure (p c : Program) (f : BlockValues) : Bool :=
  borrowedExit p f && closureAt p c f && interfaceClosure p c f

-- At a factory's return: NULL with nothing live, or an export passing the factory's exit check
-- and the consumer's values premises.
def factoryClosure (p c : Program) (f : BlockValues) : Exit → Bool
  | .null => f.store.all vacant
  | .exported r => checkExport p f r && closureAt p c f && interfaceClosure p c f
  | _ => false

-- The return kind of a borrowed provider.
def providerKind (p : Program) : ReturnKind := if p.voidResult then .void else .scalar

-- The closure verdicts: from every premised entry state of a borrowed producer, and from the
-- initial state of a factory.
def borrowedClosureVerdict (p c : Program) : Bool :=
  let fuel := p.blocks.length + 1
  entryMatchesEntry p c && p.receiver.isSome && interfaceFootprintOk p && !(entryStarts p).isEmpty &&
  (entryStarts p).all fun q => checkOutcomes (providerKind p) p [] (fun f _ => borrowedClosure p c f) fuel q

def factoryStart (p : Program) : ExecutionPoint :=
  ExecutionPoint.mk 0 0 (initialStore p) (AllocationHistory.entry (initialStore p) (fun _ => none)) [] 0

def factoryClosureVerdict (p c : Program) : Bool :=
  p.pointerResult && exitMatchesEntry p c && checkProducer p (factoryClosure p c) (p.blocks.length + 1) (factoryStart p)

/-! #### Soundness of the closure check -/

-- The consumer's values premises, stated of member values: `val m` is the value of the consumer's
-- member `m`, `bounds` the values of the child's prefix bounds (M4: at least min of them bytes are
-- initialized; none: no evidence).
def RelationValues (val : Nat → Option Int) : EntryRelation → Prop
  | .le a b => ∃ za zb, val a = some za ∧ val b = some zb ∧ za ≤ zb
  | .leIfPositive x a b => ∃ zx za zb, val x = some zx ∧ val a = some za ∧ val b = some zb ∧ (1 ≤ zx → za ≤ zb)

structure ClosureView where
  member : Nat → Option Int
  bounds : Option (List Int)

def ViewMeets (e' : EntryRecord) (bound : Int) (v : ClosureView) : Prop :=
  (∀ x ∈ e'.scalars, ∃ z, v.member x.1 = some z ∧ 0 ≤ z ∧ z ≤ bound) ∧
  (∀ r ∈ e'.relations, RelationValues v.member r) ∧
  (∀ m, e'.initialized = some m → ∃ z, v.member m = some z ∧ (z ≤ 0 ∨ ∃ bs, v.bounds = some bs ∧ ∀ b ∈ bs, z ≤ b))

-- The view of the producer's return `f` in the consumer's member space, under valuation `env`.
def viewAt (p c : Program) (f : BlockValues) (env : Nat → Int) : ClosureView :=
  ⟨fun m => (closureRow p c f m).map (GraphArithmetic.value · env),
   (closureBounds p f).map (·.map (GraphArithmetic.value · env))⟩

theorem closureRow_length {m r} (h : closureRow p c f m = some r) : r.length = p.slots.length + 1 := by
  unfold closureRow at h
  simp only [bind, Option.bind_eq_some] at h
  obtain ⟨_, _, _, _, _, _, _, _, h⟩ := h
  exact memberRow_length h

theorem closureBounds_length {bs} (h : closureBounds p f = some bs) : ∀ b ∈ bs, b.length = p.slots.length + 1 := by
  unfold closureBounds at h
  simp only [bind, Option.bind_eq_some] at h
  obtain ⟨cs, _, h⟩ := h
  obtain ⟨_, _, _, _, _, rfl⟩ := childBounds_current h
  intro b mem
  rcases List.mem_append.mp mem with m | m
  · obtain ⟨_, _, rfl⟩ := List.mem_map.mp m; exact symbolRow_length p _
  · split at m <;> simp at m
    subst m; exact symbolRow_length p _

theorem closureScalar_sound {m} (ok : closureScalar p c f m = true) :
    ∃ r, closureRow p c f m = some r ∧ ∀ env, ExitPremises p f.store (closureFacts p f) env →
      0 ≤ GraphArithmetic.value r env ∧ GraphArithmetic.value r env ≤ sizeMax c := by
  unfold closureScalar at ok
  cases hr : closureRow p c f m with
  | none => simp [hr] at ok
  | some r =>
    simp only [hr, bind, Option.bind, pure, Option.getD, Bool.and_eq_true] at ok
    refine ⟨r, rfl, fun env premises => ?_⟩
    have valid := pathContext_sound premises.1 premises.2
    have lo := pathEntails_sound ok.1 valid
    have hi := pathEntails_sound ok.2 valid
    rw [value_rowSub env ((rowConst_length p 0).trans (closureRow_length hr).symm), value_rowConst] at lo
    rw [value_rowSub env ((closureRow_length hr).trans (rowConst_length p _).symm), value_rowConst] at hi
    exact ⟨Int.le_of_sub_nonpos lo, Int.le_of_sub_nonpos hi⟩

theorem closureRelation_sound {r} (ok : closureRelation p c f r = true) (env : Nat → Int)
    (premises : ExitPremises p f.store (closureFacts p f) env) :
    RelationValues (viewAt p c f env).member r := by
  cases r with
  | le a b =>
    unfold closureRelation at ok
    cases ha : closureRow p c f a with
    | none => simp [ha] at ok
    | some ra =>
    cases hb : closureRow p c f b with
    | none => simp [ha, hb] at ok
    | some rb =>
    simp only [ha, hb, bind, Option.bind, pure, Option.getD] at ok
    have := pathEntails_sound ok (pathContext_sound premises.1 premises.2)
    rw [value_rowSub env ((closureRow_length ha).trans (closureRow_length hb).symm)] at this
    exact ⟨GraphArithmetic.value ra env, GraphArithmetic.value rb env, by simp [viewAt, ha], by simp [viewAt, hb], by omega⟩
  | leIfPositive x a b =>
    unfold closureRelation at ok
    cases hx : closureRow p c f x with
    | none => simp [hx] at ok
    | some rx =>
    cases ha : closureRow p c f a with
    | none => simp [hx, ha] at ok
    | some ra =>
    cases hb : closureRow p c f b with
    | none => simp [hx, ha, hb] at ok
    | some rb =>
    simp only [hx, ha, hb, bind, Option.bind, pure, Option.getD] at ok
    refine ⟨GraphArithmetic.value rx env, GraphArithmetic.value ra env, GraphArithmetic.value rb env,
      by simp [viewAt, hx], by simp [viewAt, ha], by simp [viewAt, hb], fun pos => ?_⟩
    rcases Bool.or_eq_true_iff.mp ok with nonpos | conditional
    · have := pathEntails_sound nonpos (pathContext_sound premises.1 premises.2); omega
    · have assume : GraphArithmetic.value (rowSub (rowConst p 1) rx) env ≤ 0 := by
        rw [value_rowSub env ((rowConst_length p 1).trans (closureRow_length hx).symm)]
        have := value_rowConst p 1 env
        omega
      have base : GraphArithmetic.Holds ((rowSub (rowConst p 1) rx :: closureFacts p f) ++ rangeRows p f.store ++
          relationRows p) env := by
        intro r mem
        simp only [List.cons_append, List.mem_cons] at mem
        rcases mem with rfl | inner
        · exact assume
        · exact premises.1 r inner
      have := pathEntails_sound conditional (pathContext_sound base premises.2)
      rw [value_rowSub env ((closureRow_length ha).trans (closureRow_length hb).symm)] at this
      omega

theorem closurePrefix_sound {m} (ok : closurePrefix p c f m = true) (env : Nat → Int)
    (premises : ExitPremises p f.store (closureFacts p f) env) :
    ∃ z, (viewAt p c f env).member m = some z ∧
      (z ≤ 0 ∨ ∃ bs, (viewAt p c f env).bounds = some bs ∧ ∀ b ∈ bs, z ≤ b) := by
  unfold closurePrefix at ok
  have valid := pathContext_sound premises.1 premises.2
  cases hl : closureRow p c f m with
  | none => simp [hl] at ok
  | some rl =>
    refine ⟨GraphArithmetic.value rl env, by simp [viewAt, hl], ?_⟩
    simp only [hl] at ok
    rcases Bool.or_eq_true_iff.mp ok with zero | bounded
    · exact .inl (pathEntails_sound zero valid)
    · cases hb : closureBounds p f with
      | none => simp [hb] at bounded
      | some bs =>
        simp only [hb, List.all_eq_true] at bounded
        refine .inr ⟨bs.map (GraphArithmetic.value · env), by simp [viewAt, hb], fun z mem => ?_⟩
        obtain ⟨b, inb, rfl⟩ := List.mem_map.mp mem
        have := pathEntails_sound (bounded b inb) valid
        rw [value_rowSub env ((closureRow_length hl).trans (closureBounds_length hb b inb).symm)] at this
        omega

-- An accepted closure: under every valuation satisfying the producer's path premises at the
-- return, the return's member values meet the consumer's values premises (E8-E10).
theorem closureAt_meets {e'} (ok : closureAt p c f = true) (he : c.entryRecord = some e') (env : Nat → Int)
    (premises : ExitPremises p f.store (closureFacts p f) env) :
    ViewMeets e' (sizeMax c) (viewAt p c f env) := by
  unfold closureAt at ok
  rw [he] at ok
  simp only [Bool.and_eq_true, List.all_eq_true] at ok
  obtain ⟨⟨⟨sc, rel⟩, pre⟩, _⟩ := ok
  refine ⟨fun x mem => ?_, fun r mem => closureRelation_sound (rel r mem) env premises, fun m hm => ?_⟩
  · obtain ⟨r, hr, bounds⟩ := closureScalar_sound (sc x mem)
    obtain ⟨lo, hi⟩ := bounds env premises
    exact ⟨GraphArithmetic.value r env, by simp [viewAt, hr], lo, hi⟩
  · rw [hm] at pre
    exact closurePrefix_sound pre env premises

theorem childPositive_sound {cs nullable} (ok : childPositive p f cs nullable = true) :
    (f.store[cs]? = some .null ∧ nullable = true) ∨
    (∃ a k n, f.store[cs]? = some (.bytes (some a) k n) ∧
      (positiveKey p f.store k = true ∨ ∀ env, ExitPremises p f.store (closureFacts p f) env →
        1 ≤ GraphArithmetic.value (symbolRow p k) env)) ∨
    (∃ a live, f.store[cs]? = some (.owner (some a)) ∧ p.exitRecord = none ∧ f.history.live cs = some live ∧
      live.identity = .incoming cs) := by
  unfold childPositive at ok
  cases hs : f.store[cs]? with
  | none => simp [hs] at ok
  | some b =>
    rw [hs] at ok
    cases b with
    | null => exact .inl ⟨rfl, ok⟩
    | bytes a k n =>
      cases a with
      | none => simp at ok
      | some a =>
        simp only at ok
        rcases Bool.or_eq_true_iff.mp ok with pos | ent
        · exact .inr (.inl ⟨a, k, n, rfl, .inl pos⟩)
        · refine .inr (.inl ⟨a, k, n, rfl, .inr fun env premises => ?_⟩)
          have := pathEntails_sound ent (pathContext_sound premises.1 premises.2)
          rw [value_rowSub env ((rowConst_length p 1).trans (symbolRow_length p k).symm), value_rowConst] at this
          omega
    | owner a =>
      cases a with
      | none => simp at ok
      | some a =>
        simp only [Bool.and_eq_true, Option.isNone_iff_eq_none] at ok
        obtain ⟨none_, live_ok⟩ := ok
        cases hl : f.history.live cs with
        | none => simp [hl] at live_ok
        | some live =>
          simp only [hl, Option.any_some, decide_eq_true_eq] at live_ok
          exact .inr (.inr ⟨a, live, rfl, none_, rfl, live_ok⟩)
    | _ => simp at ok

-- E5 of an accepted closure, at the return: the child is null only where the consumer admits it;
-- otherwise a captured symbol positive by its range or entailed `≥ 1`, or the producer's own entry
-- child in its entry lifetime (a borrowed producer), whose positive extent is that entry's premise.
theorem closureAt_child {e'} (ok : closureAt p c f = true) (he : c.entryRecord = some e') :
    (producerChild p = none ∧ e'.child = none) ∨
    ∃ cs ch, producerChild p = some cs ∧ e'.child = some ch ∧ childPositive p f cs ch.nullable = true := by
  unfold closureAt at ok
  rw [he] at ok
  simp only [Bool.and_eq_true] at ok
  have child := ok.2
  unfold closureChild at child
  rw [he] at child
  cases hc : e'.child with
  | none =>
    cases hp : producerChild p with
    | none => exact .inl ⟨rfl, rfl⟩
    | some _ => simp [hc, hp] at child
  | some ch =>
    cases hp : producerChild p with
    | none => simp [hc, hp] at child
    | some cs => simp only [hc, hp] at child; exact .inr ⟨cs, ch, rfl, rfl, child⟩

/-! #### Returns, and the inductive append closure -/

-- One modeled return of `p` reached from `q`: a return point, or a successor's return.
inductive Returns (kind : ReturnKind) (p : Program) : ExecutionPoint → BlockValues → kind.Evidence → Prop where
  | here {q f r} : evaluateOutcomeAt kind p q [] = some (f, r) → allNextPoints p q = none → Returns kind p q f r
  | next {q q' f r} {ns : List ExecutionPoint} : allNextPoints p q = some ns → q' ∈ ns → Returns kind p q' f r →
      Returns kind p q f r

theorem OutcomePath.returns {kind p allowed post q f r} (path : OutcomePath kind p [] allowed post q)
    (ret : Returns kind p q f r) : post f r := by
  induction path with
  | done _ hr ok term =>
    cases ret with
    | here hr' _ => rw [hr] at hr'; cases hr'; exact ok
    | next hs _ _ => rw [term] at hs; cases hs
  | step _ hs _ ih =>
    cases ret with
    | here _ term => rw [hs] at term; cases term
    | next hs' mem rest =>
      rw [hs] at hs'; cases hs'
      simp only [List.mem_singleton] at mem; subst mem; exact ih rest
  | branches _ hs _ ih =>
    cases ret with
    | here _ term => rw [hs] at term; cases term
    | next hs' mem rest => rw [hs] at hs'; cases hs'; exact ih _ mem rest

-- One modeled return of a factory reached from `q`.
inductive FactoryReturns (p : Program) : ExecutionPoint → BlockValues → Exit → Prop where
  | here {q f x} : factoryOutcome p q = some (f, x) → allNextPoints p q = none → FactoryReturns p q f x
  | next {q q' f x} {ns : List ExecutionPoint} : allNextPoints p q = some ns → q' ∈ ns → FactoryReturns p q' f x →
      FactoryReturns p q f x

theorem FactoryPath.returns {p post q f x} (path : FactoryPath p post q) (ret : FactoryReturns p q f x) :
    post f x := by
  induction path with
  | done hr ok term =>
    cases ret with
    | here hr' _ => rw [hr] at hr'; cases hr'; exact ok
    | next hs _ _ => rw [term] at hs; cases hs
  | branches hs _ ih =>
    cases ret with
    | here _ term => rw [hs] at term; cases term
    | next hs' mem rest => rw [hs] at hs'; cases hs'; exact ih _ mem rest

theorem borrowedClosure_returns {kind q fr r} (ok : checkOutcomes kind p [] (fun f _ => borrowedClosure p c f)
    (p.blocks.length + 1) q = true) (ret : Returns kind p q fr r) : borrowedClosure p c fr = true :=
  (checkOutcomes_sound ok).returns ret

theorem borrowedClosureVerdict_returns {q fr r} (ok : borrowedClosureVerdict p c = true) (start : q ∈ entryStarts p)
    (ret : Returns (providerKind p) p q fr r) :
    entryMatchesEntry p c = true ∧ borrowedExit p fr = true ∧ closureAt p c fr = true := by
  unfold borrowedClosureVerdict at ok
  simp only [Bool.and_eq_true, List.all_eq_true] at ok
  obtain ⟨⟨⟨⟨decl, _⟩, _⟩, _⟩, all⟩ := ok
  have run := all q start
  have bc : borrowedClosure p c fr = true := borrowedClosure_returns run ret
  simp only [borrowedClosure, Bool.and_eq_true] at bc
  exact ⟨decl, bc.1.1, bc.1.2⟩

theorem factoryClosureVerdict_returns {fr x} (ok : factoryClosureVerdict p c = true)
    (ret : FactoryReturns p (factoryStart p) fr x) :
    exitMatchesEntry p c = true ∧
    ((x = .null ∧ fr.store.all vacant = true) ∨
     ∃ r, x = .exported r ∧ checkExport p fr r = true ∧ MeetsEntry p c fr r ∧ closureAt p c fr = true) := by
  unfold factoryClosureVerdict at ok
  simp only [Bool.and_eq_true] at ok
  obtain ⟨⟨_, compat⟩, run⟩ := ok
  have post := (checkProducer_sound run).returns ret
  refine ⟨compat, ?_⟩
  cases x <;> simp only [factoryClosure] at post
  case null => exact .inl ⟨rfl, post⟩
  case exported r =>
    simp only [Bool.and_eq_true] at post
    exact .inr ⟨r, rfl, post.1.1, factory_exit_meets_entry compat post.1.1, post.1.2⟩
  all_goals simp at post

-- The view the factory's export gives the consumer `c`: one of its modeled exports, under a
-- valuation satisfying the factory's path premises there.
def FactoryView (p c : Program) (v : ClosureView) : Prop :=
  ∃ f r env, FactoryReturns p (factoryStart p) f (.exported r) ∧
    ExitPremises p f.store (closureFacts p f) env ∧ v = viewAt p c f env

-- The entry valuation agrees with the caller's view: each entry symbol is that member's value.
def EntryAgrees (p : Program) (env : Nat → Int) (v : ClosureView) : Prop :=
  ∀ e, p.entryRecord = some e → ∀ x ∈ e.scalars, v.member x.1 = some (env x.2)

-- One modeled invocation of the borrowed provider `p` from the caller's view `v`: a premised entry
-- state, a modeled return `f` with its return evidence `r` (for an int result, its value: 0 and -1
-- are distinct steps), and a valuation satisfying the path premises there whose entry symbols are
-- `v`'s values; the next view is the return's.
def ProviderStep (p : Program) (v : ClosureView) (r : (providerKind p).Evidence)
    (v' : ClosureView) : Prop :=
  ∃ q f env, q ∈ entryStarts p ∧ Returns (providerKind p) p q f r ∧
    ExitPremises p f.store (closureFacts p f) env ∧ EntryAgrees p env v ∧ v' = viewAt p p f env

-- A finite chain of invocations from `v`, each from the previous one's view.
def Chain (p : Program) : ClosureView →
    List ((providerKind p).Evidence × ClosureView) → Prop
  | _, [] => True
  | v, (r, v') :: rest => ProviderStep p v r v' ∧ Chain p v' rest

-- Every invocation of a chain is a modeled invocation from the view before it.
theorem Chain.steps {a : Program} : ∀ {v chain}, Chain a v chain → ∀ x ∈ chain, ∃ u, ProviderStep a u x.1 x.2
  | _, [], _, _, mem => by cases mem
  | v, (r, v') :: rest, ⟨step, tail⟩, x, mem => by
    rcases List.mem_cons.mp mem with rfl | later
    · exact ⟨v, step⟩
    · exact Chain.steps tail x later

-- What one modeled invocation of `a` gives its next caller: the return passes `a`'s exit check
-- and, for each consumer `d` whose closure is accepted, its declarations match and the return's
-- view meets `d`'s values premises.
theorem ProviderStep.closes {a d : Program} {u r v' e'} (step : ProviderStep a u r v')
    (ok : borrowedClosureVerdict a d = true) (hd : d.entryRecord = some e') :
    ∃ f env, ExitPremises a f.store (closureFacts a f) env ∧ v' = viewAt a a f env ∧ borrowedExit a f = true ∧
      entryMatchesEntry a d = true ∧ ViewMeets e' (sizeMax d) (viewAt a d f env) := by
  obtain ⟨q, f, env, start, ret, prem, _, rfl⟩ := step
  obtain ⟨decl, exit, closed⟩ := borrowedClosureVerdict_returns ok start ret
  exact ⟨f, env, prem, rfl, exit, decl, closureAt_meets closed hd env prem⟩

-- Inductive append closure (L1). For every finite sequence of modeled invocations of the borrowed
-- provider `a`, starting from a factory export and each from the previous one's view, whatever each
-- returned (for an int result, 0 and -1 are distinct steps): the view before every invocation meets
-- `a`'s entry values premises (E8-E10), so each invocation is within `a`'s verified contract; and at
-- every return, `a`'s exit check holds and each listed consumer's (`next`) declarations match and
-- values premises are met. By induction on the sequence: the factory's export meets them (its
-- closure), and each return does (the self-closure at every return of `a`).
-- Contract closure only: it does not establish that the C program makes these calls, with this
-- receiver and nothing intervening, nor that any call is permitted after a given return value.
theorem append_closure {fac a : Program} {e : EntryRecord} (he : a.entryRecord = some e)
    (factoryOk : factoryClosureVerdict fac a = true) (selfOk : borrowedClosureVerdict a a = true)
    (next : List Program) (nextOk : ∀ d ∈ next, borrowedClosureVerdict a d = true)
    {v0 : ClosureView} (init : FactoryView fac a v0) :
    ∀ chain, Chain a v0 chain →
      ViewMeets e (sizeMax a) v0 ∧
      ∀ x ∈ chain, ViewMeets e (sizeMax a) x.2 ∧
        ∀ d ∈ next, ∀ e', d.entryRecord = some e' → ∃ f env, ExitPremises a f.store (closureFacts a f) env ∧
          x.2 = viewAt a a f env ∧ borrowedExit a f = true ∧ entryMatchesEntry a d = true ∧
          ViewMeets e' (sizeMax d) (viewAt a d f env) := by
  intro chain links
  obtain ⟨f0, r0, env0, ret0, prem0, rfl⟩ := init
  refine ⟨?_, fun x mem => ?_⟩
  · obtain ⟨_, out⟩ := factoryClosureVerdict_returns factoryOk ret0
    rcases out with ⟨bad, _⟩ | ⟨r, _, _, _, ok⟩
    · cases bad
    · exact closureAt_meets ok he env0 prem0
  · obtain ⟨u, step⟩ := Chain.steps links x mem
    refine ⟨?_, fun d dm e' hd => step.closes (nextOk d dm) hd⟩
    obtain ⟨_, _, _, same, _, _, meets⟩ := step.closes selfOk he
    rw [same]; exact meets

end ContractClosure

/-! ### Dispatch summaries (L3b)

A dispatch applies a provider's contract, not its body. The summary is derived from the provider's own
verified return states (`returnOutcomes`, from every premised entry state): each return's value and what
happened to the receiver's child (kept in its lifetime, replaced by a new one, null), grouped into classes that
are never merged across returned values or child outcomes; a member is unchanged in a class when it holds its
entry symbol at every return of the class. A provider is summarized only when it is accepted by its own
checker and every return is admissible (its exit check, every scalar in size_t, a replacement's extent
positive); otherwise it is refused. -/
section DispatchSummaries

def outcomeInt : (k : ReturnKind) → k.Evidence → Option Int
  | .scalar, r => some r.value.z
  | .void, _ => none

def returnOutcomes (p : Program) : Nat → ExecutionPoint → Option (List (BlockValues × Option Int))
  | 0, _ => none
  | fuel+1, point =>
    if atReturn p point then (evaluateOutcomeAt (providerKind p) p point []).map fun (f, r) => [(f, outcomeInt _ r)]
    else do
      let next ← allNextPoints p point
      guard !next.isEmpty
      let outs ← next.mapM (returnOutcomes p fuel)
      return outs.flatten

theorem mapM_option_some_of_mem {α β} {g : α → Option β} : ∀ {xs : List α} {ys : List β}, xs.mapM g = some ys →
    ∀ x ∈ xs, ∃ y, g x = some y ∧ y ∈ ys
  | [], _, _, x, mem => by cases mem
  | a :: xs, ys, h, x, mem => by
    simp only [List.mapM_cons, bind, Option.bind_eq_some, pure, Option.some.injEq] at h
    obtain ⟨b, hb, rest, hr, rfl⟩ := h
    rcases List.mem_cons.mp mem with rfl | inner
    · exact ⟨b, hb, List.mem_cons_self ..⟩
    · obtain ⟨y, hy, my⟩ := mapM_option_some_of_mem hr x inner
      exact ⟨y, hy, List.mem_cons_of_mem _ my⟩

-- Completeness: every modelled return of the provider is among its enumerated outcomes.
theorem returnOutcomes_complete {p : Program} : ∀ {fuel q outs f r}, returnOutcomes p fuel q = some outs →
    Returns (providerKind p) p q f r → (f, outcomeInt _ r) ∈ outs
  | 0, _, _, _, _, h, _ => by simp [returnOutcomes] at h
  | fuel+1, q, outs, f, r, h, ret => by
    by_cases terminal : atReturn p q = true
    · simp only [returnOutcomes, terminal, if_true] at h
      cases hev : evaluateOutcomeAt (providerKind p) p q [] with
      | none => simp [hev] at h
      | some pair =>
        simp only [hev, Option.map_some', Option.some.injEq] at h
        subst h
        cases ret with
        | here hr _ =>
          rw [hev] at hr
          cases hr
          exact List.mem_singleton_self _
        | next hs _ _ =>
          rw [terminal_has_no_successors terminal] at hs
          cases hs
    · simp only [returnOutcomes, terminal, if_false, Bool.false_eq_true, bind, Option.bind_eq_some, guard, failure,
        pure, Option.some.injEq] at h
      obtain ⟨next, hn, _, _, results, hres, rfl⟩ := h
      cases ret with
      | here _ term => rw [hn] at term; cases term
      | next hs mem rest =>
        rw [hn] at hs
        cases hs
        obtain ⟨y, hy, my⟩ := mapM_option_some_of_mem hres _ mem
        exact List.mem_flatten.mpr ⟨y, my, returnOutcomes_complete hy rest⟩

def childOutcomeAt (p : Program) (f : BlockValues) : Option ChildOutcome := do
  let e ← p.entryRecord
  let c ← e.child
  let root ← f.history.live e.root
  let object ← root.fields
  match f.store[c.slot]? with
  | some .null => some .null
  | some (.bytes (some _) k _) => if object.cells[c.cap]? = some (some (.symbol k)) then some .replace else none
  | some (.owner (some _)) => do
    let live ← f.history.live c.slot
    if live.identity = .incoming c.slot then some .preserve else none
  | _ => none

def unchangedAt (p : Program) (f : BlockValues) : List Nat :=
  match p.entryRecord.bind fun e => (f.history.live e.root).bind (·.fields) with
  | some object => ((p.entryRecord.map (·.scalars)).getD []).filterMap fun (m, k) =>
      if object.cells[m]? = some (some (.symbol k)) then some m else none
  | none => []

def returnAdmissible (p : Program) (f : BlockValues) : Bool :=
  borrowedExit p f && ((p.entryRecord.map (·.scalars)).getD []).all (fun x => closureScalar p p f x.1) &&
  (match childOutcomeAt p f, p.entryRecord.bind (·.child) with
   | some .replace, some c => childPositive p f c.slot false
   | some _, _ => true
   | none, _ => false)

def dedupKeys {α} [DecidableEq α] : List α → List α
  | [] => []
  | x :: xs => if x ∈ dedupKeys xs then dedupKeys xs else x :: dedupKeys xs

theorem mem_dedupKeys {α} [DecidableEq α] : ∀ {l : List α} {a}, a ∈ l → a ∈ dedupKeys l
  | [], _, h => by cases h
  | x :: xs, a, h => by
    unfold dedupKeys
    rcases List.mem_cons.mp h with rfl | inner
    · split
      · assumption
      · exact List.mem_cons_self ..
    · split
      · exact mem_dedupKeys inner
      · exact List.mem_cons_of_mem _ (mem_dedupKeys inner)

def intersectAll : List (List Nat) → List Nat
  | [] => []
  | l :: rest => l.filter fun m => rest.all (·.contains m)

def keyOf (p : Program) (b : Bool) (x : BlockValues × Option Int) :
    Option ((Option Int × ChildOutcome × Bool) × List Nat) :=
  if returnAdmissible p x.1 then (childOutcomeAt p x.1).map fun c => ((x.2, c, b), unchangedAt p x.1) else none

-- E1: the keys of one entry start's returns, each with the start's child state (null or live).
def summaryKeys (p : Program) (b : Bool) (outs : List (BlockValues × Option Int)) :
    Option (List ((Option Int × ChildOutcome × Bool) × List Nat)) :=
  outs.mapM (keyOf p b)

-- The provider's own verdict: a borrowed provider's checker, or a consumed-record provider's, from every
-- premised entry state.
def providerAccepted (P : Program) : Bool :=
  interfaceFootprintOk P && !(entryStarts P).isEmpty &&
  (entryStarts P).all (if P.voidResult then borrowedProviderInvocation P (P.blocks.length + 1)
                       else borrowedScalarProviderInvocation P (P.blocks.length + 1))

def consumerAccepted (P : Program) : Bool :=
  P.voidResult && interfaceFootprintOk P && !(entryStarts P).isEmpty &&
  (entryStarts P).all (safeProviderInvocation P (P.blocks.length + 1))

def summarize (e : EntryRecord) (l : IntegerRecordLayout) (P : Program)
    (keyed : List ((Option Int × ChildOutcome × Bool) × List Nat)) : DispatchSummary :=
  ⟨e, l, P.sizeBits, P.interfaceTable, P.entryInterface, P.receiver, P.voidResult, P.providerInputs,
    P.sourceRegions, P.sourceDisjoint, P.sourceUnshared,
    (dedupKeys (keyed.map (·.1))).map fun k => ⟨k.1, k.2.1, intersectAll ((keyed.filter (·.1 == k)).map (·.2)), k.2.2⟩, false,
    P.ownedProjections⟩

def consumedSummary (e : EntryRecord) (l : IntegerRecordLayout) (P : Program) : DispatchSummary :=
  ⟨e, l, P.sizeBits, P.interfaceTable, P.entryInterface, none, true, P.providerInputs, P.sourceRegions,
    P.sourceDisjoint, P.sourceUnshared, [⟨none, .null, [], false⟩], true, P.ownedProjections⟩

def summaryOf (P : Program) : Option DispatchSummary :=
  match P.entryRecord, P.integerRecord with
  | some e, some l =>
    -- a consumed-record provider (destruction): every path discharges everything (safeProviderInvocation)
    if P.receiver.isNone then
      if consumerAccepted P then some (consumedSummary e l P) else none
    else if providerAccepted P then
      -- E1: each start's returns keyed with that start's child state
      match (entryStarts P).mapM (fun q => (returnOutcomes P (P.blocks.length + 1) q).bind
                                    (summaryKeys P (childNullIn P q.store))) with
      | none => none
      | some ks =>
        let keyed := ks.flatten
        if (dedupKeys (keyed.map (·.1))).isEmpty then none else some (summarize e l P keyed)
    else none
  | _, _ => none

-- M1.2: a qualified nullable-entry provider's contract: a borrowed provider whose root is nullable, accepted from
-- its live starts (its live summary, exactly `summaryOf`) and from its null start (`nullRootInvocation`: every
-- return retains nothing), with the values of its null-start normal returns (non-empty).
def nullableSummaryOf (P : Program) : Option NullableSummary :=
  if P.entryRootNullable && P.receiver.isSome && (nullRootStarts P).all (nullRootInvocation P (P.blocks.length + 1))
  then
    match summaryOf P, (nullRootStarts P).mapM (returnOutcomes P (P.blocks.length + 1)) with
    | some live, some outs =>
      let vs := dedupKeys (outs.flatten.map (·.2))
      if vs.isEmpty then none else some ⟨live, vs⟩
    | _, _ => none
  else none

theorem summaryOf_spec {P S} (h : summaryOf P = some S) :
    ∃ e l, P.entryRecord = some e ∧ P.integerRecord = some l ∧
      ((P.receiver.isNone = true ∧ consumerAccepted P = true ∧ S = consumedSummary e l P) ∨
       (P.receiver.isNone = false ∧ providerAccepted P = true ∧ ∃ ks,
          (entryStarts P).mapM (fun q => (returnOutcomes P (P.blocks.length + 1) q).bind
            (summaryKeys P (childNullIn P q.store))) = some ks ∧ S = summarize e l P ks.flatten)) := by
  unfold summaryOf at h
  split at h
  · rename_i e l he hl
    refine ⟨e, l, he, hl, ?_⟩
    by_cases none_ : P.receiver.isNone = true
    · rw [if_pos none_] at h
      by_cases ok : consumerAccepted P = true
      · rw [if_pos ok] at h
        simp only [Option.some.injEq] at h
        exact .inl ⟨none_, ok, h.symm⟩
      · rw [if_neg ok] at h; cases h
    · rw [if_neg none_] at h
      by_cases ok : providerAccepted P = true
      · rw [if_pos ok] at h
        cases hks : (entryStarts P).mapM (fun q => (returnOutcomes P (P.blocks.length + 1) q).bind
            (summaryKeys P (childNullIn P q.store))) with
        | none => simp [hks] at h
        | some ks =>
          simp only [hks] at h
          split at h
          · cases h
          · simp only [Option.some.injEq] at h
            exact .inr ⟨by cases hr : P.receiver <;> simp_all, ok, ks, rfl, h.symm⟩
      · rw [if_neg ok] at h; cases h
  · cases h

theorem intersectAll_sub : ∀ {ls : List (List Nat)} {l}, l ∈ ls → ∀ m ∈ intersectAll ls, m ∈ l
  | [], _, mem, _, _ => by cases mem
  | a :: rest, l, mem, m, hm => by
    simp only [intersectAll, List.mem_filter, List.all_eq_true] at hm
    rcases List.mem_cons.mp mem with rfl | inner
    · exact hm.1
    · have := hm.2 l inner
      simpa using this

-- S4 (coverage): every modelled return of a summarized provider, from any of its premised entry states, is
-- admissible and belongs to a class with its returned value and child outcome, whose unchanged members are
-- unchanged at that return.
theorem summary_covers {P S} (h : summaryOf P = some S) (borrowed : P.receiver.isSome = true) {q f r}
    (start : q ∈ entryStarts P) (ret : Returns (providerKind P) P q f r) :
    returnAdmissible P f = true ∧ ∃ cl ∈ S.classes, cl.value = outcomeInt _ r ∧ childOutcomeAt P f = some cl.child ∧
      (∀ m ∈ cl.unchanged, m ∈ unchangedAt P f) ∧ cl.entryNull = childNullIn P q.store := by
  have notNone : P.receiver.isNone = false := by cases hr : P.receiver <;> simp_all
  obtain ⟨e, l, _, _, consumed | ⟨_, _, ks, hks, rfl⟩⟩ := summaryOf_spec h
  · rw [notNone] at consumed; cases consumed.1
  obtain ⟨k, hk, mk⟩ := mapM_option_some_of_mem hks q start
  simp only [Option.bind_eq_some] at hk
  obtain ⟨o, ho, hk⟩ := hk
  obtain ⟨y, hy, my⟩ := mapM_option_some_of_mem hk _ (returnOutcomes_complete ho ret)
  have mflat : y ∈ ks.flatten := List.mem_flatten.mpr ⟨k, mk, my⟩
  unfold keyOf at hy
  split at hy
  case isFalse => cases hy
  rename_i admissible
  cases hc : childOutcomeAt P f with
  | none => simp [hc] at hy
  | some c =>
  simp only [hc, Option.map_some', Option.some.injEq] at hy
  subst hy
  refine ⟨admissible, ⟨outcomeInt _ r, c, intersectAll ((ks.flatten.filter (·.1 == (outcomeInt _ r, c, childNullIn P q.store))).map (·.2)),
    childNullIn P q.store⟩, ?_, rfl, rfl, ?_, rfl⟩
  · exact List.mem_map.mpr ⟨(outcomeInt _ r, c, childNullIn P q.store), mem_dedupKeys (List.mem_map.mpr ⟨_, mflat, rfl⟩), rfl⟩
  · intro m hm
    exact intersectAll_sub (List.mem_map.mpr ⟨_, List.mem_filter.mpr ⟨mflat, by simp⟩, rfl⟩) m hm

-- The summary is bound to the provider: its declarations are the provider's own.
theorem summary_declarations {P S} (h : summaryOf P = some S) :
    P.entryRecord = some S.entry ∧ P.integerRecord = some S.layout ∧ P.entryInterface = S.iface ∧
      P.interfaceTable = S.table ∧ P.receiver = S.receiver ∧ P.providerInputs = S.inputs ∧
      P.sourceRegions = S.regions ∧ P.sourceDisjoint = S.disjoint ∧ P.sourceUnshared = S.unshared := by
  obtain ⟨e, l, he, hl, ⟨none_, _, rfl⟩ | ⟨_, _, ks, _, rfl⟩⟩ := summaryOf_spec h
  · exact ⟨he, hl, rfl, rfl, by simpa using none_, rfl, rfl, rfl, rfl⟩
  · exact ⟨he, hl, rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩

-- S4 (destruction): a consuming summary comes only from a consumed-record provider accepted by its own checker,
-- so every path of it, from every premised entry state, ends with everything discharged.
theorem summary_consumes {P S} (h : summaryOf P = some S) (c : S.consumes = true) :
    P.receiver = none ∧ ∀ q ∈ entryStarts P,
      OutcomePath .void P [] (fun _ => True) (fun g _ => g.store.all vacant = true) q := by
  obtain ⟨e, l, _, _, ⟨none_, ok, rfl⟩ | ⟨_, _, ks, _, rfl⟩⟩ := summaryOf_spec h
  · simp only [consumerAccepted, Bool.and_eq_true, List.all_eq_true] at ok
    exact ⟨by simpa using none_, fun q mem => safeProviderInvocation_sound (ok.2 q mem)⟩
  · simp [summarize] at c

end DispatchSummaries

/-! #### Dispatch soundness (L3b) -/

-- Fresh bindings touch only fresh symbols.
theorem bindAll_other : ∀ {pairs : List (Slot × Binding)} {s : Store} {j}, j ∉ pairs.map Prod.fst →
    (bindAll s pairs)[j]? = s[j]?
  | [], _, _, _ => rfl
  | (k, b) :: rest, s, j, h => by
    simp only [List.map_cons, List.mem_cons, not_or] at h
    simp only [bindAll, List.foldl_cons]
    have := bindAll_other (pairs := rest) (s := s.set k b) h.2
    simp only [bindAll] at this
    rw [this, List.getElem?_set_ne (Ne.symm h.1)]

theorem freshBindings_fresh {S cl fresh bits pairs} (h : freshBindings S cl fresh bits = some pairs) :
    ∀ k ∈ pairs.map Prod.fst, k ∈ fresh := by
  intro k mem
  obtain ⟨⟨k', b⟩, mp, rfl⟩ := List.mem_map.mp mem
  obtain ⟨x, _, hx⟩ := mapM_option_mem h _ mp
  simp only [bind, Option.bind_eq_some, pure, Option.some.injEq, Prod.mk.injEq] at hx
  obtain ⟨k'', hk, rfl, _⟩ := hx
  exact List.mem_of_getElem? hk

-- Unaffected caller resources: an outcome's store differs from the caller's only at fresh symbols, the receiver
-- and its child (and, in every fact, the path facts).
theorem classStore_unaffected {p s S cl fresh st e j} (h : classStore p s S cl fresh = some st)
    (he : p.entryRecord = some e) (notFresh : j ∉ fresh) (notRoot : j ≠ e.root)
    (notChild : ∀ c, e.child = some c → j ≠ c.slot) : st[j]? = s[j]? := by
  unfold classStore at h
  rw [he] at h
  simp only at h
  split at h
  · have h' := Option.some.inj h
    subst h'
    split
    · rename_i c hc
      rw [List.getElem?_set_ne (Ne.symm (notChild c hc)), List.getElem?_set_ne (Ne.symm notRoot)]
    · rw [List.getElem?_set_ne (Ne.symm notRoot)]
  · split at h
    · cases h
    · rename_i pairs hp
      have base : (bindAll s pairs)[j]? = s[j]? := bindAll_other fun mem => notFresh (freshBindings_fresh hp j mem)
      split at h
      · split at h
        · rename_i c j' hc _
          split at h
          · cases h
          · cases hk : fresh[j']? with
            | none => simp [hk] at h
            | some k =>
              simp only [hk, Option.map_some', Option.some.injEq] at h
              subst h
              rw [List.getElem?_set_ne (Ne.symm (notChild c hc)), base]
        · cases h
      · have h' := Option.some.inj h
        subst h'
        split
        · rename_i c hc
          rw [List.getElem?_set_ne (Ne.symm (notChild c hc)), base]
        · exact base
      · have h' := Option.some.inj h
        subst h'
        exact base

-- L3 review (null child): an outcome class whose provider returns with its child null leaves the caller's
-- child null, never live.
theorem classStore_null_child {p s S cl fresh st e c} (h : classStore p s S cl fresh = some st)
    (he : p.entryRecord = some e) (hc : e.child = some c) (keep : S.consumes = false) (null : cl.child = .null)
    (inside : c.slot < s.length) : st[c.slot]? = some .null := by
  unfold classStore at h
  rw [he] at h
  simp only [keep, Bool.false_eq_true, if_false] at h
  cases hp : freshBindings S cl fresh (p.sizeBits.getD 64) with
  | none => simp [hp] at h
  | some pairs =>
    simp only [hp, null, hc, Option.some.injEq] at h
    subst h
    have len : c.slot < (bindAll s pairs).length := by
      have : ∀ (ps : List (Slot × Binding)) (t : Store), (bindAll t ps).length = t.length := by
        intro ps
        induction ps with
        | nil => intro t; rfl
        | cons x rest ih => intro t; simp only [bindAll, List.foldl_cons] at ih ⊢; rw [ih]; simp
      rw [this]; exact inside
    simp [List.getElem?_set_self len]

-- L3 review (replacement provenance): a replacement child is bound to the receiver's premised instance with
-- one of the dispatch's fresh symbols as its captured extent.
theorem classStore_replace_child {p s S cl fresh st e c} (h : classStore p s S cl fresh = some st)
    (he : p.entryRecord = some e) (hc : e.child = some c) (keep : S.consumes = false) (rep : cl.child = .replace) :
    ∃ k ∈ fresh, ∀ b, st[c.slot]? = some b → b = .bytes (some e.inst) k 0 := by
  unfold classStore at h
  rw [he] at h
  simp only [keep, Bool.false_eq_true, if_false] at h
  cases hp : freshBindings S cl fresh (p.sizeBits.getD 64) with
  | none => simp [hp] at h
  | some pairs =>
    simp only [hp, rep, hc] at h
    cases hj : capIndex S with
    | none => simp [hj] at h
    | some j =>
      simp only [hj] at h
      split at h
      · cases h
      · cases hk : fresh[j]? with
        | none => simp [hk] at h
        | some k =>
          simp only [hk, Option.map_some', Option.some.injEq] at h
          subst h
          refine ⟨k, List.mem_of_getElem? hk, fun b hb => ?_⟩
          by_cases hl : c.slot < (bindAll s pairs).length
          · simp only [List.getElem?_set_self hl, Option.some.injEq] at hb
            exact hb.symm
          · simp [List.getElem?_set, hl] at hb

-- L3 review (per class): every successor of a dispatch is one outcome class's own: the caller's facts kept
-- whole, that class's exit relations over its post-call symbols, and one assignment of its conditional
-- relations. No successor combines the facts of two classes (mutually exclusive provider returns).
theorem dispatchFacts_per_class {p s S fs rows cur fr test yes no out q}
    (h : dispatchFacts p s S fs rows cur fr test yes no = some out) (mem : q ∈ out) :
    ∃ cl ∈ S.classes, ∃ plain conds st combo, dispatchRelations p S cl cur fr = some (plain, conds) ∧
      classStore p s S cl fr = some st ∧ combo ∈ conditionCombos p conds ∧
      q = ⟨dispatchTarget test cl.value yes no, st.set fs (.facts (rows ++ plain ++ combo))⟩ := by
  unfold dispatchFacts at h
  simp only [bind, Option.bind_eq_some, pure, Option.some.injEq] at h
  obtain ⟨perClass, hp, rfl⟩ := h
  obtain ⟨xs, hx, hq⟩ := List.mem_flatten.mp mem
  obtain ⟨cl, hcl, hg⟩ := mapM_option_mem hp xs hx
  simp only [Option.bind_eq_some] at hg
  obtain ⟨⟨plain, conds⟩, hr, hg⟩ := hg
  simp only [Option.bind_eq_some] at hg
  obtain ⟨st, hs, hg⟩ := hg
  split at hg
  · simp only [Option.some.injEq] at hg
    subst hg
    obtain ⟨combo, hc, rfl⟩ := List.mem_map.mp hq
    exact ⟨cl, hcl, plain, conds, st, combo, hr, hs, hc, rfl⟩
  · cases hg

-- L3 review (conditional exit relations): each assignment takes, for every conditional relation `x > 0 ⇒ a ≤ b`
-- (rows `x`, `a − b`), either `x ≤ 0` or both `x ≥ 1` and `a ≤ b`.
theorem conditionCombos_cons {rx rab rest combo} :
    combo ∈ conditionCombos p ((rx, rab) :: rest) ↔
      ∃ r ∈ conditionCombos p rest, combo = rx :: r ∨ combo = rowSub (rowConst p 1) rx :: rab :: r := by
  simp only [conditionCombos, List.mem_flatMap, List.mem_cons, List.mem_singleton, List.not_mem_nil, or_false]

theorem mapM_option_length {α β} {g : α → Option β} : ∀ {xs : List α} {ys : List β}, xs.mapM g = some ys →
    ys.length = xs.length
  | [], ys, h => by simp at h; subst h; rfl
  | x :: xs, ys, h => by
    simp only [List.mapM_cons, bind, Option.bind_eq_some, pure, Option.some.injEq] at h
    obtain ⟨b, _, rest, hr, rfl⟩ := h
    simp [mapM_option_length hr]

theorem flatten_length_const {α} {n : Nat} : ∀ {ls : List (List α)}, (∀ l ∈ ls, l.length = n) →
    ls.flatten.length = ls.length * n
  | [], _ => by simp
  | l :: rest, h => by
    simp only [List.flatten_cons, List.length_append, List.length_cons]
    rw [h l (List.mem_cons_self ..), flatten_length_const (fun l' m => h l' (List.mem_cons_of_mem _ m))]
    rw [Nat.succ_mul, Nat.add_comm]

-- No outcome merging: one fact per outcome class and assignment of the conditional exit relations.
theorem dispatchFacts_length {p s S fs rows current fresh test yes no out}
    (ok : dispatchFacts p s S fs rows current fresh test yes no = some out) :
    out.length = S.classes.length * splitCount S := by
  unfold dispatchFacts at ok
  simp only [bind, Option.bind_eq_some, pure, Option.some.injEq] at ok
  obtain ⟨perClass, hp, rfl⟩ := ok
  have each : ∀ l ∈ perClass, l.length = splitCount S := by
    intro l ml
    obtain ⟨cl, _, hcl⟩ := mapM_option_mem hp l ml
    simp only [Option.bind_eq_some] at hcl
    obtain ⟨⟨plain, conds⟩, _, st, _, rest⟩ := hcl
    split at rest
    · rename_i hlen
      simp only [Option.some.injEq] at rest
      subst rest
      simpa using hlen
    · cases rest
  rw [flatten_length_const each, mapM_option_length hp]

-- S3: an admitted dispatch: the receiver is the caller's entry record, ready, in its entry lifetime; its own
-- interface binds the slot to the provider, which premises exactly that interface; the caller holds the
-- permission the provider needs; the provider's entry premises (declarations, E5, E8-E10, interface) hold here.
theorem dispatchAdmitted_spec {p f slot recv provider args current fresh test}
    (ok : dispatchAdmitted p f slot recv provider args current fresh test = true) :
    ∃ S e I, p.dispatchTargets.lookup provider = some S ∧ p.entryRecord = some e ∧ e.root = recv ∧
      receiverReady p f = true ∧ receiverInterface p f = some I ∧ I.slots.lookup slot = some provider ∧
      S.iface = some I.slots ∧ S.table = some I.table ∧ permissionOk p S = true ∧
      entryMatchesEntry p (dispatchStub S) = true ∧ closureAt p (dispatchStub S) f = true ∧
      interfaceClosure p (dispatchStub S) f = true := by
  unfold dispatchAdmitted at ok
  split at ok
  case h_2 => cases ok
  rename_i S e layout I fs hS he hl hI hfs
  split at ok
  case h_2 => cases ok
  split at ok
  case h_2 => cases ok
  simp only [Bool.and_eq_true, beq_iff_eq] at ok
  refine ⟨S, e, I, hS, he, ?_, ?_, hI, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩ <;> simp_all

-- Fresh lifetimes: a replaced child's new lifetime is distinct from every lifetime live before the dispatch.
theorem dispatch_child_fresh {h : AllocationHistory} (prior : h.Bounded) :
    ∀ i y, h.live i = some y → y.identity ≠ .created h.next :=
  fun _ _ hy => AllocationHistory.fresh_distinct prior hy

-- L3b: a caller graph with embedded provider graphs (`provider ID` … `end_provider`): each provider is
-- decoded and summarized from its own verified return states; the caller's dispatches resolve to them.
def decodeCaller (source : String) : Option Program := do
  let lines := source.splitOn "\n"
  let rec go : List String → Option Nat → List String → List String → List (Nat × List String) →
      Option (List String × List (Nat × List String))
    | [], none, _, rest, ps => some (rest, ps)
    | [], some _, _, _, _ => none
    | l :: ls, none, _, rest, ps =>
      match l.splitOn " " with
      | ["provider", n] => do go ls (some (← n.toNat?)) [] rest ps
      | _ => go ls none [] (rest ++ [l]) ps
    | l :: ls, some id, cur, rest, ps =>
      if l == "end_provider" then go ls none [] rest (ps ++ [(id, cur)]) else go ls (some id) (cur ++ [l]) rest ps
  let (callerLines, providers) ← go lines none [] [] []
  let p ← decodeFunctionGraph ("\n".intercalate callerLines)
  let targets ← providers.mapM fun (id, ls) => do
    let P ← decodeFunctionGraph ("\n".intercalate ls)
    guard !P.entryRootNullable  -- L3d: a provider's receiver is premised live
    return (id, ← summaryOf P)
  guard ((targets.map (·.1)).eraseDups.length == targets.length)
  return {p with dispatchTargets := targets}




-- M1: a caller's own lines and its embedded graphs: `provider ID` (a dispatch target) or `provider ID direct` (a
-- direct-call target) … `end_provider`. An embedded graph's own embedded blocks stay inside its text (nesting).
def splitEmbedded : List String → Nat → Option (Nat × Bool) → List String → List String →
    List (Nat × Bool × List String) → Option (List String × List (Nat × Bool × List String))
  | [], 0, none, _, rest, ps => some (rest, ps)
  | [], _, _, _, _, _ => none
  | l :: ls, depth, cur?, cur, rest, ps =>
    match cur?, l.splitOn " " with
    | none, ["provider", n] => do splitEmbedded ls 1 (some (← n.toNat?, false)) [] rest ps
    | none, ["provider", n, "direct"] => do splitEmbedded ls 1 (some (← n.toNat?, true)) [] rest ps
    | none, ["end_provider"] => none
    | none, _ => splitEmbedded ls 0 none [] (rest ++ [l]) ps
    | some h, ["provider", _] => splitEmbedded ls (depth + 1) (some h) (cur ++ [l]) rest ps
    | some h, ["provider", _, "direct"] => splitEmbedded ls (depth + 1) (some h) (cur ++ [l]) rest ps
    | some (id, d), ["end_provider"] =>
      if depth == 1 then splitEmbedded ls 0 none [] rest (ps ++ [(id, d, cur)])
      else splitEmbedded ls (depth - 1) (some (id, d)) (cur ++ [l]) rest ps
    | some h, _ => splitEmbedded ls depth (some h) (cur ++ [l]) rest ps

-- M1: depth-bounded decoding. The caller is at depth 0; a graph embedded in a depth-k graph is at depth k+1.
-- decodeCallerAt d decodes a graph that may embed graphs down to d levels below it; at 0 it is a leaf (no
-- embedded graph: decodeFunctionGraph parses no `provider` line). Structural recursion on d.
def decodeCallerAt : Nat → String → Option Program
  | 0, source => decodeFunctionGraph source
  | d + 1, source => do
    let (callerLines, providers) ← splitEmbedded (source.splitOn "\n") 0 none [] [] []
    let p ← decodeFunctionGraph ("\n".intercalate callerLines)
    -- M1.2: a provider whose root is nullable is admitted only as a direct target (`provider ID direct`), summarized
    -- by `nullableSummaryOf` into `nullableTargets`, never into `dispatchTargets`.
    let targets ← providers.mapM fun (id, direct, ls) => do
      let P ← decodeCallerAt d ("\n".intercalate ls)
      if P.entryRootNullable then
        guard direct
        return (id, Sum.inr (← nullableSummaryOf P))
      else return (id, Sum.inl (← summaryOf P))
    guard ((targets.map (·.1)).eraseDups.length == targets.length)
    return {p with dispatchTargets := targets.filterMap (fun x => x.2.getLeft?.map (x.1, ·)),
                   directTargets := (providers.filter (·.2.1)).map (·.1),
                   nullableTargets := targets.filterMap (fun x => x.2.getRight?.map (x.1, ·))}

-- The number of embedded graph occurrences in a complete nested text (each `provider` header, at any depth).
def embeddedCount (source : String) : Nat :=
  ((source.splitOn "\n").filter fun l => match l.splitOn " " with
    | ["provider", _] | ["provider", _, "direct"] => true
    | _ => false).length

-- M1.1: the canonical input language, the native reader's exactly (src/kernel/reader.cpp, `canonicalInput`): at
-- most 1 MiB in all; printable ASCII (0x20-0x7E) and line feeds only; one optional final line feed; every line
-- non-blank, at most 4096 bytes, indentation (spaces) then tokens separated by single spaces, no trailing space.
def canonicalLine (l : String) : Bool :=
  l.utf8ByteSize ≤ 4096 && l.all (fun c => 0x20 ≤ c.toNat && c.toNat ≤ 0x7E) &&
    (let body := l.dropWhile (· == ' '); !body.isEmpty && (body.splitOn " ").all (!·.isEmpty))

def inputContract (source : String) : Bool :=
  source.utf8ByteSize ≤ 1048576 &&
    ((if source.endsWith "\n" then source.dropRight 1 else source).splitOn "\n").all canonicalLine

-- M1.1: at every level, embedded graphs precede the level's first block, and their ids are 32-bit (the native
-- reader's rules). The stack holds, per open level, whether a `block` line has been seen at it.
def providersFirst : List String → List Bool → Bool
  | [], _ => true
  | l :: ls, st => match l.splitOn " " with
    | ["provider", n] | ["provider", n, "direct"] =>
      (match st with | seen :: _ => !seen | [] => true) && (n.toNat?.any (· < 2 ^ 32)) &&
        providersFirst ls (false :: st)
    | ["end_provider"] => providersFirst ls st.tail
    | "block" :: _ => providersFirst ls (match st with | _ :: r => true :: r | [] => [])
    | _ => providersFirst ls st

-- M1.1: every command of the CLI reads a crust-ir program through the canonical input language (the native
-- reader checks every input the same way): a text outside it reads as empty, which no decoder accepts.
def readGraph (path : System.FilePath) : IO String := do
  let s ← IO.FS.readFile path
  return if inputContract s then s else ""

-- M1: the limits (the canonical input language and embedded graphs first, M1.1; 16 embedded graph occurrences;
-- depth 3 below the caller), then depth-3 decoding.
def decodeCallerNested (source : String) : Option Program := do
  guard (inputContract source && embeddedCount source ≤ 16 && providersFirst (source.splitOn "\n") [false])
  decodeCallerAt 3 source

-- M1.1: the CLI's one decoder for callers. There is no selection and no fallback: a flat caller decodes exactly as
-- the legacy decodeCaller (decodeCallerNested_flat), anything else only as decodeCallerNested.
def decodeCallerCLI (source : String) : Option Program := decodeCallerNested source

theorem safeInvocation_sound {p fuel q} (ok : safeInvocation p fuel q = true) :
    CheckedPath p [] (fun _ => True) (fun f r => cleanReturn f r = true) q :=
  checkContinuations_sound ok

-- A verified summary and a proof for every related frame/result suffice for
-- universal composition. All successors and the original progress proof stay
-- in the certificate. No existential return is used to discharge a caller.
theorem OutcomePath.compose {kind p params allowed post q}
    (provider : OutcomePath kind p params allowed post q)
    (continuation : BlockValues → kind.Evidence → Prop)
    (discharge : ∀ f r, post f r → continuation f r) :
    OutcomePath kind p params allowed continuation q := by
  induction provider with
  | done admissible evaluated guaranteed terminal =>
    exact .done admissible evaluated (discharge _ _ guaranteed) terminal
  | step admissible successors _ ih => exact .step admissible successors ih
  | branches admissible successors _ ih => exact .branches admissible successors ih

-- Local parameters are substituted by the ordinary call binder. A proof
-- covers all successful bindings, including different scalar values and
-- histories. Callers must also prove binding succeeds for their own frame.
theorem apply_bound_provider {p entry args frame bound}
    (contract : ProviderContract (List CallArgument × BlockValues))
    (certificate : ∀ actual incoming instantiated,
      prepareProvider p entry actual incoming = some instantiated →
      contract.requires incoming.store incoming.history (actual,incoming) →
      ProviderAt instantiated entry contract incoming.store incoming.history
        (actual,incoming) (incoming.cursor+1))
    (binding : prepareProvider p entry args frame = some bound)
    (requires : contract.requires frame.store frame.history (args,frame))
    (substituted : contract.parameters (args,frame) = [])
    (continuation : BlockValues → Prop)
    (resume : ∀ out r, contract.ensures frame.store frame.history (args,frame) out r →
      continuation (resumeReturn frame entry args out r)) :
    CheckedPath bound [] (contract.footprint (args,frame))
      (fun out r => continuation (resumeReturn frame entry args out r))
      ⟨entry,0,frame.store,frame.history,[],frame.cursor+1⟩ :=
  substituted ▸ (certificate args frame bound binding requires).compose _ resume

-- Proof fields are erased when the source-level caller checker runs.
structure SuppliedWrite (caller provider : Program) (scalar : Nat) (place : ScalarPlace)
    (args : List CallArgument) (f : BlockValues) where
  actual : Slot
  backing : Slot
  old : ScalarRecord
  z : Int
  bound : Program
  fit : CInt.fits place.ty z = true
  requires : f.history.Valid → WriteEntry provider f.store f.history actual backing place old
  resolved : prepareProvider provider 0 args f caller = some bound
  substituted : instantiateProvider provider 0 [(0,actual)]
    (if scalar == 1 then [none,some ⟨place.ty,z⟩] else [some ⟨place.ty,z⟩,none]) = some bound

def supplyWrite (caller provider : Program) (scalar : Nat) (place : ScalarPlace)
    (args : List CallArgument) (f : BlockValues) :
    Option (SuppliedWrite caller provider scalar place args f) := do
  let .place actual ← args[1-scalar]? | none
  let .scalar id ← args[scalar]? | none
  let value ← executedOperand f id
  guard (value.value.ty == place.ty)
  let z := value.value.z
  if fit : CInt.fits place.ty z = true then
    match perm : f.store[actual]? with
    | some (.loan .exclusive backing) =>
      if authority : canStore f.store actual = true then
        match access : checkedRecord provider ⟨f.store,f.history,[],0,0,0,0⟩ backing place with
        | some (live,layout) =>
          match fields : live.fields with
          | some old =>
            if decl : old.declaration = place.record then
              if len : old.cells.length = layout.members.length then
                match resolved : prepareProvider provider 0 args f caller with
                | some bound =>
                  if subst : instantiateProvider provider 0 [(0,actual)]
                      (if scalar == 1 then [none,some ⟨place.ty,z⟩] else [some ⟨place.ty,z⟩,none]) = some bound then
                    return ⟨actual,backing,old,z,bound,fit,
                      fun valid => ⟨valid,perm,authority,live,layout,access,fields,decl,len⟩,resolved,subst⟩
                  else none
                | none => none
              else none
            else none
          | none => none
        | none => none
      else none
    | _ => none
  else none

def writeContinuation {caller provider scalar place args f}
    (b : SuppliedWrite caller provider scalar place args f) (entry : Nat) :=
  let h := storeHistory f.history b.backing place.member ⟨place.record,b.old.cells.set place.member (some (.int ⟨place.ty,b.z⟩))⟩
  bindOutcome f entry args f.store h (f.cursor+1) 0 (expectedValue (resultKind provider 0) ⟨place.ty,b.z⟩)

-- A provider-local scalar definition is relocated to the block's absolute
-- definition base. This comparison is additional to same-TU source binding.
def writeBodyAt (caller provider : Program) (entry scalar : Nat) (place : ScalarPlace) : Bool := Id.run do
  let some formal := caller.localEntries.lookup entry | return false
  let some (some (.exclusive,slot)) := formal[1-scalar]? | return false
  let expected := if scalar == 1 then [some (.exclusive,slot),none] else [none,some (.exclusive,slot)]
  let k := definitionBase caller.blocks entry
  return scalar < 2 && formal == expected && provider.integerRecord == caller.integerRecord &&
    resultKind provider 0 == resultKind caller entry && provider.scalarSignature == caller.scalarSignature && caller.localEntries.length == 1 &&
    entry > 0 && entry+2 == caller.blocks.length &&
    caller.blocks[entry]? == some ⟨[.argumentInt scalar,.storeMember slot place k],
      .ret (writeReturnExit (resultKind provider 0) place.ty k)⟩ &&
    caller.blocks[entry+1]? == some ⟨[],.ret .plain⟩

structure VerifiedInvoke (caller provider : Program) where
  invoke : Invoke
  covers : ∀ entry args f resume, f.history.Valid → invoke entry args f resume = true →
    ∃ bound, prepareProvider provider 0 args f caller = some bound ∧
      OutcomePath (resultKind provider 0) bound [] (fun _ => True) (fun out r =>
        out.history.Valid ∧ resume (resumeOutcome (resultKind provider 0) f entry args out r) = true)
        ⟨0,0,f.store,f.history,[],f.cursor+1⟩

def writeInvoke (caller provider : Program) (scalar : Nat) (place : ScalarPlace)
    (certificate : SatisfiesWriteReturn provider 0 scalar place) : VerifiedInvoke caller provider where
  invoke := fun entry args f resume =>
    writeBodyAt caller provider entry scalar place &&
    (supplyWrite caller provider scalar place args f).any (fun b => resume (writeContinuation b entry))
  covers := by
    intro entry args f resume valid accepted
    simp only [Bool.and_eq_true] at accepted
    obtain ⟨_,accepted⟩ := accepted
    cases hb : supplyWrite caller provider scalar place args f with
    | none => simp [hb] at accepted
    | some b =>
      refine ⟨b.bound,b.resolved,?_⟩
      obtain ⟨code,inst,path⟩ := certificate.2.2 _ _ _ _ _ _ (f.cursor+1) (b.requires valid) b.fit
      have eq := Option.some.inj (inst.symm.trans b.substituted)
      subst code
      apply path.compose
      intro out r post
      obtain ⟨store,history,value,inv,pc⟩ := post
      constructor
      · rw [history]
        exact install_valid valid
      · simpa only [hb,Option.any_some,writeContinuation,resumeOutcome,store,history,value,inv,pc] using accepted

private theorem any_true {x : Option α} {pred : α → Bool} (h : x.any pred = true) :
    ∃ a, x = some a ∧ pred a = true := by
  cases x <;> simp_all


-- This judgment uses the regular instruction transition and the real callee
-- execution relation. It has no summary evaluator.
def SafeCallInstructions (p provider : Program) (post : BlockValues → Prop) :
    List Effect → BlockValues → Prop
  | [],f => post f
  | .callLocal entry args :: rest,f =>
    ∃ bound, prepareProvider provider 0 args f p = some bound ∧
      OutcomePath (resultKind provider 0) bound [] (fun _ => True) (fun out r =>
        SafeCallInstructions p provider post rest (resumeOutcome (resultKind provider 0) f entry args out r))
        ⟨0,0,f.store,f.history,[],f.cursor+1⟩
  | op :: rest,f => ∃ out, executeInstruction p f op = some out ∧
      SafeCallInstructions p provider post rest out

theorem checkedInstructions_cover {p provider} (rules : VerifiedInvoke p provider)
    {finish : BlockValues → Bool} {post : BlockValues → Prop}
    (tail : ∀ f, f.history.Valid → finish f = true → post f) {ops f}
    (good : f.history.Valid) (checked : checkInstructionsWith rules.invoke p finish ops f = true) :
    SafeCallInstructions p provider post ops f := by
  induction ops generalizing f with
  | nil => exact tail _ good checked
  | cons op rest ih =>
    cases op with
    | callLocal entry args =>
      obtain ⟨bound,binding,path⟩ := rules.covers entry args f _ good checked
      refine ⟨bound,binding,path.compose _ ?_⟩
      intro out r result
      apply ih _ result.2
      have preserved : (resumeOutcome (resultKind provider 0) f entry args out r).history = out.history := by
        unfold resumeOutcome bindOutcome
        split <;> rfl
      exact preserved ▸ result.1
    | _ =>
      all_goals
        change Option.any _ (executeInstruction p f _) = true at checked
        obtain ⟨out,run,next⟩ := any_true checked
        exact ⟨out,run,ih (instruction_valid run good) next⟩

def SafeCallerBlocks (p provider : Program) (expected : Option Int) : Nat → ExecutionPoint → Prop
  | 0,_ => False
  | fuel+1,q => ∃ block sig, p.blocks[q.pc]? = some block ∧ p.scalarSignature = some sig ∧
      SafeCallInstructions p provider (fun f => match block.term with
        | .ret (.scalar expr) => ∃ out r, returnFromFrame sig [] expr f = some (out,r) ∧
            cleanReturn out r = true ∧ expected.all (· == r.value.z) = true
        | t => ∃ ns, frameSuccessors p q t f = some ns ∧ ns ≠ [] ∧
            ∀ n ∈ ns, SafeCallerBlocks p provider expected fuel n)
        block.ops ⟨q.store,q.history,q.definitions,definitionBase p.blocks q.pc,q.visit,q.pc,q.invocation⟩

theorem checkedBlocks_cover {p provider} (rules : VerifiedInvoke p provider) {expected fuel q}
    (valid : q.history.Valid)
    (accepted : checkBlocksWith rules.invoke p expected fuel q = true) :
    SafeCallerBlocks p provider expected fuel q := by
  induction fuel generalizing q with
  | zero => contradiction
  | succ fuel ih =>
    cases blockEq : p.blocks[q.pc]? with
    | none => simp [checkBlocksWith,Id.run,blockEq] at accepted
    | some block =>
      cases sigEq : p.scalarSignature with
      | none => simp [checkBlocksWith,Id.run,blockEq,sigEq] at accepted
      | some sig =>
        simp only [checkBlocksWith,Id.run,blockEq,sigEq] at accepted
        refine ⟨block,sig,blockEq,sigEq,checkedInstructions_cover rules ?_ valid accepted⟩
        intro f good checked
        have edges (t : Term) (ok : (match frameSuccessors p q t f with
              | some ns => !ns.isEmpty && ns.all (checkBlocksWith rules.invoke p expected fuel) | _ => false) = true) :
            ∃ ns, frameSuccessors p q t f = some ns ∧ ns ≠ [] ∧
              ∀ n ∈ ns, SafeCallerBlocks p provider expected fuel n := by
          cases got : frameSuccessors p q t f with
          | none => simp [got] at ok
          | some ns =>
            simp only [got,Bool.and_eq_true,Bool.not_eq_true',List.isEmpty_eq_false_iff] at ok
            refine ⟨ns,rfl,ok.1,?_⟩
            intro n member
            apply ih _ ((List.all_eq_true.mp ok.2) n member)
            unfold frameSuccessors at got
            obtain ⟨choices,_,doneStep⟩ := Option.bind_eq_some.mp got
            cases doneStep
            obtain ⟨⟨_,i⟩,_,rfl⟩ := List.mem_map.mp member
            exact ⟨AllocationHistory.afterEdge_bounded good.1 _ i, AllocationHistory.unique_edge good.2 good.1 _ i⟩
        cases termEq : block.term with
        | ret exit =>
          cases exit with
          | scalar expr =>
            simp only [termEq] at checked
            obtain ⟨⟨out,r⟩,run,next⟩ := any_true checked
            exact ⟨out,r,run,by simpa only [Bool.and_eq_true] using next⟩
          | _ => all_goals exact edges _ (by simp only [termEq] at checked; split at checked <;> simp_all)
        | _ => all_goals exact edges _ (by simp only [termEq] at checked; split at checked <;> simp_all)
-- Proof discovery may construct a candidate graph, but a certificate applies
-- only after comparing the independently decoded graph in its entirety.
structure GraphProof (judgment : Program → Prop) where
  graph : Program
  establishes : judgment graph

def GraphProof.matches (w : GraphProof J) (source : String) : Bool :=
  decide (decodeFunctionGraph source = some w.graph)

theorem GraphProof.sound (w : GraphProof J) (accepted : w.matches source = true) :
    ∃ p, decodeFunctionGraph source = some p ∧ J p :=
  ⟨w.graph, of_decide_eq_true accepted, w.establishes⟩



-- View an existing caller frame in the callee's place numbering. This is
-- an involution; allocation names and contents do not change under it.
def exchange (a b i : Slot) : Slot := if i = a then b else if i = b then a else i

theorem exchange_twice (a b i) : exchange a b (exchange a b i) = i := by
  by_cases ha : i = a <;> by_cases hb : i = b <;> by_cases ab : a = b <;>
    simp_all [exchange]

def Binding.rename (f : Slot → Slot) : Binding → Binding
  | .empty => .empty
  | .null => .null
  | .owner via => .owner (via.map f)
  | .loan mode parent => .loan mode (f parent)
  | .sized via key => .sized (via.map f) (f key)
  | .extent key => .extent (f key)
  | .bytes via key initialized => .bytes (via.map f) (f key) initialized
  | .view backing window active => .view (f backing) window active
  | .designates inst => .designates (f inst)
  | .range lo hi => .range lo hi
  | .value k => .value (f k)
  | .facts rows => .facts rows

def exchangeStore (s : Store) (a b : Slot) : Option Store := do
  guard (a < s.length ∧ b < s.length)
  (List.range s.length).mapM fun i => do
    return (← s[exchange a b i]?).rename (exchange a b)

def AllocationHistory.exchangeSlots (h : AllocationHistory) (a b : Slot) : AllocationHistory :=
  {h with live := fun i => h.live (exchange a b i), installed := fun i => h.installed (exchange a b i)}

theorem transported_lifetime (h : AllocationHistory) (a b i) :
    (h.exchangeSlots a b).live (exchange a b i) = h.live i := by simp [AllocationHistory.exchangeSlots,exchange_twice]

def FieldArgument.rename (f : Slot → Slot) : FieldArgument → FieldArgument
  | .absent => .absent
  | .present backing value => .present (f backing) value

-- Before summary application, discharge caller-side premises using the actual
-- argument. Both checks use the same live cells; no new owner/loan is minted.
structure CallBinding where
  actual : FieldArgument
  localArg : FieldArgument
  localStore : Store
  localHistory : AllocationHistory

-- This renaming is internal to one declaration environment. Cross-unit execution
-- relocates instructions and checks them against the live caller heap instead.
def bindSharedCall (provider : Program) (spec : SharedFormal) (s : Store) (h : AllocationHistory)
    (args : List Slot) : Option CallBinding := do
  let pre : IncomingField := ⟨spec.parameter,spec.field,spec.onNull⟩
  let arg ← args[spec.parameter]?
  let actual ← bindFieldArgument provider s h.fieldEnv args pre
  let ren := exchange arg spec.slot
  let localStore ← exchangeStore s arg spec.slot
  let localHistory := h.exchangeSlots arg spec.slot
  let localArgs := args.map ren
  let localArg ← bindFieldArgument provider localStore localHistory.fieldEnv localArgs pre
  guard (localArg = actual.rename ren)
  return ⟨actual,localArg,localStore,localHistory⟩

theorem bindSharedCall_instance {provider spec s h args binding}
    (ok : bindSharedCall provider spec s h args = some binding) :
    ∃ src, args[spec.parameter]? = some src ∧
      SatisfiesField provider s h.fieldEnv src ⟨spec.parameter,spec.field,spec.onNull⟩ binding.actual ∧
      SatisfiesField provider binding.localStore binding.localHistory.fieldEnv spec.slot
        ⟨spec.parameter,spec.field,spec.onNull⟩ binding.localArg ∧
      binding.localArg = binding.actual.rename (exchange src spec.slot) ∧
      (∀ i, binding.localHistory.live (exchange src spec.slot i) = h.live i) := by
  unfold bindSharedCall at ok
  simp only [bind,Option.bind_eq_some] at ok
  obtain ⟨src,arg,actual,called,ls,frame,localArg,localCall,test,permitted,last⟩ := ok
  cases last
  have eq : localArg = actual.rename (exchange src spec.slot) := by
    by_cases good : localArg = actual.rename (exchange src spec.slot)
    · exact good
    · simp [guard,good,failure] at permitted
  obtain ⟨i,hi,first⟩ := bindFieldArgument_sound called
  obtain ⟨j,hj,second⟩ := bindFieldArgument_sound localCall
  have ei : src = i := Option.some.inj (arg.symm.trans hi)
  have ej : spec.slot = j := by simpa [List.getElem?_map,arg,exchange] using hj
  subst i
  subst j
  exact ⟨src,arg,first,second,eq,transported_lifetime h src _⟩

theorem verified_shared_call {spec s h args binding}
    (certificate : GraphProof (fun provider => SatisfiesSharedReturn provider spec))
    (ok : bindSharedCall certificate.graph spec s h args = some binding) (invocation : Nat := 0) :
    CheckedPath certificate.graph [] (sharedReadFootprint certificate.graph spec binding.localArg)
      (sharedReturnPost spec binding.localStore binding.localHistory binding.localArg)
      ⟨0,0,binding.localStore,binding.localHistory,[],invocation⟩ := by
  obtain ⟨_,_,_,supplied,_,_⟩ := bindSharedCall_instance ok
  exact certificate.establishes.2.2 _ _ _ invocation supplied

theorem verified_shared_call_returns {spec s h args binding}
    (certificate : GraphProof (fun provider => SatisfiesSharedReturn provider spec))
    (ok : bindSharedCall certificate.graph spec s h args = some binding) :
    ∃ result, InvocationReturns certificate.graph binding.localStore binding.localHistory [] result
      (fun _ _ out history value =>
        out = binding.localStore ∧ history = binding.localHistory ∧ value = result) ∧
      (match binding.localArg with
       | .absent => result.value = ⟨spec.field.ty,spec.onNull⟩
       | .present _ value => result.value = value) := by
  obtain ⟨q,f,r,reach,eval,store,history,origin⟩ :=
    (verified_shared_call certificate ok).return_witness InvocationReach.start
  refine ⟨r,⟨q,f,reach,eval,store,history,rfl⟩,?_⟩
  cases arg : binding.localArg with
  | absent =>
    rw [arg] at origin
    exact origin.2.2
  | present backing value =>
    rw [arg] at origin
    obtain ⟨_,_,_,_,_,_,valueEq⟩ := origin
    exact valueEq

def parseProgram (source : String) : Option Program := do
  let lines ← rows source
  let info ← lines.foldlM collectScalar {}
  let p ← parseProgramCore (String.intercalate "\n" (info.graph.reverse.map (String.intercalate " ")))
  let p ← compatibleMetadataProfile p info
  if info.decls.isEmpty then
    guard (p.blocks.all fun b => match b.term with | .impossible => false | _ => true)
    return {p with scalarHeader := []}
  let p := {p with scalarHeader := info.decls.reverse, scalarBranches := info.branches,
                     scalarRequests := info.requests, scalarCreations := info.creations}
  GraphArithmetic.verify p
  return p


-- Parsing a numeric wire graph cannot bypass the checker whose acceptance
-- is the premise of verified_finite_prefixes.
theorem parsed_numeric_verified {source : String} {p : Program}
    (parsed : parseProgram source = some p) (typed : p.scalarHeader ≠ []) :
    GraphArithmetic.verify p = some () := by
  simp only [parseProgram,bind,Option.bind_eq_some] at parsed
  obtain ⟨_,_,info,_,base,_,_,_,choice⟩ := parsed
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
  | .argumentInt _ | .callLocal .. | .storeMember .. | .loadMember .. | .storePointer .. | .testPointer .. | .storeDescriptor .. | .loadDescriptor .. | .storeRoot .. | .loadRoot .. | .defineScalar _ | .destroySized .. | .readField .. | .checkMetadata .. | .setNull _ | .alloc _ | .initialize _ | .bindView .. | .park _ | .resume _ => false
  | .allocatorCopy .. | .allocatorRequire .. | .allocatorInvalidate _ | .releaseSized .. | .releaseMember .. | .valueInput .. | .valueSet .. | .storeValue .. | .storeFunction .. | .loadValue .. | .valueArith .. | .valueScale .. | .copyBytes .. => false
  | .sliceRead .. | .slice .. | .byteAccess .. | .scalarStore .. | .scalarLoad .. => g.intent == .construct
  | .setExtent key _ => g.scalarHeader.any fun row =>
      match row with
      | ["scalar_extent",k,_] => natural k == some key
      | _ => false
  | .scalarEval _ | .move .. | .destroy .. | .borrow .. | .access .. | .finish _ => true

private def symbolicTerm (p : Program) (pc : Nat) : Term → Bool
  | .create .. => (p.scalarCreations.lookup pc).isSome
  | .replace .. => (p.scalarRequests.lookup pc).isSome
  | .edges _ => (p.scalarBranches.lookup pc).isSome
  | .branchValue .. | .resize .. | .createSized .. | .query .. | .compare .. | .createValue ..
  | .resizeChild .. | .dispatch .. | .call .. | .callNullable .. => false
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
  p.windows.isEmpty && p.prefixes.isEmpty && p.metadataResults.isEmpty && p.viewIndices.isEmpty && p.resizeSizes.isEmpty && p.initializedThrough.isEmpty && p.projection.isNone && p.firstMember.isNone &&
  p.blocks.zipIdx.all fun (b,pc) => b.ops.all (symbolicEffect p) && symbolicTerm p pc b.term

private def literalEffect : Effect → Bool
  | .checkMetadata .. => true
  | .setNull _ => true
  | .argumentInt _ | .callLocal .. | .storeMember .. | .loadMember .. | .storePointer .. | .testPointer .. | .storeDescriptor .. | .loadDescriptor .. | .storeRoot .. | .loadRoot .. | .defineScalar _ | .destroySized .. | .scalarEval _ | .readField .. | .sliceRead .. | .slice .. | .byteAccess .. | .alloc _ | .scalarStore .. | .scalarLoad .. => false
  | .allocatorCopy .. | .allocatorRequire .. | .allocatorInvalidate _ | .releaseSized .. | .releaseMember .. | .valueInput .. | .valueSet .. | .storeValue .. | .storeFunction .. | .loadValue .. | .valueArith .. | .valueScale .. | .copyBytes .. => false
  | .move .. | .destroy .. | .borrow .. | .finish _ | .access .. | .initialize _ |
    .setExtent .. | .bindView .. | .park _ | .resume _ => true

private def literalTerm : Term → Bool
  | .resize .. | .createSized .. | .present .. | .ret _ => true
  | .branchValue .. | .replace .. | .edges _ | .create .. | .impossible | .query .. | .compare .. | .createValue ..
  | .resizeChild .. | .dispatch .. | .call .. | .callNullable .. => false

-- A manually assembled Program must carry the same final point check as
-- the parser inserts for a resize_size header in a serialized CFG.
def requestsAttached (p : Program) : Bool :=
  p.resizeSizes.all fun (pc,field) => (p.blocks[pc]?).any fun b =>
    match b.term,b.ops.getLast? with
    | .resize _ _ _ key _ _ _, some (.checkMetadata f k) => field == f && key == k
    | _,_ => false

def literalSyntax (p : Program) : Bool :=
  requestsAttached p && (p.scalarHeader.isEmpty && p.scalarEvals.isEmpty && p.scalarBranches.isEmpty &&
  p.scalarRequests.isEmpty && p.scalarCreations.isEmpty && p.intent == .construct &&
  p.projection.isNone && p.firstMember.isNone && p.sizeBits.any ([32,64].contains ·) &&
  p.literals.all (fun (_,n) => p.sizeBits.any (fun w => n < 2^w)) &&
  p.blocks.all fun b => literalTerm b.term && b.ops.all literalEffect)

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
  | .checkMetadata field key => requestMatches p s field key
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
  | .setNull _ => true
  | .argumentInt _ | .callLocal .. | .storeMember .. | .loadMember .. | .storePointer .. | .testPointer .. | .storeDescriptor .. | .loadDescriptor .. | .storeRoot .. | .loadRoot .. | .defineScalar _ | .destroySized .. | .scalarEval _ | .readField .. | .sliceRead .. | .slice .. | .byteAccess .. | .alloc _ | .scalarStore .. | .scalarLoad .. => false
  | .allocatorCopy .. | .allocatorRequire .. | .allocatorInvalidate _ | .releaseSized .. | .releaseMember .. | .valueInput .. | .valueSet .. | .storeValue .. | .storeFunction .. | .loadValue .. | .valueArith .. | .valueScale .. | .copyBytes .. => false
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

theorem reached_resize_branches (accepted : checkLiteral p witness = true) (r : Reach p f)
    (block : p.blocks[f.pc]? = some b) (term : b.term = .resize old tmp a key policy yes no) :
    positiveExtent p (some key) = true ∧
    ∃ post fresh failed, b.ops.foldlM (apply p) f.store = some post ∧
      resizeBytes p post old tmp a key policy = some (fresh,failed) ∧
      Reach p ⟨yes,fresh⟩ ∧ Reach p ⟨no,failed⟩ := by
  have numerical := (literal_reachable_obligations accepted r).1
  refine ⟨by simpa [allocationExtentBound,block,term] using numerical,?_⟩
  have own := (Bool.and_eq_true_iff.mp (Bool.and_eq_true_iff.mp accepted).1).2
  obtain ⟨o,ran⟩ := no_stuck_block own r
  cases effects : b.ops.foldlM (apply p) f.store with
  | none => simp [execute,block,effects] at ran
  | some post =>
    cases result : resizeBytes p post old tmp a key policy with
    | none => simp [execute,block,effects,term,successors,result] at ran
    | some pair =>
      rcases pair with ⟨fresh,failed⟩
      have step : execute p f = some (.next [⟨yes,fresh⟩,⟨no,failed⟩]) := by
        simp [execute,block,effects,term,successors,result]
      exact ⟨post,fresh,failed,rfl,result,.edge r step (by simp),.edge r step (by simp)⟩

-- Every reached metadata-sized request uses the pre-call field value.
theorem reached_resize_request (accepted : checkLiteral p witness = true) (r : Reach p f)
    (block : p.blocks[f.pc]? = some b) (term : b.term = .resize old tmp a key policy yes no)
    (request : (f.pc,field) ∈ p.resizeSizes) :
    ∃ post n stored, b.ops.foldlM (apply p) f.store = some post ∧
      post[field]? = some (.extent stored) ∧ p.literals.lookup key = some n ∧
      p.literals.lookup stored = some n := by
  have attached : requestsAttached p = true := by
    exact (Bool.and_eq_true_iff.mp (Bool.and_eq_true_iff.mp (Bool.and_eq_true_iff.mp accepted).1).1).1
  have guardAt := List.all_eq_true.mp attached _ request
  have last : b.ops.getLast? = some (.checkMetadata field key) := by
    simp only [block,Option.any_some,term] at guardAt
    cases h : b.ops.getLast? with
    | none => simp [h] at guardAt
    | some e =>
      cases e <;> simp [h] at guardAt
      case checkMetadata => simp [guardAt]
  obtain ⟨prior,splitOps⟩ := List.getLast?_eq_some_iff.mp last
  obtain ⟨_,post,_,_,effects,_,_,_⟩ := reached_resize_branches accepted r block term
  have checked := effects
  rw [splitOps,List.foldlM_append] at checked
  cases prev : prior.foldlM (apply p) f.store with
  | none => simp [prev] at checked
  | some pre =>
    have ran : apply p pre (.checkMetadata field key) = some post := by
      simpa [prev,List.foldlM] using checked
    change (if requestMatches p pre field key then some pre else none) = some post at ran
    split at ran
    next ok =>
      cases ran
      cases val : p.literals.lookup key with
      | none => simp [requestMatches,val] at ok
      | some n =>
        cases store : post[field]? with
        | none => simp [requestMatches,val,metadataMatches,store] at ok
        | some e =>
          cases e <;> simp [requestMatches,val,metadataMatches,store] at ok
          case extent stored => exact ⟨post,n,stored,effects,store,rfl,ok.1⟩
    next => contradiction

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

-- Keep the existing provider proof interface definitionally transparent
-- after sharing these operations with suspended caller frames.
attribute [simp] frameTargets frameSuccessors returnFromFrame

end CRust.ResourceCFG

open CRust.ResourceCFG in
private def replayFile (program witness : String) : IO UInt32 := do
  let some p := parseProgram (← CRust.ResourceCFG.readGraph program) | IO.println "unsupported"; return 2
  let accepted := replayText p (← IO.FS.readFile witness)
  IO.println (if accepted then "accepted" else "rejected")
  return if accepted then 0 else 1

namespace CRust.ResourceCFG

-- The configured source checker supplies the two declaration environments.
-- Check relocation against the decoded provider, including return definitions
-- and all successors. Runtime reads still execute against the caller's heap.
def linkedReadBody (provider image : Program) (entry callerRecord callerMember : Nat) : Bool :=
  (do
    let formal ← provider.sharedFormal
    let layout ← image.integerRecord
    let [some (.nullableShared,slot)] ← image.localEntries.lookup entry | none
    guard (image.localEntries.length == 1 && formal.parameter == 0 &&
      entry + provider.blocks.length == image.blocks.length &&
      layout.declaration == callerRecord &&
      (layout.members[callerMember]?).any (fun m => m.kind == .int formal.field.ty && m.offset * 8 == formal.offsetBits))
    let target : ScalarPlace := ⟨callerRecord,callerMember,formal.field.ty⟩
    let base := definitionBase image.blocks entry
    for (b,pc) in provider.blocks.zipIdx do
      let ops ← b.ops.mapM fun op => do
        let .readField src field := op | none
        guard (src == formal.slot && field == formal.field)
        pure (Effect.loadMember slot target)
      let term ← if pc != 0 && provider.blocks.all (fun pred => !(dests pred.term).contains pc)
          then pure (.ret .plain)
        else match b.term with
        | .present src y n => do
          guard (src == formal.slot)
          pure (.present slot (entry+y) (entry+n))
        | .edges ds => pure (.edges (ds.map (· + entry)))
        | .ret (.scalar (.input ty id)) => pure (.ret (.scalar (.input ty (base+id))))
        | .ret (.scalar (.literal ty z)) => pure (.ret (.scalar (.literal ty z)))
        | _ => none
      guard (image.blocks[entry+pc]? == some ⟨ops,term⟩)
    pure () : Option Unit).isSome

end CRust.ResourceCFG

private def batch : List String → IO UInt32
  | [] => pure 0
  | program :: witness :: rest => do
    let _ ← replayFile program witness
    batch rest
  | _ => pure 2

open CRust.ResourceCFG in
private def decisions (programs : List String) : IO UInt32 := do
  for program in programs do
    match parseProgram (← CRust.ResourceCFG.readGraph program) with
    | none => IO.println "unsupported"
    | some p => IO.println (if (propose p).any (check p) then "accepted" else "rejected")
  return 0

namespace CRust.ResourceCFG
/-! ### Composition reporting (differential qualification only)

Per-exit composition results in the canonical representation shared with the
native kernel (`crust-ir --compose`). Nothing here is used by a checker or a
theorem: the verdict printed by `compose-exits` is `checkComposition`'s. -/

-- Every return outcome of a producer, along the same exploration as `checkProducer`.
def producerOutcomes (p : Program) : Nat → ExecutionPoint → Option (List (BlockValues × Exit))
  | 0, _ => none
  | fuel+1, point =>
    if atReturn p point then (factoryOutcome p point).map ([·])
    else do
      let next ← allNextPoints p point
      guard !next.isEmpty
      let outcomes ← next.mapM (producerOutcomes p fuel)
      return outcomes.flatten

-- A path-fact row, canonically: its nonzero coefficients by slot, then its constant.
def canonRow (r : List Int) : String :=
  let terms := (r.drop 1).zipIdx.filterMap fun (c,k) => if c == 0 then none else some (toString k ++ "*" ++ toString c)
  String.intercalate "," terms ++ "|" ++ toString (r.headD 0)

def canonBinding : Binding → String
  | .empty => "-" | .null => "n"
  | .owner none => "owner:-" | .owner (some a) => "owner:" ++ toString a
  | .bytes (some a) k n => "bytes:" ++ toString a ++ ":" ++ toString k ++ ":" ++ toString n
  | .designates j => "designates:" ++ toString j
  | .range lo hi => "range:" ++ toString lo ++ ":" ++ toString hi
  | .value k => "value:" ++ toString k
  | .facts rows => "facts:" ++ String.intercalate ";" (rows.map canonRow |>.mergeSort (· ≤ ·))
  | _ => "other"

def canonCell : CellValue → String
  | .int v => "int:" ++ toString v.z
  | .pointer .null => "ptr:null" | .pointer .nonnull => "ptr:nonnull"
  | .descriptor st => "desc:" ++ toString st
  | .symbol k => "sym:" ++ toString k
  | .function id => "fn:" ++ toString id

-- Bindings by slot; live allocations by slot, identities named by the slot that
-- holds them; extent evidence as recorded; record cells by member ordinal.
def canonState (p : Program) (count : Nat) (s : Store) (h : AllocationHistory) : String :=
  let slotOf (id : AllocationName) : String :=
    match (List.range count).find? (fun j => (h.live j).any (·.identity == id)) with
    | some j => toString j
    | none => "-1"
  let members := (p.integerRecord.map (·.members.length)).getD 0
  let slots := (List.range count).map fun i => "\"" ++ canonBinding ((s[i]?).getD .empty) ++ "\""
  let lives := (List.range count).filterMap fun i => (h.live i).map fun l =>
    let ev := match l.evidence with
      | none => "null"
      | some e => "{\"a\":" ++ toString e.allocator ++ ",\"x\":" ++ toString e.extent ++ ",\"g\":" ++
          (match e.alignment with | some g => toString g | none => "null") ++ "}"
    let cells := match l.fields with
      | none => "null"
      | some r =>
        if r.cells.all (·.isNone) then "null" else
        "[" ++ ",".intercalate ((List.range members).map fun m => match r.cells[m]? with
          | some (some v) => "\"" ++ canonCell v ++ "\""
          | _ => "null") ++ "]"
    let installed := match h.installed i with
      | some (rid, proj, _) => "[" ++ slotOf rid ++ "," ++ toString proj.record ++ "," ++ toString proj.member ++ "]"
      | none => "null"
    let related := match h.related i with
      | some (rid, m) => "[" ++ slotOf rid ++ "," ++ toString m ++ "]"
      | none => "null"
    "{\"slot\":" ++ toString i ++ ",\"evidence\":" ++ ev ++ ",\"cells\":" ++ cells ++
      ",\"installed\":" ++ installed ++ ",\"related\":" ++ related ++ "}"
  "{\"slots\":[" ++ ",".intercalate slots ++ "],\"live\":[" ++ ",".intercalate lives ++ "]}"

-- One line per distinct producer outcome, then `checkComposition`'s verdict.
-- Every reached return state of a borrowed-receiver provider, from every premised entry.
def borrowOutcomes (p : Program) : Nat → ExecutionPoint → Option (List BlockValues)
  | 0, _ => none
  | fuel+1, point =>
    if atReturn p point then (factoryOutcome p point).map fun (f,_) => [f]
    else do
      let next ← allNextPoints p point
      guard !next.isEmpty
      let outcomes ← next.mapM (borrowOutcomes p fuel)
      return outcomes.flatten

-- The `borrow-exits` report: each reached return state, canonically, with whether
-- `borrowHolds` holds of it; then the verdict of `borrowedProviderInvocation`.
def borrowExitsReport (p : Program) : List String :=
  let fuel := p.blocks.length + 1
  let starts := entryStarts p
  let run := if p.voidResult then borrowedProviderInvocation p fuel else borrowedScalarProviderInvocation p fuel
  let verdict := if interfaceFootprintOk p && !starts.isEmpty && starts.all run then "accepted" else "rejected"
  let lines := starts.flatMap fun s => match borrowOutcomes p fuel s with
    | none => ["{\"state\":\"unreached\"}"]
    | some fs => fs.map fun f =>
      "{\"state\":" ++ canonState p p.slots.length f.store f.history ++ ",\"holds\":" ++
        (if borrowedExit p f then "true" else "false") ++ "}"
  lines.eraseDups ++ ["{\"verdict\":\"" ++ verdict ++ "\"}"]

def composeExitsReport (f c : Program) : List String :=
  let start := ExecutionPoint.mk 0 0 (initialStore f) (AllocationHistory.entry (initialStore f) (fun _ => none)) [] 0
  let fuel := f.blocks.length + 1
  let cfuel := c.blocks.length + 1
  let verdict := if checkComposition f c fuel cfuel start then "accepted" else "rejected"
  if !checkFactory f fuel start then
    ["{\"producer\":\"rejected\"}", "{\"verdict\":\"" ++ verdict ++ "\"}"]
  else match producerOutcomes f fuel start with
    | none => ["{\"producer\":\"rejected\"}", "{\"verdict\":\"" ++ verdict ++ "\"}"]
    | some outcomes =>
      let lines := outcomes.map fun (g, x) =>
        let producer := canonState f f.slots.length g.store g.history
        match x with
        | .null => "{\"exit\":\"null\",\"producer\":" ++ producer ++
            ",\"transport\":\"n/a\",\"transported\":null,\"consumer\":\"n/a\"}"
        | .exported _ => match transportExit f c g with
          | none => "{\"exit\":\"exported\",\"producer\":" ++ producer ++
              ",\"transport\":\"refused\",\"transported\":null,\"consumer\":\"n/a\"}"
          | some q => "{\"exit\":\"exported\",\"producer\":" ++ producer ++ ",\"transport\":\"accepted\",\"transported\":" ++
              canonState c (c.slots.length + f.slots.length) q.store q.history ++ ",\"consumer\":\"" ++
              (if safeProviderInvocation c cfuel q then "accepted" else "rejected") ++ "\"}"
        | _ => "{\"exit\":\"other\"}"
      lines.eraseDups ++ ["{\"verdict\":\"" ++ verdict ++ "\"}"]

-- L1 (`closure-exits`): each return of the producer, with its return value (a factory's: null or
-- exported; a borrowed provider's: its int value, or void) and, for an export or a borrowed return,
-- whether each of the consumer's values premises holds there; then the producer's own verdict and
-- the closure verdict.
def evidenceLabel : (k : ReturnKind) → k.Evidence → String
  | .scalar, r => toString r.value.z
  | .void, _ => "void"

def closureOutcomes (p : Program) : Nat → ExecutionPoint → Option (List (BlockValues × String))
  | 0, _ => none
  | fuel+1, point =>
    if atReturn p point then (evaluateOutcomeAt (providerKind p) p point []).map fun (f, r) => [(f, evidenceLabel _ r)]
    else do
      let next ← allNextPoints p point
      guard !next.isEmpty
      let outcomes ← next.mapM (closureOutcomes p fuel)
      return outcomes.flatten

def jsonBool (b : Bool) : String := if b then "true" else "false"

def closureLine (p c : Program) (f : BlockValues) (label : String) : String :=
  let head := "{\"return\":\"" ++ label ++ "\",\"state\":" ++ canonState p p.slots.length f.store f.history
  match c.entryRecord with
  | none => head ++ "}"
  | some e' =>
    head ++ ",\"E5\":" ++ jsonBool (closureChild p c f) ++
      ",\"E8\":[" ++ ",".intercalate (e'.scalars.map fun x => jsonBool (closureScalar p c f x.1)) ++ "]" ++
      ",\"E9\":[" ++ ",".intercalate (e'.relations.map fun r => jsonBool (closureRelation p c f r)) ++ "]" ++
      ",\"E10\":" ++ (match e'.initialized with | none => "null" | some m => jsonBool (closurePrefix p c f m)) ++
      (if c.entryInterface.isSome then ",\"interface\":" ++ jsonBool (interfaceClosure p c f) else "") ++ "}"

def closureExitsReport (p c : Program) : List String :=
  let fuel := p.blocks.length + 1
  if p.pointerResult then
    let producer := checkFactory p fuel (factoryStart p)
    let lines := match producerOutcomes p fuel (factoryStart p) with
      | none => []
      | some outs => outs.map fun (gx : BlockValues × Exit) => match gx.2 with
        | Exit.exported _ => closureLine p c gx.1 "exported"
        | Exit.null => "{\"return\":\"null\",\"state\":" ++ canonState p p.slots.length gx.1.store gx.1.history ++ "}"
        | _ => "{\"return\":\"other\"}"
    lines.eraseDups ++ ["{\"producer\":\"" ++ (if producer then "accepted" else "rejected") ++ "\"}",
      "{\"verdict\":\"" ++ (if factoryClosureVerdict p c then "accepted" else "rejected") ++ "\"}"]
  else
    let starts := entryStarts p
    let run := if p.voidResult then borrowedProviderInvocation p fuel else borrowedScalarProviderInvocation p fuel
    let producer := interfaceFootprintOk p && !starts.isEmpty && starts.all run
    let lines := starts.flatMap fun s => match closureOutcomes p fuel s with
      | none => ["{\"return\":\"unreached\"}"]
      | some outs => outs.map fun (g, l) => closureLine p c g l
    lines.eraseDups ++ ["{\"producer\":\"" ++ (if producer then "accepted" else "rejected") ++ "\"}",
      "{\"verdict\":\"" ++ (if borrowedClosureVerdict p c then "accepted" else "rejected") ++ "\"}"]

/-! ### L3 modular summary soundness (admission and soundness bridge closure)

The valuation-level soundness of a dispatch's abstract successors against every applicable verified provider
normal return, from the executable transition (`frameTargets`) through admission (`dispatchAdmitted`), the
provider's graph well-formedness (`entryComposes`, `exportComposes`) and its acceptance (`returnAdmissible`).
See docs/production/l3-soundness.md. -/
section ModularSoundness
open CInt

theorem dot_agree : ∀ (cs : List Int) (e e' : Nat → Int),
    (∀ i, cs[i]?.getD 0 ≠ 0 → e i = e' i) → Affine.dot cs e = Affine.dot cs e'
  | [], _, _, _ => rfl
  | c :: rest, e, e', h => by
    simp only [Affine.dot]
    have h0 : c * e 0 = c * e' 0 := by
      by_cases hc : c = 0
      · simp [hc]
      · rw [h 0 (by simpa using hc)]
    rw [h0, dot_agree rest (fun i => e (i+1)) (fun i => e' (i+1)) (fun i hi => h (i+1) (by simpa using hi))]

theorem value_agree {r : GraphArithmetic.Row} {env env' : Nat → Int}
    (h : ∀ i, r[i+1]?.getD 0 ≠ 0 → env i = env' i) : GraphArithmetic.value r env = GraphArithmetic.value r env' := by
  unfold GraphArithmetic.value
  apply dot_agree
  intro i hi
  cases i with
  | zero => rfl
  | succ n => exact h n hi

theorem dot_set_replicate : ∀ (n k : Nat) (c : Int) (e : Nat → Int), k < n →
    Affine.dot ((List.replicate n (0 : Int)).set k c) e = c * e k
  | 0, _, _, _, h => absurd h (Nat.not_lt_zero _)
  | n+1, 0, c, e, _ => by
    simp [List.replicate_succ, Affine.dot, dot_replicate_zero]
  | n+1, k+1, c, e, h => by
    simp only [List.replicate_succ, List.set_cons_succ, Affine.dot]
    rw [dot_set_replicate n k c (fun i => e (i+1)) (by omega)]
    simp

theorem value_rowUnit {p : Program} {k : Slot} (env : Nat → Int) (h : k < p.slots.length) :
    GraphArithmetic.value (rowUnit p k) env = env k := by
  simp only [GraphArithmetic.value, rowUnit, Affine.dot]
  rw [dot_set_replicate _ _ _ _ h]
  simp


-- The caller's valuation after a dispatch: each fresh symbol carries the value given for it.
def postEnv (env : Nat → Int) (fresh : List Slot) (vals : List Int) : Nat → Int :=
  fun i => ((fresh.zip vals).lookup i).getD (env i)

theorem lookup_zip_none : ∀ {fr : List Slot} {vals : List Int} {i}, i ∉ fr → (fr.zip vals).lookup i = none
  | [], _, _, _ => rfl
  | _ :: _, [], _, _ => rfl
  | k :: fr, v :: vals, i, h => by
    simp only [List.mem_cons, not_or] at h
    simp only [List.zip_cons_cons, List.lookup_cons]
    have : (i == k) = false := by simp [h.1]
    rw [this]
    exact lookup_zip_none h.2

theorem postEnv_other {env fr vals i} (h : i ∉ fr) : postEnv env fr vals i = env i := by
  simp [postEnv, lookup_zip_none h]

theorem lookup_zip_at : ∀ {fr : List Slot} {vals : List Int} {j : Nat} {k : Slot} {v : Int}, fr.Nodup → fr[j]? = some k → vals[j]? = some v →
    (fr.zip vals).lookup k = some v
  | [], _, _, _, _, _, h, _ => by simp at h
  | _ :: _, [], _, _, _, _, _, hv => by simp at hv
  | k' :: fr, v' :: vals, 0, k, v, _, hk, hv => by
    simp at hk hv; subst hk; subst hv
    simp [List.lookup_cons]
  | k' :: fr, v' :: vals, j+1, k, v, nd, hk, hv => by
    simp only [List.getElem?_cons_succ] at hk hv
    have mem : k ∈ fr := List.mem_of_getElem? hk
    have ne : k ≠ k' := fun e => by subst e; exact (List.nodup_cons.mp nd).1 mem
    simp only [List.zip_cons_cons, List.lookup_cons]
    have : (k == k') = false := by simp [ne]
    rw [this]
    exact lookup_zip_at (List.nodup_cons.mp nd).2 hk hv

theorem postEnv_at {env : Nat → Int} {fr : List Slot} {vals : List Int} {j : Nat} {k : Slot} {v : Int} (nd : fr.Nodup) (hk : fr[j]? = some k) (hv : vals[j]? = some v) :
    postEnv env fr vals k = v := by
  simp [postEnv, lookup_zip_at nd hk hv]


-- A declared exit relation, true of the post-call rows under a valuation.
def RelGood (p : Program) (env : Nat → Int) (post : Nat → Option GraphArithmetic.Row) : EntryRelation → Prop
  | .le a b => ∀ ra rb, post a = some ra → post b = some rb → GraphArithmetic.value (rowSub ra rb) env ≤ 0
  | .leIfPositive x a b => ∀ rx ra rb, post x = some rx → post a = some ra → post b = some rb →
      GraphArithmetic.value rx env ≤ 0 ∨
        (GraphArithmetic.value (rowSub (rowConst p 1) rx) env ≤ 0 ∧ GraphArithmetic.value (rowSub ra rb) env ≤ 0)

def CondGood (p : Program) (env : Nat → Int) (c : GraphArithmetic.Row × GraphArithmetic.Row) : Prop :=
  GraphArithmetic.value c.1 env ≤ 0 ∨
    (GraphArithmetic.value (rowSub (rowConst p 1) c.1) env ≤ 0 ∧ GraphArithmetic.value c.2 env ≤ 0)

theorem dispatchRelations_good {p S cl cur fr plain conds} {env : Nat → Int}
    (h : dispatchRelations p S cl cur fr = some (plain, conds))
    (good : ∀ r ∈ S.entry.exitRelations, RelGood p env (fun m => (postSymbol S cl cur fr m).map (slotRow p)) r) :
    (∀ row ∈ plain, GraphArithmetic.value row env ≤ 0) ∧ (∀ c ∈ conds, CondGood p env c) := by
  unfold dispatchRelations at h
  generalize S.entry.exitRelations = rels at h good
  suffices key : ∀ (rels : List EntryRelation) (acc : List GraphArithmetic.Row × List (GraphArithmetic.Row × GraphArithmetic.Row)) res,
      (∀ row ∈ acc.1, GraphArithmetic.value row env ≤ 0) → (∀ c ∈ acc.2, CondGood p env c) →
      (∀ r ∈ rels, RelGood p env (fun m => (postSymbol S cl cur fr m).map (slotRow p)) r) →
      rels.foldlM (fun acc r => match r with
        | .le a b => do return (acc.1 ++ [rowSub (← (postSymbol S cl cur fr a).map (slotRow p))
                                                (← (postSymbol S cl cur fr b).map (slotRow p))], acc.2)
        | .leIfPositive x a b => do return (acc.1, acc.2 ++ [((← (postSymbol S cl cur fr x).map (slotRow p)),
            rowSub (← (postSymbol S cl cur fr a).map (slotRow p)) (← (postSymbol S cl cur fr b).map (slotRow p)))]))
        acc = some res →
      (∀ row ∈ res.1, GraphArithmetic.value row env ≤ 0) ∧ (∀ c ∈ res.2, CondGood p env c) by
    exact key rels ([], []) (plain, conds) (by simp) (by simp) good h
  intro rels
  induction rels with
  | nil => intro acc res h1 h2 _ run; simp at run; subst run; exact ⟨h1, h2⟩
  | cons r rest ih =>
    intro acc res h1 h2 hg run
    simp only [List.foldlM_cons, bind, Option.bind_eq_some] at run
    obtain ⟨acc', step, run⟩ := run
    apply ih acc' res _ _ (fun r' m => hg r' (List.mem_cons_of_mem _ m)) run
    · have gr := hg r (List.mem_cons_self ..)
      cases r with
      | le a b =>
        simp only [Option.bind_eq_some, pure, Option.some.injEq] at step
        obtain ⟨ra, hra, rb, hrb, rfl⟩ := step
        intro row mem
        simp only [List.mem_append, List.mem_singleton] at mem
        rcases mem with m | rfl
        · exact h1 row m
        · exact gr ra rb hra hrb
      | leIfPositive x a b =>
        simp only [Option.bind_eq_some, pure, Option.some.injEq] at step
        obtain ⟨_, _, _, _, _, _, rfl⟩ := step
        exact h1
    · have gr := hg r (List.mem_cons_self ..)
      cases r with
      | le a b =>
        simp only [Option.bind_eq_some, pure, Option.some.injEq] at step
        obtain ⟨_, _, _, _, rfl⟩ := step
        exact h2
      | leIfPositive x a b =>
        simp only [Option.bind_eq_some, pure, Option.some.injEq] at step
        obtain ⟨rx, hrx, ra, hra, rb, hrb, rfl⟩ := step
        intro c mem
        simp only [List.mem_append, List.mem_singleton] at mem
        rcases mem with m | rfl
        · exact h2 c m
        · exact gr rx ra rb hrx hra hrb

-- Some assignment of the conditional relations holds when each conditional pair is satisfiable.
theorem conditionCombos_holds {p : Program} {env : Nat → Int} :
    ∀ (conds : List (GraphArithmetic.Row × GraphArithmetic.Row)), (∀ c ∈ conds, CondGood p env c) →
      ∃ combo ∈ conditionCombos p conds, ∀ row ∈ combo, GraphArithmetic.value row env ≤ 0
  | [], _ => ⟨[], by simp [conditionCombos], by simp⟩
  | (rx, rab) :: rest, h => by
    obtain ⟨r, hr, hrow⟩ := conditionCombos_holds rest (fun c m => h c (List.mem_cons_of_mem _ m))
    rcases h (rx, rab) (List.mem_cons_self ..) with nonpos | ⟨pos, rel⟩
    · refine ⟨rx :: r, conditionCombos_cons.mpr ⟨r, hr, .inl rfl⟩, ?_⟩
      intro row mem
      rcases List.mem_cons.mp mem with rfl | m
      · exact nonpos
      · exact hrow row m
    · refine ⟨rowSub (rowConst p 1) rx :: rab :: r, conditionCombos_cons.mpr ⟨r, hr, .inr rfl⟩, ?_⟩
      intro row mem
      rcases List.mem_cons.mp mem with rfl | m
      · exact pos
      rcases List.mem_cons.mp m with rfl | m
      · exact rel
      · exact hrow row m

def postVals (P : Program) (S : DispatchSummary) (f : BlockValues) (envp : Nat → Int) : List Int :=
  S.entry.scalars.map fun x => ((memberRow P f S.entry x.1).map (GraphArithmetic.value · envp)).getD 0

theorem findIdx_member : ∀ {xs : List (Nat × Slot)} {m j}, xs.findIdx? (·.1 == m) = some j →
    ∃ x, xs[j]? = some x ∧ x.1 = m
  | [], _, _, h => by simp at h
  | y :: ys, m, j, h => by
    rw [List.findIdx?_cons] at h
    split at h
    · rename_i hy
      simp only [Option.some.injEq] at h
      subst h
      exact ⟨y, rfl, by simpa using hy⟩
    · cases hr : ys.findIdx? (·.1 == m) with
      | none => simp [hr] at h
      | some j' =>
        simp only [hr, Option.map_some', Option.some.injEq] at h
        subst h
        obtain ⟨x, hx, hxm⟩ := findIdx_member hr
        exact ⟨x, by simpa using hx, hxm⟩

theorem eq_of_nodup_fst : ∀ {xs : List (Nat × Slot)} {a b : Nat × Slot}, (xs.map Prod.fst).Nodup → a ∈ xs → b ∈ xs →
    a.1 = b.1 → a = b
  | [], _, _, _, ha, _, _ => by cases ha
  | y :: ys, a, b, nd, ha, hb, e => by
    simp only [List.map_cons, List.nodup_cons, List.mem_map] at nd
    rcases List.mem_cons.mp ha with rfl | ha'
    · rcases List.mem_cons.mp hb with rfl | hb'
      · rfl
      · exact absurd ⟨b, hb', e.symm⟩ nd.1
    · rcases List.mem_cons.mp hb with rfl | hb'
      · exact absurd ⟨a, ha', e⟩ nd.1
      · exact eq_of_nodup_fst nd.2 ha' hb' e

theorem value_symbolRow {P : Program} {k} (env : Nat → Int) (bound : k < P.slots.length)
    (plain : P.literals.lookup k = none) : GraphArithmetic.value (symbolRow P k) env = env k := by
  simp only [symbolRow, plain]
  exact value_rowUnit env bound

theorem value_slotRow {p : Program} {k} (env : Nat → Int) (bound : k < p.slots.length)
    (plain : p.literals.lookup k = none) : GraphArithmetic.value (slotRow p k) env = env k := by
  simp only [slotRow, plain]
  exact value_rowUnit env bound

theorem slotRow_length (p : Program) (k : Slot) : (slotRow p k).length = p.slots.length + 1 := by
  unfold slotRow; split
  · exact rowConst_length p _
  · exact rowUnit_length p k

theorem returnAdmissible_exit {p f} (h : returnAdmissible p f = true) : borrowedExit p f = true := by
  unfold returnAdmissible at h
  simp only [Bool.and_eq_true] at h
  exact h.1.1

-- Every successor the dispatch's facts produce for a class and an assignment of its conditional relations.
theorem dispatchFacts_complete {p s S fs rows cur fr test yes no out cl plain conds st combo}
    (h : dispatchFacts p s S fs rows cur fr test yes no = some out) (mem : cl ∈ S.classes)
    (hr : dispatchRelations p S cl cur fr = some (plain, conds)) (hs : classStore p s S cl fr = some st)
    (hc : combo ∈ conditionCombos p conds) :
    (⟨dispatchTarget test cl.value yes no, st.set fs (.facts (rows ++ plain ++ combo))⟩ : Fact) ∈ out := by
  unfold dispatchFacts at h
  simp only [bind, Option.bind_eq_some, pure, Option.some.injEq] at h
  obtain ⟨perClass, hp, rfl⟩ := h
  obtain ⟨y, hy, ymem⟩ := mapM_option_some_of_mem hp cl mem
  simp only [Option.bind_eq_some] at hy
  obtain ⟨⟨plain', conds'⟩, hr', hy⟩ := hy
  rw [hr] at hr'
  simp only [Option.some.injEq, Prod.mk.injEq] at hr'
  obtain ⟨rfl, rfl⟩ := hr'
  simp only [Option.bind_eq_some] at hy
  obtain ⟨st', hs', hy⟩ := hy
  rw [hs] at hs'
  cases hs'
  split at hy
  · simp only [Option.some.injEq] at hy
    subst hy
    exact List.mem_flatten.mpr ⟨_, ymem, List.mem_map.mpr ⟨combo, hc, rfl⟩⟩
  · cases hy

theorem postSymbol_mem {S cl cur fr m k} (h : postSymbol S cl cur fr m = some k) : k ∈ cur ++ fr := by
  unfold postSymbol at h
  simp only [bind, Option.bind_eq_some] at h
  obtain ⟨j, _, hk⟩ := h
  split at hk
  · exact List.mem_append_left _ (List.mem_of_getElem? hk)
  · exact List.mem_append_right _ (List.mem_of_getElem? hk)

theorem dispatchFacts_class {p s S fs rows cur fr test yes no out cl} (h : dispatchFacts p s S fs rows cur fr test yes no = some out)
    (mem : cl ∈ S.classes) :
    ∃ plain conds st, dispatchRelations p S cl cur fr = some (plain, conds) ∧ classStore p s S cl fr = some st := by
  unfold dispatchFacts at h
  simp only [bind, Option.bind_eq_some, pure, Option.some.injEq] at h
  obtain ⟨perClass, hp, _⟩ := h
  obtain ⟨y, hy, _⟩ := mapM_option_some_of_mem hp cl mem
  simp only [Option.bind_eq_some] at hy
  obtain ⟨⟨plain, conds⟩, hr, hy⟩ := hy
  simp only [Option.bind_eq_some] at hy
  obtain ⟨st, hs, _⟩ := hy
  exact ⟨plain, conds, st, hr, hs⟩

theorem eraseDups_loop_length : ∀ (l r : List Nat), (List.eraseDups.loop l r).length ≤ l.length + r.length
  | [], r => by simp [List.eraseDups.loop]
  | a :: l, r => by
    simp only [List.eraseDups.loop]
    split
    · have := eraseDups_loop_length l r; simp only [List.length_cons]; omega
    · have := eraseDups_loop_length l (a :: r); simp only [List.length_cons] at this ⊢; omega

theorem eraseDups_loop_nodup : ∀ (l r : List Nat), (List.eraseDups.loop l r).length = l.length + r.length →
    l.Nodup ∧ ∀ a ∈ l, a ∉ r
  | [], _, _ => ⟨List.nodup_nil, fun _ h => by cases h⟩
  | a :: l, r, h => by
    simp only [List.eraseDups.loop] at h
    split at h
    · have := eraseDups_loop_length l r; simp only [List.length_cons] at h; omega
    · rename_i hel
      have ih := eraseDups_loop_nodup l (a :: r) (by simp only [List.length_cons] at h ⊢; omega)
      have notr : a ∉ r := by
        intro m; have : List.elem a r = true := List.elem_eq_true_of_mem m; rw [this] at hel; cases hel
      refine ⟨List.nodup_cons.mpr ⟨fun m => ih.2 a m (List.mem_cons_self ..), ih.1⟩, ?_⟩
      intro b mb
      rcases List.mem_cons.mp mb with rfl | m
      · exact notr
      · exact fun mr => ih.2 b m (List.mem_cons_of_mem _ mr)

theorem nodup_of_eraseDups {l : List Nat} (h : l.eraseDups.length = l.length) : l.Nodup :=
  (eraseDups_loop_nodup l [] (by simpa [List.eraseDups] using h)).1

-- Executable admission (`freshOk`): the fresh symbols are distinct, not current, bounded symbol slots, no extent
-- literal, and absent from every caller fact.
theorem freshOk_spec {p : Program} {f : BlockValues} {fs : Slot} {cur fr : List Slot} {rows}
    (h : freshOk p f fs cur fr = true) (hrows : f.store[fs]? = some (.facts rows)) :
    fr.Nodup ∧ (∀ k ∈ fr, k ∉ cur) ∧ (∀ k ∈ fr, k < p.slots.length ∧ p.literals.lookup k = none) ∧
      ∀ k ∈ fr, ∀ row ∈ rows, row[k+1]?.getD 0 = 0 := by
  unfold freshOk at h
  simp only [Bool.and_eq_true, beq_iff_eq, List.all_eq_true] at h
  refine ⟨nodup_of_eraseDups h.1, fun k m => ?_, fun k m => ?_, fun k m row mr => ?_⟩
  · have := (h.2 k m).1.1.2; simpa using this
  · have hk := h.2 k m
    refine ⟨?_, by simpa using hk.1.2⟩
    have := hk.1.1.1.2
    simp only [beq_iff_eq] at this
    exact (List.getElem?_eq_some_iff.mp this).1
  · have hk := (h.2 k m).2
    unfold factsFree at hk
    rw [hrows] at hk
    simp only [List.all_eq_true, beq_iff_eq] at hk
    exact hk row mr

-- Executable admission (`claimsOk`): the claimed current symbols are the receiver's cells, one per declared
-- scalar, and as many fresh symbols.
theorem claimsOk_spec {S : DispatchSummary} {object : ScalarRecord} {cur fr : List Slot}
    (h : claimsOk S object cur fr = true) :
    cur.length = S.entry.scalars.length ∧ fr.length = S.entry.scalars.length ∧
      ∀ (j : Nat) (x : Nat × Slot) (c : Slot), S.entry.scalars[j]? = some x → cur[j]? = some c →
        object.cells[x.1]? = some (some (CellValue.symbol c)) := by
  unfold claimsOk at h
  simp only [Bool.and_eq_true, beq_iff_eq, List.all_eq_true, decide_eq_true_eq] at h
  refine ⟨h.1.1, h.1.2, fun j x c hx hc => ?_⟩
  have mem : (x, c) ∈ S.entry.scalars.zip cur := by
    rw [List.mem_iff_getElem?]; exact ⟨j, by simp [List.getElem?_zip_eq_some, hx, hc]⟩
  exact h.2 (x, c) mem

theorem claims_sameCur {S : DispatchSummary} {object : ScalarRecord} {cur fr : List Slot}
    (h : claimsOk S object cur fr = true) :
    ∀ (j1 j2 : Nat) (x1 x2 : Nat × Slot), S.entry.scalars[j1]? = some x1 → S.entry.scalars[j2]? = some x2 →
      x1.1 = x2.1 → cur[j1]? = cur[j2]? := by
  obtain ⟨len, _, cells⟩ := claimsOk_spec h
  intro j1 j2 x1 x2 h1 h2 e
  have l1 : j1 < cur.length := by rw [len]; exact (List.getElem?_eq_some_iff.mp h1).1
  have l2 : j2 < cur.length := by rw [len]; exact (List.getElem?_eq_some_iff.mp h2).1
  have c1 := cells j1 x1 cur[j1] h1 (List.getElem?_eq_getElem l1)
  have c2 := cells j2 x2 cur[j2] h2 (List.getElem?_eq_getElem l2)
  rw [e, c2] at c1
  simp only [Option.some.injEq, CellValue.symbol.injEq] at c1
  rw [List.getElem?_eq_getElem l1, List.getElem?_eq_getElem l2, c1]

theorem dispatchAdmitted_bridge {p : Program} {f : BlockValues} {slot recv pr args cur fr test}
    (ok : dispatchAdmitted p f slot recv pr args cur fr test = true) :
    ∃ S e fs rows root object, p.dispatchTargets.lookup pr = some S ∧ p.entryRecord = some e ∧
      p.factsSlot = some fs ∧ f.store[fs]? = some (.facts rows) ∧ f.history.live e.root = some root ∧
      root.fields = some object ∧ claimsOk S object cur fr = true ∧ freshOk p f fs cur fr = true ∧
      closureAt p (dispatchStub S) f = true := by
  unfold dispatchAdmitted at ok
  split at ok
  case h_2 => cases ok
  rename_i S e layout I fs hS he hl hI hfs
  split at ok
  case h_2 => cases ok
  rename_i rows root hrows hroot
  split at ok
  case h_2 => cases ok
  rename_i object hobj
  simp only [Bool.and_eq_true] at ok
  exact ⟨S, e, fs, rows, root, object, hS, he, hfs, hrows, hroot, hobj, by simp_all, by simp_all, by simp_all⟩

theorem dispatchAdmitted_iff {p : Program} {f : BlockValues} {slot recv pr : Nat} {args : List Nat}
    {cur fr : List Slot} {test : Option (Cmp × Int)} :
    dispatchAdmitted p f slot recv pr args cur fr test = true ↔
      ∃ S, p.dispatchTargets.lookup pr = some S ∧ indirectResolves p f slot pr S = true ∧
        applicationAdmitted p f S recv args cur fr test = true := by
  constructor
  · intro ok
    unfold dispatchAdmitted at ok
    split at ok
    case h_2 => cases ok
    rename_i S e l I fs hS he hl hI hfs
    split at ok
    case h_2 => cases ok
    rename_i rows root hr hroot
    split at ok
    case h_2 => cases ok
    rename_i object hobj
    simp only [Bool.and_eq_true] at ok
    refine ⟨S, hS, ?_, ?_⟩
    · simp only [indirectResolves, hI, Bool.and_eq_true]; simp_all
    · simp only [applicationAdmitted, he, hl, hfs, hr, hroot, hobj, Bool.and_eq_true]
      simp_all
  · rintro ⟨S, hS, hres, happ⟩
    unfold indirectResolves at hres
    split at hres
    case h_2 => cases hres
    rename_i I hI
    unfold applicationAdmitted at happ
    split at happ
    case h_2 => cases happ
    rename_i e l fs he hl hfs
    split at happ
    case h_2 => cases happ
    rename_i rows root hr hroot
    split at happ
    case h_2 => cases happ
    rename_i object hobj
    simp only [Bool.and_eq_true] at hres happ
    simp only [dispatchAdmitted, hS, he, hl, hI, hfs, hr, hroot, hobj, Bool.and_eq_true]
    simp_all

theorem dispatchAdmitted_eq {p : Program} {f : BlockValues} {slot recv pr : Nat} {args : List Nat}
    {cur fr : List Slot} {test : Option (Cmp × Int)} :
    dispatchAdmitted p f slot recv pr args cur fr test =
      match p.dispatchTargets.lookup pr with
      | some S => indirectResolves p f slot pr S && applicationAdmitted p f S recv args cur fr test
      | none => false := by
  apply Bool.eq_iff_iff.mpr
  rw [dispatchAdmitted_iff]
  constructor
  · rintro ⟨S, hS, h1, h2⟩
    simp [hS, h1, h2]
  · intro h
    split at h
    · rename_i S hS
      simp only [Bool.and_eq_true] at h
      exact ⟨S, hS, h.1, h.2⟩
    · cases h

theorem applicationAdmitted_bridge {p : Program} {f : BlockValues} {S : DispatchSummary} {recv args cur fr test}
    (ok : applicationAdmitted p f S recv args cur fr test = true) :
    ∃ e fs rows root object, p.entryRecord = some e ∧
      p.factsSlot = some fs ∧ f.store[fs]? = some (.facts rows) ∧ f.history.live e.root = some root ∧
      root.fields = some object ∧ claimsOk S object cur fr = true ∧ freshOk p f fs cur fr = true ∧
      closureAt p (dispatchStub S) f = true := by
  unfold applicationAdmitted at ok
  split at ok
  case h_2 => cases ok
  rename_i e layout fs he hl hfs
  split at ok
  case h_2 => cases ok
  rename_i rows root hrows hroot
  split at ok
  case h_2 => cases ok
  rename_i object hobj
  simp only [Bool.and_eq_true] at ok
  exact ⟨e, fs, rows, root, object, he, hfs, hrows, hroot, hobj, by simp_all, by simp_all, by simp_all⟩

theorem slotRow_col {p : Program} {k i : Nat} (h : (slotRow p k)[i+1]?.getD 0 ≠ 0) : i = k := by
  unfold slotRow at h
  split at h
  · simp [rowConst, List.getElem?_replicate] at h
    split at h <;> simp_all
  · simp only [rowUnit, List.getElem?_cons_succ] at h
    by_cases ne : i = k
    · exact ne
    · exfalso
      rw [List.getElem?_set_ne (Ne.symm ne)] at h
      simp [List.getElem?_replicate] at h
      split at h <;> simp_all

theorem value_slotRow_postEnv {p : Program} {k : Slot} {env : Nat → Int} {fr : List Slot} {vals : List Int}
    (notFresh : k ∉ fr) :
    GraphArithmetic.value (slotRow p k) (postEnv env fr vals) = GraphArithmetic.value (slotRow p k) env :=
  value_agree (fun i hi => by rw [slotRow_col hi]; exact postEnv_other notFresh)

theorem post_value {p P : Program} {S : DispatchSummary} {cl : OutcomeClass} {cur fr : List Slot} {f : BlockValues}
    {envc envp : Nat → Int} {m k row}
    (hdecl : P.entryRecord = some S.entry) (hpost : postSymbol S cl cur fr m = some k)
    (unch : ∀ m ∈ cl.unchanged, m ∈ unchangedAt P f) (nd : fr.Nodup) (disj : ∀ k ∈ fr, k ∉ cur)
    (freshWF : ∀ k ∈ fr, k < p.slots.length ∧ p.literals.lookup k = none)
    (sameCur : ∀ (j1 j2 : Nat) (x1 x2 : Nat × Slot), S.entry.scalars[j1]? = some x1 → S.entry.scalars[j2]? = some x2 →
      x1.1 = x2.1 → cur[j1]? = cur[j2]?)
    (pslots : ∀ x ∈ S.entry.scalars, x.2 < P.slots.length ∧ P.literals.lookup x.2 = none)
    (inst : ∀ (j : Nat) (x : Nat × Slot) (c : Slot), S.entry.scalars[j]? = some x → cur[j]? = some c →
      envp x.2 = GraphArithmetic.value (slotRow p c) envc)
    (hrow : memberRow P f S.entry m = some row) :
    GraphArithmetic.value (slotRow p k) (postEnv envc fr (postVals P S f envp)) = GraphArithmetic.value row envp := by
  unfold postSymbol at hpost
  simp only [bind, Option.bind_eq_some] at hpost
  obtain ⟨j, hj, hk⟩ := hpost
  obtain ⟨x, hx, hxm⟩ := findIdx_member hj
  split at hk
  · rename_i hc
    have mu : m ∈ unchangedAt P f := unch m (by simpa using hc)
    have notFresh : k ∉ fr := fun mem => disj k mem (List.mem_of_getElem? hk)
    rw [value_slotRow_postEnv notFresh]
    unfold memberRow at hrow
    cases hl : f.history.live S.entry.root with
    | none => simp [hl] at hrow
    | some root =>
      cases hf : root.fields with
      | none => simp [hl, hf] at hrow
      | some object =>
        simp only [unchangedAt, hdecl, Option.bind, hl, hf, List.mem_filterMap] at mu
        obtain ⟨⟨m', k'⟩, hmem, hsel⟩ := mu
        split at hsel
        · rename_i hcell
          simp only [Option.some.injEq] at hsel
          subst hsel
          simp only [Option.map_some', Option.getD_some] at hmem
          obtain ⟨j', hj'⟩ := List.mem_iff_getElem?.mp hmem
          have same := sameCur j j' x (m', k') hx hj' hxm
          rw [hk] at same
          have hv := inst j' (m', k') k hj' same.symm
          simp only at hcell
          simp [hl, hf, hcell] at hrow
          subst hrow
          rw [value_symbolRow envp (pslots _ hmem).1 (pslots _ hmem).2]
          exact hv.symm
        · cases hsel
  · have wf := freshWF k (List.mem_of_getElem? hk)
    rw [value_slotRow _ wf.1 wf.2]
    have hv : (postVals P S f envp)[j]? = some (((memberRow P f S.entry x.1).map (GraphArithmetic.value · envp)).getD 0) := by
      simp [postVals, hx]
    rw [postEnv_at nd hk hv, hxm, hrow]
    rfl

-- Graph well-formedness (`entryComposes`, checked once every line is decoded): every entry scalar's symbol is a
-- symbol slot of the program, and no extent literal.
theorem entryComposes_scalars {P : Program} {e} (h : entryComposes P = true) (he : P.entryRecord = some e) :
    ∀ x ∈ e.scalars, x.2 < P.slots.length ∧ P.literals.lookup x.2 = none := by
  intro x hx
  unfold entryComposes at h
  rw [he] at h
  split at h
  · simp_all
  · rename_i g layout heq _ _
    simp only [Option.some.injEq] at heq
    subst heq
    simp only [Bool.and_eq_true] at h
    have hb := h.1.1.1.1.2.1.1.1.1.1.1.1.1.1.1
    have := List.all_eq_true.mp hb x hx
    simp only [Bool.and_eq_true, beq_iff_eq, Option.isNone_iff_eq_none] at this
    exact ⟨(List.getElem?_eq_some_iff.mp this.1.1.1.2).1, this.1.2⟩
  · simp at h
-- E1: filtering a summary's classes changes nothing but its classes.
theorem classStore_withEntry {p : Program} {s : Store} {S : DispatchSummary} {b : Bool} {cl : OutcomeClass}
    {fr : List Slot} : classStore p s (withEntry S b) cl fr = classStore p s S cl fr := by
  unfold withEntry; split <;> rfl

theorem dispatchRelations_withEntry {p : Program} {S : DispatchSummary} {b : Bool} {cl : OutcomeClass}
    {cur fr : List Slot} : dispatchRelations p (withEntry S b) cl cur fr = dispatchRelations p S cl cur fr := by
  unfold withEntry; split <;> rfl

theorem claimsOk_withEntry {S : DispatchSummary} {b : Bool} {object cur fr} :
    claimsOk (withEntry S b) object cur fr = claimsOk S object cur fr := by
  unfold withEntry; split <;> rfl

theorem splitCount_withEntry {S : DispatchSummary} {b : Bool} : splitCount (withEntry S b) = splitCount S := by
  unfold withEntry; split <;> rfl

-- E1 (F-E1.1, completeness of the filter): a class of the summary whose entry state is `b` is applicable to a
-- caller whose child state is `b`.
theorem mem_withEntry {S : DispatchSummary} {b : Bool} {cl : OutcomeClass} (h : cl ∈ S.classes)
    (e : cl.entryNull = b) : cl ∈ (withEntry S b).classes := by
  unfold withEntry
  split
  · exact h
  · exact List.mem_filter.mpr ⟨h, by simp [e]⟩

/-- E1 (F-E1.1): filtering cannot exclude an applicable outcome. Every verified normal return of a summarized
provider from an entry start whose child state is the caller's (`b`) is admissible and lies in an applicable class,
with its value, child outcome and unchanged members. -/
theorem withEntry_complete {P S} (h : summaryOf P = some S) (borrowed : P.receiver.isSome = true) {q f r} {b : Bool}
    (start : q ∈ entryStarts P) (ret : Returns (providerKind P) P q f r) (entry : childNullIn P q.store = b) :
    returnAdmissible P f = true ∧ ∃ cl ∈ (withEntry S b).classes, cl.value = outcomeInt _ r ∧
      childOutcomeAt P f = some cl.child ∧ ∀ m ∈ cl.unchanged, m ∈ unchangedAt P f := by
  obtain ⟨adm, cl, hcl, hval, hchild, hunch, hentry⟩ := summary_covers h borrowed start ret
  exact ⟨adm, cl, mem_withEntry hcl (hentry.trans entry), hval, hchild, hunch⟩

theorem dispatch_summary_core
    {p P : Program} {S : DispatchSummary} {s : Store} {fs : Slot} {rows : List GraphArithmetic.Row}
    {cur fr : List Slot} {test : Option (Cmp × Int)} {yes no : Nat} {out : List Fact}
    {q : ExecutionPoint} {f : BlockValues} {r : (providerKind P).Evidence} {envc envp : Nat → Int}
    {rowsF : List GraphArithmetic.Row}
    {b : Bool}
    (sum : summaryOf P = some S) (borrowed : P.receiver.isSome = true)
    (start : q ∈ entryStarts P) (ret : Returns (providerKind P) P q f r) (entry : childNullIn P q.store = b)
    (facts : dispatchFacts p s (withEntry S b) fs rows cur fr test yes no = some out)
    (nd : fr.Nodup) (disj : ∀ k ∈ fr, k ∉ cur)
    (free : ∀ k ∈ fr, ∀ row ∈ rows, row[k+1]?.getD 0 = 0)
    (freshWF : ∀ k ∈ fr, k < p.slots.length ∧ p.literals.lookup k = none)
    (sameCur : ∀ (j1 j2 : Nat) (x1 x2 : Nat × Slot), S.entry.scalars[j1]? = some x1 → S.entry.scalars[j2]? = some x2 →
      x1.1 = x2.1 → cur[j1]? = cur[j2]?)
    (pslots : ∀ x ∈ S.entry.scalars, x.2 < P.slots.length ∧ P.literals.lookup x.2 = none)
    (hc : GraphArithmetic.Holds rows envc)
    (hf : closureFacts P f = rowsF) (hp : ExitPremises P f.store rowsF envp)
    (inst : ∀ (j : Nat) (x : Nat × Slot) (c : Slot), S.entry.scalars[j]? = some x → cur[j]? = some c →
      envp x.2 = GraphArithmetic.value (slotRow p c) envc) :
    ∃ cl ∈ S.classes, cl.value = outcomeInt _ r ∧ childOutcomeAt P f = some cl.child ∧
      ∃ st plain combo, classStore p s S cl fr = some st ∧
        (⟨dispatchTarget test cl.value yes no, st.set fs (.facts (rows ++ plain ++ combo))⟩ : Fact) ∈ out ∧
        GraphArithmetic.Holds (rows ++ plain ++ combo) (postEnv envc fr (postVals P S f envp)) ∧
        ∀ i, i ∉ fr → postEnv envc fr (postVals P S f envp) i = envc i := by
  obtain ⟨adm, cl, hcl, hval, hchild, hunch, hentry⟩ := summary_covers sum borrowed start ret
  have hcl' := mem_withEntry hcl (hentry.trans entry)
  have hdecl := (summary_declarations sum).1
  obtain ⟨plain, conds, st, hr0, hs0⟩ := dispatchFacts_class facts hcl'
  have hr : dispatchRelations p S cl cur fr = some (plain, conds) := by rw [← dispatchRelations_withEntry]; exact hr0
  have hs : classStore p s S cl fr = some st := by rw [← classStore_withEntry]; exact hs0
  -- the provider's declared exit relations hold at this return
  have exitOK : ∀ rel ∈ S.entry.exitRelations, exitRelationHolds P f S.entry rowsF rel = true := by
    by_cases d : P.declaresExit = true
    · obtain ⟨rows', hf', hrel, _⟩ :=
        exitObligations_declared (borrowedExit_obligations (returnAdmissible_exit adm)) hdecl d
      have e : rowsF = rows' := by rw [← hf]; simp [closureFacts, hf']
      subst e
      exact hrel
    · intro rel hrel
      exfalso
      simp only [Program.declaresExit, hdecl, Option.any_some, Bool.or_eq_true, Bool.not_eq_true',
        not_or] at d
      have : S.entry.exitRelations = [] := by simpa using d.1
      rw [this] at hrel
      cases hrel
  -- each post-call row's value is the provider's member value
  have rowVal : ∀ m k row, postSymbol S cl cur fr m = some k → memberRow P f S.entry m = some row →
      GraphArithmetic.value (slotRow p k) (postEnv envc fr (postVals P S f envp)) = GraphArithmetic.value row envp := by
    intro m k row hk hrow
    exact post_value hdecl hk hunch nd disj freshWF sameCur pslots inst hrow
  have good : ∀ rel ∈ S.entry.exitRelations,
      RelGood p (postEnv envc fr (postVals P S f envp)) (fun m => (postSymbol S cl cur fr m).map (slotRow p)) rel := by
    intro rel hrel
    have ok := exitOK rel hrel
    cases rel with
    | le a b =>
      intro ra rb ha hb
      obtain ⟨ma, mb, hma, hmb, le⟩ := exitRelation_le_sound ok
      simp only [Option.map_eq_some'] at ha hb
      obtain ⟨ka, hka, rfl⟩ := ha
      obtain ⟨kb, hkb, rfl⟩ := hb
      rw [value_rowSub _ ((slotRow_length p ka).trans (slotRow_length p kb).symm), rowVal a ka ma hka hma,
        rowVal b kb mb hkb hmb]
      have := le envp hp
      omega
    | leIfPositive x a b =>
      intro rx ra rb hx ha hb
      obtain ⟨mx, ma, mb, hmx, hma, hmb, cond⟩ := exitRelation_conditional_sound ok
      simp only [Option.map_eq_some'] at hx ha hb
      obtain ⟨kx, hkx, rfl⟩ := hx
      obtain ⟨ka, hka, rfl⟩ := ha
      obtain ⟨kb, hkb, rfl⟩ := hb
      have vx := rowVal x kx mx hkx hmx
      by_cases pos : 1 ≤ GraphArithmetic.value mx envp
      · right
        constructor
        · rw [value_rowSub _ ((rowConst_length p 1).trans (slotRow_length p kx).symm), value_rowConst, vx]
          omega
        · rw [value_rowSub _ ((slotRow_length p ka).trans (slotRow_length p kb).symm), rowVal a ka ma hka hma,
            rowVal b kb mb hkb hmb]
          have := cond envp hp pos
          omega
      · left
        rw [vx]
        omega
  obtain ⟨plainOK, condsOK⟩ := dispatchRelations_good hr good
  obtain ⟨combo, hcombo, comboOK⟩ := conditionCombos_holds conds condsOK
  refine ⟨cl, hcl, hval, hchild, st, plain, combo, hs, dispatchFacts_complete facts hcl' hr0 hs0 hcombo, ?_,
    fun i hi => postEnv_other hi⟩
  intro row mem
  simp only [List.mem_append] at mem
  rcases mem with (inRows | inPlain) | inCombo
  · -- the caller's facts: unchanged, as no fresh symbol occurs in them
    rw [← value_agree (env := envc) (fun i hi => (postEnv_other fun m => hi (free i m row inRows)).symm)]
    exact hc row inRows
  · exact plainOK row inPlain
  · exact comboOK row inCombo


/-- L3 modular summary soundness from the executable transition. A dispatch the caller's graph takes
(`frameTargets … = some out`: admitted, `dispatchAdmitted`, and its successors computed) to a provider whose
summary is `S` (decoded and summarized: `summaryOf P = some S`, with the provider's graph well-formed,
`entryComposes P`). For every applicable verified normal return of the provider, an instantiated successor in
`out` is that return's class, its control target, its store, and its complete path facts, which hold under the
caller's valuation extended only at the fresh symbols with the provider's post-call member values.

Every admission condition is derived from `dispatchAdmitted` (`freshOk`, `claimsOk`). Every provider condition is
derived from its well-formedness. The remaining premises are the semantic ones of an applicable outcome: the
caller valuation satisfies the caller's facts (`hc`); the provider valuation satisfies its exit premises at that
return (`hp`) and agrees with the caller's on the entry symbols (`inst`). -/
-- The common application: an admitted application of S's summary (by whatever resolution) has the successors of
-- dispatchStores, and dispatch_summary_core applies.
theorem application_summary_sound
    {p P : Program} {S : DispatchSummary} {F : BlockValues} {recv pr : Nat} {argList : List Nat}
    {cur fr : List Slot} {test : Option (Cmp × Int)} {yes no : Nat} {out : List Fact}
    {q : ExecutionPoint} {f : BlockValues} {r : (providerKind P).Evidence} {envc envp : Nat → Int}
    {rowsF rows : List GraphArithmetic.Row} {fs : Slot}
    (adm : applicationAdmitted p F S recv argList cur fr test = true)
    (stores : dispatchStores p F.store pr cur fr test yes no = some out)
    (target : p.dispatchTargets.lookup pr = some S)
    (sum : summaryOf P = some S) (borrowed : P.receiver.isSome = true) (wfP : entryComposes P = true)
    (start : q ∈ entryStarts P) (entryState : childNullIn P q.store = childNullIn p F.store)
    (ret : Returns (providerKind P) P q f r)
    (hfs : p.factsSlot = some fs) (hrows : F.store[fs]? = some (.facts rows))
    (hc : GraphArithmetic.Holds rows envc)
    (hf : closureFacts P f = rowsF) (hp : ExitPremises P f.store rowsF envp)
    (inst : ∀ (j : Nat) (x : Nat × Slot) (c : Slot), S.entry.scalars[j]? = some x → cur[j]? = some c →
      envp x.2 = GraphArithmetic.value (slotRow p c) envc) :
    ∃ cl ∈ S.classes, cl.value = outcomeInt _ r ∧ childOutcomeAt P f = some cl.child ∧
      ∃ st plain combo, classStore p F.store S cl fr = some st ∧
        (⟨dispatchTarget test cl.value yes no, st.set fs (.facts (rows ++ plain ++ combo))⟩ : Fact) ∈ out ∧
        GraphArithmetic.Holds (rows ++ plain ++ combo) (postEnv envc fr (postVals P S f envp)) ∧
        ∀ i, i ∉ fr → postEnv envc fr (postVals P S f envp) i = envc i := by
  obtain ⟨e, fs', rows', root, object, he, hfs', hrows', hroot, hobj, claims, fresh, _⟩ :=
    applicationAdmitted_bridge adm
  rw [hfs] at hfs'; cases hfs'
  rw [hrows] at hrows'; cases hrows'
  obtain ⟨nd, disj, freshWF, free⟩ := freshOk_spec fresh hrows
  have pslots : ∀ x ∈ S.entry.scalars, x.2 < P.slots.length ∧ P.literals.lookup x.2 = none :=
    entryComposes_scalars wfP (summary_declarations sum).1
  simp only [dispatchStores, target, hfs, bind] at stores
  simp only [Option.bind, hrows] at stores
  split at stores
  · cases stores
  · exact dispatch_summary_core sum borrowed start ret entryState stores nd disj free freshWF (claims_sameCur claims)
      pslots hc hf hp inst

-- Its statement unchanged; proved through the common application (M1 increment 1).
theorem dispatch_summary_sound
    {p P : Program} {S : DispatchSummary} {F : BlockValues} {slot recv pr : Nat} {argList : List Nat}
    {cur fr : List Slot} {test : Option (Cmp × Int)} {yes no : Nat} {out : List Fact}
    {q : ExecutionPoint} {f : BlockValues} {r : (providerKind P).Evidence} {envc envp : Nat → Int}
    {rowsF rows : List GraphArithmetic.Row} {fs : Slot}
    (step : frameTargets p F (.dispatch slot recv pr argList cur fr test yes no) = some out)
    (target : p.dispatchTargets.lookup pr = some S)
    (sum : summaryOf P = some S) (borrowed : P.receiver.isSome = true) (wfP : entryComposes P = true)
    (start : q ∈ entryStarts P) (entryState : childNullIn P q.store = childNullIn p F.store)
    (ret : Returns (providerKind P) P q f r)
    (hfs : p.factsSlot = some fs) (hrows : F.store[fs]? = some (.facts rows))
    (hc : GraphArithmetic.Holds rows envc)
    (hf : closureFacts P f = rowsF) (hp : ExitPremises P f.store rowsF envp)
    (inst : ∀ (j : Nat) (x : Nat × Slot) (c : Slot), S.entry.scalars[j]? = some x → cur[j]? = some c →
      envp x.2 = GraphArithmetic.value (slotRow p c) envc) :
    ∃ cl ∈ S.classes, cl.value = outcomeInt _ r ∧ childOutcomeAt P f = some cl.child ∧
      ∃ st plain combo, classStore p F.store S cl fr = some st ∧
        (⟨dispatchTarget test cl.value yes no, st.set fs (.facts (rows ++ plain ++ combo))⟩ : Fact) ∈ out ∧
        GraphArithmetic.Holds (rows ++ plain ++ combo) (postEnv envc fr (postVals P S f envp)) ∧
        ∀ i, i ∉ fr → postEnv envc fr (postVals P S f envp) i = envc i := by
  simp only [frameTargets] at step
  split at step
  · rename_i adm
    obtain ⟨S', hS, _, app⟩ := dispatchAdmitted_iff.mp adm
    rw [target] at hS; cases hS
    simp only [successors] at step
    exact application_summary_sound app step target sum borrowed wfP start entryState ret hfs hrows hc hf hp inst
  · cases step

-- The range of every fresh symbol after a dispatch: the provider's member value at its return, within size_t
-- (the provider's own E8 check at that return, `closureScalar`).
theorem dispatch_fresh_range
    {P : Program} {S : DispatchSummary} {fr : List Slot} {f : BlockValues}
    {envc envp : Nat → Int} {rowsF : List GraphArithmetic.Row} {l : IntegerRecordLayout} {j : Nat} {k : Slot}
    {x : Nat × Slot}
    (hdecl : P.entryRecord = some S.entry) (noExit : P.exitRecord = none) (hint : P.integerRecord = some l)
    (hlay : ∀ y ∈ S.entry.scalars, layoutMember l l y.1 = some y.1)
    (adm : returnAdmissible P f = true)
    (hf : closureFacts P f = rowsF) (hp : ExitPremises P f.store rowsF envp)
    (nd : fr.Nodup) (hk : fr[j]? = some k) (hx : S.entry.scalars[j]? = some x) :
    0 ≤ postEnv envc fr (postVals P S f envp) k ∧ postEnv envc fr (postVals P S f envp) k ≤ sizeMax P := by
  have hxmem : x ∈ S.entry.scalars := List.mem_of_getElem? hx
  unfold returnAdmissible at adm
  simp only [Bool.and_eq_true, List.all_eq_true, hdecl, Option.map_some', Option.getD_some] at adm
  have cs := adm.1.2 x hxmem
  obtain ⟨r, hr, range⟩ := closureScalar_sound cs
  have row : memberRow P f S.entry x.1 = some r := by
    have hl := hlay x hxmem
    have same : closureRow P P f x.1 = memberRow P f S.entry x.1 := by
      simp [closureRow, hint, producerRoot, noExit, hdecl, hl, memberRow]
    rw [← same]
    exact hr
  have facts : closureFacts P f = rowsF := hf
  rw [facts] at range
  have hv : (postVals P S f envp)[j]? = some (GraphArithmetic.value r envp) := by
    simp [postVals, hx, row]
  rw [postEnv_at nd hk hv]
  exact range envp hp

-- The initialization guarantee after a dispatch: the caller's prefix bound is the initialized member's post-call
-- symbol, whose value is the provider's initialized member value at its return; the provider's own exit check
-- (`prefix_sound`) bounds that value by its child's prefix evidence (or by 0 when the child is null).
theorem dispatch_prefix_sound
    {p P : Program} {S : DispatchSummary} {cl : OutcomeClass} {cur fr : List Slot} {f : BlockValues}
    {envc envp : Nat → Int} {rowsF : List GraphArithmetic.Row} {m k : Nat}
    (hdecl : P.entryRecord = some S.entry) (adm : returnAdmissible P f = true) (declared : S.entry.initialized = some m)
    (hpost : postSymbol S cl cur fr m = some k)
    (unch : ∀ m ∈ cl.unchanged, m ∈ unchangedAt P f) (nd : fr.Nodup) (disj : ∀ k ∈ fr, k ∉ cur)
    (freshWF : ∀ k ∈ fr, k < p.slots.length ∧ p.literals.lookup k = none)
    (sameCur : ∀ (j1 j2 : Nat) (x1 x2 : Nat × Slot), S.entry.scalars[j1]? = some x1 → S.entry.scalars[j2]? = some x2 →
      x1.1 = x2.1 → cur[j1]? = cur[j2]?)
    (pslots : ∀ x ∈ S.entry.scalars, x.2 < P.slots.length ∧ P.literals.lookup x.2 = none)
    (inst : ∀ (j : Nat) (x : Nat × Slot) (c : Slot), S.entry.scalars[j]? = some x → cur[j]? = some c →
      envp x.2 = GraphArithmetic.value (slotRow p c) envc)
    (hf : closureFacts P f = rowsF) (hp : ExitPremises P f.store rowsF envp) :
    ∃ rl c, memberRow P f S.entry m = some rl ∧ S.entry.child = some c ∧
      GraphArithmetic.value (slotRow p k) (postEnv envc fr (postVals P S f envp)) = GraphArithmetic.value rl envp ∧
      ((f.store[c.slot]? = some .null ∧ GraphArithmetic.value rl envp ≤ 0) ∨
       ∃ bs, childBounds P f c = some bs ∧ ∀ r ∈ bs, GraphArithmetic.value rl envp ≤ GraphArithmetic.value r envp) := by
  have d : P.declaresExit = true := by simp [Program.declaresExit, hdecl, declared]
  obtain ⟨rows', hf', _, hpre⟩ :=
    exitObligations_declared (borrowedExit_obligations (returnAdmissible_exit adm)) hdecl d
  have e : rowsF = rows' := by rw [← hf]; simp [closureFacts, hf']
  subst e
  obtain ⟨rl, c, hrl, hc, cases⟩ := prefix_sound hpre declared
  refine ⟨rl, c, hrl, hc, post_value hdecl hpost unch nd disj freshWF sameCur pslots inst hrl, ?_⟩
  rcases cases with ⟨hnull, le⟩ | ⟨bs, hbs, le⟩
  · exact .inl ⟨hnull, le envp hp⟩
  · exact .inr ⟨bs, hbs, fun r mem => le r mem envp hp⟩

theorem mapM_option_index {α β} {g : α → Option β} : ∀ {xs : List α} {ys : List β} {i : Nat} {x : α}, xs.mapM g = some ys →
    xs[i]? = some x → ∃ y, g x = some y ∧ ys[i]? = some y
  | [], _, _, _, _, hx => by simp at hx
  | a :: xs, ys, i, x, h, hx => by
    simp only [List.mapM_cons, bind, Option.bind_eq_some, pure, Option.some.injEq] at h
    obtain ⟨b, hb, rest, hr, rfl⟩ := h
    cases i with
    | zero => simp at hx; subst hx; exact ⟨b, hb, rfl⟩
    | succ i =>
      simp only [List.getElem?_cons_succ] at hx ⊢
      exact mapM_option_index hr hx

theorem flatten_index {α} {n : Nat} : ∀ {L : List (List α)} {i j ys y}, (∀ zs ∈ L, zs.length = n) →
    L[i]? = some ys → ys[j]? = some y → L.flatten[i * n + j]? = some y
  | [], _, _, _, _, _, h, _ => by simp at h
  | zs :: L, 0, j, ys, y, len, h, hy => by
    simp at h; subst h
    simp only [List.flatten_cons, Nat.zero_mul, Nat.zero_add]
    rw [List.getElem?_append_left (List.getElem?_eq_some_iff.mp hy).1]
    exact hy
  | zs :: L, i+1, j, ys, y, len, h, hy => by
    simp only [List.getElem?_cons_succ] at h
    simp only [List.flatten_cons]
    have hz : zs.length = n := len zs (List.mem_cons_self ..)
    rw [List.getElem?_append_right (by rw [hz]; exact Nat.le_add_right_of_le (Nat.le_mul_of_pos_left n (Nat.succ_pos i)))]
    have : (i + 1) * n + j - zs.length = i * n + j := by rw [hz, Nat.succ_mul]; omega
    rw [this]
    exact flatten_index (fun z m => len z (List.mem_cons_of_mem _ m)) h hy

-- The successor exhibited for a class and an assignment lies at an index whose class (`o / splitCount S`) is
-- that class: the history of that successor is the class's (`dispatchHistory`).
theorem dispatchFacts_index {p s S fs rows cur fr test yes no out cl plain conds st combo} {i : Nat}
    (h : dispatchFacts p s S fs rows cur fr test yes no = some out) (hi : S.classes[i]? = some cl)
    (hr : dispatchRelations p S cl cur fr = some (plain, conds)) (hs : classStore p s S cl fr = some st)
    (hc : combo ∈ conditionCombos p conds) :
    ∃ o, out[o]? = some ⟨dispatchTarget test cl.value yes no, st.set fs (.facts (rows ++ plain ++ combo))⟩ ∧
      S.classes[o / splitCount S]? = some cl := by
  unfold dispatchFacts at h
  simp only [bind, Option.bind_eq_some, pure, Option.some.injEq] at h
  obtain ⟨perClass, hp, rfl⟩ := h
  obtain ⟨y, hy, hyi⟩ := mapM_option_index hp hi
  simp only [Option.bind_eq_some] at hy
  obtain ⟨⟨plain', conds'⟩, hr', hy⟩ := hy
  rw [hr] at hr'
  simp only [Option.some.injEq, Prod.mk.injEq] at hr'
  obtain ⟨rfl, rfl⟩ := hr'
  simp only [Option.bind_eq_some] at hy
  obtain ⟨st', hs', hy⟩ := hy
  rw [hs] at hs'
  cases hs'
  split at hy
  · rename_i hlen
    simp only [Option.some.injEq] at hy
    subst hy
    obtain ⟨j, hj⟩ := List.mem_iff_getElem?.mp hc
    have hjlt : j < splitCount S := by
      have := (List.getElem?_eq_some_iff.mp hj).1
      have e : (conditionCombos p conds).length = splitCount S := by simpa using hlen
      omega
    have lens : ∀ zs ∈ perClass, zs.length = splitCount S := by
      intro zs mem
      obtain ⟨x, _, gx⟩ := mapM_option_mem hp zs mem
      simp only [Option.bind_eq_some] at gx
      obtain ⟨_, _, gx⟩ := gx
      try simp only [Option.bind_eq_some] at gx
      obtain ⟨_, _, gx⟩ := gx
      split at gx
      · rename_i hl; simp only [Option.some.injEq] at gx; subst gx; simpa using hl
      · cases gx
    refine ⟨i * splitCount S + j, flatten_index lens hyi (by simp [hj]), ?_⟩
    have pos : 0 < splitCount S := by unfold splitCount; exact Nat.pow_pos (by decide)
    rw [Nat.add_comm, Nat.add_mul_div_right _ _ pos, Nat.div_eq_of_lt hjlt, Nat.zero_add]
    exact hi
  · cases hy

theorem dispatchHistory?_class {h : AllocationHistory} {p : Program} {S : DispatchSummary} {cl : OutcomeClass}
    {e : EntryRecord} {o pr : Nat} {cur fr : List Slot}
    (hS : p.dispatchTargets.lookup pr = some S)
    (hcl : (withEntry S (childNullAt p h)).classes[o / splitCount S]? = some cl)
    (he : p.entryRecord = some e) :
    h.dispatchHistory? p o pr cur fr =
      if S.consumes then h.consumedHistory e else h.keptHistory p (withEntry S (childNullAt p h)) cl e cur fr := by
  simp only [AllocationHistory.dispatchHistory?, hS, bind, Option.bind]
  rw [splitCount_withEntry, hcl]
  have hc : (withEntry S (childNullAt p h)).consumes = S.consumes := by unfold withEntry; split <;> rfl
  simp [he, hc]

theorem range_row_mem {p : Program} {s : Store} {k : Slot} {lo hi : Nat} (h : s[k]? = some (.range lo hi)) :
    rowSub (rowConst p lo) (rowUnit p k) ∈ rangeRows p s := by
  unfold rangeRows
  refine List.mem_flatMap.mpr ⟨(.range lo hi, k), ?_, by simp⟩
  rw [List.mem_zipIdx_iff_getElem?]
  simpa using h

theorem rangeRows_mem {p : Program} {s : Store} {row} (h : row ∈ rangeRows p s) :
    ∃ (k lo hi : Nat), s[k]? = some (.range lo hi) ∧
      (row = rowSub (rowConst p lo) (rowUnit p k) ∨ row = rowSub (rowUnit p k) (rowConst p hi)) := by
  unfold rangeRows at h
  obtain ⟨⟨b, k⟩, hbk, hr⟩ := List.mem_flatMap.mp h
  rw [List.mem_zipIdx_iff_getElem?] at hbk
  cases b with
  | range lo hi =>
    simp only [List.mem_cons, List.mem_singleton, List.not_mem_nil, or_false] at hr
    exact ⟨k, lo, hi, by simpa using hbk, hr⟩
  | _ => simp at hr

theorem bindAll_mem : ∀ {pairs : List (Slot × Binding)} {s : Store} {k b}, k ∈ pairs.map Prod.fst →
    (bindAll s pairs)[k]? = some b → (k, b) ∈ pairs
  | [], _, _, _, h, _ => by cases h
  | (k', b') :: rest, s, k, b, h, hv => by
    simp only [bindAll, List.foldl_cons] at hv
    by_cases inRest : k ∈ rest.map Prod.fst
    · exact List.mem_cons_of_mem _ (bindAll_mem (s := s.set k' b') inRest (by simpa [bindAll] using hv))
    · have eq : k = k' := by
        simp only [List.map_cons, List.mem_cons] at h
        rcases h with e | m
        · exact e
        · exact absurd m inRest
      subst eq
      have := bindAll_other (pairs := rest) (s := s.set k b') inRest
      simp only [bindAll] at this
      rw [this] at hv
      by_cases lt : k < s.length
      · rw [List.getElem?_set_self lt] at hv
        simp only [Option.some.injEq] at hv
        subst hv
        exact List.mem_cons_self ..
      · simp [List.getElem?_set, lt] at hv

theorem freshBindings_mem {S : DispatchSummary} {cl : OutcomeClass} {fr : List Slot} {bits pairs} {k b}
    (h : freshBindings S cl fr bits = some pairs) (mem : (k, b) ∈ pairs) :
    ∃ j x, S.entry.scalars[j]? = some x ∧ fr[j]? = some k ∧
      b = .range (if cl.child == .replace && capIndex S == some j then 1 else 0) (2 ^ bits - 1) := by
  unfold freshBindings at h
  obtain ⟨⟨x, j⟩, hxj, g⟩ := mapM_option_mem h (k, b) mem
  rw [List.mem_filter, List.mem_zipIdx_iff_getElem?] at hxj
  simp only [bind, Option.bind_eq_some, pure, Option.some.injEq, Prod.mk.injEq] at g
  obtain ⟨k', hk', rfl, rfl⟩ := g
  exact ⟨j, x, by simpa using hxj.1, hk', rfl⟩

theorem rowUnit_col {p : Program} {k i : Nat} (h : (rowUnit p k)[i+1]?.getD 0 ≠ 0) : i = k := by
  simp only [rowUnit, List.getElem?_cons_succ] at h
  by_cases ne : i = k
  · exact ne
  · exfalso
    rw [List.getElem?_set_ne (Ne.symm ne)] at h
    simp [List.getElem?_replicate] at h
    split at h <;> simp_all

theorem value_rowUnit_agree {p : Program} {k : Nat} {env env' : Nat → Int} (h : env k = env' k) :
    GraphArithmetic.value (rowUnit p k) env = GraphArithmetic.value (rowUnit p k) env' :=
  value_agree (fun i hi => by rw [rowUnit_col hi]; exact h)

-- A positive key at a return, without any slot bound: its value is at least 1 under the return's exit premises,
-- provided an extent-literal key is a positive literal.
-- U3 (L3 final invariant closure): no range binding on an extent literal, in every store a well-formed
-- provider reaches; a positive key that is a literal is then positive.
/-- U3's store invariant: a range binding is never on an extent literal (whose rows read it as its constant). -/
def RangeOk (p : Program) (s : Store) : Prop :=
  ∀ k lo hi, s[k]? = some (Binding.range lo hi) → p.literals.lookup k = none

theorem RangeOk.set {p : Program} {s : Store} {i : Nat} {b : Binding} (ok : RangeOk p s)
    (hb : ∀ lo hi, b = .range lo hi → p.literals.lookup i = none) : RangeOk p (s.set i b) := by
  intro k lo hi h
  rw [List.getElem?_set] at h
  split at h
  · rename_i e
    subst e
    split at h
    · simp only [Option.some.injEq] at h; exact hb lo hi h
    · cases h
  · exact ok k lo hi h

theorem RangeOk.relocate {p : Program} {s : Store} {old dest} (ok : RangeOk p s) :
    RangeOk p (CRust.ResourceCFG.relocate s old dest) := by
  intro k lo hi h
  unfold CRust.ResourceCFG.relocate at h
  rw [List.getElem?_map] at h
  cases hs : s[k]? with
  | none => rw [hs] at h; cases h
  | some b =>
    rw [hs] at h
    simp only [Option.map_some', Option.some.injEq] at h
    cases b with
    | range a c => simp only [Binding.range.injEq] at h; obtain ⟨rfl, rfl⟩ := h; exact ok k _ _ hs
    | view bk w act =>
      cases act with
      | true => cases h
      | false =>
        revert h
        by_cases e : (old == bk) = true
        · simp only [e, if_true]; cases dest <;> simp [Option.elim]
        · simp only [e, if_false]; simp
    | _ => cases h

theorem RangeOk.foldl_empty {p : Program} (l : List Slot) {s : Store} (ok : RangeOk p s) :
    RangeOk p (l.foldl (fun t i => t.set i .empty) s) := by
  induction l generalizing s with
  | nil => exact ok
  | cons i l ih => exact ih (ok.set (fun _ _ h => by cases h))

theorem RangeOk.clearMetadata {p : Program} {s : Store} {a} (ok : RangeOk p s) :
    RangeOk p (CRust.ResourceCFG.clearMetadata p s a) := by
  unfold CRust.ResourceCFG.clearMetadata; split
  · exact RangeOk.foldl_empty _ ok
  · exact ok

theorem RangeOk.clearFields {p : Program} {s : Store} {a} (ok : RangeOk p s) :
    RangeOk p (CRust.ResourceCFG.clearFields p s a) := by
  unfold CRust.ResourceCFG.clearFields; split
  · split
    · exact RangeOk.foldl_empty _ ok.clearMetadata
    · exact ok
  · exact ok

theorem RangeOk.release {p : Program} {s s' : Store} {src via} (ok : RangeOk p s)
    (h : releaseResource p s src via = some s') : RangeOk p s' := by
  unfold releaseResource at h
  simp only [bind, Option.bind_eq_some, pure, Option.some.injEq] at h
  obtain ⟨_, _, rfl⟩ := h
  exact (ok.clearFields.relocate).set (fun _ _ h => by cases h)

theorem RangeOk.access {p : Program} {s s' : Store} {src w} (ok : RangeOk p s)
    (h : accessResource p s src w = some s') : RangeOk p s' := by
  unfold accessResource at h
  simp only [bind, Option.bind_eq_some, pure] at h
  obtain ⟨b, _, h⟩ := h
  split at h <;> simp only [Option.bind_eq_some, Option.some.injEq] at h <;>
    first | (obtain ⟨_, _, rfl⟩ := h; exact ok) | cases h

set_option hygiene false in
macro "l3_side" : tactic => `(tactic| (
  intro _ _ hb
  first
    | (cases hb; done)
    | (split at hb <;> cases hb; done)
    | (exact res _ _ _ _ _ rfl)
    | (exact res2 _ _ _ _ _ rfl)
    | (subst hb; simp [owner, guard] at *; done)))

set_option hygiene false in
macro "l3_rok" : tactic => `(tactic| (
  repeat' (first
    | exact ok
    | exact ok.release h
    | exact ok.access h
    | l3_side
    | (apply RangeOk.set) | (apply RangeOk.relocate) | (apply RangeOk.clearFields) | (apply RangeOk.clearMetadata)
    | (cases h; done))))

theorem apply_rangeOk {p : Program} {s s' : Store} {op : Effect} (noExit : p.exitRecord = none)
    (res : ∀ add v a b d, op = .valueArith add v a b d → p.literals.lookup d = none)
    (res2 : ∀ mul v a k d, op = .valueScale mul v a k d → p.literals.lookup d = none)
    (ok : RangeOk p s) (h : apply p s op = some s') : RangeOk p s' := by
  cases op
  all_goals (try simp only [apply, bind, Option.bind_eq_some, pure, Option.some.injEq] at h)
  all_goals (repeat (first
    | (obtain ⟨_, _, h⟩ := h)
    | (simp only [Option.bind_eq_some, pure, Option.some.injEq] at h)
    | (split at h)))
  all_goals (try (simp only [Option.some.injEq] at h))
  all_goals (try subst h)
  all_goals (try l3_rok)
  all_goals (try (simp_all [guard]; done))

theorem bindAll_rangeOk {p : Program} : ∀ {pairs : List (Slot × Binding)} {s : Store},
    (∀ x ∈ pairs, ∀ lo hi, x.2 = .range lo hi → p.literals.lookup x.1 = none) → RangeOk p s →
      RangeOk p (bindAll s pairs)
  | [], s, _, ok => ok
  | x :: xs, s, hx, ok => by
    unfold bindAll; simp only [List.foldl_cons]
    exact bindAll_rangeOk (fun y hy => hx y (List.mem_cons_of_mem _ hy))
      (ok.set (fun lo hi h => hx x (List.mem_cons_self ..) lo hi h))

theorem freshBindings_keys {S cl fresh bits pairs} (h : freshBindings S cl fresh bits = some pairs) :
    ∀ x ∈ pairs, x.1 ∈ fresh := by
  intro x hx
  unfold freshBindings at h
  obtain ⟨y, _, hy⟩ := mapM_option_mem h x hx
  simp only [bind, Option.bind_eq_some, pure, Option.some.injEq] at hy
  obtain ⟨k, hk, rfl⟩ := hy
  exact List.mem_of_getElem? hk

theorem classStore_rangeOk {p : Program} {s st : Store} {S cl fresh}
    (fl : ∀ k ∈ fresh, p.literals.lookup k = none) (ok : RangeOk p s) (h : classStore p s S cl fresh = some st) :
    RangeOk p st := by
  unfold classStore at h
  split at h
  · cases h
  · split at h
    · simp only [Option.some.injEq] at h; subst h
      split
      · exact (ok.set (fun _ _ h => by cases h)).set (fun _ _ h => by cases h)
      · exact ok.set (fun _ _ h => by cases h)
    · split at h
      · cases h
      · rename_i pairs hp
        have base : RangeOk p (bindAll s pairs) :=
          bindAll_rangeOk (fun x hx _ _ _ => fl _ (freshBindings_keys hp x hx)) ok
        split at h
        · split at h
          · split at h
            · cases h
            · simp only [Option.map_eq_some'] at h
              obtain ⟨_, _, rfl⟩ := h
              exact base.set (fun _ _ h => by cases h)
          · cases h
        · simp only [Option.some.injEq] at h; subst h
          split
          · exact base.set (fun _ _ h => by cases h)
          · exact base
        · simp only [Option.some.injEq] at h; subst h; exact base

theorem dispatchStores_rangeOk {p : Program} {s : Store} {pr cur fr test yes no out}
    (fl : ∀ k ∈ fr, p.literals.lookup k = none) (ok : RangeOk p s)
    (h : dispatchStores p s pr cur fr test yes no = some out) : ∀ n ∈ out, RangeOk p n.store := by
  intro n hn
  unfold dispatchStores at h
  simp only [bind, Option.bind_eq_some] at h
  obtain ⟨S, _, fs, _, h⟩ := h
  split at h
  · simp only [Option.bind_eq_some] at h
    obtain ⟨_, _, h⟩ := h
    unfold dispatchFacts at h
    simp only [bind, Option.bind_eq_some, pure, Option.some.injEq] at h
    obtain ⟨per, hper, rfl⟩ := h
    obtain ⟨fs', hfs', hn'⟩ := List.mem_flatten.mp hn
    obtain ⟨cl, _, hcl⟩ := mapM_option_mem hper fs' hfs'
    simp only [Option.bind_eq_some] at hcl
    obtain ⟨_, _, st, hst, hcl⟩ := hcl
    split at hcl
    · simp only [Option.some.injEq] at hcl; subst hcl
      obtain ⟨_, _, rfl⟩ := List.mem_map.mp hn'
      exact (classStore_rangeOk fl ok hst).set (fun _ _ h => by cases h)
    · cases hcl
  · cases h

theorem dispatchStoresWith_rangeOk {p : Program} {s : Store} {S0 cur fr test yes no out}
    (fl : ∀ k ∈ fr, p.literals.lookup k = none) (ok : RangeOk p s)
    (h : dispatchStoresWith p s S0 cur fr test yes no = some out) : ∀ n ∈ out, RangeOk p n.store := by
  intro n hn
  unfold dispatchStoresWith at h
  simp only [bind, Option.bind_eq_some] at h
  obtain ⟨fs, _, h⟩ := h
  split at h
  · simp only [Option.bind_eq_some] at h
    obtain ⟨_, _, h⟩ := h
    unfold dispatchFacts at h
    simp only [bind, Option.bind_eq_some, pure, Option.some.injEq] at h
    obtain ⟨per, hper, rfl⟩ := h
    obtain ⟨fs', hfs', hn'⟩ := List.mem_flatten.mp hn
    obtain ⟨cl, _, hcl⟩ := mapM_option_mem hper fs' hfs'
    simp only [Option.bind_eq_some] at hcl
    obtain ⟨_, _, st, hst, hcl⟩ := hcl
    split at hcl
    · simp only [Option.some.injEq] at hcl; subst hcl
      obtain ⟨_, _, rfl⟩ := List.mem_map.mp hn'
      exact (classStore_rangeOk fl ok hst).set (fun _ _ h => by cases h)
    · cases hcl
  · cases h

-- M1.2: a `call_nullable`'s successors keep the range invariant: the null case keeps the store; the live case is the
-- common application.
theorem nullableSuccessors_rangeOk {p : Program} {s : Store} {recv pr cur fr test yes no out} (ok : RangeOk p s)
    (h : nullableSuccessors p s recv pr cur fr test yes no = some out) : ∀ n ∈ out, RangeOk p n.store := by
  intro n hn
  unfold nullableSuccessors at h
  simp only [bind, Option.bind_eq_some] at h
  obtain ⟨N, _, h⟩ := h
  split at h
  · split at h
    · cases h
    · simp only [Option.some.injEq] at h
      subst h
      simp only [nullCallStores] at hn
      obtain ⟨v, _, rfl⟩ := List.mem_map.mp hn
      exact ok
  · split at h
    · rename_i g
      exact dispatchStoresWith_rangeOk (fun k hk => by
        have := List.all_eq_true.mp g k hk
        simpa [Option.isNone_iff_eq_none] using this) ok h n hn
    · cases h

theorem compareOutcomes_rangeOk {p : Program} {s : Store} {op l r outs} (noExit : p.exitRecord = none)
    (ok : RangeOk p s) (h : compareOutcomes p s op l r = some outs) : ∀ x ∈ outs, RangeOk p x.2 := by
  intro x hx
  unfold compareOutcomes at h
  split at h
  · unfold providerCompare at h
    simp only [bind, Option.bind_eq_some] at h
    obtain ⟨f, _, h⟩ := h
    split at h
    · simp only [Option.bind_eq_some] at h
      obtain ⟨_, _, _, _, _, _, h⟩ := h
      split at h
      · split at h
        · simp only [Option.bind_eq_some, guard, pure, Option.some.injEq] at h
          split at h
          · obtain ⟨_, _, rfl⟩ := h
            simp only [List.mem_singleton] at hx; subst hx; exact ok
          · obtain ⟨_, hf, _⟩ := h; cases hf
        · simp only [pure, Option.some.injEq] at h; subst h
          simp only [List.mem_cons, List.mem_singleton, List.not_mem_nil, or_false] at hx
          rcases hx with rfl | rfl <;> exact ok.set (fun _ _ h => by cases h)
      · cases h
    · cases h
  · unfold compareOutcomes' at h
    simp only [bind, Option.bind_eq_some] at h
    obtain ⟨_, _, _, hg, _⟩ := h
    simp only [guard, noExit, Option.isSome_none] at hg
    cases hg

theorem resizeBytes_rangeOk {p : Program} {s : Store} {old tmp a key failure x y}
    (ok : RangeOk p s) (h : resizeBytes p s old tmp a key failure = some (x, y)) : RangeOk p x ∧ RangeOk p y := by
  unfold resizeBytes at h
  simp only [bind, Option.bind_eq_some, guard, pure] at h
  obtain ⟨_, _, _, _, _, _, h⟩ := h
  obtain ⟨b, _, h⟩ := h
  split at h
  · simp only [Option.some.injEq, Prod.mk.injEq] at h; obtain ⟨rfl, rfl⟩ := h
    exact ⟨ok.set (fun _ _ h => by cases h), ok.set (fun _ _ h => by cases h)⟩
  · simp only [Option.bind_eq_some] at h
    obtain ⟨_, _, h⟩ := h
    split at h
    · obtain ⟨_, _, h⟩ := h
      simp only [Option.some.injEq, Prod.mk.injEq] at h; obtain ⟨rfl, rfl⟩ := h
      have r : RangeOk p ((CRust.ResourceCFG.relocate s old none).set old .empty) :=
        ok.relocate.set (fun _ _ h => by cases h)
      refine ⟨r.set (fun _ _ h => by cases h), ?_⟩
      split
      · exact r.set (fun _ _ h => by cases h)
      · exact ok.set (fun _ _ h => by cases h)
    · simp at h
  · cases h

theorem resizeChildStores_rangeOk {p : Program} {s : Store} {c t a old new x y}
    (ok : RangeOk p s) (h : resizeChildStores p s c t a old new = some (x, y)) : RangeOk p x ∧ RangeOk p y := by
  unfold resizeChildStores at h
  simp only [bind, Option.bind_eq_some] at h
  obtain ⟨_, _, _, _, h⟩ := h
  split at h
  · simp only [Option.bind_eq_some, guard, pure] at h
    obtain ⟨_, _, _, _, h⟩ := h
    split at h
    · obtain ⟨_, _, h⟩ := h
      simp only [Option.some.injEq, Prod.mk.injEq] at h; obtain ⟨rfl, rfl⟩ := h
      exact ⟨((ok.relocate).set (fun _ _ h => by cases h)).set (fun _ _ h => by cases h),
        ok.set (fun _ _ h => by cases h)⟩
    · simp at h
  · cases h

theorem replacement_rangeOk {p : Program} {s : Store} {c t a x' x y}
    (ok : RangeOk p s) (h : replacement p s c t a x' = some (x, y)) : RangeOk p x ∧ RangeOk p y := by
  unfold replacement at h
  split at h
  · split at h
    · simp only [Option.some.injEq, Prod.mk.injEq] at h; obtain ⟨rfl, rfl⟩ := h
      exact ⟨((ok.relocate).set (fun _ _ h => by cases h)).set (fun _ _ h => by cases h),
        ok.set (fun _ _ h => by cases h)⟩
    · cases h
  · cases h

theorem successors_rangeOk {p : Program} {s : Store} {t out} (noExit : p.exitRecord = none)
    (hd : ∀ slot recv pr args cur fr test yes no, t = .dispatch slot recv pr args cur fr test yes no →
      ∀ k ∈ fr, p.literals.lookup k = none)
    (ok : RangeOk p s) (h : successors p s t = some out) : ∀ n ∈ out, RangeOk p n.store := by
  intro n hn
  cases t
  case dispatch slot recv pr args cur fr test yes no =>
    exact dispatchStores_rangeOk (hd _ _ _ _ _ _ _ _ _ rfl) ok h n hn
  case call recv pr args cur fr test yes no =>
    -- M1: the guard carried by the call's successor arm gives the fresh symbols' non-literal fact
    simp only [successors] at h
    split at h
    · rename_i g
      exact dispatchStores_rangeOk (fun k hk => by
        have := List.all_eq_true.mp g k hk
        simpa [Option.isNone_iff_eq_none] using this) ok h n hn
    · cases h
  case callNullable recv pr args cur fr test yes no =>
    simp only [successors] at h
    exact nullableSuccessors_rangeOk ok h n hn
  case compare op l r yes no =>
    simp only [successors, compareTargets, bind, Option.bind_eq_some, pure, Option.some.injEq] at h
    obtain ⟨outs, ho, rfl⟩ := h
    obtain ⟨⟨_, s'⟩, hm, rfl⟩ := List.mem_map.mp hn
    exact compareOutcomes_rangeOk noExit ok ho _ hm
  case resize c t a k failure yes no =>
    simp only [successors, bind, Option.bind_eq_some, pure, Option.some.injEq] at h
    obtain ⟨⟨x, y⟩, hr, rfl⟩ := h
    have := resizeBytes_rangeOk ok hr
    simp only [List.mem_cons, List.mem_singleton, List.not_mem_nil, or_false] at hn
    rcases hn with rfl | rfl
    · exact this.1
    · exact this.2
  case resizeChild c t a old new yes no =>
    simp only [successors, bind, Option.bind_eq_some, pure, Option.some.injEq] at h
    obtain ⟨⟨x, y⟩, hr, rfl⟩ := h
    have := resizeChildStores_rangeOk ok hr
    simp only [List.mem_cons, List.mem_singleton, List.not_mem_nil, or_false] at hn
    rcases hn with rfl | rfl
    · exact this.1
    · exact this.2
  case replace c t a x yes no =>
    simp only [successors, bind, Option.bind_eq_some, pure, Option.some.injEq] at h
    obtain ⟨⟨x, y⟩, hr, rfl⟩ := h
    have := replacement_rangeOk ok hr
    simp only [List.mem_cons, List.mem_singleton, List.not_mem_nil, or_false] at hn
    rcases hn with rfl | rfl
    · exact this.1
    · exact this.2
  case ret r => cases h
  case impossible => cases h
  case branchValue id yes no =>
    simp only [successors, Option.some.injEq] at h; subst h
    simp only [List.mem_cons, List.mem_singleton, List.not_mem_nil, or_false] at hn
    rcases hn with rfl | rfl <;> exact ok
  case edges ts =>
    simp only [successors, Option.some.injEq] at h; subst h
    obtain ⟨_, _, rfl⟩ := List.mem_map.mp hn; exact ok
  case query d yes no =>
    simp only [successors, bind, Option.bind_eq_some, guard, pure] at h
    obtain ⟨_, _, h⟩ := h
    simp only [Option.some.injEq] at h; subst h
    simp only [List.mem_cons, List.mem_singleton, List.not_mem_nil, or_false] at hn
    rcases hn with rfl | rfl <;> exact ok
  case create dst fam yes no =>
    simp only [successors, bind, Option.bind_eq_some, guard, pure] at h
    obtain ⟨_, _, h⟩ := h
    simp only [Option.some.injEq] at h; subst h
    simp only [List.mem_cons, List.mem_singleton, List.not_mem_nil, or_false] at hn
    rcases hn with rfl | rfl <;> exact ok.set (fun _ _ h => by cases h)
  case createSized dst a k yes no dest =>
    simp only [successors, bind, Option.bind_eq_some, guard, pure] at h
    obtain ⟨_, _, h⟩ := h
    simp only [Option.some.injEq] at h; subst h
    simp only [List.mem_cons, List.mem_singleton, List.not_mem_nil, or_false] at hn
    rcases hn with rfl | rfl <;> exact ok.set (fun _ _ h => by cases h)
  case createValue dst a v yes no dest =>
    simp only [successors, bind, Option.bind_eq_some, guard, pure] at h
    obtain ⟨_, _, _, _, _, _, h⟩ := h
    simp only [Option.some.injEq] at h; subst h
    simp only [List.mem_cons, List.mem_singleton, List.not_mem_nil, or_false] at hn
    rcases hn with rfl | rfl <;> exact ok.set (fun _ _ h => by cases h)
  case present src yes no =>
    simp only [successors, bind, Option.bind_eq_some, guard, pure] at h
    obtain ⟨_, _, _, _, h⟩ := h
    split at h <;> first
      | (cases h; done)
      | (simp only [Option.some.injEq] at h; subst h
         simp only [List.mem_singleton] at hn; subst hn; exact ok)

/-- The arithmetic results of a well-formed provider's blocks are no extent literals (`entryComposes`'s `symbolFree`). -/
theorem entryComposes_results {P : Program} {e l} (h : entryComposes P = true) (he : P.entryRecord = some e)
    (hl : P.integerRecord = some l) {b : Block} (hb : b ∈ P.blocks) {op : Effect} (hop : op ∈ b.ops) :
    (∀ add v a bb d, op = .valueArith add v a bb d → P.literals.lookup d = none) ∧
    (∀ mul v a kk d, op = .valueScale mul v a kk d → P.literals.lookup d = none) := by
  unfold entryComposes at h
  rw [he, hl] at h
  split at h
  · exact Option.noConfusion ‹some e = none›
  · rename_i g layout heq _ heq2
    simp only [Option.some.injEq] at heq heq2
    subst heq heq2
    simp only [Bool.and_eq_true] at h
    have h1 := List.all_eq_true.mp h.1.1.1.1.2.1.2.2 b hb
    simp only [Bool.and_eq_true] at h1
    have h2 := List.all_eq_true.mp h1.2 _ hop
    constructor
    · rintro add v a bb d rfl
      simp only [Bool.and_eq_true] at h2
      exact Option.isNone_iff_eq_none.mp h2.1.1.2.1.1.1.2
    · rintro mul v a kk d rfl
      simp only [Bool.and_eq_true] at h2
      exact Option.isNone_iff_eq_none.mp h2.1.1.1.2.1.1.1.2
  · exact absurd h (by decide)

/-- A well-formed provider's declared inputs bind non-literal symbols. -/
theorem entryComposes_inputs {P : Program} {e l} (h : entryComposes P = true) (he : P.entryRecord = some e)
    (hl : P.integerRecord = some l) : ∀ x ∈ P.inputValues, P.literals.lookup x.2.2 = none := by
  intro x hx
  unfold entryComposes at h
  rw [he, hl] at h
  split at h
  · exact Option.noConfusion ‹some e = none›
  · rename_i g layout heq _ heq2
    simp only [Option.some.injEq] at heq heq2
    subst heq heq2
    simp only [Bool.and_eq_true] at h
    have h1 := List.all_eq_true.mp h.1.1.1.1.2.1.2.1.1.1.2 x hx
    simp only [Bool.and_eq_true] at h1
    exact Option.isNone_iff_eq_none.mp h1.1.1.2
  · exact absurd h (by decide)

def OpsOk (p : Program) (ops : List Effect) : Prop :=
  ∀ op ∈ ops, (∀ add v a bb d, op = .valueArith add v a bb d → p.literals.lookup d = none) ∧
    (∀ mul v a kk d, op = .valueScale mul v a kk d → p.literals.lookup d = none)

theorem executeInstruction_rangeOk {p : Program} {frame f' : BlockValues} {op : Effect} (noExit : p.exitRecord = none)
    (res : ∀ add v a bb d, op = .valueArith add v a bb d → p.literals.lookup d = none)
    (res2 : ∀ mul v a kk d, op = .valueScale mul v a kk d → p.literals.lookup d = none)
    (ok : RangeOk p frame.store) (h : executeInstruction p frame op = some f') : RangeOk p f'.store := by
  unfold executeInstruction at h
  simp only [bind, Option.bind_eq_some, pure, Option.some.injEq] at h
  obtain ⟨_, _, ⟨s, hh⟩, hrt, rfl⟩ := h
  unfold resourceTransition at hrt
  simp only [bind, Option.bind_eq_some, pure, Option.some.injEq, Prod.mk.injEq] at hrt
  obtain ⟨next, hn, _, _, _, _, rfl, _⟩ := hrt
  exact apply_rangeOk noExit res res2 ok hn

theorem fold_rangeOk {p : Program} (noExit : p.exitRecord = none) : ∀ (ops : List Effect) (fr f' : BlockValues),
    OpsOk p ops → RangeOk p fr.store →
    ops.foldlM (fun (frame : BlockValues) op => executeInstruction p frame op) fr = some f' → RangeOk p f'.store
  | [], fr, f', _, ok, h => by simp only [List.foldlM, pure, Option.some.injEq] at h; subst h; exact ok
  | op :: ops, fr, f', oo, ok, h => by
    simp only [List.foldlM, bind, Option.bind_eq_some] at h
    obtain ⟨f1, h1, h⟩ := h
    have o := oo op (List.mem_cons_self ..)
    exact fold_rangeOk noExit ops f1 f' (fun x hx => oo x (List.mem_cons_of_mem _ hx))
      (executeInstruction_rangeOk noExit o.1 o.2 ok h1) h

theorem evaluateEffects_rangeOk {p : Program} {point : ExecutionPoint} {ops f} (noExit : p.exitRecord = none)
    (oo : OpsOk p ops) (ok : RangeOk p point.store) (h : evaluateEffects p point ops = some f) : RangeOk p f.store :=
  fold_rangeOk noExit ops _ f oo ok (evaluateEffects_fold h)

theorem frameTargets_rangeOk {p : Program} {f : BlockValues} {t out} (noExit : p.exitRecord = none)
    (ok : RangeOk p f.store) (h : frameTargets p f t = some out) : ∀ n ∈ out, RangeOk p n.store := by
  intro n hn
  cases t
  case branchValue id yes no =>
    simp only [frameTargets, bind, Option.bind_eq_some, guard, pure] at h
    obtain ⟨_, _, _, _, _, _, h⟩ := h
    simp only [Option.some.injEq] at h; subst h
    simp only [List.mem_singleton] at hn; subst hn; exact ok
  case dispatch slot recv pr args cur fr test yes no =>
    simp only [frameTargets] at h
    split at h
    · rename_i adm
      obtain ⟨S, e, fs, rows, root, object, _, _, _, hrows, _, _, _, fok, _⟩ := dispatchAdmitted_bridge adm
      have spec := freshOk_spec fok hrows
      exact successors_rangeOk noExit (fun _ _ _ _ _ _ _ _ _ eq => by
        cases eq; exact fun k hk => (spec.2.2.1 k hk).2) ok h n hn
    · cases h
  case resizeChild c t a old new yes no =>
    simp only [frameTargets] at h
    split at h
    · exact successors_rangeOk noExit (fun _ _ _ _ _ _ _ _ _ eq => by cases eq) ok h n hn
    · cases h
  case call recv pr args cur fr test yes no =>
    simp only [frameTargets] at h
    split at h
    · exact successors_rangeOk noExit (fun _ _ _ _ _ _ _ _ _ eq => by cases eq) ok h n hn
    · cases h
  case callNullable recv pr args cur fr test yes no =>
    simp only [frameTargets] at h
    split at h
    · exact successors_rangeOk noExit (fun _ _ _ _ _ _ _ _ _ eq => by cases eq) ok h n hn
    · cases h
  all_goals (simp only [frameTargets] at h
             exact successors_rangeOk noExit (fun _ _ _ _ _ _ _ _ _ eq => by cases eq) ok h n hn)

def BlocksOk (p : Program) : Prop := ∀ b ∈ p.blocks, OpsOk p b.ops

theorem allNextPoints_rangeOk {p : Program} {q q' : ExecutionPoint} {ns} (noExit : p.exitRecord = none)
    (bo : BlocksOk p) (ok : RangeOk p q.store) (h : allNextPoints p q = some ns) (mem : q' ∈ ns) :
    RangeOk p q'.store := by
  unfold allNextPoints at h
  simp only [bind, Option.bind_eq_some] at h
  obtain ⟨b, hb, f, hf, h⟩ := h
  have fo := evaluateEffects_rangeOk noExit (bo b (List.mem_of_getElem? hb)) ok hf
  unfold frameSuccessors at h
  simp only [bind, Option.bind_eq_some, pure, Option.some.injEq] at h
  obtain ⟨choices, hc, rfl⟩ := h
  obtain ⟨⟨n, i⟩, hni, rfl⟩ := List.mem_map.mp mem
  exact frameTargets_rangeOk noExit fo hc n (List.mem_of_getElem? (List.mk_mem_zipIdx_iff_getElem?.mp hni))

theorem evaluateOutcomeAt_rangeOk {kind : ReturnKind} {p : Program} {q : ExecutionPoint} {f r}
    (noExit : p.exitRecord = none) (bo : BlocksOk p) (ok : RangeOk p q.store)
    (h : evaluateOutcomeAt kind p q [] = some (f, r)) : RangeOk p f.store := by
  cases kind
  · simp only [evaluateOutcomeAt, evaluateReturnAt, bind, Option.bind_eq_some] at h
    obtain ⟨_, _, b, hb, h⟩ := h
    split at h
    · simp only [Option.bind_eq_some] at h
      obtain ⟨f0, hf0, h⟩ := h
      unfold returnFromFrame at h
      simp only [bind, Option.bind_eq_some, pure, Option.some.injEq, Prod.mk.injEq] at h
      obtain ⟨_, _, _, _, _, _, _, _, _, _, _, _, rfl, _⟩ := h
      exact evaluateEffects_rangeOk noExit (bo b (List.mem_of_getElem? hb)) ok hf0
    · cases h
  · simp only [evaluateOutcomeAt, bind, Option.bind_eq_some, guard, pure] at h
    obtain ⟨_, _, b, hb, h⟩ := h
    split at h
    · simp only [Option.bind_eq_some, Option.some.injEq, Prod.mk.injEq] at h
      obtain ⟨f0, hf0, rfl, _⟩ := h
      exact evaluateEffects_rangeOk noExit (bo b (List.mem_of_getElem? hb)) ok hf0
    · cases h

theorem returns_rangeOk {kind : ReturnKind} {p : Program} {q : ExecutionPoint} {f r} (noExit : p.exitRecord = none)
    (bo : BlocksOk p) (ok : RangeOk p q.store) (ret : Returns kind p q f r) : RangeOk p f.store := by
  induction ret with
  | here hr _ => exact evaluateOutcomeAt_rangeOk noExit bo ok hr
  | next hs mem _ ih => exact ih (allNextPoints_rangeOk noExit bo ok hs mem)

theorem foldl_set_rangeOk {α} {p : Program} (key : α → Slot) (val : α → Binding) :
    ∀ (xs : List α) {st : Store}, (∀ x ∈ xs, ∀ lo hi, val x = .range lo hi → p.literals.lookup (key x) = none) →
      RangeOk p st → RangeOk p (xs.foldl (fun st x => st.set (key x) (val x)) st)
  | [], _, _, ok => ok
  | x :: xs, st, hx, ok => by
    simp only [List.foldl_cons]
    exact foldl_set_rangeOk key val xs (fun y hy => hx y (List.mem_cons_of_mem _ hy))
      (ok.set (hx x (List.mem_cons_self ..)))

theorem entryRanged_rangeOk {P : Program} {e : EntryRecord} {st : Store} (ok : RangeOk P st)
    (sc : ∀ x ∈ e.scalars, P.literals.lookup x.2 = none) (iv : ∀ x ∈ P.inputValues, P.literals.lookup x.2.2 = none) :
    RangeOk P (entryRanged P e st) := by
  unfold entryRanged
  have h1 : RangeOk P (e.scalars.foldl (fun st (x : Nat × Slot) => st.set x.2 (.range 0 (2 ^ (P.sizeBits.getD 64) - 1))) st) :=
    foldl_set_rangeOk (fun x : Nat × Slot => x.2) (fun _ => .range 0 (2 ^ (P.sizeBits.getD 64) - 1)) e.scalars
      (fun x hx _ _ _ => sc x hx) ok
  have h2 : ∀ (xs : List (Nat × Slot × Slot)) (st : Store), (∀ x ∈ xs, P.literals.lookup x.2.2 = none) → RangeOk P st →
      RangeOk P (xs.foldl (fun st (x : Nat × Slot × Slot) =>
        (st.set x.2.2 (.range 0 (2 ^ (P.sizeBits.getD 64) - 1))).set x.2.1 (.value x.2.2)) st) := by
    intro xs
    induction xs with
    | nil => intro st _ ok; exact ok
    | cons x xs ih =>
      intro st hx ok
      simp only [List.foldl_cons]
      exact ih _ (fun y hy => hx y (List.mem_cons_of_mem _ hy))
        ((ok.set (fun _ _ _ => hx x (List.mem_cons_self ..))).set (fun _ _ h => by cases h))
  have h3 := h2 P.inputValues _ iv h1
  split
  · exact h3.set (fun _ _ h => by cases h)
  · exact h3

theorem replicate_empty_rangeOk {p : Program} (n : Nat) : RangeOk p (List.replicate n Binding.empty) := by
  intro k lo hi h
  rw [List.getElem?_replicate] at h
  split at h <;> cases h

theorem entryStarts_rangeOk {P : Program} {q : ExecutionPoint} (wf : entryComposes P = true) (start : q ∈ entryStarts P) :
    RangeOk P q.store := by
  unfold entryStarts at start
  split at start
  · rename_i e layout he hl
    have sc : ∀ x ∈ e.scalars, P.literals.lookup x.2 = none := fun x hx => (entryComposes_scalars wf he x hx).2
    have iv := entryComposes_inputs wf he hl
    have base : RangeOk P ((List.replicate P.slots.length Binding.empty).set e.root (.bytes (some e.inst) e.key 0)) :=
      (replicate_empty_rangeOk _).set (fun _ _ h => by cases h)
    split at start
    · simp only [List.mem_singleton] at start; subst start
      exact entryRanged_rangeOk base sc iv
    · split at start
      · simp only [List.mem_cons, List.mem_singleton, List.not_mem_nil, or_false] at start
        rcases start with rfl | rfl
        · exact entryRanged_rangeOk (base.set (fun _ _ h => by cases h)) sc iv
        · exact entryRanged_rangeOk (base.set (fun _ _ h => by cases h)) sc iv
      · simp only [List.mem_singleton] at start; subst start
        exact entryRanged_rangeOk (base.set (fun _ _ h => by cases h)) sc iv
  · cases start

/-- `positiveKey` on a store with no range binding on a literal: a literal key is positive. -/
theorem positiveKey_literal {p : Program} {s : Store} {k : Slot} (ok : RangeOk p s) (pk : positiveKey p s k = true) :
    ∀ n, p.literals.lookup k = some n → 0 < n := by
  intro n hn
  unfold positiveKey at pk
  rw [hn] at pk
  simp only [Option.any_some, decide_eq_true_eq, Bool.or_eq_true] at pk
  rcases pk with pos | rng
  · exact pos
  · split at rng
    · rename_i lo hi hs
      have := ok k lo hi hs
      rw [hn] at this; cases this
    · cases rng

/-- U3: every store a well-formed provider returns with satisfies `RangeOk`. -/
theorem provider_returns_rangeOk {kind : ReturnKind} {P : Program} {q : ExecutionPoint} {f r} {e l}
    (wf : entryComposes P = true) (he : P.entryRecord = some e) (hl : P.integerRecord = some l)
    (noExit : P.exitRecord = none) (start : q ∈ entryStarts P) (ret : Returns kind P q f r) : RangeOk P f.store :=
  returns_rangeOk noExit (fun b hb op hop => entryComposes_results wf he hl hb hop)
    (entryStarts_rangeOk wf start) ret

theorem positiveKey_sound {p : Program} {s : Store} {k : Slot} {rows env} (ok : positiveKey p s k = true)
    (lit : ∀ n, p.literals.lookup k = some n → 0 < n) (premises : ExitPremises p s rows env) :
    1 ≤ GraphArithmetic.value (symbolRow p k) env := by
  unfold positiveKey at ok
  cases hl : p.literals.lookup k with
  | some n =>
    simp only [symbolRow, hl, value_rowConst]
    have := lit n hl
    omega
  | none =>
    simp only [hl, Option.any_none, Bool.false_or] at ok
    simp only [symbolRow, hl]
    cases hs : s[k]? with
    | none => simp [hs] at ok
    | some b =>
      cases b with
      | range lo hi =>
        simp only [hs, decide_eq_true_eq] at ok
        have mem := range_row_mem (p := p) hs
        have := premises.1 _ (List.mem_append.mpr (.inl (List.mem_append.mpr (.inr mem))))
        rw [value_rowSub env ((rowConst_length p lo).trans (rowUnit_length p k).symm), value_rowConst] at this
        omega
      | _ => simp [hs] at ok

-- A replacement's captured extent after a dispatch is positive: the caller's fresh symbol for the extent member
-- carries the provider's replacement extent, which the provider's own check at that return (`childPositive`)
-- bounds from 1.
theorem dispatch_replace_extent
    {P : Program} {S : DispatchSummary} {fr : List Slot} {f : BlockValues} {envc envp : Nat → Int}
    {rowsF : List GraphArithmetic.Row} {c : EntryChild} {j : Nat} {k : Slot}
    (hdecl : P.entryRecord = some S.entry) (hc : S.entry.child = some c) (adm : returnAdmissible P f = true)
    (rep : childOutcomeAt P f = some .replace) (hj : capIndex S = some j) (nd : fr.Nodup) (hk : fr[j]? = some k)
    (rangeOk : RangeOk P f.store)
    (hf : closureFacts P f = rowsF) (hp : ExitPremises P f.store rowsF envp) :
    1 ≤ postEnv envc fr (postVals P S f envp) k := by
  -- the provider's child at this return: a replacement with extent key k', held by the extent member
  cases hl : f.history.live S.entry.root with
  | none => simp [childOutcomeAt, hdecl, hc, hl] at rep
  | some root =>
  cases hfl : root.fields with
  | none => simp [childOutcomeAt, hdecl, hc, hl, hfl] at rep
  | some object =>
  have rep0 := rep
  unfold childOutcomeAt at rep
  rw [hdecl] at rep
  try simp only [bind, Option.bind] at rep
  rw [hc] at rep
  try simp only [bind, Option.bind] at rep
  rw [hl] at rep
  try simp only [bind, Option.bind] at rep
  rw [hfl] at rep
  try simp only [bind, Option.bind] at rep
  cases hs : f.store[c.slot]? with
  | none => simp [hs] at rep
  | some b =>
  cases b with
  | bytes a k' n =>
    cases a with
    | none => simp [hs] at rep
    | some a =>
    by_cases hcell : object.cells[c.cap]? = some (some (.symbol k'))
    · -- the provider's own positivity check for its replaced child
      unfold returnAdmissible at adm
      simp only [Bool.and_eq_true, hdecl, Option.bind_some, hc] at adm
      rw [rep0] at adm
      have pos := adm.2
      simp only [bind, Option.bind, hc] at pos
      rcases childPositive_sound pos with ⟨hnull, ff⟩ | ⟨a', k'', n', hs', key⟩ | ⟨a', live, hs', _⟩
      · cases ff
      · rw [hs] at hs'
        simp only [Option.some.injEq, Binding.bytes.injEq] at hs'
        obtain ⟨_, rfl, _⟩ := hs'
        have val : 1 ≤ GraphArithmetic.value (symbolRow P k') envp := by
          rcases key with pk | ent
          · exact positiveKey_sound pk (positiveKey_literal rangeOk pk) hp
          · have facts : closureFacts P f = rowsF := hf
            rw [facts] at ent
            exact ent envp hp
        unfold capIndex at hj
        simp only [hc, bind, Option.bind_some] at hj
        obtain ⟨x, hx, hxm⟩ := findIdx_member hj
        have row : memberRow P f S.entry x.1 = some (symbolRow P k') := by
          rw [hxm]; simp [memberRow, hl, hfl, hcell]
        have hv : (postVals P S f envp)[j]? = some (GraphArithmetic.value (symbolRow P k') envp) := by
          simp [postVals, hx, row]
        rw [postEnv_at nd hk hv]
        exact val
      · rw [hs] at hs'; cases hs'
    · simp [hs, hcell] at rep
  | null => simp [hs] at rep
  | owner a =>
    cases a with
    | none => simp [hs] at rep
    | some a =>
      simp only [hs] at rep
      cases hlv : f.history.live c.slot with
      | none => simp [hlv] at rep
      | some live =>
        simp only [hlv, bind, Option.bind] at rep
        split at rep <;> cases rep
  | _ => simp [hs] at rep


-- Gap D: the successor store's range rows. Every range binding of the successor holds under the caller's
-- valuation extended at the fresh symbols: a fresh symbol's range from the provider's own checks at its return
-- (`dispatch_fresh_range`, `dispatch_replace_extent2`), every other one the caller's own, unchanged.
theorem dispatch_ranges_sound
    {p P : Program} {S : DispatchSummary} {cl : OutcomeClass} {s st : Store} {fr : List Slot} {f : BlockValues}
    {envc envp : Nat → Int} {rowsF : List GraphArithmetic.Row} {l : IntegerRecordLayout} {e : EntryRecord}
    (hs : classStore p s S cl fr = some st) (he : p.entryRecord = some e) (keep : S.consumes = false)
    (nd : fr.Nodup) (freshEmpty : ∀ k ∈ fr, s[k]? = some .empty)
    (freshWF : ∀ k ∈ fr, k < p.slots.length ∧ p.literals.lookup k = none)
    (rangesC : GraphArithmetic.Holds (rangeRows p s) envc)
    (hdecl : P.entryRecord = some S.entry) (noExit : P.exitRecord = none) (hint : P.integerRecord = some l)
    (hlay : ∀ y ∈ S.entry.scalars, layoutMember l l y.1 = some y.1)
    (adm : returnAdmissible P f = true) (child : childOutcomeAt P f = some cl.child)
    (hf : closureFacts P f = rowsF) (hp : ExitPremises P f.store rowsF envp)
    (bitsEq : S.entry.scalars ≠ [] → p.sizeBits = P.sizeBits) (rangeOk : RangeOk P f.store) :
    GraphArithmetic.Holds (rangeRows p st) (postEnv envc fr (postVals P S f envp)) := by
  intro row mem
  obtain ⟨k, lo, hi, hk, hrow⟩ := rangeRows_mem mem
  unfold classStore at hs
  rw [he] at hs
  simp only [keep, Bool.false_eq_true, if_false] at hs
  cases hpairs : freshBindings S cl fr (p.sizeBits.getD 64) with
  | none => simp [hpairs] at hs
  | some pairs =>
  simp only [hpairs] at hs
  -- st is bindAll s pairs, with the child's binding replaced (replace / null) or not
  have base : ∀ b, (bindAll s pairs)[k]? = some b → b = .range lo hi →
      GraphArithmetic.value row (postEnv envc fr (postVals P S f envp)) ≤ 0 := by
    intro b hb hbr
    subst hbr
    by_cases key : k ∈ pairs.map Prod.fst
    · obtain ⟨j, x, hx, hkj, hb'⟩ := freshBindings_mem hpairs (bindAll_mem key hb)
      simp only [Binding.range.injEq] at hb'
      obtain ⟨hlo, hhi⟩ := hb'
      have rng := dispatch_fresh_range (envc := envc) hdecl noExit hint hlay adm hf hp nd hkj hx
      have kb := (freshWF k (List.mem_of_getElem? hkj)).1
      have hv : GraphArithmetic.value (rowUnit p k) (postEnv envc fr (postVals P S f envp)) =
          postEnv envc fr (postVals P S f envp) k := value_rowUnit _ kb
      rcases hrow with rfl | rfl
      · rw [value_rowSub _ ((rowConst_length p lo).trans (rowUnit_length p k).symm), value_rowConst, hv]
        by_cases rp : (cl.child == .replace && capIndex S == some j) = true
        · simp only [rp, if_true] at hlo
          simp only [Bool.and_eq_true, beq_iff_eq] at rp
          have hcap := rp.2
          unfold capIndex at hcap
          cases hc : S.entry.child with
          | none => simp [hc] at hcap
          | some c =>
            have one := dispatch_replace_extent (envc := envc) hdecl hc adm (rp.1 ▸ child) (by simp [capIndex, hc]; simpa [hc] using hcap) nd hkj rangeOk hf hp
            omega
        · simp only [rp, Bool.false_eq_true, if_false] at hlo
          omega
      · rw [value_rowSub _ ((rowUnit_length p k).trans (rowConst_length p hi).symm), value_rowConst, hv]
        have : (hi : Int) = sizeMax P := by
          have h1 : 1 ≤ 2 ^ (p.sizeBits.getD 64) := Nat.one_le_two_pow
          rw [hhi, sizeMax, ← bitsEq (fun e => by rw [e] at hx; cases hx), Int.ofNat_sub h1]
          simp [Int.natCast_pow]
        omega
    · rw [bindAll_other key] at hb
      have kf : k ∉ fr := by
        intro m
        rw [freshEmpty k m] at hb
        cases hb
      have old := rangesC row (by
        unfold rangeRows
        refine List.mem_flatMap.mpr ⟨(.range lo hi, k), ?_, ?_⟩
        · rw [List.mem_zipIdx_iff_getElem?]; simpa using hb
        · rcases hrow with rfl | rfl <;> simp)
      have agree : postEnv envc fr (postVals P S f envp) k = envc k := postEnv_other kf
      rcases hrow with rfl | rfl
      · rw [value_rowSub _ ((rowConst_length p lo).trans (rowUnit_length p k).symm), value_rowConst,
          value_rowUnit_agree agree, ← value_rowConst p lo envc,
          ← value_rowSub _ ((rowConst_length p lo).trans (rowUnit_length p k).symm)]
        exact old
      · rw [value_rowSub _ ((rowUnit_length p k).trans (rowConst_length p hi).symm), value_rowConst,
          value_rowUnit_agree agree, ← value_rowConst p hi envc,
          ← value_rowSub _ ((rowUnit_length p k).trans (rowConst_length p hi).symm)]
        exact old
  split at hs
  · -- replacement: the child's binding is the new bytes
    split at hs
    · rename_i c j hc hj
      split at hs
      · cases hs
      · cases hk' : fr[j]? with
        | none => simp [hk'] at hs
        | some kc =>
          simp only [hk', Option.map_some', Option.some.injEq] at hs
          subst hs
          rw [List.getElem?_set] at hk
          split at hk
          · split at hk <;> simp at hk
          · exact base _ hk rfl
    · cases hs
  · -- null child
    simp only [Option.some.injEq] at hs
    subst hs
    split at hk
    · rw [List.getElem?_set] at hk
      split at hk
      · split at hk <;> simp at hk
      · exact base _ hk rfl
    · exact base _ hk rfl
  · simp only [Option.some.injEq] at hs
    subst hs
    exact base _ hk rfl


theorem parseProgramCore_wf {source : String} {b : Bool} {P : Program} (h : parseProgramCore source b = some P) :
    entryComposes P = true ∧ exportComposes P = true := by
  unfold parseProgramCore at h
  simp only [bind, Option.bind_eq_some] at h
  obtain ⟨lines, _, h⟩ := h
  split at h
  · simp only [Option.bind_eq_some] at h
    obtain ⟨s, _, h⟩ := h
    simp only [Option.bind_eq_some, guard, pure] at h
    split at h
    · rename_i ok
      obtain ⟨_, _, h⟩ := h
      simp only [Option.some.injEq] at h
      subst h
      simp only [Bool.and_eq_true] at ok
      have fs := ok.1.1.1.1.1.2
      unfold finishStructure at fs
      simp only [Bool.and_eq_true] at fs
      exact ⟨fs.1.1.1.1.2, fs.1.1.1.2⟩
    · simp at h
  · cases h

theorem bind_const_some {α β} : ∀ (x : Option α) (p P : β), (x.bind fun _ => some p) = some P → p = P
  | none, _, _, h => by cases h
  | some _, _, _, h => by simpa using h

theorem decodeFunctionGraphForEntry_parse {source : String} {b : Bool} {P : Program}
    (h : decodeFunctionGraphForEntry source b = some P) : parseProgramCore source true = some P := by
  unfold decodeFunctionGraphForEntry at h
  simp only [bind, Option.bind_eq_some] at h
  obtain ⟨p, hp, h⟩ := h
  suffices e : p = P by rw [← e]; exact hp
  revert h
  generalize hd : List.lookup 0 p.localEntries = incoming
  intro h
  repeat (first
    | (obtain ⟨_, _, h⟩ := h)
    | (simp only [Option.bind_eq_some] at h)
    | (split at h))
  all_goals (first | rfl | (simp only [pure, Option.some.injEq] at h; exact h) | (exact bind_const_some _ _ _ h) |
    (simp only [bind] at h; exact bind_const_some _ _ _ h) | (exact bind_const_some _ _ _ ‹_ = some P›) | (cases h) | (simp at h))
  all_goals (repeat (first
    | (obtain ⟨_, _, h⟩ := h)
    | (simp only [Option.bind_eq_some] at h)
    | (split at h)))
  all_goals (first | rfl | (simp only [pure, Option.some.injEq] at h; exact h) | (cases h) | (simp at h))

theorem guard_some_iff {c : Prop} [Decidable c] {u : Unit} : (guard c : Option Unit) = some u ↔ c := by
  by_cases hc : c <;> simp [guard, hc]

-- M1.1: a decoded flat graph carries no embedded targets: it is the admitted record (`guard (p = admittedProgram)`),
-- whose target fields are the defaults.
set_option maxHeartbeats 4000000 in
theorem decodeFunctionGraphForEntry_targets {source : String} {b : Bool} {P : Program}
    (h : decodeFunctionGraphForEntry source b = some P) : P.dispatchTargets = [] ∧ P.directTargets = [] := by
  unfold decodeFunctionGraphForEntry at h
  simp only [bind, Option.bind_eq_some] at h
  obtain ⟨p, _, h⟩ := h
  revert h
  generalize List.lookup 0 p.localEntries = incoming
  intro h
  repeat' (first
    | (obtain ⟨_, _, h⟩ := h)
    | (simp only [Option.bind_eq_some] at h)
    | (simp only [pure, Option.some_bind] at h)
    | (simp only [bind, Option.bind_eq_some] at h)
    | (split at h))
  all_goals (first
    | (have e1 : p = P := by
         first
         | rfl
         | (simp only [pure, Option.some.injEq] at *; assumption)
         | (exact bind_const_some _ _ _ ‹_›)
         | (simp only [bind] at *; exact bind_const_some _ _ _ ‹_›)
       simp only [guard_some_iff] at *
       subst_vars
       exact ⟨rfl, rfl⟩)
    | (simp only [guard_some_iff] at *; rw [‹P = _›]; exact ⟨rfl, rfl⟩)
    | contradiction)

-- M1.2: a function graph (no embedded provider) has no nullable target.
theorem decodeFunctionGraphForEntry_nullable {source : String} {b : Bool} {P : Program}
    (h : decodeFunctionGraphForEntry source b = some P) : P.nullableTargets = [] := by
  unfold decodeFunctionGraphForEntry at h
  simp only [bind, Option.bind_eq_some] at h
  obtain ⟨p, _, h⟩ := h
  revert h
  generalize List.lookup 0 p.localEntries = incoming
  intro h
  repeat' (first
    | (obtain ⟨_, _, h⟩ := h)
    | (simp only [Option.bind_eq_some] at h)
    | (simp only [pure, Option.some_bind] at h)
    | (simp only [bind, Option.bind_eq_some] at h)
    | (split at h))
  all_goals (first
    | (have e1 : p = P := by
         first
         | rfl
         | (simp only [pure, Option.some.injEq] at *; assumption)
         | (exact bind_const_some _ _ _ ‹_›)
         | (simp only [bind] at *; exact bind_const_some _ _ _ ‹_›)
       simp only [guard_some_iff] at *
       subst_vars
       exact rfl)
    | (simp only [guard_some_iff] at *; rw [‹P = _›]; exact rfl)
    | (simp only [guard_some_iff, decide_eq_true_eq] at *
       exact (congrArg Program.nullableTargets ‹P = _›).trans rfl)
    | contradiction)

theorem decodeFunctionGraph_nullable {source : String} {P : Program} (h : decodeFunctionGraph source = some P) :
    P.nullableTargets = [] :=
  decodeFunctionGraphForEntry_nullable h

theorem decodeFunctionGraph_targets {source : String} {P : Program} (h : decodeFunctionGraph source = some P) :
    P.dispatchTargets = [] ∧ P.directTargets = [] :=
  decodeFunctionGraphForEntry_targets h

theorem decodeFunctionGraph_wf {source : String} {P : Program} (h : decodeFunctionGraph source = some P) :
    entryComposes P = true ∧ exportComposes P = true :=
  parseProgramCore_wf (decodeFunctionGraphForEntry_parse h)

theorem exportComposes_noExit {P : Program} {e} (h : exportComposes P = true) (he : P.entryRecord = some e) :
    P.exitRecord = none := by
  unfold exportComposes at h
  split at h
  · assumption
  · simp_all
  · simp at h

theorem lookup_mem {β} : ∀ {l : List (Nat × β)} {k b}, l.lookup k = some b → (k, b) ∈ l
  | [], _, _, h => by simp at h
  | (k', b') :: rest, k, b, h => by
    simp only [List.lookup_cons] at h
    split at h
    · rename_i e
      simp only [Option.some.injEq] at h
      subst h
      have : k = k' := by simpa using e
      subst this
      exact List.mem_cons_self ..
    · exact List.mem_cons_of_mem _ (lookup_mem h)

-- Every dispatch target of a decoded caller is the summary of a decoded provider graph whose root is premised live.
theorem decodeCaller_target {source : String} {p : Program} {pr : Nat} {S : DispatchSummary}
    (h : decodeCaller source = some p) (t : p.dispatchTargets.lookup pr = some S) :
    ∃ src P, decodeFunctionGraph src = some P ∧ P.entryRootNullable = false ∧ summaryOf P = some S := by
  unfold decodeCaller at h
  simp only [bind, Option.bind_eq_some, pure, Option.some.injEq] at h
  obtain ⟨⟨callerLines, providers⟩, _, p0, _, targets, ht, h⟩ := h
  obtain ⟨_, _, h⟩ := h
  subst h
  · have mem := lookup_mem t
    obtain ⟨⟨id, ls⟩, _, g⟩ := mapM_option_mem ht (pr, S) mem
    simp only [Option.bind_eq_some, guard, pure, Option.some.injEq] at g
    obtain ⟨P, hP, g⟩ := g
    split at g
    · rename_i nn
      simp only [Option.bind_eq_some, Option.some.injEq] at g
      obtain ⟨_, _, S', hS', e⟩ := g
      simp only [Prod.mk.injEq] at e
      obtain ⟨_, rfl⟩ := e
      exact ⟨_, P, hP, by simpa using nn, hS'⟩
    · simp at g


/-- The admission-to-soundness chain, from decoding. Take a caller decoded from its graph text with its
embedded providers (`decodeCaller`), and a dispatch it takes (`frameTargets`: admitted, successors computed)
to provider `pr`. Then that provider is a decoded, well-formed provider graph `P` whose verified summary is
the dispatch's (`decodeCaller_target`, `decodeFunctionGraph_wf`). For every applicable verified normal
return of `P`, `dispatch_summary_sound` instantiates a successor in `out`. The premises left are the
semantic ones of applicability (`hc`, `hp`, `inst`). -/
theorem dispatch_decoded_sound
    {source : String} {p : Program} {F : BlockValues} {slot recv pr : Nat} {argList : List Nat}
    {cur fr : List Slot} {test : Option (Cmp × Int)} {yes no : Nat} {out : List Fact} {S : DispatchSummary}
    {fs : Slot} {rows : List GraphArithmetic.Row} {envc : Nat → Int}
    (dec : decodeCaller source = some p)
    (step : frameTargets p F (.dispatch slot recv pr argList cur fr test yes no) = some out)
    (target : p.dispatchTargets.lookup pr = some S)
    (hfs : p.factsSlot = some fs) (hrows : F.store[fs]? = some (.facts rows))
    (hc : GraphArithmetic.Holds rows envc) :
    ∃ src P, decodeFunctionGraph src = some P ∧ summaryOf P = some S ∧
      ∀ (q : ExecutionPoint) (f : BlockValues) (r : (providerKind P).Evidence) (envp : Nat → Int)
        (rowsF : List GraphArithmetic.Row),
        P.receiver.isSome = true → q ∈ entryStarts P → childNullIn P q.store = childNullIn p F.store →
        Returns (providerKind P) P q f r →
        closureFacts P f = rowsF → ExitPremises P f.store rowsF envp →
        (∀ (j : Nat) (x : Nat × Slot) (c : Slot), S.entry.scalars[j]? = some x → cur[j]? = some c →
          envp x.2 = GraphArithmetic.value (slotRow p c) envc) →
        ∃ cl ∈ S.classes, cl.value = outcomeInt _ r ∧ childOutcomeAt P f = some cl.child ∧
          ∃ st plain combo, classStore p F.store S cl fr = some st ∧
            (⟨dispatchTarget test cl.value yes no, st.set fs (.facts (rows ++ plain ++ combo))⟩ : Fact) ∈ out ∧
            GraphArithmetic.Holds (rows ++ plain ++ combo) (postEnv envc fr (postVals P S f envp)) ∧
            ∀ i, i ∉ fr → postEnv envc fr (postVals P S f envp) i = envc i := by
  obtain ⟨src, P, hP, _, hS⟩ := decodeCaller_target dec target
  exact ⟨src, P, hP, hS, fun q f r envp rowsF borrowed start entryState ret hf hp inst =>
    dispatch_summary_sound step target hS borrowed (decodeFunctionGraph_wf hP).1 start entryState ret hfs hrows hc hf hp
      inst⟩


-- U1 (L3 final invariant closure): a decoded graph's record layout is valid, so a member is its own first
-- member of its offset and kind.
theorem findIdx?_first {α} (q : α → Bool) : ∀ (l : List α) (m : Nat) (a : α), l[m]? = some a → q a = true →
    (∀ i b, i < m → l[i]? = some b → q b = false) → l.findIdx? q = some m
  | [], m, a, h, _, _ => by simp at h
  | x :: xs, 0, a, h, ha, _ => by
    simp only [List.getElem?_cons_zero, Option.some.injEq] at h
    subst h; simp [List.findIdx?_cons, ha]
  | x :: xs, m+1, a, h, ha, before => by
    have hx : q x = false := before 0 x (Nat.succ_pos _) rfl
    have rest := findIdx?_first q xs m a (by simpa using h) ha
      (fun i b hi hb => before (i+1) b (by omega) (by simpa using hb))
    simp [List.findIdx?_cons, hx, rest]

theorem valid_width_pos {r : IntegerRecordLayout} (v : r.valid = true) {m : RecordMember} (hm : m ∈ r.members) :
    0 < m.width r.pointerBits := by
  unfold IntegerRecordLayout.valid at v
  simp only [Bool.and_eq_true, List.all_eq_true] at v
  have h := v.1.2 m hm
  simp only [Bool.and_eq_true] at h
  have k := h.1.1.1.1.1
  unfold RecordMember.width
  cases hk : m.kind with
  | int ty => rw [hk] at k; simp at k; rcases k with k | k | k <;> simp [k]
  | _ => rw [hk] at k; simp at k; rcases k with k | k <;> simp [k]

theorem valid_offsets_lt {r : IntegerRecordLayout} (v : r.valid = true) {i j : Nat} {a b : RecordMember}
    (hij : i < j) (ha : r.members[i]? = some a) (hb : r.members[j]? = some b) : a.offset < b.offset := by
  have pw : r.members.Pairwise (fun a b => a.offset + a.width r.pointerBits ≤ b.offset) := by
    unfold IntegerRecordLayout.valid at v
    simp only [Bool.and_eq_true, decide_eq_true_eq] at v
    exact v.2
  have hi : i < r.members.length := by
    rcases List.getElem?_eq_some_iff.mp ha with ⟨h, _⟩; exact h
  have hj : j < r.members.length := by
    rcases List.getElem?_eq_some_iff.mp hb with ⟨h, _⟩; exact h
  have ea : r.members[i] = a := by rw [List.getElem?_eq_getElem hi] at ha; simpa using ha
  have eb : r.members[j] = b := by rw [List.getElem?_eq_getElem hj] at hb; simpa using hb
  have := List.pairwise_iff_getElem.mp pw i j hi hj hij
  rw [ea, eb] at this
  have pos := valid_width_pos v (ea ▸ List.getElem_mem hi)
  omega

/-- U1: in a valid layout, a member's first member of the same offset and kind is itself. -/
theorem layoutMember_self {r : IntegerRecordLayout} (v : r.valid = true) {m : Nat} (hm : m < r.members.length) :
    layoutMember r r m = some m := by
  unfold layoutMember
  have hb : r.members[m]? = some r.members[m] := List.getElem?_eq_getElem hm
  simp only [bind, Option.bind, hb]
  apply findIdx?_first _ r.members m r.members[m] hb (by simp)
  intro i b hi hbi
  have := valid_offsets_lt v hi hbi hb
  simp; omega

theorem dite_Q {α : Sort _} (Q : α → Prop) {c : Prop} [Decidable c] {t : c → α} {e : ¬c → α}
    (ht : ∀ h, Q (t h)) (he : ∀ h, Q (e h)) : Q (dite c t e) := by
  by_cases h : c
  · rw [dif_pos h]; exact ht h
  · rw [dif_neg h]; exact he h

theorem ite_eq_some_iff {α} {c : Prop} [Decidable c] {a b : Option α} {x : α} :
    (if c then a else b) = some x ↔ (c ∧ a = some x) ∨ (¬c ∧ b = some x) := by
  by_cases hc : c <;> simp [hc]

set_option hygiene false in
macro "l3_split_h" : tactic => `(tactic| (
  repeat (first
    | (obtain ⟨_, _, h⟩ := h)
    | (obtain ⟨_, h⟩ := h)
    | (simp only [bind, Option.bind_eq_some, pure, Option.some.injEq, Functor.map, Option.map_eq_some'] at h)
    | (split at h))))

set_option hygiene false in
macro "l3_close_h" : tactic => `(tactic| (first
  | rfl | (simp only [closeBlock]; done) | (subst h; rfl) | (subst h; simp only [closeBlock]; done)
  | (cases h) | (simp at h; done)))

set_option hygiene false in
macro "l3_keep_tac" : tactic => `(tactic| (
  l3_split_h
  all_goals l3_split_h
  all_goals (first | l3_close_h | (simp at h; l3_split_h; all_goals l3_close_h) | simp_all)))

theorem headerEntry_match_all {α : Type} (Q : α → Prop) (line : List String)
    (a0 : String → String → String → String → α) (a1 : String → String → α) (a2 : String → String → String → α) (a3 : String → α) (a4 : Unit → α) (a5 : String → String → α) (a6 : String → String → α) (a7 : String → String → String → α) (a8 : String → String → α) (a9 : String → String → String → α) (a10 : String → α) (a11 : Unit → α) (a12 : String → String → α) (a13 : String → α) (a14 : String → α) (a15 : String → α) (a16 : String → String → String → α) (a17 : String → String → α) (a18 : List String → α)
    (h0 : ∀ x0 x1 x2 x3, Q (a0 x0 x1 x2 x3)) (h1 : ∀ x0 x1, Q (a1 x0 x1)) (h2 : ∀ x0 x1 x2, Q (a2 x0 x1 x2)) (h3 : ∀ x0, Q (a3 x0)) (h4 : Q (a4 ())) (h5 : ∀ x0 x1, Q (a5 x0 x1)) (h6 : ∀ x0 x1, Q (a6 x0 x1)) (h7 : ∀ x0 x1 x2, Q (a7 x0 x1 x2)) (h8 : ∀ x0 x1, Q (a8 x0 x1)) (h9 : ∀ x0 x1 x2, Q (a9 x0 x1 x2)) (h10 : ∀ x0, Q (a10 x0)) (h11 : Q (a11 ())) (h12 : ∀ x0 x1, Q (a12 x0 x1)) (h13 : ∀ x0, Q (a13 x0)) (h14 : ∀ x0, Q (a14 x0)) (h15 : ∀ x0, Q (a15 x0)) (h16 : ∀ x0 x1 x2, Q (a16 x0 x1 x2)) (h17 : ∀ x0 x1, Q (a17 x0 x1)) (h18 : ∀ x, Q (a18 x)) :
    Q (headerEntry.match_1 (fun _ => α) line a0 a1 a2 a3 a4 a5 a6 a7 a8 a9 a10 a11 a12 a13 a14 a15 a16 a17 a18) := by
  delta headerEntry.match_1
  cases line with
  | nil => exact h18 _
  | cons a t =>
    dsimp only
    repeat (any_goals (first
      | (focus (apply_assumption; done))
      | (apply dite_Q <;> intro hh <;> (try subst hh) <;> (try dsimp only))
      | (cases ‹List String› <;> dsimp only)))

theorem headerLists_match_all {α : Type} (Q : α → Prop) (line : List String)
    (a0 : String → String → String → α) (a1 : String → String → α) (a2 : String → String → α) (a3 : String → String → α) (a4 : String → String → α) (a5 : String → String → String → α) (a6 : String → String → α) (a7 : String → String → String → String → α) (a8 : String → String → String → α) (a9 : List String → α)
    (h0 : ∀ x0 x1 x2, Q (a0 x0 x1 x2)) (h1 : ∀ x0 x1, Q (a1 x0 x1)) (h2 : ∀ x0 x1, Q (a2 x0 x1)) (h3 : ∀ x0 x1, Q (a3 x0 x1)) (h4 : ∀ x0 x1, Q (a4 x0 x1)) (h5 : ∀ x0 x1 x2, Q (a5 x0 x1 x2)) (h6 : ∀ x0 x1, Q (a6 x0 x1)) (h7 : ∀ x0 x1 x2 x3, Q (a7 x0 x1 x2 x3)) (h8 : ∀ x0 x1 x2, Q (a8 x0 x1 x2)) (h9 : ∀ x, Q (a9 x)) :
    Q (headerLists.match_1 (fun _ => α) line a0 a1 a2 a3 a4 a5 a6 a7 a8 a9) := by
  delta headerLists.match_1
  cases line with
  | nil => exact h9 _
  | cons a t =>
    dsimp only
    repeat (any_goals (first
      | (focus (apply_assumption; done))
      | (apply dite_Q <;> intro hh <;> (try subst hh) <;> (try dsimp only))
      | (cases ‹List String› <;> dsimp only)))

theorem headerEntry_keep {p line p'} (h : headerEntry p line = some p') : p'.integerRecord = p.integerRecord := by
  revert p' h; unfold headerEntry
  apply headerEntry_match_all (α := Option Program) (fun o => ∀ p', o = some p' → p'.integerRecord = p.integerRecord)
  all_goals (intros; rename_i h; l3_keep_tac)

theorem headerLists_keep {p line p'} (h : headerLists p line = some p') : p'.integerRecord = p.integerRecord := by
  revert p' h; unfold headerLists
  apply headerLists_match_all (α := Option Program) (fun o => ∀ p', o = some p' → p'.integerRecord = p.integerRecord)
  all_goals (intros; rename_i h; l3_keep_tac)

theorem headerScalar_keep {b p line p'} (h : headerScalar b p line = some p') : p'.integerRecord = p.integerRecord := by
  unfold headerScalar at h; l3_keep_tac
theorem headerInterface_keep {p line p'} (h : headerInterface p line = some p') : p'.integerRecord = p.integerRecord := by
  unfold headerInterface at h; l3_keep_tac
theorem factoryHeader_keep {p line p'} (h : factoryHeader p line = some p') : p'.integerRecord = p.integerRecord := by
  unfold factoryHeader at h; l3_keep_tac
theorem headerShape_keep {p op root via cs p'} (h : headerShape p op root via cs = some p') :
    p'.integerRecord = p.integerRecord := by
  unfold headerShape at h
  split at h
  · l3_split_h
    all_goals (try l3_close_h)
  · split at h
    · l3_split_h
      all_goals (try l3_close_h)
    · split at h
      · rcases cs with _ | ⟨initial, _ | ⟨_, _⟩⟩ <;> simp only [] at h
        · cases h
        · l3_split_h
          all_goals (try l3_close_h)
        · cases h
      · split at h
        · l3_split_h
          all_goals (try l3_close_h)
        · cases h
theorem decodeHeader_match_all {α : Type} (Q : α → Prop) (line : List String)
    (a0 : String → α) (a1 : List String → α)
    (h0 : ∀ x0, Q (a0 x0)) (h1 : ∀ x, Q (a1 x)) :
    Q (decodeHeader.match_2 (fun _ => α) line a0 a1) := by
  delta decodeHeader.match_2
  cases line with
  | nil => exact h1 _
  | cons a t =>
    dsimp only
    repeat (any_goals (first
      | (focus (apply_assumption; done))
      | (apply dite_Q <;> intro hh <;> (try subst hh) <;> (try dsimp only))
      | (cases ‹List String› <;> dsimp only)))

theorem decodeHeader_keep {b s line s'} (h : decodeHeader b s line = some s') : s'.p.integerRecord = s.p.integerRecord := by
  revert s' h; unfold decodeHeader
  apply decodeHeader_match_all (α := Option DecodeState) (fun o => ∀ s', o = some s' → s'.p.integerRecord = s.p.integerRecord)
  · intro n s' h
    l3_split_h
    all_goals l3_close_h
  · intro x s'
    simp only [bind, pure]
    repeat (any_goals split)
    all_goals intro h
    all_goals first
      | (cases h)
      | (simp only [Option.bind_eq_some, Option.some.injEq] at h
         obtain ⟨p', hp, rfl⟩ := h
         first | exact headerScalar_keep hp | exact headerEntry_keep hp | exact headerInterface_keep hp |
           exact headerLists_keep hp | exact headerShape_keep hp)
theorem decodeBranchValue_keep {b s line s'} (h : decodeBranchValue b s line = some s') : s'.p.integerRecord = s.p.integerRecord := by
  unfold decodeBranchValue at h; l3_keep_tac
theorem decodeReturn_keep {s line s'} (h : decodeReturn s line = some s') : s'.p.integerRecord = s.p.integerRecord := by
  unfold decodeReturn at h; l3_keep_tac
theorem projectAcquisition_keep {p t p'} (h : projectAcquisition p t = some p') : p'.integerRecord = p.integerRecord := by
  unfold projectAcquisition at h
  simp only [bind, Option.bind_eq_some, pure] at h
  split at h
  · simp only [Option.bind_eq_some, Option.some.injEq] at h
    obtain ⟨_, _, _, _, h⟩ := h
    subst h; split <;> rfl
  · simp only [Option.some.injEq] at h; subst h; rfl
theorem decodeTermLine_keep {s line s'} (h : decodeTermLine s line = some s') : s'.p.integerRecord = s.p.integerRecord := by
  unfold decodeTermLine at h
  simp only [bind, Option.bind_eq_some, pure] at h
  obtain ⟨_, _, h⟩ := h
  split at h
  all_goals simp only [Option.some_bind, Option.none_bind, Option.bind_eq_some, reduceCtorEq] at h
  case h_1 =>
    obtain ⟨p, hp, h⟩ := h
    rw [← projectAcquisition_keep hp]
    split at h
    · cases h
    · simp only [Option.some.injEq] at h; subst h; rfl
  case h_2 =>
    obtain ⟨p, hp, h⟩ := h
    rw [← projectAcquisition_keep hp]
    split at h
    · split at h
      · simp only [Option.some.injEq] at h; subst h; rfl
      · cases h
    · simp only [Option.some.injEq] at h; subst h; rfl
theorem decodeBlockLine_keep {b s line s'} (h : decodeBlockLine b s line = some s') : s'.p.integerRecord = s.p.integerRecord := by
  unfold decodeBlockLine at h
  simp only [bind, Option.bind_eq_some, pure] at h
  obtain ⟨_, _, h⟩ := h
  split at h
  · simp only [Functor.map, Option.map_eq_some'] at h; obtain ⟨_, _, rfl⟩ := h; rfl
  · split at h
    · simp only [Functor.map, Option.map_eq_some'] at h; obtain ⟨_, _, rfl⟩ := h; rfl
    · split at h
      · simp only [Functor.map, Option.map_eq_some'] at h; obtain ⟨_, _, rfl⟩ := h; rfl
      · simp only [Option.bind_eq_some, guard, Option.some.injEq] at h
        obtain ⟨_, _, h⟩ := h
        split at h
        · first | (subst h; rfl) | (obtain ⟨_, _, h⟩ := h; subst h; rfl) | (simp at h; subst h; rfl)
        · simp at h
theorem closeBlock_keep (s t) : (closeBlock s t).p.integerRecord = s.p.integerRecord := by
  unfold closeBlock; rfl

theorem recordHeader_match_all {α : Type} (Q : α → Prop) (line : List String)
    (a0 : String → String → String → String → List String → α)
    (a1 : String → String → String → String → List String → α)
    (a2 : String → String → α) (a3 : List String → α)
    (h0 : ∀ x0 x1 x2 x3 x4, Q (a0 x0 x1 x2 x3 x4)) (h1 : ∀ x0 x1 x2 x3 x4, Q (a1 x0 x1 x2 x3 x4))
    (h2 : ∀ x0 x1, Q (a2 x0 x1)) (h3 : ∀ x, Q (a3 x)) :
    Q (recordHeader.match_1 (fun _ => α) line a0 a1 a2 a3) := by
  delta recordHeader.match_1
  cases line with
  | nil => exact h3 _
  | cons a t =>
    dsimp only
    repeat (any_goals (first
      | (focus (apply_assumption; done))
      | (apply dite_Q <;> intro hh <;> (try subst hh) <;> (try dsimp only))
      | (cases ‹List String› <;> dsimp only)))

def LayoutOk (p : Program) : Prop := ∀ l, p.integerRecord = some l → l.valid = true

theorem recordHeader_ok {p line p'} (h : recordHeader p line = some p') (ok : LayoutOk p) : LayoutOk p' := by
  unfold recordHeader at h
  simp only [bind, Option.bind_eq_some] at h
  obtain ⟨_, _, h⟩ := h
  revert p' h
  apply recordHeader_match_all (α := Option Program) (fun o => ∀ p', o = some p' → LayoutOk p')
  · intro _ _ _ _ _ p' h
    l3_split_h
    all_goals first
      | (intro l hl; simp only [Option.some.injEq] at hl; subst hl
         rename_i hg
         revert hg; simp only [guard]; split
         · rename_i c; intro _; (try simp only [Bool.and_eq_true] at c); first | exact c.2 | exact c
         · intro hg; cases hg)
      | (cases h)
      | (simp at h; done)
  · intro _ _ _ _ _ p' h
    l3_split_h
    all_goals first
      | (intro l hl; simp only [Option.some.injEq] at hl; subst hl
         rename_i hg
         revert hg; simp only [guard]; split
         · rename_i c; intro _; (try simp only [Bool.and_eq_true] at c); first | exact c.2 | exact c
         · intro hg; cases hg)
      | (cases h)
      | (simp at h; done)
  · intro _ _ p' h
    l3_split_h
    all_goals first | exact ok | (cases h) | (simp at h; done) | (subst h; exact ok)
  · intro _ p' h; cases h

theorem LayoutOk.keep {p p' : Program} (e : p'.integerRecord = p.integerRecord) (ok : LayoutOk p) : LayoutOk p' :=
  fun l hl => ok l (e ▸ hl)

theorem ite_some_cases {α} {c : Prop} {inst : Decidable c} {a b : Option α} {x : α}
    (h : @ite _ c inst a b = some x) : (c ∧ a = some x) ∨ (¬c ∧ b = some x) := by
  by_cases hc : c
  · exact .inl ⟨hc, by rw [if_pos hc] at h; exact h⟩
  · exact .inr ⟨hc, by rw [if_neg hc] at h; exact h⟩

theorem optmatch_some_cases {α β} {o : Option β} {f : β → Option α} {g : Option α} {x : α}
    (h : (match o with | some t => f t | none => g) = some x) :
    (∃ t, o = some t ∧ f t = some x) ∨ (o = none ∧ g = some x) := by
  cases o with
  | some t => exact .inl ⟨t, rfl, h⟩
  | none => exact .inr ⟨rfl, h⟩

theorem decodeEntry_keep {b s line p'} (h : decodeEntry b s line = some p') : p'.integerRecord = s.p.integerRecord := by
  unfold decodeEntry at h
  rcases line with _ | ⟨hd, _ | ⟨e, fs⟩⟩ <;> simp only at h
  · cases h
  · cases h
  · l3_keep_tac
theorem decodeConsumeChild_keep {b s line p'} (h : decodeConsumeChild b s line = some p') :
    p'.integerRecord = s.p.integerRecord := by
  unfold decodeConsumeChild at h
  repeat (first | (rcases line with _ | ⟨hd, line⟩ <;> simp only at h <;> try cases h) )
  all_goals l3_keep_tac

theorem map_some_cases {α β} {f : α → β} {o : Option α} {y : β} (h : f <$> o = some y) : ∃ x, o = some x ∧ f x = y := by
  cases o with
  | none => cases h
  | some x => exact ⟨x, rfl, Option.some.inj h⟩

theorem decodeLine_ok {b s line s'} (h : decodeLine b s line = some s') (ok : LayoutOk s.p) : LayoutOk s'.p := by
  unfold decodeLine at h; dsimp only at h
  repeat (any_goals (refine Or.elim (ite_some_cases h) (fun hh => ?_) (fun hh => ?_) <;> obtain ⟨_, h⟩ := hh))
  all_goals (try (split at h))
  repeat (any_goals (refine Or.elim (ite_some_cases h) (fun hh => ?_) (fun hh => ?_) <;> obtain ⟨_, h⟩ := hh))
  all_goals first
    | (cases h)
    | (obtain ⟨x, hx, rfl⟩ := map_some_cases h
       first
         | exact ok
         | exact LayoutOk.keep (decodeEntry_keep hx) ok
         | exact LayoutOk.keep (decodeConsumeChild_keep hx) ok
         | exact recordHeader_ok hx ok
         | exact LayoutOk.keep (factoryHeader_keep hx) ok)
    | exact LayoutOk.keep (decodeHeader_keep h) ok
    | exact LayoutOk.keep (decodeBranchValue_keep h) ok
    | exact LayoutOk.keep (decodeReturn_keep h) ok
    | exact LayoutOk.keep (decodeTermLine_keep h) ok
    | exact LayoutOk.keep (decodeBlockLine_keep h) ok

theorem foldlM_ok {b} : ∀ (lines : List (List String)) (s s' : DecodeState),
    lines.foldlM (decodeLine b) s = some s' → LayoutOk s.p → LayoutOk s'.p
  | [], s, s', h, ok => by simp only [List.foldlM, pure, Option.some.injEq] at h; subst h; exact ok
  | l :: ls, s, s', h, ok => by
    simp only [List.foldlM, bind, Option.bind_eq_some] at h
    obtain ⟨s1, h1, h⟩ := h
    exact foldlM_ok ls s1 s' h (decodeLine_ok h1 ok)

theorem parseProgramCore_layout {source : String} {b : Bool} {P : Program} (h : parseProgramCore source b = some P) :
    LayoutOk P := by
  unfold parseProgramCore at h
  simp only [bind, Option.bind_eq_some] at h
  obtain ⟨lines, _, h⟩ := h
  split at h
  · simp only [Option.bind_eq_some] at h
    obtain ⟨s, hs, h⟩ := h
    simp only [Option.bind_eq_some, guard, pure] at h
    split at h
    · obtain ⟨_, _, h⟩ := h
      simp only [Option.some.injEq] at h
      subst h
      exact foldlM_ok _ _ _ hs (fun l hl => by cases hl)
    · simp at h
  · cases h

/-- U1 (decoding): a decoded function graph's record layout is valid. -/
theorem decodeFunctionGraph_layout {source : String} {P : Program} (h : decodeFunctionGraph source = some P) :
    LayoutOk P :=
  parseProgramCore_layout (decodeFunctionGraphForEntry_parse h)

theorem entryComposes_sizeMembers {P : Program} {e l} (h : entryComposes P = true) (he : P.entryRecord = some e)
    (hl : P.integerRecord = some l) :
    ∀ x ∈ e.scalars, ∃ mm ty, l.members[x.1]? = some mm ∧ mm.kind = .int ty ∧ ty.signed = false ∧
      P.sizeBits = some ty.bits := by
  intro x hx
  unfold entryComposes at h
  rw [he, hl] at h
  split at h
  · simp_all
  · rename_i g layout heq _ heq2
    simp only [Option.some.injEq] at heq heq2
    subst heq heq2
    simp only [Bool.and_eq_true] at h
    have hb := h.1.1.1.1.2.1.1.1.1.1.1.1.1.1.1
    have := List.all_eq_true.mp hb x hx
    simp only [Bool.and_eq_true] at this
    have sm := this.1.1.1.1
    cases hm : l.members[x.1]? with
    | none => simp [hm] at sm
    | some mm =>
      simp only [hm, Option.any_some] at sm
      cases hk : mm.kind with
      | int ty =>
        rw [hk] at sm
        simp only [Bool.and_eq_true, Bool.not_eq_true', beq_iff_eq] at sm
        exact ⟨mm, ty, rfl, hk, sm.1, sm.2⟩
      | _ => rw [hk] at sm; simp at sm
  · simp at h

-- U2 (L3 final invariant closure): in every reachable caller state a record cell holds a symbol only at a
-- caller size member; at an admitted dispatch the caller's and the provider's size widths then agree.
/-- A member of the program's record layout that is an unsigned integer of the program's size width. -/
def SizeMember (p : Program) (m : Nat) : Prop :=
  ∃ l mm ty, p.integerRecord = some l ∧ l.members[m]? = some mm ∧ mm.kind = .int ty ∧ p.sizeBits = some ty.bits

/-- U2's history invariant: every record cell holding a symbol is at a size member. -/
def CellsOk (p : Program) (h : AllocationHistory) : Prop :=
  ∀ i a r m k, h.live i = some a → a.object = some (.record r) → r.cells[m]? = some (some (.symbol k)) →
    SizeMember p m

theorem CellsOk.live_eq {p : Program} {h h' : AllocationHistory} (e : h'.live = h.live) (ok : CellsOk p h) :
    CellsOk p h' := fun i a r m k hi => ok i a r m k (e ▸ hi)

theorem CellsOk.set {p : Program} {h : AllocationHistory} {slot v} (ok : CellsOk p h)
    (hv : ∀ a r m k, v = some a → a.object = some (.record r) → r.cells[m]? = some (some (.symbol k)) → SizeMember p m) :
    CellsOk p (h.set slot v) := by
  intro i a r m k hi
  simp only [AllocationHistory.set] at hi
  split at hi
  · exact hv a r m k hi
  · exact ok i a r m k hi

theorem CellsOk.retire {p : Program} {h : AllocationHistory} {slot} (ok : CellsOk p h) : CellsOk p (h.retire slot) :=
  ok.set (fun _ _ _ _ hv => by cases hv)

theorem CellsOk.fresh {p : Program} {h : AllocationHistory} {slot ev dest} (ok : CellsOk p h) :
    CellsOk p (h.fresh slot ev dest) := by
  intro i a r m k hi ho
  simp only [AllocationHistory.fresh, AllocationHistory.set] at hi
  split at hi
  · simp only [Option.some.injEq] at hi; subst hi; cases ho
  · exact ok i a r m k hi ho

theorem CellsOk.move {p : Program} {h : AllocationHistory} {src dst} (ok : CellsOk p h) : CellsOk p (h.move src dst) :=
  (ok.retire).set (fun a r m k hv => ok src a r m k hv)

theorem CellsOk.forget {p : Program} {h : AllocationHistory} (ok : CellsOk p h) : CellsOk p h.forgetContents := by
  intro i a r m k hi ho
  simp only [AllocationHistory.forgetContents] at hi
  cases hl : h.live i with
  | none => rw [hl] at hi; cases hi
  | some b => rw [hl] at hi; simp only [Option.map_some', Option.some.injEq] at hi; subst hi; cases ho

theorem CellsOk.afterEffect {p : Program} {h : AllocationHistory} (ok : CellsOk p h) (op : Effect) :
    CellsOk p (h.afterEffect op) := by
  cases op
  all_goals try cases ‹Bool›
  all_goals first
    | exact ok
    | exact ok.fresh
    | exact ok.retire
    | exact ok.move
    | exact ok.forget

theorem CellsOk.withObject {p : Program} {h : AllocationHistory} {slot obj} (ok : CellsOk p h)
    (ho : ∀ r m k, obj = .record r → r.cells[m]? = some (some (.symbol k)) → SizeMember p m) :
    CellsOk p (h.withObject slot obj) := by
  intro i a r m k hi hob
  simp only [AllocationHistory.withObject] at hi
  cases hl : h.live i with
  | none => rw [hl] at hi; cases hi
  | some b =>
    rw [hl] at hi; simp only [Option.map_some', Option.some.injEq] at hi
    split at hi
    · subst hi; simp only [Option.some.injEq] at hob; exact ho r m k hob
    · subst hi; exact ok i b r m k hl hob

theorem CellsOk.install {p : Program} {h : AllocationHistory} {slot obj} (ok : CellsOk p h)
    (ho : ∀ r m k, obj = .record r → r.cells[m]? = some (some (.symbol k)) → SizeMember p m) :
    CellsOk p (installObject h slot obj) :=
  CellsOk.withObject (slot := slot) ok ho

/-- An updated record's symbol cells: the written member, or a cell of the allocation's previous record. -/
theorem updatedCells_symbols {live : LiveAllocation} {layout record member value r}
    (hu : updatedCells live layout record member value = some r) {m k}
    (hc : r.cells[m]? = some (some (.symbol k))) :
    (m = member ∧ value = .symbol k) ∨ ∃ old, live.fields = some old ∧ old.cells[m]? = some (some (.symbol k)) := by
  unfold updatedCells at hu
  have setcase : ∀ (cells : List (Option CellValue)), r = ⟨record, cells.set member (some value)⟩ →
      (m = member ∧ value = .symbol k) ∨ cells[m]? = some (some (.symbol k)) := by
    intro cells e
    subst e
    simp only at hc
    rw [List.getElem?_set] at hc
    split at hc
    · rename_i e; subst e
      split at hc
      · simp only [Option.some.injEq] at hc; exact .inl ⟨rfl, hc⟩
      · cases hc
    · exact .inr hc
  split at hu
  · simp only [bind, pure, Option.bind_eq_some, Option.some.injEq] at hu
    obtain ⟨cells, rfl, e⟩ := hu
    rcases setcase _ e.symm with h1 | h2
    · exact .inl h1
    · rw [List.getElem?_replicate] at h2
      split at h2
      · exact Option.noConfusion (Option.some.inj h2)
      · cases h2
  · rename_i old hf
    simp only [bind, pure, Option.bind_eq_some, Option.some.injEq] at hu
    obtain ⟨_, _, cells, rfl, e⟩ := hu
    rcases setcase _ e.symm with h1 | h2
    · exact .inl h1
    · exact .inr ⟨old, hf, h2⟩

theorem CellsOk.install_updated {p : Program} {h : AllocationHistory} {slot live layout record member value r}
    (ok : CellsOk p h) (hl : h.live slot = some live) (hu : updatedCells live layout record member value = some r)
    (hv : ∀ k, value = .symbol k → SizeMember p member) : CellsOk p (installObject h slot (.record r)) := by
  apply ok.install
  intro r' m k e hc
  cases e
  rcases updatedCells_symbols hu hc with ⟨rfl, hval⟩ | ⟨old, hf, hold⟩
  · exact hv k hval
  · have : live.object = some (.record old) := by
      unfold LiveAllocation.fields at hf; split at hf <;> simp_all
    exact ok slot live old m k hl this hold

theorem checkedMember_facts {p : Program} {f : BlockValues} {slot record member live layout m}
    (h : checkedMember p f slot record member = some (live, layout, m)) :
    f.history.live slot = some live ∧ p.integerRecord = some layout ∧ layout.members[member]? = some m := by
  unfold checkedMember at h
  simp only [bind, Option.bind_eq_some, pure] at h
  obtain ⟨layout', hl, h⟩ := h
  split at h
  · simp only [Option.bind_eq_some] at h
    obtain ⟨live', hlv, _, _, _, _, _, _, _, _, m', hm, _, _, h⟩ := h
    simp only [Option.some.injEq, Prod.mk.injEq] at h
    obtain ⟨rfl, rfl, rfl⟩ := h
    exact ⟨hlv, hl, hm⟩
  · cases h

theorem CellsOk.of_storeRecord {p : Program} {f : BlockValues} {slot place id r} (ok : CellsOk p f.history)
    (h : storeRecord p f slot place id = some r) : CellsOk p (installObject f.history (writeBacking f.store slot) (.record r)) := by
  unfold storeRecord checkedRecord at h
  simp only [bind, Option.bind_eq_some, pure] at h
  obtain ⟨_, _, ⟨live, layout⟩, hcr, h⟩ := h
  obtain ⟨⟨live', layout', m⟩, hcm, hcr⟩ := hcr
  simp only [Option.bind_eq_some, Option.some.injEq, Prod.mk.injEq] at hcr
  obtain ⟨_, _, rfl, rfl⟩ := hcr
  obtain ⟨_, _, _, _, _, _, hu⟩ := h
  exact ok.install_updated (checkedMember_facts hcm).1 hu (fun _ e => by cases e)

theorem CellsOk.of_storePointer {p : Program} {f : BlockValues} {slot record member value r} (ok : CellsOk p f.history)
    (h : storePointerRecord p f slot record member value = some r) :
    CellsOk p (installObject f.history (writeBacking f.store slot) (.record r)) := by
  unfold storePointerRecord at h
  simp only [bind, Option.bind_eq_some] at h
  obtain ⟨_, _, ⟨live, layout, m⟩, hcm, _, _, hu⟩ := h
  exact ok.install_updated (checkedMember_facts hcm).1 hu (fun _ e => by cases e)

theorem CellsOk.of_storeDescriptor {p : Program} {f : BlockValues} {slot record member st r} (ok : CellsOk p f.history)
    (h : storeDescriptorRecord p f slot record member st = some r) :
    CellsOk p (installObject f.history (writeBacking f.store slot) (.record r)) := by
  unfold storeDescriptorRecord at h
  simp only [bind, Option.bind_eq_some] at h
  obtain ⟨_, _, ⟨live, layout, m⟩, hcm, _, _, hu⟩ := h
  exact ok.install_updated (checkedMember_facts hcm).1 hu (fun _ e => by cases e)

theorem CellsOk.of_storeFunction {p : Program} {f : BlockValues} {slot record member id r} (ok : CellsOk p f.history)
    (h : storeFunctionRecord p f slot record member id = some r) :
    CellsOk p (installObject f.history (writeBacking f.store slot) (.record r)) := by
  unfold storeFunctionRecord at h
  simp only [bind, Option.bind_eq_some] at h
  obtain ⟨_, _, ⟨live, layout, m⟩, hcm, _, _, hu⟩ := h
  exact ok.install_updated (checkedMember_facts hcm).1 hu (fun _ e => by cases e)

theorem CellsOk.of_storeValue {p : Program} {f : BlockValues} {slot record member v r k} (ok : CellsOk p f.history)
    (h : storeValueRecord p f slot record member v = some (r, k)) :
    CellsOk p (installObject f.history (writeBacking f.store slot) (.record r)) := by
  unfold storeValueRecord at h
  simp only [bind, Option.bind_eq_some, pure] at h
  obtain ⟨_, _, k', _, ⟨live, layout, m⟩, hcm, h⟩ := h
  obtain ⟨_, hsm, r', hu, h⟩ := h
  simp only [Option.some.injEq, Prod.mk.injEq] at h
  obtain ⟨rfl, rfl⟩ := h
  obtain ⟨hlv, hl, hm⟩ := checkedMember_facts hcm
  refine ok.install_updated hlv hu (fun _ _ => ?_)
  cases hk : m.kind with
  | int ty =>
    simp only [hk, guard] at hsm
    split at hsm
    · rename_i c
      simp only [Bool.and_eq_true, beq_iff_eq] at c
      exact ⟨layout, m, ty, hl, hm, hk, c.2⟩
    · cases hsm
  | _ => simp only [hk, guard] at hsm; cases hsm

theorem executionHistory_cellsOk {p : Program} {f : BlockValues} {op h'} (ok : CellsOk p f.history)
    (h : executionHistory p f op = some h') : CellsOk p h' := by
  cases op
  case storeRoot slot receiver field ty align rhs =>
    simp only [executionHistory, Option.map_eq_some'] at h
    obtain ⟨_, _, rfl⟩ := h
    exact ok.install (fun _ _ _ e => by cases e)
  case storeMember slot place rhs =>
    simp only [executionHistory, Option.map_eq_some'] at h
    obtain ⟨r, hr, rfl⟩ := h
    exact CellsOk.live_eq rfl (ok.of_storeRecord hr)
  case storePointer slot record member value =>
    simp only [executionHistory, Option.map_eq_some'] at h
    obtain ⟨r, hr, rfl⟩ := h
    exact ok.of_storePointer hr
  case storeDescriptor slot record member st =>
    simp only [executionHistory, Option.map_eq_some'] at h
    obtain ⟨r, hr, rfl⟩ := h
    exact ok.of_storeDescriptor hr
  case storeFunction slot record member id =>
    simp only [executionHistory, Option.map_eq_some'] at h
    obtain ⟨r, hr, rfl⟩ := h
    exact ok.of_storeFunction hr
  case storeValue slot record member v =>
    simp only [executionHistory, bind, Option.bind_eq_some, pure, Option.some.injEq] at h
    obtain ⟨⟨r, k⟩, hr, ⟨rel, inst, pend⟩, _, rfl⟩ := h
    have base : CellsOk p (storeHistory f.history (writeBacking f.store slot) member r) :=
      CellsOk.live_eq rfl (ok.of_storeValue hr)
    obtain ⟨rel', e⟩ := relateExtent_form p f.store (storeHistory f.history (writeBacking f.store slot) member r)
      (writeBacking f.store slot) record member k
    apply CellsOk.live_eq _ base
    simp only [e]
  case loadDescriptor =>
    simp only [executionHistory, bind, Option.bind_eq_some, pure, Option.some.injEq] at h
    obtain ⟨_, _, rfl⟩ := h; exact ok
  case loadValue =>
    simp only [executionHistory, bind, Option.bind_eq_some, pure, Option.some.injEq] at h
    obtain ⟨_, _, rfl⟩ := h; exact ok
  case destroy =>
    simp only [executionHistory, bind, Option.bind_eq_some, pure, Option.some.injEq] at h
    obtain ⟨_, _, rfl⟩ := h; exact ok.afterEffect _
  case destroySized =>
    simp only [executionHistory, bind, Option.bind_eq_some, pure, Option.some.injEq] at h
    obtain ⟨_, _, _, _, rfl⟩ := h; exact ok.afterEffect _
  case releaseSized =>
    simp only [executionHistory, bind, Option.bind_eq_some, pure, Option.some.injEq] at h
    obtain ⟨_, _, _, _, _, _, _, _, rfl⟩ := h; exact ok.afterEffect _
  case releaseMember =>
    simp only [executionHistory, bind, Option.bind_eq_some, pure, Option.some.injEq] at h
    obtain ⟨_, _, _, _, rfl⟩ := h; exact ok.afterEffect _
  all_goals (simp only [executionHistory, Option.some.injEq] at h; subst h; exact ok.afterEffect _)

theorem resourceTransition_cellsOk {p : Program} {f : BlockValues} {op s h'} (ok : CellsOk p f.history)
    (h : resourceTransition p f op = some (s, h')) : CellsOk p h' := by
  unfold resourceTransition at h
  simp only [bind, Option.bind_eq_some, pure, Option.some.injEq, Prod.mk.injEq] at h
  obtain ⟨_, _, h1, he, h2, hc, _, rfl⟩ := h
  have o1 := executionHistory_cellsOk ok he
  unfold copyTransition at hc
  split at hc
  · simp only [bind, Option.bind_eq_some, pure, Option.some.injEq] at hc
    obtain ⟨_, _, rfl⟩ := hc; exact o1
  · simp only [Option.some.injEq] at hc; subst hc; exact o1

theorem executeInstruction_cellsOk {p : Program} {frame f' : BlockValues} {op} (ok : CellsOk p frame.history)
    (h : executeInstruction p frame op = some f') : CellsOk p f'.history := by
  unfold executeInstruction at h
  simp only [bind, Option.bind_eq_some, pure, Option.some.injEq] at h
  obtain ⟨_, _, ⟨s, hh⟩, hrt, rfl⟩ := h
  exact resourceTransition_cellsOk ok hrt

theorem fold_cellsOk {p : Program} : ∀ (ops : List Effect) (fr f' : BlockValues), CellsOk p fr.history →
    ops.foldlM (fun (frame : BlockValues) op => executeInstruction p frame op) fr = some f' → CellsOk p f'.history
  | [], fr, f', ok, h => by simp only [List.foldlM, pure, Option.some.injEq] at h; subst h; exact ok
  | op :: ops, fr, f', ok, h => by
    simp only [List.foldlM, bind, Option.bind_eq_some] at h
    obtain ⟨f1, h1, h⟩ := h
    exact fold_cellsOk ops f1 f' (executeInstruction_cellsOk ok h1) h

theorem evaluateEffects_cellsOk {p : Program} {point : ExecutionPoint} {ops f} (ok : CellsOk p point.history)
    (h : evaluateEffects p point ops = some f) : CellsOk p f.history :=
  fold_cellsOk ops _ f ok (evaluateEffects_fold h)

theorem CellsOk.withPrefix {p : Program} {h : AllocationHistory} {b} (ok : CellsOk p h) : CellsOk p (h.withPrefix b) := ok
theorem CellsOk.withPending {p : Program} {h : AllocationHistory} {q} (ok : CellsOk p h) : CellsOk p (h.withPending q) := ok
theorem CellsOk.withRelated {p : Program} {h : AllocationHistory} {c r} (ok : CellsOk p h) :
    CellsOk p (h.withRelated c r) := ok

theorem kept_cells {p : Program} : ∀ (xs : List ((Nat × Slot) × Nat)) (cells : List (Option CellValue))
    (unchanged : List Nat) (fresh : List Slot),
    (∀ x ∈ xs, SizeMember p x.1.1) → (∀ m k, cells[m]? = some (some (.symbol k)) → SizeMember p m) →
    ∀ m k, (xs.foldl (fun cs (x : (Nat × Slot) × Nat) =>
      if unchanged.contains x.1.1 then cs else match fresh[x.2]? with
        | some k => cs.set x.1.1 (some (.symbol k))
        | none => cs) cells)[m]? = some (some (.symbol k)) → SizeMember p m
  | [], cells, _, _, _, hc => hc
  | x :: xs, cells, unchanged, fresh, hx, hc => by
    simp only [List.foldl_cons]
    apply kept_cells xs _ unchanged fresh (fun y hy => hx y (List.mem_cons_of_mem _ hy))
    intro m k hm
    split at hm
    · exact hc m k hm
    · split at hm
      · rw [List.getElem?_set] at hm
        split at hm
        · rename_i e; subst e; exact hx x (List.mem_cons_self ..)
        · exact hc m k hm
      · exact hc m k hm

theorem CellsOk.kept {p : Program} {h h' : AllocationHistory} {S cl e cur fr root object}
    (ok : CellsOk p h) (hroot : h.live e.root = some root) (hobj : root.fields = some object)
    (claims : claimsOk S object cur fr = true) (hk : h.keptHistory p S cl e cur fr = some h') : CellsOk p h' := by
  have spec := claimsOk_spec claims
  have robj : root.object = some (.record object) := by
    unfold LiveAllocation.fields at hobj; split at hobj <;> simp_all
  have old : ∀ m k, object.cells[m]? = some (some (.symbol k)) → SizeMember p m :=
    fun m k hm => ok e.root root object m k hroot robj hm
  have good : ∀ x ∈ S.entry.scalars.zipIdx, SizeMember p x.1.1 := by
    intro x hx
    have hj := List.mk_mem_zipIdx_iff_getElem?.mp (by simpa using hx)
    have hlen : x.2 < cur.length := by
      rw [spec.1]; exact (List.getElem?_eq_some_iff.mp hj).1
    obtain ⟨c, hc⟩ : ∃ c, cur[x.2]? = some c := ⟨cur[x.2], List.getElem?_eq_getElem hlen⟩
    exact old _ _ (spec.2.2 x.2 x.1 c hj hc)
  unfold AllocationHistory.keptHistory at hk
  simp only [bind, Option.bind_eq_some, hroot, hobj, Option.some.injEq] at hk
  obtain ⟨r0, hr0, w, hw, hk⟩ := hk
  cases hr0
  rw [hobj] at hw; cases hw
  have h1 := ok.withObject (slot := e.root) (obj := .record ⟨object.declaration, S.entry.scalars.zipIdx.foldl
    (fun cs (x : (Nat × Slot) × Nat) =>
      if cl.unchanged.contains x.1.1 then cs else match fr[x.2]? with
        | some k => cs.set x.1.1 (some (.symbol k))
        | none => cs) object.cells⟩)
    (fun r m k er hm => by
      cases er
      exact kept_cells _ object.cells cl.unchanged fr good old m k hm)
  split at hk
  · simp only [Option.bind_eq_some, pure, Option.some.injEq] at hk
    obtain ⟨_, _, rfl⟩ := hk
    exact ((h1.retire.fresh).withRelated).withPrefix
  · simp only [Option.bind_eq_some, pure, Option.some.injEq] at hk
    obtain ⟨_, _, rfl⟩ := hk
    exact h1.withPrefix
  · simp only [pure, Option.some.injEq] at hk; subst hk; exact h1.retire
  · simp only [pure, Option.some.injEq] at hk; subst hk; exact h1

theorem afterEdge_cellsOk {p : Program} {f : BlockValues} {t choices} (i : Nat) (ok : CellsOk p f.history)
    (ft : frameTargets p f t = some choices) : CellsOk p (f.history.afterEdge p i t) := by
  cases t
  case dispatch slot recv pr args cur fr test yes no =>
    simp only [frameTargets] at ft
    split at ft
    · rename_i adm
      obtain ⟨S, e, fs, rows, root, object, hS, he, _, _, hroot, hobj, claims, _, _⟩ := dispatchAdmitted_bridge adm
      simp only [AllocationHistory.afterEdge, AllocationHistory.dispatchHistory]
      cases hd : f.history.dispatchHistory? p i pr cur fr with
      | none => exact CellsOk.live_eq rfl ok
      | some h' =>
        simp only [Option.getD_some]
        apply CellsOk.live_eq (h := h') rfl
        unfold AllocationHistory.dispatchHistory? at hd
        simp only [bind, Option.bind_eq_some, hS, he] at hd
        obtain ⟨S', hS', cl, _, e', he', hd⟩ := hd
        cases hS'; cases he'
        split at hd
        · unfold AllocationHistory.consumedHistory at hd
          simp only [Option.some.injEq] at hd; subst hd
          split
          · exact ok.retire.retire
          · exact ok.retire
        · have claims' : claimsOk (withEntry S (childNullAt p f.history)) object cur fr = true := by
            rw [claimsOk_withEntry]; exact claims
          exact ok.kept hroot hobj claims' hd
    · cases ft
  case call recv pr args cur fr test yes no =>
    -- M1: the same history as a dispatch's, through the common application's admission facts
    simp only [frameTargets] at ft
    split at ft
    · rename_i adm
      unfold callAdmitted at adm
      split at adm
      · rename_i S hS
        simp only [Bool.and_eq_true] at adm
        obtain ⟨e, fs, rows, root, object, he, _, _, hroot, hobj, claims, _, _⟩ := applicationAdmitted_bridge adm.2
        simp only [AllocationHistory.afterEdge, AllocationHistory.dispatchHistory]
        cases hd : f.history.dispatchHistory? p i pr cur fr with
        | none => exact CellsOk.live_eq rfl ok
        | some h' =>
          simp only [Option.getD_some]
          apply CellsOk.live_eq (h := h') rfl
          unfold AllocationHistory.dispatchHistory? at hd
          simp only [bind, Option.bind_eq_some, hS, he] at hd
          obtain ⟨S', hS', cl, _, e', he', hd⟩ := hd
          cases hS'; cases he'
          split at hd
          · unfold AllocationHistory.consumedHistory at hd
            simp only [Option.some.injEq] at hd; subst hd
            split
            · exact ok.retire.retire
            · exact ok.retire
          · have claims' : claimsOk (withEntry S (childNullAt p f.history)) object cur fr = true := by
              rw [claimsOk_withEntry]; exact claims
            exact ok.kept hroot hobj claims' hd
      · cases adm
    · cases ft
  case callNullable recv pr args cur fr test yes no =>
    -- M1.2: from a null receiver the history is unchanged; from a live one, the common application's history
    simp only [frameTargets] at ft
    split at ft
    · rename_i adm
      unfold nullableCallAdmitted at adm
      split at adm
      · rename_i N hN
        simp only [Bool.and_eq_true, Bool.or_eq_true] at adm
        rcases adm.2 with hnull | hlive
        · obtain ⟨e, he, _, _, hnone⟩ := receiverNullAt_spec (nullApplication_receiverNull hnull)
          simp only [AllocationHistory.afterEdge, AllocationHistory.nullableCallHistory, hN, he, hnone,
            Option.isNone_none, if_true]
          exact ok
        · obtain ⟨e, fs, rows, root, object, he, _, _, hroot, hobj, claims, _, _⟩ := applicationAdmitted_bridge hlive
          simp only [AllocationHistory.afterEdge, AllocationHistory.nullableCallHistory, hN, he, hroot,
            Option.isNone_some, Bool.false_eq_true, if_false]
          cases hd : f.history.dispatchHistoryWith? p i N.live cur fr with
          | none => exact CellsOk.live_eq rfl ok
          | some h' =>
            simp only [Option.getD_some]
            apply CellsOk.live_eq (h := h') rfl
            unfold AllocationHistory.dispatchHistoryWith? at hd
            simp only [bind, Option.bind_eq_some, he] at hd
            obtain ⟨cl, _, e', he', hd⟩ := hd
            cases he'
            split at hd
            · unfold AllocationHistory.consumedHistory at hd
              simp only [Option.some.injEq] at hd; subst hd
              split
              · exact ok.retire.retire
              · exact ok.retire
            · have claims' : claimsOk (withEntry N.live (childNullAt p f.history)) object cur fr = true := by
                rw [claimsOk_withEntry]; exact claims
              exact ok.kept hroot hobj claims' hd
      · cases adm
    · cases ft
  all_goals (by_cases z : i = 0 <;> simp only [AllocationHistory.afterEdge, z, if_true, if_false])
  all_goals first
    | exact ok
    | exact ok.fresh
    | exact ok.retire.fresh
    | exact ok.retire
    | exact (ok.retire.fresh.withPending).withPrefix
    | (split <;> first | exact ok.retire | exact ok)

theorem frameSuccessors_cellsOk {p : Program} {q : ExecutionPoint} {f : BlockValues} {t ns q'}
    (ok : CellsOk p f.history) (h : frameSuccessors p q t f = some ns) (mem : q' ∈ ns) : CellsOk p q'.history := by
  unfold frameSuccessors at h
  simp only [bind, Option.bind_eq_some, pure, Option.some.injEq] at h
  obtain ⟨choices, hc, rfl⟩ := h
  obtain ⟨⟨n, i⟩, _, rfl⟩ := List.mem_map.mp mem
  exact afterEdge_cellsOk i ok hc

theorem allNextPoints_cellsOk {p : Program} {q q' : ExecutionPoint} {ns} (ok : CellsOk p q.history)
    (h : allNextPoints p q = some ns) (mem : q' ∈ ns) : CellsOk p q'.history := by
  unfold allNextPoints at h
  simp only [bind, Option.bind_eq_some] at h
  obtain ⟨b, _, f, hf, h⟩ := h
  exact frameSuccessors_cellsOk (evaluateEffects_cellsOk ok hf) h mem

theorem foldl_symbols {p : Program} : ∀ (xs : List (Nat × Slot)) (cells : List (Option CellValue)),
    (∀ x ∈ xs, SizeMember p x.1) → (∀ m k, cells[m]? = some (some (.symbol k)) → SizeMember p m) →
    ∀ m k, (xs.foldl (fun cs (x : Nat × Slot) => cs.set x.1 (some (.symbol x.2))) cells)[m]? = some (some (.symbol k)) →
      SizeMember p m
  | [], cells, _, hc => hc
  | x :: xs, cells, hx, hc => by
    simp only [List.foldl_cons]
    apply foldl_symbols xs _ (fun y hy => hx y (List.mem_cons_of_mem _ hy))
    intro m k hm
    rw [List.getElem?_set] at hm
    split at hm
    · rename_i e; subst e; exact hx x (List.mem_cons_self ..)
    · exact hc m k hm

theorem entryStarts_cellsOk {p : Program} {q : ExecutionPoint} (wf : entryComposes p = true) (start : q ∈ entryStarts p) :
    CellsOk p q.history := by
  unfold entryStarts at start
  split at start
  · rename_i e layout he hl
    have sizes := entryComposes_sizeMembers wf he hl
    have good : ∀ x ∈ e.scalars, SizeMember p x.1 := fun x hx => by
      obtain ⟨mm, ty, hm, hk, _, hb⟩ := sizes x hx
      exact ⟨layout, mm, ty, hl, hm, hk, hb⟩
    have root : ∀ r m k, (entryRoot e layout).object = some (.record r) → r.cells[m]? = some (some (.symbol k)) →
        SizeMember p m := by
      intro r m k hr hm
      simp only [entryRoot, Option.some.injEq, TypedObject.record.injEq] at hr
      subst hr
      apply foldl_symbols e.scalars _ good _ m k hm
      intro m' k' hm'
      split at hm'
      · rw [List.getElem?_set] at hm'
        split at hm'
        · split at hm' <;> simp only [Option.some.injEq, reduceCtorEq] at hm'
        · rw [List.getElem?_replicate] at hm'
          split at hm'
          · exact Option.noConfusion (Option.some.inj hm')
          · cases hm'
      · rw [List.getElem?_replicate] at hm'
        split at hm'
        · exact Option.noConfusion (Option.some.inj hm')
        · cases hm'
    have base : CellsOk p ⟨0, 0, fun i => if i = e.root then some (entryRoot e layout) else none, fun _ => none,
        fun _ => none, none, fun _ => none⟩ := by
      intro i a r m k hi ho hm
      simp only at hi
      split at hi
      · simp only [Option.some.injEq] at hi; subst hi; exact root r m k ho hm
      · cases hi
    split at start
    · simp only [List.mem_singleton] at start; subst start; exact base
    · split at start
      · simp only [List.mem_cons, List.mem_singleton, List.not_mem_nil, or_false] at start
        rcases start with rfl | rfl
        · intro i a r m k hi ho hm
          simp only at hi
          split at hi
          · simp only [Option.some.injEq] at hi; subst hi; cases ho
          · exact base i a r m k hi ho hm
        · exact base
      · simp only [List.mem_singleton] at start; subst start
        intro i a r m k hi ho hm
        simp only at hi
        split at hi
        · simp only [Option.some.injEq] at hi; subst hi; cases ho
        · exact base i a r m k hi ho hm
  · cases start

/-- The caller's points reachable from its entry starts. -/
inductive Reached (p : Program) : ExecutionPoint → Prop
  | start {q} : q ∈ entryStarts p → Reached p q
  | nullStart {q} : q ∈ nullRootStarts p → Reached p q
  | step {q q' ns} : Reached p q → allNextPoints p q = some ns → q' ∈ ns → Reached p q'

theorem Reached.cellsOk {p : Program} {q : ExecutionPoint} (wf : entryComposes p = true) (r : Reached p q) :
    CellsOk p q.history := by
  induction r with
  | start h => exact entryStarts_cellsOk wf h
  | nullStart h =>
    unfold nullRootStarts at h
    split at h
    · simp only [List.mem_singleton] at h; subst h
      intro i a r m k hi; cases hi
    · cases h
  | step _ hs mem ih => exact allNextPoints_cellsOk ih hs mem

theorem ty_bits {a b : CInt.Ty} (h : (a == b) = true) : a.bits = b.bits := by
  cases a; cases b
  have h' : (_ == _ && (_ == _ && _ == _)) = true := h
  simp only [Bool.and_eq_true, beq_iff_eq] at h'
  exact h'.2.1
theorem kind_int {t1 t2 : CInt.Ty} (h : (MemberKind.int t1 == MemberKind.int t2) = true) : (t1 == t2) = true := h
theorem member_kind {a b : RecordMember} (h : (a == b) = true) : (a.kind == b.kind) = true := by
  cases a; cases b
  have h' : (_ == _ && (_ == _ && _ == _)) = true := h
  simp only [Bool.and_eq_true] at h'
  exact h'.2.2
theorem list_beq_get {α} [BEq α] (l1 : List α) : ∀ (l2 : List α) (i : Nat) (x y : α), (l1 == l2) = true →
    l1[i]? = some x → l2[i]? = some y → (x == y) = true := by
  induction l1 with
  | nil => intro l2 i x y _ h1 _; cases h1
  | cons a as ih =>
    intro l2 i x y h h1 h2
    cases l2 with
    | nil => cases h
    | cons b bs =>
      have h' : (a == b && as == bs) = true := h
      simp only [Bool.and_eq_true] at h'
      cases i with
      | zero =>
        simp only [List.getElem?_cons_zero, Option.some.injEq] at h1 h2; subst h1 h2; exact h'.1
      | succ i =>
        simp only [List.getElem?_cons_succ] at h1 h2
        exact ih bs i x y h'.2 h1 h2

theorem dispatchAdmitted_layout {p : Program} {f : BlockValues} {slot recv pr args cur fr test}
    (ok : dispatchAdmitted p f slot recv pr args cur fr test = true) :
    ∃ S layout, p.dispatchTargets.lookup pr = some S ∧ p.integerRecord = some layout ∧
      (layout.members == S.layout.members) = true := by
  unfold dispatchAdmitted at ok
  split at ok
  case h_2 => cases ok
  rename_i S e layout I fs hS he hl hI hfs
  split at ok
  case h_2 => cases ok
  split at ok
  case h_2 => cases ok
  simp only [Bool.and_eq_true] at ok
  exact ⟨S, layout, hS, hl, ok.1.1.1.1.1.1.1.1.1.1.1.1.1.2⟩

/-- U2: at an admitted dispatch from a reachable caller state, the caller's and the provider's size widths agree. -/
theorem dispatch_sizeBits {p P : Program} {S : DispatchSummary} {F : BlockValues} {slot recv pr args cur fr test}
    (cells : CellsOk p F.history) (adm : dispatchAdmitted p F slot recv pr args cur fr test = true)
    (target : p.dispatchTargets.lookup pr = some S) (sum : summaryOf P = some S) (borrowed : P.receiver.isSome = true)
    (wfP : entryComposes P = true) (ne : S.entry.scalars ≠ []) : p.sizeBits = P.sizeBits := by
  obtain ⟨S1, e, fs, rows, root, object, hS1, he, _, _, hroot, hobj, claims, _, _⟩ := dispatchAdmitted_bridge adm
  obtain ⟨S2, layout, hS2, hl, hmem⟩ := dispatchAdmitted_layout adm
  rw [target] at hS1 hS2; cases hS1; cases hS2
  have spec := claimsOk_spec claims
  obtain ⟨x, hx⟩ : ∃ x, S.entry.scalars[0]? = some x := by
    cases hs : S.entry.scalars with
    | nil => exact absurd hs ne
    | cons y ys => exact ⟨y, rfl⟩
  have hc0 : 0 < cur.length := by rw [spec.1]; exact (List.getElem?_eq_some_iff.mp hx).1
  obtain ⟨c, hc⟩ : ∃ c, cur[0]? = some c := ⟨cur[0], List.getElem?_eq_getElem hc0⟩
  have cell := spec.2.2 0 x c hx hc
  have robj : root.object = some (.record object) := by
    unfold LiveAllocation.fields at hobj; split at hobj <;> simp_all
  obtain ⟨l1, mm, ty, hl1, hm, hk, hbits⟩ := cells e.root root object x.1 c hroot robj cell
  rw [hl] at hl1; cases hl1
  -- the provider's side: its summary's layout and entry, whose scalar members have its width
  obtain ⟨e', l', he', hl', alt⟩ := summaryOf_spec sum
  rcases alt with ⟨hn, _, _⟩ | ⟨_, _, ks, _, hSe⟩
  · rw [Option.isNone_iff_eq_none] at hn; rw [hn] at borrowed; cases borrowed
  · subst hSe
    have hxm : x ∈ e'.scalars := List.mem_of_getElem? hx
    obtain ⟨mm', ty', hm', hk', _, hbits'⟩ := entryComposes_sizeMembers wfP he' hl' x hxm
    have mb := list_beq_get _ _ _ _ _ hmem hm hm'
    have kb := member_kind mb
    rw [hk, hk'] at kb
    have tb := ty_bits (kind_int kb)
    rw [hbits, hbits', tb]


-- The caller is itself a well-formed decoded graph.
theorem decodeCaller_wf {source : String} {p : Program} (h : decodeCaller source = some p) : entryComposes p = true := by
  unfold decodeCaller at h
  simp only [bind, Option.bind_eq_some, pure, Option.some.injEq] at h
  obtain ⟨⟨callerLines, providers⟩, _, p0, hp0, targets, _, h⟩ := h
  obtain ⟨_, _, h⟩ := h
  subst h
  exact (decodeFunctionGraph_wf hp0).1

-- A fresh symbol is unbound in the dispatching state (`freshOk`'s first per-symbol conjunct).
theorem freshOk_empty {p : Program} {f : BlockValues} {fs : Slot} {cur fr : List Slot}
    (h : freshOk p f fs cur fr = true) : ∀ k ∈ fr, f.store[k]? = some .empty := by
  intro k hk
  unfold freshOk at h
  simp only [Bool.and_eq_true, List.all_eq_true] at h
  have := h.2 k hk
  simp only [Bool.and_eq_true, decide_eq_true_eq] at this
  exact this.1.1.1.1

/-- The closed L3 chain. A caller decoded with its embedded providers, at an admitted dispatch from a state it
reaches. For every applicable verified normal return of the dispatched provider: the instantiated successor is in
`out`, its path facts hold and every other slot keeps its value (`dispatch_summary_sound`); and every range binding
of the successor store holds (`dispatch_ranges_sound`). Each internal side condition is discharged: admission
(`dispatchAdmitted_bridge`, `freshOk_spec`, `freshOk_empty`), graph well-formedness (`decodeFunctionGraph_wf`,
`exportComposes_noExit`), layout identity (U1: `decodeFunctionGraph_layout`, `layoutMember_self`), width agreement
(U2: `Reached.cellsOk`, `dispatch_sizeBits`), positive literal extents (U3: `provider_returns_rangeOk`). The
premises left are semantic: the caller's facts and ranges hold (`hc`, `rangesC`) and the provider's return is
applicable (`hp`, `inst`). -/
theorem dispatch_closed_sound
    {source : String} {p : Program} {q : ExecutionPoint} {b : Block} {F : BlockValues}
    {slot recv pr : Nat} {argList : List Nat} {cur fr : List Slot} {test : Option (Cmp × Int)} {yes no : Nat}
    {out : List Fact} {S : DispatchSummary} {fs : Slot} {rows : List GraphArithmetic.Row} {envc : Nat → Int}
    (dec : decodeCaller source = some p) (reach : Reached p q) (hb : p.blocks[q.pc]? = some b)
    (hF : evaluateEffects p q b.ops = some F)
    (step : frameTargets p F (.dispatch slot recv pr argList cur fr test yes no) = some out)
    (target : p.dispatchTargets.lookup pr = some S)
    (hfs : p.factsSlot = some fs) (hrows : F.store[fs]? = some (.facts rows))
    (hc : GraphArithmetic.Holds rows envc) (rangesC : GraphArithmetic.Holds (rangeRows p F.store) envc) :
    ∃ src P, decodeFunctionGraph src = some P ∧ summaryOf P = some S ∧
      ∀ (q' : ExecutionPoint) (f : BlockValues) (r : (providerKind P).Evidence) (envp : Nat → Int)
        (rowsF : List GraphArithmetic.Row),
        P.receiver.isSome = true → q' ∈ entryStarts P → childNullIn P q'.store = childNullIn p F.store →
        Returns (providerKind P) P q' f r →
        closureFacts P f = rowsF → ExitPremises P f.store rowsF envp →
        (∀ (j : Nat) (x : Nat × Slot) (c : Slot), S.entry.scalars[j]? = some x → cur[j]? = some c →
          envp x.2 = GraphArithmetic.value (slotRow p c) envc) →
        ∃ cl ∈ S.classes, cl.value = outcomeInt _ r ∧ childOutcomeAt P f = some cl.child ∧
          ∃ st plain combo, classStore p F.store S cl fr = some st ∧
            (⟨dispatchTarget test cl.value yes no, st.set fs (.facts (rows ++ plain ++ combo))⟩ : Fact) ∈ out ∧
            GraphArithmetic.Holds (rows ++ plain ++ combo) (postEnv envc fr (postVals P S f envp)) ∧
            (∀ i, i ∉ fr → postEnv envc fr (postVals P S f envp) i = envc i) ∧
            GraphArithmetic.Holds (rangeRows p st) (postEnv envc fr (postVals P S f envp)) := by
  obtain ⟨src, P, hP, nonNull, hS⟩ := decodeCaller_target dec target
  refine ⟨src, P, hP, hS, fun q' f r envp rowsF borrowed start entryState ret hf hp inst => ?_⟩
  obtain ⟨cl, hcl, hval, hchild, st, plain, combo, hst, hmem, hholds, hframe⟩ :=
    dispatch_summary_sound step target hS borrowed (decodeFunctionGraph_wf hP).1 start entryState ret hfs hrows hc hf hp
      inst
  refine ⟨cl, hcl, hval, hchild, st, plain, combo, hst, hmem, hholds, hframe, ?_⟩
  -- the admission facts at the dispatch
  have adm : dispatchAdmitted p F slot recv pr argList cur fr test = true := by
    simp only [frameTargets] at step; split at step
    · assumption
    · cases step
  obtain ⟨S1, e, fs1, rows1, root, object, hS1, he, hfs1, hrows1, _, _, _, fok, _⟩ := dispatchAdmitted_bridge adm
  have spec := freshOk_spec fok hrows1
  -- the provider: its summary's entry, layout and width, its well-formedness
  have wfP := decodeFunctionGraph_wf hP
  obtain ⟨e', l, he', hl, alt⟩ := summaryOf_spec hS
  rcases alt with ⟨hn, _, _⟩ | ⟨_, _, ks, _, hSe⟩
  · rw [Option.isNone_iff_eq_none] at hn; rw [hn] at borrowed; cases borrowed
  have hdecl : P.entryRecord = some S.entry := by rw [hSe]; exact he'
  have hint : P.integerRecord = some l := hl
  have keep : S.consumes = false := by rw [hSe]; rfl
  have noExit : P.exitRecord = none := exportComposes_noExit wfP.2 he'
  -- U1
  have hlay : ∀ y ∈ S.entry.scalars, layoutMember l l y.1 = some y.1 := by
    intro y hy
    rw [hSe] at hy
    obtain ⟨mm, _, hm, _⟩ := entryComposes_sizeMembers wfP.1 he' hl y hy
    exact layoutMember_self (decodeFunctionGraph_layout hP l hl) (List.getElem?_eq_some_iff.mp hm).1
  -- U2
  have cells : CellsOk p F.history := evaluateEffects_cellsOk (reach.cellsOk (decodeCaller_wf dec)) hF
  have bitsEq : S.entry.scalars ≠ [] → p.sizeBits = P.sizeBits :=
    dispatch_sizeBits cells adm target hS borrowed wfP.1
  -- U3
  have rangeOk : RangeOk P f.store := provider_returns_rangeOk wfP.1 he' hl noExit start ret
  -- provider acceptance at this return
  have adm' := (summary_covers hS borrowed start ret).1
  exact dispatch_ranges_sound hst he keep spec.1 (freshOk_empty fok) spec.2.2.1 rangesC hdecl noExit hint hlay adm'
    hchild hf hp bitsEq rangeOk


-- Every program decodeCallerAt yields is a decoded function graph with targets attached.
-- M1.2 (the one authorized historical statement change): a decoded caller differs from its flat base in its
-- dispatch, direct and nullable targets only.
theorem decodeCallerAt_base {d : Nat} {src : String} {p : Program} (h : decodeCallerAt d src = some p) :
    ∃ src0 p0, decodeFunctionGraph src0 = some p0 ∧
      ∃ ts ds ns, p = {p0 with dispatchTargets := ts, directTargets := ds, nullableTargets := ns} := by
  cases d with
  | zero => exact ⟨src, p, h, p.dispatchTargets, p.directTargets, p.nullableTargets, by cases p; rfl⟩
  | succ d =>
    unfold decodeCallerAt at h
    simp only [bind, Option.bind_eq_some, pure, Option.some.injEq] at h
    obtain ⟨⟨callerLines, providers⟩, _, p0, hp0, targets, _, h⟩ := h
    obtain ⟨_, _, h⟩ := h
    exact ⟨_, p0, hp0, _, _, _, h.symm⟩

-- The historical statement, preserved as the non-nullable specialization.
theorem decodeCallerAt_base_nonNullable {d : Nat} {src : String} {p : Program} (h : decodeCallerAt d src = some p)
    (nn : p.nullableTargets = []) :
    ∃ src0 p0, decodeFunctionGraph src0 = some p0 ∧
      ∃ ts ds, p = {p0 with dispatchTargets := ts, directTargets := ds} := by
  obtain ⟨src0, p0, hp0, ts, ds, ns, rfl⟩ := decodeCallerAt_base h
  have h0 := decodeFunctionGraph_nullable hp0
  simp only at nn
  subst nn
  refine ⟨src0, p0, hp0, ts, ds, ?_⟩
  cases p0
  simp only at h0
  subst h0
  rfl

theorem decodeCallerAt_wf {d : Nat} {src : String} {p : Program} (h : decodeCallerAt d src = some p) :
    entryComposes p = true ∧ exportComposes p = true := by
  obtain ⟨_, p0, hp0, ts, ds, ns, rfl⟩ := decodeCallerAt_base h
  have w := decodeFunctionGraph_wf hp0
  exact w

theorem decodeCallerAt_layout {d : Nat} {src : String} {p : Program} (h : decodeCallerAt d src = some p) :
    LayoutOk p := by
  obtain ⟨_, p0, hp0, ts, ds, ns, rfl⟩ := decodeCallerAt_base h
  have w := decodeFunctionGraph_layout hp0
  exact w

-- One level down: every target of a program decoded at depth d+1 is the summary of a program decoded at depth d.
theorem decodeCallerAt_target {d : Nat} {src : String} {p : Program} {pr : Nat} {S : DispatchSummary}
    (h : decodeCallerAt (d + 1) src = some p) (t : p.dispatchTargets.lookup pr = some S) :
    ∃ src' P, decodeCallerAt d src' = some P ∧ P.entryRootNullable = false ∧ summaryOf P = some S := by
  unfold decodeCallerAt at h
  simp only [bind, Option.bind_eq_some, pure, Option.some.injEq] at h
  obtain ⟨⟨callerLines, providers⟩, _, p0, _, targets, ht, h⟩ := h
  obtain ⟨_, _, h⟩ := h
  subst h
  have mem := lookup_mem t
  obtain ⟨⟨id, v⟩, hx, hv⟩ := List.mem_filterMap.mp mem
  obtain ⟨⟨id', flag, ls⟩, _, g⟩ := mapM_option_mem ht (id, v) hx
  simp only [Option.bind_eq_some] at g
  obtain ⟨P, hP, g⟩ := g
  split at g
  · -- a nullable provider is recorded as `Sum.inr`, never in dispatchTargets
    simp only [guard, pure, Option.bind_eq_some] at g
    split at g
    · obtain ⟨_, _, N, _, g⟩ := g
      simp only [Option.some.injEq, Prod.mk.injEq] at g
      obtain ⟨_, rfl⟩ := g
      simp at hv
    · simp at g
  · rename_i nn
    simp only [Option.bind_eq_some, pure, Option.some.injEq] at g
    obtain ⟨S', hS', g⟩ := g
    simp only [Prod.mk.injEq] at g
    obtain ⟨rfl, rfl⟩ := g
    simp only [Sum.getLeft?_inl, Option.map_some', Option.some.injEq, Prod.mk.injEq] at hv
    obtain ⟨rfl, rfl⟩ := hv
    exact ⟨_, P, hP, by simpa using nn, hS'⟩


-- M1: the summary soundness of a direct call: the common application, reached through callAdmitted.
theorem call_summary_sound
    {p P : Program} {S : DispatchSummary} {F : BlockValues} {recv pr : Nat} {argList : List Nat}
    {cur fr : List Slot} {test : Option (Cmp × Int)} {yes no : Nat} {out : List Fact}
    {q : ExecutionPoint} {f : BlockValues} {r : (providerKind P).Evidence} {envc envp : Nat → Int}
    {rowsF rows : List GraphArithmetic.Row} {fs : Slot}
    (step : frameTargets p F (.call recv pr argList cur fr test yes no) = some out)
    (target : p.dispatchTargets.lookup pr = some S)
    (sum : summaryOf P = some S) (borrowed : P.receiver.isSome = true) (wfP : entryComposes P = true)
    (start : q ∈ entryStarts P) (entryState : childNullIn P q.store = childNullIn p F.store)
    (ret : Returns (providerKind P) P q f r)
    (hfs : p.factsSlot = some fs) (hrows : F.store[fs]? = some (.facts rows))
    (hc : GraphArithmetic.Holds rows envc)
    (hf : closureFacts P f = rowsF) (hp : ExitPremises P f.store rowsF envp)
    (inst : ∀ (j : Nat) (x : Nat × Slot) (c : Slot), S.entry.scalars[j]? = some x → cur[j]? = some c →
      envp x.2 = GraphArithmetic.value (slotRow p c) envc) :
    ∃ cl ∈ S.classes, cl.value = outcomeInt _ r ∧ childOutcomeAt P f = some cl.child ∧
      ∃ st plain combo, classStore p F.store S cl fr = some st ∧
        (⟨dispatchTarget test cl.value yes no, st.set fs (.facts (rows ++ plain ++ combo))⟩ : Fact) ∈ out ∧
        GraphArithmetic.Holds (rows ++ plain ++ combo) (postEnv envc fr (postVals P S f envp)) ∧
        ∀ i, i ∉ fr → postEnv envc fr (postVals P S f envp) i = envc i := by
  simp only [frameTargets] at step
  split at step
  · rename_i adm
    unfold callAdmitted at adm
    rw [target] at adm
    simp only [Bool.and_eq_true] at adm
    simp only [successors] at step
    split at step
    · exact application_summary_sound adm.2 step target sum borrowed wfP start entryState ret hfs hrows hc hf hp inst
    · cases step
  · cases step

theorem callAdmitted_application {p : Program} {f : BlockValues} {recv pr args cur fr test}
    (ok : callAdmitted p f recv pr args cur fr test = true) :
    ∃ S, p.dispatchTargets.lookup pr = some S ∧ directResolves p pr = true ∧
      applicationAdmitted p f S recv args cur fr test = true := by
  unfold callAdmitted at ok
  split at ok
  · rename_i S hS
    simp only [Bool.and_eq_true] at ok
    exact ⟨S, hS, ok.1, ok.2⟩
  · cases ok

theorem applicationAdmitted_layout {p : Program} {f : BlockValues} {S : DispatchSummary} {recv args cur fr test}
    (ok : applicationAdmitted p f S recv args cur fr test = true) :
    ∃ layout, p.integerRecord = some layout ∧ (layout.members == S.layout.members) = true := by
  unfold applicationAdmitted at ok
  split at ok
  case h_2 => cases ok
  rename_i e layout fs he hl hfs
  split at ok
  case h_2 => cases ok
  split at ok
  case h_2 => cases ok
  simp only [Bool.and_eq_true] at ok
  exact ⟨layout, hl, by simp_all⟩
theorem application_sizeBits {p P : Program} {S : DispatchSummary} {F : BlockValues} {recv args cur fr test}
    (cells : CellsOk p F.history) (adm : applicationAdmitted p F S recv args cur fr test = true)
    (sum : summaryOf P = some S) (borrowed : P.receiver.isSome = true)
    (wfP : entryComposes P = true) (ne : S.entry.scalars ≠ []) : p.sizeBits = P.sizeBits := by
  obtain ⟨e, fs, rows, root, object, he, _, _, hroot, hobj, claims, _, _⟩ := applicationAdmitted_bridge adm
  obtain ⟨layout, hl, hmem⟩ := applicationAdmitted_layout adm
  have spec := claimsOk_spec claims
  obtain ⟨x, hx⟩ : ∃ x, S.entry.scalars[0]? = some x := by
    cases hs : S.entry.scalars with
    | nil => exact absurd hs ne
    | cons y ys => exact ⟨y, rfl⟩
  have hc0 : 0 < cur.length := by rw [spec.1]; exact (List.getElem?_eq_some_iff.mp hx).1
  obtain ⟨c, hc⟩ : ∃ c, cur[0]? = some c := ⟨cur[0], List.getElem?_eq_getElem hc0⟩
  have cell := spec.2.2 0 x c hx hc
  have robj : root.object = some (.record object) := by
    unfold LiveAllocation.fields at hobj; split at hobj <;> simp_all
  obtain ⟨l1, mm, ty, hl1, hm, hk, hbits⟩ := cells e.root root object x.1 c hroot robj cell
  rw [hl] at hl1; cases hl1
  -- the provider's side: its summary's layout and entry, whose scalar members have its width
  obtain ⟨e', l', he', hl', alt⟩ := summaryOf_spec sum
  rcases alt with ⟨hn, _, _⟩ | ⟨_, _, ks, _, hSe⟩
  · rw [Option.isNone_iff_eq_none] at hn; rw [hn] at borrowed; cases borrowed
  · subst hSe
    have hxm : x ∈ e'.scalars := List.mem_of_getElem? hx
    obtain ⟨mm', ty', hm', hk', _, hbits'⟩ := entryComposes_sizeMembers wfP he' hl' x hxm
    have mb := list_beq_get _ _ _ _ _ hmem hm hm'
    have kb := member_kind mb
    rw [hk, hk'] at kb
    have tb := ty_bits (kind_int kb)
    rw [hbits, hbits', tb]



theorem call_decoded_sound
    {d : Nat} {source : String} {p : Program} {F : BlockValues} {recv pr : Nat} {argList : List Nat}
    {cur fr : List Slot} {test : Option (Cmp × Int)} {yes no : Nat} {out : List Fact} {S : DispatchSummary}
    {fs : Slot} {rows : List GraphArithmetic.Row} {envc : Nat → Int}
    (dec : decodeCallerAt (d + 1) source = some p)
    (step : frameTargets p F (.call recv pr argList cur fr test yes no) = some out)
    (target : p.dispatchTargets.lookup pr = some S)
    (hfs : p.factsSlot = some fs) (hrows : F.store[fs]? = some (.facts rows))
    (hc : GraphArithmetic.Holds rows envc) :
    ∃ src P, decodeCallerAt d src = some P ∧ summaryOf P = some S ∧
      ∀ (q : ExecutionPoint) (f : BlockValues) (r : (providerKind P).Evidence) (envp : Nat → Int)
        (rowsF : List GraphArithmetic.Row),
        P.receiver.isSome = true → q ∈ entryStarts P → childNullIn P q.store = childNullIn p F.store →
        Returns (providerKind P) P q f r →
        closureFacts P f = rowsF → ExitPremises P f.store rowsF envp →
        (∀ (j : Nat) (x : Nat × Slot) (c : Slot), S.entry.scalars[j]? = some x → cur[j]? = some c →
          envp x.2 = GraphArithmetic.value (slotRow p c) envc) →
        ∃ cl ∈ S.classes, cl.value = outcomeInt _ r ∧ childOutcomeAt P f = some cl.child ∧
          ∃ st plain combo, classStore p F.store S cl fr = some st ∧
            (⟨dispatchTarget test cl.value yes no, st.set fs (.facts (rows ++ plain ++ combo))⟩ : Fact) ∈ out ∧
            GraphArithmetic.Holds (rows ++ plain ++ combo) (postEnv envc fr (postVals P S f envp)) ∧
            ∀ i, i ∉ fr → postEnv envc fr (postVals P S f envp) i = envc i := by
  obtain ⟨src, P, hP, _, hS⟩ := decodeCallerAt_target dec target
  exact ⟨src, P, hP, hS, fun q f r envp rowsF borrowed start entryState ret hf hp inst =>
    call_summary_sound step target hS borrowed (decodeCallerAt_wf hP).1 start entryState ret hfs hrows hc hf hp
      inst⟩



theorem call_closed_sound
    {d : Nat} {source : String} {p : Program} {q : ExecutionPoint} {b : Block} {F : BlockValues}
    {recv pr : Nat} {argList : List Nat} {cur fr : List Slot} {test : Option (Cmp × Int)} {yes no : Nat}
    {out : List Fact} {S : DispatchSummary} {fs : Slot} {rows : List GraphArithmetic.Row} {envc : Nat → Int}
    (dec : decodeCallerAt (d + 1) source = some p) (reach : Reached p q) (hb : p.blocks[q.pc]? = some b)
    (hF : evaluateEffects p q b.ops = some F)
    (step : frameTargets p F (.call recv pr argList cur fr test yes no) = some out)
    (target : p.dispatchTargets.lookup pr = some S)
    (hfs : p.factsSlot = some fs) (hrows : F.store[fs]? = some (.facts rows))
    (hc : GraphArithmetic.Holds rows envc) (rangesC : GraphArithmetic.Holds (rangeRows p F.store) envc) :
    ∃ src P, decodeCallerAt d src = some P ∧ summaryOf P = some S ∧
      ∀ (q' : ExecutionPoint) (f : BlockValues) (r : (providerKind P).Evidence) (envp : Nat → Int)
        (rowsF : List GraphArithmetic.Row),
        P.receiver.isSome = true → q' ∈ entryStarts P → childNullIn P q'.store = childNullIn p F.store →
        Returns (providerKind P) P q' f r →
        closureFacts P f = rowsF → ExitPremises P f.store rowsF envp →
        (∀ (j : Nat) (x : Nat × Slot) (c : Slot), S.entry.scalars[j]? = some x → cur[j]? = some c →
          envp x.2 = GraphArithmetic.value (slotRow p c) envc) →
        ∃ cl ∈ S.classes, cl.value = outcomeInt _ r ∧ childOutcomeAt P f = some cl.child ∧
          ∃ st plain combo, classStore p F.store S cl fr = some st ∧
            (⟨dispatchTarget test cl.value yes no, st.set fs (.facts (rows ++ plain ++ combo))⟩ : Fact) ∈ out ∧
            GraphArithmetic.Holds (rows ++ plain ++ combo) (postEnv envc fr (postVals P S f envp)) ∧
            (∀ i, i ∉ fr → postEnv envc fr (postVals P S f envp) i = envc i) ∧
            GraphArithmetic.Holds (rangeRows p st) (postEnv envc fr (postVals P S f envp)) := by
  obtain ⟨src, P, hP, nonNull, hS⟩ := decodeCallerAt_target dec target
  refine ⟨src, P, hP, hS, fun q' f r envp rowsF borrowed start entryState ret hf hp inst => ?_⟩
  obtain ⟨cl, hcl, hval, hchild, st, plain, combo, hst, hmem, hholds, hframe⟩ :=
    call_summary_sound step target hS borrowed (decodeCallerAt_wf hP).1 start entryState ret hfs hrows hc hf hp
      inst
  refine ⟨cl, hcl, hval, hchild, st, plain, combo, hst, hmem, hholds, hframe, ?_⟩
  -- the admission facts at the dispatch
  have cadm : callAdmitted p F recv pr argList cur fr test = true := by
    simp only [frameTargets] at step; split at step
    · assumption
    · cases step
  obtain ⟨S1, hS1, _, adm⟩ := callAdmitted_application cadm
  rw [target] at hS1; cases hS1
  obtain ⟨e, fs1, rows1, root, object, he, hfs1, hrows1, _, _, _, fok, _⟩ := applicationAdmitted_bridge adm
  have spec := freshOk_spec fok hrows1
  -- the provider: its summary's entry, layout and width, its well-formedness
  have wfP := decodeCallerAt_wf hP
  obtain ⟨e', l, he', hl, alt⟩ := summaryOf_spec hS
  rcases alt with ⟨hn, _, _⟩ | ⟨_, _, ks, _, hSe⟩
  · rw [Option.isNone_iff_eq_none] at hn; rw [hn] at borrowed; cases borrowed
  have hdecl : P.entryRecord = some S.entry := by rw [hSe]; exact he'
  have hint : P.integerRecord = some l := hl
  have keep : S.consumes = false := by rw [hSe]; rfl
  have noExit : P.exitRecord = none := exportComposes_noExit wfP.2 he'
  -- U1
  have hlay : ∀ y ∈ S.entry.scalars, layoutMember l l y.1 = some y.1 := by
    intro y hy
    rw [hSe] at hy
    obtain ⟨mm, _, hm, _⟩ := entryComposes_sizeMembers wfP.1 he' hl y hy
    exact layoutMember_self (decodeCallerAt_layout hP l hl) (List.getElem?_eq_some_iff.mp hm).1
  -- U2
  have cells : CellsOk p F.history := evaluateEffects_cellsOk (reach.cellsOk ((decodeCallerAt_wf dec).1)) hF
  have bitsEq : S.entry.scalars ≠ [] → p.sizeBits = P.sizeBits :=
    application_sizeBits cells adm hS borrowed wfP.1
  -- U3
  have rangeOk : RangeOk P f.store := provider_returns_rangeOk wfP.1 he' hl noExit start ret
  -- provider acceptance at this return
  have adm' := (summary_covers hS borrowed start ret).1
  exact dispatch_ranges_sound hst he keep spec.1 (freshOk_empty fok) spec.2.2.1 rangesC hdecl noExit hint hlay adm'
    hchild hf hp bitsEq rangeOk



theorem dispatch_decoded_nested_sound
    {d : Nat} {source : String} {p : Program} {F : BlockValues} {slot recv pr : Nat} {argList : List Nat}
    {cur fr : List Slot} {test : Option (Cmp × Int)} {yes no : Nat} {out : List Fact} {S : DispatchSummary}
    {fs : Slot} {rows : List GraphArithmetic.Row} {envc : Nat → Int}
    (dec : decodeCallerAt (d + 1) source = some p)
    (step : frameTargets p F (.dispatch slot recv pr argList cur fr test yes no) = some out)
    (target : p.dispatchTargets.lookup pr = some S)
    (hfs : p.factsSlot = some fs) (hrows : F.store[fs]? = some (.facts rows))
    (hc : GraphArithmetic.Holds rows envc) :
    ∃ src P, decodeCallerAt d src = some P ∧ summaryOf P = some S ∧
      ∀ (q : ExecutionPoint) (f : BlockValues) (r : (providerKind P).Evidence) (envp : Nat → Int)
        (rowsF : List GraphArithmetic.Row),
        P.receiver.isSome = true → q ∈ entryStarts P → childNullIn P q.store = childNullIn p F.store →
        Returns (providerKind P) P q f r →
        closureFacts P f = rowsF → ExitPremises P f.store rowsF envp →
        (∀ (j : Nat) (x : Nat × Slot) (c : Slot), S.entry.scalars[j]? = some x → cur[j]? = some c →
          envp x.2 = GraphArithmetic.value (slotRow p c) envc) →
        ∃ cl ∈ S.classes, cl.value = outcomeInt _ r ∧ childOutcomeAt P f = some cl.child ∧
          ∃ st plain combo, classStore p F.store S cl fr = some st ∧
            (⟨dispatchTarget test cl.value yes no, st.set fs (.facts (rows ++ plain ++ combo))⟩ : Fact) ∈ out ∧
            GraphArithmetic.Holds (rows ++ plain ++ combo) (postEnv envc fr (postVals P S f envp)) ∧
            ∀ i, i ∉ fr → postEnv envc fr (postVals P S f envp) i = envc i := by
  obtain ⟨src, P, hP, _, hS⟩ := decodeCallerAt_target dec target
  exact ⟨src, P, hP, hS, fun q f r envp rowsF borrowed start entryState ret hf hp inst =>
    dispatch_summary_sound step target hS borrowed (decodeCallerAt_wf hP).1 start entryState ret hfs hrows hc hf hp
      inst⟩



theorem dispatch_closed_nested_sound
    {d : Nat} {source : String} {p : Program} {q : ExecutionPoint} {b : Block} {F : BlockValues}
    {slot recv pr : Nat} {argList : List Nat} {cur fr : List Slot} {test : Option (Cmp × Int)} {yes no : Nat}
    {out : List Fact} {S : DispatchSummary} {fs : Slot} {rows : List GraphArithmetic.Row} {envc : Nat → Int}
    (dec : decodeCallerAt (d + 1) source = some p) (reach : Reached p q) (hb : p.blocks[q.pc]? = some b)
    (hF : evaluateEffects p q b.ops = some F)
    (step : frameTargets p F (.dispatch slot recv pr argList cur fr test yes no) = some out)
    (target : p.dispatchTargets.lookup pr = some S)
    (hfs : p.factsSlot = some fs) (hrows : F.store[fs]? = some (.facts rows))
    (hc : GraphArithmetic.Holds rows envc) (rangesC : GraphArithmetic.Holds (rangeRows p F.store) envc) :
    ∃ src P, decodeCallerAt d src = some P ∧ summaryOf P = some S ∧
      ∀ (q' : ExecutionPoint) (f : BlockValues) (r : (providerKind P).Evidence) (envp : Nat → Int)
        (rowsF : List GraphArithmetic.Row),
        P.receiver.isSome = true → q' ∈ entryStarts P → childNullIn P q'.store = childNullIn p F.store →
        Returns (providerKind P) P q' f r →
        closureFacts P f = rowsF → ExitPremises P f.store rowsF envp →
        (∀ (j : Nat) (x : Nat × Slot) (c : Slot), S.entry.scalars[j]? = some x → cur[j]? = some c →
          envp x.2 = GraphArithmetic.value (slotRow p c) envc) →
        ∃ cl ∈ S.classes, cl.value = outcomeInt _ r ∧ childOutcomeAt P f = some cl.child ∧
          ∃ st plain combo, classStore p F.store S cl fr = some st ∧
            (⟨dispatchTarget test cl.value yes no, st.set fs (.facts (rows ++ plain ++ combo))⟩ : Fact) ∈ out ∧
            GraphArithmetic.Holds (rows ++ plain ++ combo) (postEnv envc fr (postVals P S f envp)) ∧
            (∀ i, i ∉ fr → postEnv envc fr (postVals P S f envp) i = envc i) ∧
            GraphArithmetic.Holds (rangeRows p st) (postEnv envc fr (postVals P S f envp)) := by
  obtain ⟨src, P, hP, nonNull, hS⟩ := decodeCallerAt_target dec target
  refine ⟨src, P, hP, hS, fun q' f r envp rowsF borrowed start entryState ret hf hp inst => ?_⟩
  obtain ⟨cl, hcl, hval, hchild, st, plain, combo, hst, hmem, hholds, hframe⟩ :=
    dispatch_summary_sound step target hS borrowed (decodeCallerAt_wf hP).1 start entryState ret hfs hrows hc hf hp
      inst
  refine ⟨cl, hcl, hval, hchild, st, plain, combo, hst, hmem, hholds, hframe, ?_⟩
  -- the admission facts at the dispatch
  have adm : dispatchAdmitted p F slot recv pr argList cur fr test = true := by
    simp only [frameTargets] at step; split at step
    · assumption
    · cases step
  obtain ⟨S1, e, fs1, rows1, root, object, hS1, he, hfs1, hrows1, _, _, _, fok, _⟩ := dispatchAdmitted_bridge adm
  have spec := freshOk_spec fok hrows1
  -- the provider: its summary's entry, layout and width, its well-formedness
  have wfP := decodeCallerAt_wf hP
  obtain ⟨e', l, he', hl, alt⟩ := summaryOf_spec hS
  rcases alt with ⟨hn, _, _⟩ | ⟨_, _, ks, _, hSe⟩
  · rw [Option.isNone_iff_eq_none] at hn; rw [hn] at borrowed; cases borrowed
  have hdecl : P.entryRecord = some S.entry := by rw [hSe]; exact he'
  have hint : P.integerRecord = some l := hl
  have keep : S.consumes = false := by rw [hSe]; rfl
  have noExit : P.exitRecord = none := exportComposes_noExit wfP.2 he'
  -- U1
  have hlay : ∀ y ∈ S.entry.scalars, layoutMember l l y.1 = some y.1 := by
    intro y hy
    rw [hSe] at hy
    obtain ⟨mm, _, hm, _⟩ := entryComposes_sizeMembers wfP.1 he' hl y hy
    exact layoutMember_self (decodeCallerAt_layout hP l hl) (List.getElem?_eq_some_iff.mp hm).1
  -- U2
  have cells : CellsOk p F.history := evaluateEffects_cellsOk (reach.cellsOk ((decodeCallerAt_wf dec).1)) hF
  have bitsEq : S.entry.scalars ≠ [] → p.sizeBits = P.sizeBits :=
    dispatch_sizeBits cells adm target hS borrowed wfP.1
  -- U3
  have rangeOk : RangeOk P f.store := provider_returns_rangeOk wfP.1 he' hl noExit start ret
  -- provider acceptance at this return
  have adm' := (summary_covers hS borrowed start ret).1
  exact dispatch_ranges_sound hst he keep spec.1 (freshOk_empty fok) spec.2.2.1 rangesC hdecl noExit hint hlay adm'
    hchild hf hp bitsEq rangeOk





/-! M1.1: flat-decoder preservation. On a flat caller text (the legacy form: `provider N` blocks without nested
blocks, `end_provider` exactly, no direct targets; the decidable `flatForm`), the nested decoder is the legacy
decoder: `decodeCallerNested_flat`. `flatForm` also checks, per embedded text, that splitting it at line feeds and
joining it again gives it back (`flatChild`): core Lean has no `String.splitOn`/`intercalate` round-trip lemma, so
the round trip is checked, not assumed. -/

def headerLine (l : String) : Bool := match l.splitOn " " with
  | ["provider", _] | ["provider", _, "direct"] | ["end_provider"] => true
  | _ => false

def flatLines : List String → Bool → Bool
  | [], inBlock => !inBlock
  | l :: ls, false => match l.splitOn " " with
    | ["provider", _] => flatLines ls true
    | ["provider", _, "direct"] => false
    | ["end_provider"] => false
    | _ => flatLines ls false
  | l :: ls, true =>
    if l == "end_provider" then (l.splitOn " " == ["end_provider"]) && flatLines ls false
    else !headerLine l && flatLines ls true

def tagFlat (x : Nat × List String) : Nat × Bool × List String := (x.1, false, x.2)

theorem split_agree : ∀ (ls : List String) (st : Option Nat) (cur rest : List String)
    (ps : List (Nat × List String)), flatLines ls st.isSome = true →
    splitEmbedded ls (if st.isSome then 1 else 0) (st.map (·, false)) cur rest (ps.map tagFlat) =
      (decodeCaller.go ls st cur rest ps).map (fun r => (r.1, r.2.map tagFlat))
  | [], none, _, _, _, _ => by simp [splitEmbedded, decodeCaller.go]
  | [], some _, _, _, _, h => by simp [flatLines] at h
  | l :: ls, none, cur, rest, ps, h => by
    have ih := fun st cur rest ps (hf : flatLines ls (Option.isSome st) = true) => split_agree ls st cur rest ps hf
    simp only [Option.isSome_none, flatLines] at h
    show splitEmbedded (l :: ls) 0 none cur rest (ps.map tagFlat) =
      (decodeCaller.go (l :: ls) none cur rest ps).map (fun r => (r.1, r.2.map tagFlat))
    split at h
    · rename_i n hw
      have e1 : decodeCaller.go (l :: ls) none cur rest ps =
          n.toNat?.bind fun k => decodeCaller.go ls (some k) [] rest ps := by
        simp only [decodeCaller.go, hw]; rfl
      have e2 : splitEmbedded (l :: ls) 0 none cur rest (ps.map tagFlat) =
          n.toNat?.bind fun k => splitEmbedded ls 1 (some (k, false)) [] rest (ps.map tagFlat) := by
        simp only [splitEmbedded, hw]; rfl
      rw [e1, e2]
      cases n.toNat? with
      | none => rfl
      | some k => simpa using ih (some k) [] rest ps h
    · simp at h
    · simp at h
    · rename_i hw1 hw2 hw3
      have e1 : decodeCaller.go (l :: ls) none cur rest ps = decodeCaller.go ls none [] (rest ++ [l]) ps := by
        simp only [decodeCaller.go]
        try (split <;> simp_all)
      have e2 : splitEmbedded (l :: ls) 0 none cur rest (ps.map tagFlat) =
          splitEmbedded ls 0 none [] (rest ++ [l]) (ps.map tagFlat) := by
        simp only [splitEmbedded]
        try (split <;> simp_all)
      rw [e1, e2]
      simpa using ih none [] (rest ++ [l]) ps h
  | l :: ls, some id, cur, rest, ps, h => by
    have ih := fun st cur rest ps (hf : flatLines ls (Option.isSome st) = true) => split_agree ls st cur rest ps hf
    simp only [Option.isSome_some, flatLines] at h
    show splitEmbedded (l :: ls) 1 (some (id, false)) cur rest (ps.map tagFlat) =
      (decodeCaller.go (l :: ls) (some id) cur rest ps).map (fun r => (r.1, r.2.map tagFlat))
    split at h
    · rename_i he
      simp only [Bool.and_eq_true, beq_iff_eq] at h
      obtain ⟨hw, hf⟩ := h
      have e1 : decodeCaller.go (l :: ls) (some id) cur rest ps = decodeCaller.go ls none [] rest (ps ++ [(id, cur)]) := by
        simp [decodeCaller.go, he]
      have e2 : splitEmbedded (l :: ls) 1 (some (id, false)) cur rest (ps.map tagFlat) =
          splitEmbedded ls 0 none [] rest ((ps ++ [(id, cur)]).map tagFlat) := by
        simp only [splitEmbedded, hw]
        simp [tagFlat]
      rw [e1, e2]
      simpa using ih none [] rest (ps ++ [(id, cur)]) hf
    · rename_i he
      simp only [Bool.and_eq_true, Bool.not_eq_true'] at h
      obtain ⟨hh, hf⟩ := h
      have e1 : decodeCaller.go (l :: ls) (some id) cur rest ps = decodeCaller.go ls (some id) (cur ++ [l]) rest ps := by
        simp [decodeCaller.go, he]
      have e2 : splitEmbedded (l :: ls) 1 (some (id, false)) cur rest (ps.map tagFlat) =
          splitEmbedded ls 1 (some (id, false)) (cur ++ [l]) rest (ps.map tagFlat) := by
        simp only [headerLine] at hh
        simp only [splitEmbedded]
        try (split <;> first | (simp_all; done) | (rename_i hx; exact absurd ‹(id, false) = _›.symm (hx id).1))
      rw [e1, e2]
      simpa using ih (some id) (cur ++ [l]) rest ps hf


def noHeaderLines (ls : List String) : Bool := ls.all (!headerLine ·)

theorem split_noHeaders : ∀ (ls rest : List String) (ps : List (Nat × Bool × List String)),
    noHeaderLines ls = true → splitEmbedded ls 0 none [] rest ps = some (rest ++ ls, ps)
  | [], _, _, _ => by simp [splitEmbedded]
  | l :: ls, rest, ps, h => by
    simp only [noHeaderLines, List.all_cons, Bool.and_eq_true, Bool.not_eq_true'] at h
    obtain ⟨hl, hr⟩ := h
    have e : splitEmbedded (l :: ls) 0 none [] rest ps = splitEmbedded ls 0 none [] (rest ++ [l]) ps := by
      simp only [headerLine] at hl
      simp only [splitEmbedded]
      try (split <;> first | (simp_all; done) | skip)
    rw [e, split_noHeaders ls (rest ++ [l]) ps hr]
    simp

def flatChild (t : String) : Bool :=
  noHeaderLines (t.splitOn "\n") && "\n".intercalate (t.splitOn "\n") == t

theorem decodeCallerAt_flatChild
    {d : Nat} {t : String} (h : flatChild t = true) : decodeCallerAt (d + 1) t = decodeFunctionGraph t := by
  simp only [flatChild, Bool.and_eq_true, beq_iff_eq] at h
  obtain ⟨hn, hr⟩ := h
  unfold decodeCallerAt
  rw [split_noHeaders _ [] [] hn]
  simp only [List.nil_append, hr, bind, Option.bind]
  cases hp : decodeFunctionGraph t with
  | none => rfl
  | some p =>
    obtain ⟨h1, h2⟩ := decodeFunctionGraph_targets hp
    have h3 := decodeFunctionGraph_nullable hp
    simp only [List.mapM, List.mapM.loop, List.reverse_nil, List.map_nil, List.eraseDups, List.length_nil,
      if_true, guard, pure, failure]
    cases p
    simp_all [List.eraseDups.loop]

def flatForm (source : String) : Bool :=
  flatLines (source.splitOn "\n") false && providersFirst (source.splitOn "\n") [false] &&
    match decodeCaller.go (source.splitOn "\n") none [] [] [] with
    | some (_, ps) => ps.all fun x => flatChild ("\n".intercalate x.2)
    | none => true

theorem mapM_flat
    {d : Nat} : ∀ (ps : List (Nat × List String)), ps.all (fun x => flatChild ("\n".intercalate x.2)) = true →
    (ps.map tagFlat).mapM (fun (x : Nat × Bool × List String) => do
        let P ← decodeCallerAt (d + 1) ("\n".intercalate x.2.2)
        guard !P.entryRootNullable
        return (x.1, ← summaryOf P)) =
      ps.mapM (fun (x : Nat × List String) => do
        let P ← decodeFunctionGraph ("\n".intercalate x.2)
        guard !P.entryRootNullable
        return (x.1, ← summaryOf P))
  | [], _ => rfl
  | x :: ps, h => by
    simp only [List.all_cons, Bool.and_eq_true] at h
    simp only [List.map_cons, List.mapM_cons, tagFlat, decodeCallerAt_flatChild h.1]
    rw [mapM_flat ps h.2]

-- M1.2: the same agreement for the decoder's step, which records a nullable provider as `Sum.inr` (refused for a
-- flat child: no `direct` header) and every other as `Sum.inl` (the flat map, injected).
theorem mapM_flat_nullable
    {d : Nat} : ∀ (ps : List (Nat × List String)), ps.all (fun x => flatChild ("\n".intercalate x.2)) = true →
    (ps.map tagFlat).mapM (fun (x : Nat × Bool × List String) => do
        let P ← decodeCallerAt (d + 1) ("\n".intercalate x.2.2)
        if P.entryRootNullable then
          guard x.2.1
          return (x.1, (Sum.inr (← nullableSummaryOf P) : DispatchSummary ⊕ NullableSummary))
        else return (x.1, (Sum.inl (← summaryOf P) : DispatchSummary ⊕ NullableSummary))) =
      (ps.mapM (fun (x : Nat × List String) => do
        let P ← decodeFunctionGraph ("\n".intercalate x.2)
        guard !P.entryRootNullable
        return (x.1, ← summaryOf P))).map
        (List.map fun (y : Nat × DispatchSummary) => (y.1, (Sum.inl y.2 : DispatchSummary ⊕ NullableSummary)))
  | [], _ => rfl
  | x :: ps, h => by
    simp only [List.all_cons, Bool.and_eq_true] at h
    simp only [List.map_cons, List.mapM_cons, tagFlat, decodeCallerAt_flatChild h.1]
    rw [mapM_flat_nullable ps h.2]
    cases hp : decodeFunctionGraph ("\n".intercalate x.2) with
    | none => simp [hp]
    | some P =>
      cases hn : P.entryRootNullable
      · cases hs : summaryOf P <;> cases hm : ps.mapM (fun (x : Nat × List String) => do
            let P ← decodeFunctionGraph ("\n".intercalate x.2)
            guard !P.entryRootNullable
            return (x.1, ← summaryOf P)) <;> simp [hp, hn, hs, hm, guard]
      · simp [hp, hn, guard, failure]

theorem filter_tagFlat : ∀ (ps : List (Nat × List String)),
    (ps.map tagFlat).filter (fun x => x.snd.fst) = []
  | [] => rfl
  | _ :: ps => filter_tagFlat ps

theorem decodeCallerNested_flat
    {source : String} (flat : flatForm source = true) (contract : inputContract source = true)
    (count : embeddedCount source ≤ 16) : decodeCallerNested source = decodeCaller source := by
  simp only [flatForm, Bool.and_eq_true] at flat
  obtain ⟨⟨hl, hfirst⟩, hc⟩ := flat
  have agree := split_agree (source.splitOn "\n") none [] [] [] hl
  simp only [Option.isSome_none, Option.map_none, List.map_nil] at agree
  have hguard : (inputContract source && decide (embeddedCount source ≤ 16) &&
      providersFirst (source.splitOn "\n") [false]) = true := by
    rw [contract, decide_eq_true count, hfirst]; rfl
  unfold decodeCallerNested decodeCaller decodeCallerAt
  simp only [hguard, guard, if_true, pure, Option.some_bind, Bind.bind]
  rw [show splitEmbedded (source.splitOn "\n") 0 none [] [] [] = _ from agree]
  cases hg : decodeCaller.go (source.splitOn "\n") none [] [] [] with
  | none => rfl
  | some r =>
    obtain ⟨callerLines, ps⟩ := r
    rw [hg] at hc
    simp only at hc
    simp only [Option.map_some', Option.some_bind]
    cases hp : decodeFunctionGraph ("\n".intercalate callerLines) with
    | none => simp
    | some p =>
      simp only [Option.some_bind]
      have e := mapM_flat_nullable (d := 1) ps hc
      simp only [Bind.bind, pure, guard] at e
      rw [e]
      obtain ⟨h1, h2⟩ := decodeFunctionGraph_targets hp
      have h3 := decodeFunctionGraph_nullable hp
      have hf : List.map (fun x => x.fst) (List.filter (fun x => x.snd.fst) (List.map tagFlat ps)) = [] := by
        rw [filter_tagFlat]; rfl
      rw [Option.bind_map]
      congr 1
      funext targets
      simp only [hf, Function.comp_def, List.map_map, List.filterMap_map, Sum.getLeft?_inl, Sum.getRight?_inl,
        Option.map_some', Option.map_none', List.filterMap_some, List.length_map]
      cases p
      simp only [List.filterMap_eq_nil_iff.mpr (fun _ _ => rfl)]
      simp_all

/-! ### M1.2: nullable direct application — soundness (integrated from N0) -/

theorem nullableSummaryOf_spec {P : Program} {N : NullableSummary} (h : nullableSummaryOf P = some N) :
    P.entryRootNullable = true ∧ P.receiver.isSome = true ∧ summaryOf P = some N.live ∧
    (nullRootStarts P).all (nullRootInvocation P (P.blocks.length + 1)) = true ∧ N.nullValues ≠ [] ∧
    ∃ outs, (nullRootStarts P).mapM (returnOutcomes P (P.blocks.length + 1)) = some outs ∧
      N.nullValues = dedupKeys (outs.flatten.map (·.2)) := by
  unfold nullableSummaryOf at h
  split at h
  case isFalse => cases h
  rename_i g
  simp only [Bool.and_eq_true] at g
  split at h
  · rename_i live outs hl ho
    dsimp only at h
    split at h
    · cases h
    · rename_i ne
      simp only [Option.some.injEq] at h
      subst h
      refine ⟨g.1.1, g.1.2, hl, g.2, ?_, outs, ho, rfl⟩
      intro hn; apply ne; simpa [List.map_flatten] using hn
  · cases h

-- Null-return outcome coverage (independently of the frame): every normal return of the provider's null alternative
-- has its value among the summarized null values.
theorem nullable_null_coverage {P : Program} {N : NullableSummary} {q : ExecutionPoint} {f : BlockValues}
    {r : (providerKind P).Evidence} (sum : nullableSummaryOf P = some N) (start : q ∈ nullRootStarts P)
    (ret : Returns (providerKind P) P q f r) : outcomeInt _ r ∈ N.nullValues := by
  obtain ⟨_, _, _, _, _, outs, houts, hvals⟩ := nullableSummaryOf_spec sum
  obtain ⟨o, ho, mo⟩ := mapM_option_some_of_mem houts q start
  have hm := returnOutcomes_complete ho ret
  rw [hvals]
  exact mem_dedupKeys (List.mem_map.mpr ⟨_, List.mem_flatten.mpr ⟨o, mo, hm⟩, rfl⟩)

-- The provider's null alternative premises nothing (no live allocation, no pending operation) and every
-- null-receiver normal return retains nothing (`vacant`).
theorem nullable_null_return_vacant {P : Program} {N : NullableSummary} {q : ExecutionPoint} {f : BlockValues}
    {r : (providerKind P).Evidence} (sum : nullableSummaryOf P = some N) (start : q ∈ nullRootStarts P)
    (ret : Returns (providerKind P) P q f r) :
    f.store.all vacant = true ∧ (∀ i, q.history.live i = none) ∧ q.history.pending = none := by
  obtain ⟨_, _, _, all, _⟩ := nullableSummaryOf_spec sum
  refine ⟨?_, nullRootStarts_premise_nothing start⟩
  have ok := List.all_eq_true.mp all q start
  rcases nullRootInvocation_sound ok with ⟨hv, path⟩ | ⟨hv, path⟩
  · have hk : providerKind P = .void := by simp [providerKind, hv]
    revert r; rw [hk]; intro r ret; exact path.returns ret
  · have hk : providerKind P = .scalar := by simp [providerKind, hv]
    revert r; rw [hk]; intro r ret; exact path.returns ret

theorem applicationAdmitted_live {p f S recv args cur fr test}
    (h : applicationAdmitted p f S recv args cur fr test = true) :
    ∃ e root, p.entryRecord = some e ∧ f.history.live e.root = some root := by
  obtain ⟨e, _, _, root, _, he, _, _, hroot, _⟩ := applicationAdmitted_bridge h
  exact ⟨e, root, he, hroot⟩

-- Exclusivity: the null-receiver and the live-receiver applications never both hold.
theorem null_excludes_live {p f N S recv args cur fr test}
    (h : nullApplicationAdmitted p f N recv args fr test = true) :
    applicationAdmitted p f S recv args cur fr test = false := by
  obtain ⟨e, he, _, _, hnone⟩ := receiverNullAt_spec (nullApplication_receiverNull h)
  cases ha : applicationAdmitted p f S recv args cur fr test
  · rfl
  · obtain ⟨e', root, he', hroot⟩ := applicationAdmitted_live ha
    rw [he] at he'; cases he'
    rw [hnone] at hroot; cases hroot

theorem dispatchAdmitted_live {p f slot recv pr args cur fr test}
    (h : dispatchAdmitted p f slot recv pr args cur fr test = true) :
    ∃ e root, p.entryRecord = some e ∧ f.history.live e.root = some root := by
  obtain ⟨_, e, _, _, root, _, _, he, _, _, hroot, _⟩ := dispatchAdmitted_bridge h
  exact ⟨e, root, he, hroot⟩

-- Indirect dispatch through a null receiver stays refused.
theorem null_receiver_no_dispatch {p f slot recv pr args cur fr test} (h : receiverNullAt p f recv = true) :
    dispatchAdmitted p f slot recv pr args cur fr test = false := by
  obtain ⟨e, he, _, _, hnone⟩ := receiverNullAt_spec h
  cases hd : dispatchAdmitted p f slot recv pr args cur fr test
  · rfl
  · obtain ⟨e', root, he', hroot⟩ := dispatchAdmitted_live hd
    rw [he] at he'; cases he'
    rw [hnone] at hroot; cases hroot

theorem applicationAdmitted_ready {p f S recv args cur fr test}
    (h : applicationAdmitted p f S recv args cur fr test = true) : receiverReady p f = true := by
  unfold applicationAdmitted at h
  split at h
  · split at h
    · split at h
      · simp only [Bool.and_eq_true] at h
        exact h.1.1.1.1.1.1.1.1.1.1.1.1.2
      · cases h
    · cases h
  · cases h

theorem receiverReady_bytes {p f e} (h : receiverReady p f = true) (he : p.entryRecord = some e) :
    ∃ a k n, f.store[e.root]? = some (.bytes (some a) k n) := by
  unfold receiverReady at h
  rw [he] at h
  cases hl : p.integerRecord with
  | none => simp [hl] at h
  | some layout =>
    simp only [hl] at h
    cases hs : f.store[e.root]? with
    | none => simp [hs] at h
    | some b =>
      cases b with
      | bytes a k n =>
        cases a with
        | none => simp [hs] at h
        | some a => exact ⟨a, k, n, rfl⟩
      | _ => simp [hs] at h

-- Null-receiver frame (independent of coverage): every successor carries the caller's store unchanged (bindings,
-- resources, path facts), one per summarized null value.
theorem callNullable_null_frame {p : Program} {N : NullableSummary} {F : BlockValues} {recv pr : Nat}
    {args : List Nat} {cur fr : List Slot} {test : Option (Cmp × Int)} {yes no : Nat} {out : List Fact}
    (step : frameTargets p F (.callNullable recv pr args cur fr test yes no) = some out)
    (target : p.nullableTargets.lookup pr = some N) (isNull : receiverNullAt p F recv = true) :
    out = nullCallStores F.store N test yes no ∧ ∀ x ∈ out, x.store = F.store := by
  obtain ⟨e, he, hroot, hnull, _⟩ := receiverNullAt_spec isNull
  simp only [frameTargets] at step
  split at step
  case isFalse => cases step
  simp only [successors] at step
  unfold nullableSuccessors at step
  simp only [target, bind, Option.bind, he, Option.any_some, hroot, beq_self_eq_true, hnull, Bool.and_self,
    if_true] at step
  split at step
  · cases step
  · simp only [Option.some.injEq] at step
    subst step
    refine ⟨rfl, ?_⟩
    intro x hx
    simp only [nullCallStores] at hx
    obtain ⟨v, _, rfl⟩ := List.mem_map.mp hx
    rfl

-- The caller's history after a null-receiver outcome is unchanged.
theorem callNullable_null_history {p : Program} {N : NullableSummary} {F : BlockValues} {recv pr o : Nat}
    {args : List Nat} {cur fr : List Slot} {test : Option (Cmp × Int)} {yes no : Nat}
    (target : p.nullableTargets.lookup pr = some N) (isNull : receiverNullAt p F recv = true) :
    F.history.afterEdge p o (.callNullable recv pr args cur fr test yes no) = F.history := by
  obtain ⟨e, he, _, _, hnone⟩ := receiverNullAt_spec isNull
  simp [AllocationHistory.afterEdge, AllocationHistory.nullableCallHistory, target, he, hnone]

-- Null-receiver soundness: every normal return of the provider's null alternative is applied (its routed successor
-- is a successor), the caller's abstract state (store, path facts, history) is unchanged, and the provider premised
-- nothing and retains nothing.
theorem callNullable_null_sound {p P : Program} {N : NullableSummary} {F : BlockValues} {recv pr o : Nat}
    {args : List Nat} {cur fr : List Slot} {test : Option (Cmp × Int)} {yes no : Nat} {out : List Fact}
    {q : ExecutionPoint} {f : BlockValues} {r : (providerKind P).Evidence}
    (step : frameTargets p F (.callNullable recv pr args cur fr test yes no) = some out)
    (target : p.nullableTargets.lookup pr = some N) (sum : nullableSummaryOf P = some N)
    (isNull : receiverNullAt p F recv = true)
    (start : q ∈ nullRootStarts P) (ret : Returns (providerKind P) P q f r) :
    (⟨dispatchTarget test (outcomeInt _ r) yes no, F.store⟩ : Fact) ∈ out ∧ (∀ x ∈ out, x.store = F.store) ∧
    F.history.afterEdge p o (.callNullable recv pr args cur fr test yes no) = F.history ∧
    f.store.all vacant = true ∧ (∀ i, q.history.live i = none) ∧ q.history.pending = none := by
  obtain ⟨hout, hframe⟩ := callNullable_null_frame step target isNull
  refine ⟨?_, hframe, callNullable_null_history target isNull, nullable_null_return_vacant sum start ret⟩
  rw [hout]
  exact List.mem_map.mpr ⟨_, nullable_null_coverage sum start ret, rfl⟩

-- The live case's admission: the common application of the live summary (the null application is excluded).
theorem callNullable_live_admitted {p : Program} {N : NullableSummary} {F : BlockValues} {recv pr : Nat}
    {args : List Nat} {cur fr : List Slot} {test : Option (Cmp × Int)} {yes no : Nat} {out : List Fact}
    (step : frameTargets p F (.callNullable recv pr args cur fr test yes no) = some out)
    (target : p.nullableTargets.lookup pr = some N) (isLive : receiverNullAt p F recv = false) :
    applicationAdmitted p F N.live recv args cur fr test = true ∧
      nullableSuccessors p F.store recv pr cur fr test yes no = some out := by
  simp only [frameTargets] at step
  split at step
  case isFalse => cases step
  rename_i adm
  unfold nullableCallAdmitted at adm
  rw [target] at adm
  simp only [Bool.and_eq_true, Bool.or_eq_true] at adm
  refine ⟨?_, by simpa only [successors] using step⟩
  rcases adm.2 with h | h
  · rw [nullApplication_receiverNull h] at isLive; cases isLive
  · exact h

-- Live-receiver soundness: exactly call_summary_sound's conclusion for the live summary, through the existing
-- common application (`dispatch_summary_core`).
theorem callNullable_live_sound
    {p P : Program} {N : NullableSummary} {F : BlockValues} {recv pr : Nat} {argList : List Nat}
    {cur fr : List Slot} {test : Option (Cmp × Int)} {yes no : Nat} {out : List Fact}
    {q : ExecutionPoint} {f : BlockValues} {r : (providerKind P).Evidence} {envc envp : Nat → Int}
    {rowsF rows : List GraphArithmetic.Row} {fs : Slot}
    (step : frameTargets p F (.callNullable recv pr argList cur fr test yes no) = some out)
    (target : p.nullableTargets.lookup pr = some N) (sum : nullableSummaryOf P = some N)
    (isLive : receiverNullAt p F recv = false) (wfP : entryComposes P = true)
    (start : q ∈ entryStarts P) (entryState : childNullIn P q.store = childNullIn p F.store)
    (ret : Returns (providerKind P) P q f r)
    (hfs : p.factsSlot = some fs) (hrows : F.store[fs]? = some (.facts rows))
    (hc : GraphArithmetic.Holds rows envc)
    (hf : closureFacts P f = rowsF) (hp : ExitPremises P f.store rowsF envp)
    (inst : ∀ (j : Nat) (x : Nat × Slot) (c : Slot), N.live.entry.scalars[j]? = some x → cur[j]? = some c →
      envp x.2 = GraphArithmetic.value (slotRow p c) envc) :
    ∃ cl ∈ N.live.classes, cl.value = outcomeInt _ r ∧ childOutcomeAt P f = some cl.child ∧
      ∃ st plain combo, classStore p F.store N.live cl fr = some st ∧
        (⟨dispatchTarget test cl.value yes no, st.set fs (.facts (rows ++ plain ++ combo))⟩ : Fact) ∈ out ∧
        GraphArithmetic.Holds (rows ++ plain ++ combo) (postEnv envc fr (postVals P N.live f envp)) ∧
        ∀ i, i ∉ fr → postEnv envc fr (postVals P N.live f envp) i = envc i := by
  obtain ⟨_, borrowed, hsum, _⟩ := nullableSummaryOf_spec sum
  obtain ⟨adm, step⟩ := callNullable_live_admitted step target isLive
  obtain ⟨e, fs', rows', root, object, he, hfs', hrows', hroot, hobj, claims, fresh, _⟩ :=
    applicationAdmitted_bridge adm
  rw [hfs] at hfs'; cases hfs'
  rw [hrows] at hrows'; cases hrows'
  obtain ⟨nd, disj, freshWF, free⟩ := freshOk_spec fresh hrows
  have pslots : ∀ x ∈ N.live.entry.scalars, x.2 < P.slots.length ∧ P.literals.lookup x.2 = none :=
    entryComposes_scalars wfP (summary_declarations hsum).1
  have notNull : ((p.entryRecord.any (·.root == recv)) && F.store[recv]? == some .null) = false := by
    obtain ⟨a, k, n, hb⟩ := receiverReady_bytes (applicationAdmitted_ready adm) he
    rw [he]
    simp only [Option.any_some]
    cases hr : (e.root == recv)
    · simp
    · simp only [beq_iff_eq] at hr
      subst hr
      simp [hb]
  unfold nullableSuccessors at step
  simp only [target, bind, Option.bind, notNull, Bool.false_eq_true, if_false] at step
  split at step
  · unfold dispatchStoresWith at step
    simp only [hfs, bind, Option.bind, hrows] at step
    split at step
    · cases step
    · exact dispatch_summary_core hsum borrowed start ret entryState step nd disj free freshWF
        (claims_sameCur claims) pslots hc hf hp inst
  · cases step

-- One level down, for nullable targets (the companion of decodeCallerAt_target): every nullable target of a program
-- decoded at depth d+1 is the nullable summary of a program decoded at depth d, and a direct target.
theorem decodeCallerAt_nullableTarget {d : Nat} {src : String} {p : Program} {pr : Nat} {N : NullableSummary}
    (h : decodeCallerAt (d + 1) src = some p) (t : p.nullableTargets.lookup pr = some N) :
    ∃ src' P, decodeCallerAt d src' = some P ∧ P.entryRootNullable = true ∧ nullableSummaryOf P = some N ∧
      pr ∈ p.directTargets := by
  unfold decodeCallerAt at h
  simp only [bind, Option.bind_eq_some, pure, Option.some.injEq] at h
  obtain ⟨⟨callerLines, providers⟩, _, p0, _, targets, ht, h⟩ := h
  obtain ⟨_, _, h⟩ := h
  subst h
  have mem := lookup_mem t
  obtain ⟨⟨id, v⟩, hx, hv⟩ := List.mem_filterMap.mp mem
  obtain ⟨⟨id', flag, ls⟩, hprov, g⟩ := mapM_option_mem ht (id, v) hx
  simp only [Option.bind_eq_some] at g
  obtain ⟨P, hP, g⟩ := g
  split at g
  · rename_i nn
    simp only [guard, pure, Option.bind_eq_some] at g
    split at g
    · rename_i hd
      obtain ⟨_, _, N', hN', g⟩ := g
      simp only [Option.some.injEq, Prod.mk.injEq] at g
      obtain ⟨rfl, rfl⟩ := g
      simp only [Sum.getRight?_inr, Option.map_some', Option.some.injEq, Prod.mk.injEq] at hv
      obtain ⟨rfl, rfl⟩ := hv
      refine ⟨_, P, hP, nn, hN', ?_⟩
      exact List.mem_map.mpr ⟨(id', flag, ls), List.mem_filter.mpr ⟨hprov, by simpa using hd⟩, rfl⟩
    · simp at g
  · simp only [Option.bind_eq_some, pure, Option.some.injEq] at g
    obtain ⟨S', _, g⟩ := g
    simp only [Prod.mk.injEq] at g
    obtain ⟨_, rfl⟩ := g
    simp at hv

-- The decoded and closed form (as call_decoded_sound / call_closed_sound): the call's nullable target is the
-- nullable summary of a program decoded one level down; from a null receiver every null-start return is applied
-- with the caller's abstract state unchanged; from a live receiver the live summary's classes apply, the range
-- facts holding after the call.
theorem callNullable_closed_sound
    {d : Nat} {source : String} {p : Program} {q : ExecutionPoint} {b : Block} {F : BlockValues}
    {recv pr o : Nat} {argList : List Nat} {cur fr : List Slot} {test : Option (Cmp × Int)} {yes no : Nat}
    {out : List Fact} {N : NullableSummary} {fs : Slot} {rows : List GraphArithmetic.Row} {envc : Nat → Int}
    (dec : decodeCallerAt (d + 1) source = some p) (reach : Reached p q) (hb : p.blocks[q.pc]? = some b)
    (hF : evaluateEffects p q b.ops = some F)
    (step : frameTargets p F (.callNullable recv pr argList cur fr test yes no) = some out)
    (target : p.nullableTargets.lookup pr = some N)
    (hfs : p.factsSlot = some fs) (hrows : F.store[fs]? = some (.facts rows))
    (hc : GraphArithmetic.Holds rows envc) (rangesC : GraphArithmetic.Holds (rangeRows p F.store) envc) :
    ∃ src P, decodeCallerAt d src = some P ∧ nullableSummaryOf P = some N ∧ pr ∈ p.directTargets ∧
      (receiverNullAt p F recv = true →
        ∀ (q' : ExecutionPoint) (f : BlockValues) (r : (providerKind P).Evidence),
          q' ∈ nullRootStarts P → Returns (providerKind P) P q' f r →
          (⟨dispatchTarget test (outcomeInt _ r) yes no, F.store⟩ : Fact) ∈ out ∧ (∀ x ∈ out, x.store = F.store) ∧
          F.history.afterEdge p o (.callNullable recv pr argList cur fr test yes no) = F.history ∧
          f.store.all vacant = true) ∧
      (receiverNullAt p F recv = false →
        ∀ (q' : ExecutionPoint) (f : BlockValues) (r : (providerKind P).Evidence) (envp : Nat → Int)
          (rowsF : List GraphArithmetic.Row),
          q' ∈ entryStarts P → childNullIn P q'.store = childNullIn p F.store →
          Returns (providerKind P) P q' f r →
          closureFacts P f = rowsF → ExitPremises P f.store rowsF envp →
          (∀ (j : Nat) (x : Nat × Slot) (c : Slot), N.live.entry.scalars[j]? = some x → cur[j]? = some c →
            envp x.2 = GraphArithmetic.value (slotRow p c) envc) →
          ∃ cl ∈ N.live.classes, cl.value = outcomeInt _ r ∧ childOutcomeAt P f = some cl.child ∧
            ∃ st plain combo, classStore p F.store N.live cl fr = some st ∧
              (⟨dispatchTarget test cl.value yes no, st.set fs (.facts (rows ++ plain ++ combo))⟩ : Fact) ∈ out ∧
              GraphArithmetic.Holds (rows ++ plain ++ combo) (postEnv envc fr (postVals P N.live f envp)) ∧
              (∀ i, i ∉ fr → postEnv envc fr (postVals P N.live f envp) i = envc i) ∧
              GraphArithmetic.Holds (rangeRows p st) (postEnv envc fr (postVals P N.live f envp))) := by
  obtain ⟨src, P, hP, _, hN, hdir⟩ := decodeCallerAt_nullableTarget dec target
  refine ⟨src, P, hP, hN, hdir, ?_, ?_⟩
  · intro isNull q' f r start ret
    obtain ⟨h1, h2, h3, h4, _⟩ := callNullable_null_sound (o := o) step target hN isNull start ret
    exact ⟨h1, h2, h3, h4⟩
  intro isLive q' f r envp rowsF start entryState ret hf hp inst
  have wfP := decodeCallerAt_wf hP
  obtain ⟨_, borrowed, hS, _⟩ := nullableSummaryOf_spec hN
  obtain ⟨cl, hcl, hval, hchild, st, plain, combo, hst, hmem, hholds, hframe⟩ :=
    callNullable_live_sound step target hN isLive wfP.1 start entryState ret hfs hrows hc hf hp inst
  refine ⟨cl, hcl, hval, hchild, st, plain, combo, hst, hmem, hholds, hframe, ?_⟩
  obtain ⟨adm, _⟩ := callNullable_live_admitted step target isLive
  obtain ⟨e, fs1, rows1, root, object, he, hfs1, hrows1, _, _, _, fok, _⟩ := applicationAdmitted_bridge adm
  have spec := freshOk_spec fok hrows1
  obtain ⟨e', l, he', hl, alt⟩ := summaryOf_spec hS
  rcases alt with ⟨hn, _, _⟩ | ⟨_, _, ks, _, hSe⟩
  · rw [Option.isNone_iff_eq_none] at hn; rw [hn] at borrowed; cases borrowed
  have hdecl : P.entryRecord = some N.live.entry := by rw [hSe]; exact he'
  have hint : P.integerRecord = some l := hl
  have keep : N.live.consumes = false := by rw [hSe]; rfl
  have noExit : P.exitRecord = none := exportComposes_noExit wfP.2 he'
  have hlay : ∀ y ∈ N.live.entry.scalars, layoutMember l l y.1 = some y.1 := by
    intro y hy
    rw [hSe] at hy
    obtain ⟨mm, _, hm, _⟩ := entryComposes_sizeMembers wfP.1 he' hl y hy
    exact layoutMember_self (decodeCallerAt_layout hP l hl) (List.getElem?_eq_some_iff.mp hm).1
  have cells : CellsOk p F.history := evaluateEffects_cellsOk (reach.cellsOk ((decodeCallerAt_wf dec).1)) hF
  have bitsEq : N.live.entry.scalars ≠ [] → p.sizeBits = P.sizeBits :=
    application_sizeBits cells adm hS borrowed wfP.1
  have rangeOk : RangeOk P f.store := provider_returns_rangeOk wfP.1 he' hl noExit start ret
  have adm' := (summary_covers hS borrowed start ret).1
  exact dispatch_ranges_sound hst he keep spec.1 (freshOk_empty fok) spec.2.2.1 rangesC hdecl noExit hint hlay adm'
    hchild hf hp bitsEq rangeOk

end ModularSoundness

/-! E2: member-disjoint writes. A declared write of a path object's integer member emits no operation in the
graph; its soundness rests on the configured layout alone. Over a byte-addressed store, a write of `w` bytes at
`a` leaves every load of `u` bytes at `b` unchanged when the ranges are disjoint, by the very test both
correspondence checkers apply to the configured offsets and sizes (`disjointRanges`). The path member is read
after the writes with the same value (so I1 and the dispatch's receiver are unaffected); a sequence of such writes
preserves it as well. `load_store_overlap` shows the test is necessary: an overlapping write can change the load. -/
namespace MemberWrites

/-- Byte-addressed storage (a value per address). -/
abbrev Store := Nat → Nat

def store (m : Store) (a w : Nat) (v : Nat → Nat) : Store :=
  fun x => if a ≤ x ∧ x < a + w then v (x - a) else m x

def load (m : Store) (b u : Nat) : List Nat := (List.range u).map (fun i => m (b + i))

/-- The checkers' test (allocator_correspondence / correspondence.cpp): `at + width <= pathAt || pathAt +
pathWidth <= at`. -/
def disjointRanges (a w b u : Nat) : Bool := a + w ≤ b || b + u ≤ a

theorem load_store_disjoint (m : Store) (a w b u : Nat) (v : Nat → Nat) (h : disjointRanges a w b u = true) :
    load (store m a w v) b u = load m b u := by
  unfold load
  apply List.map_congr_left
  intro i hi
  have hi' : i < u := List.mem_range.mp hi
  unfold store
  have : ¬ (a ≤ b + i ∧ b + i < a + w) := by
    simp only [disjointRanges, Bool.or_eq_true, decide_eq_true_eq] at h
    omega
  simp [this]

/-- A sequence of writes, each `(offset, width, value)`. -/
def storeAll (m : Store) : List (Nat × Nat × (Nat → Nat)) → Store
  | [] => m
  | (a, w, v) :: rest => storeAll (store m a w v) rest

theorem load_storeAll_disjoint (m : Store) (b u : Nat) :
    ∀ (ws : List (Nat × Nat × (Nat → Nat))), (∀ x ∈ ws, disjointRanges x.1 x.2.1 b u = true) →
      load (storeAll m ws) b u = load m b u
  | [], _ => rfl
  | (a, w, v) :: rest, h => by
      have hrest := load_storeAll_disjoint (store m a w v) b u rest (fun x hx => h x (List.mem_cons_of_mem _ hx))
      simp only [storeAll]
      rw [hrest]
      exact load_store_disjoint m a w b u v (h _ (List.mem_cons_self ..))

/-- Necessity: without disjointness a write can change the path member's bytes. -/
theorem load_store_overlap : ∃ (m : Store) (a w b u : Nat) (v : Nat → Nat),
    disjointRanges a w b u = false ∧ load (store m a w v) b u ≠ load m b u :=
  ⟨fun _ => 0, 0, 1, 0, 1, fun _ => 1, by decide, by decide⟩

end MemberWrites

end CRust.ResourceCFG

open CRust.ResourceCFG in
def main (args : List String) : IO UInt32 := do
  match args with
  | ["invocation",path] => do
    let some p := decodeCallerCLI (← CRust.ResourceCFG.readGraph path) | IO.println "unsupported"; return 2
    if p.sharedFormal.isSome then
      IO.println "entry premises required"
      return 2
    let store := initialStore p
    let starts := if p.entryRecord.isSome then entryStarts p
      else [ExecutionPoint.mk 0 0 store (AllocationHistory.entry store (fun _ => none)) [] 0]
    let run := if p.receiver.isSome then
        (if p.voidResult then borrowedProviderInvocation p else borrowedScalarProviderInvocation p)
      else if p.entryRecord.isSome && !p.voidResult && !p.pointerResult then safeScalarProviderInvocation p
      else if p.voidResult then safeProviderInvocation p
      else if p.pointerResult then checkFactory p
      else if p.localEntries.isEmpty then safeInvocation p else checkLocalBlocks p none
    -- L3d: a nullable entry root's null alternative is checked as well (it premises nothing).
    if interfaceFootprintOk p && !starts.isEmpty && starts.all (run (p.blocks.length+1)) &&
        (nullRootStarts p).all (nullRootInvocation p (p.blocks.length+1)) then
      IO.println "accepted"
      return 0
    IO.println "rejected"
    return 1
  | ["close-rows",path] => do
    -- The elimination probe (M2c qualification; native crust-ir --close-rows): one row per line,
    -- `c a0 a1 ...`, decimal integers with an optional leading '-'. Unbounded integers.
    let token (w : String) : Option Int :=
      let digits := if w.startsWith "-" then w.drop 1 else w
      if !digits.isEmpty && digits.toList.all Char.isDigit then w.toInt? else none
    let rows := ((← IO.FS.readFile path).splitOn "\n").filterMap fun line =>
      let ws := (line.splitOn " ").filter (· ≠ "")
      if ws.isEmpty then none else some (ws.map token)
    if rows.any (·.any Option.isNone) then IO.println "malformed"; return 2
    let rows := rows.map (·.filterMap id)
    if rows.any (·.length ≠ (rows.head?.map List.length).getD 0) then IO.println "malformed"; return 2
    if GraphArithmetic.close rows then IO.println "infeasible"; return 0
    IO.println "undecided"
    return 1
  | ["entails-rows",path] => do
    -- The entailment probe (native crust-ir --entails-rows): the first row is the goal, the rest the
    -- premises; which attempt of `pathEntails` establishes it.
    let token (w : String) : Option Int :=
      let digits := if w.startsWith "-" then w.drop 1 else w
      if !digits.isEmpty && digits.toList.all Char.isDigit then w.toInt? else none
    let rows := ((← IO.FS.readFile path).splitOn "\n").filterMap fun line =>
      let ws := (line.splitOn " ").filter (· ≠ "")
      if ws.isEmpty then none else some (ws.map token)
    if rows.any (·.any Option.isNone) then IO.println "malformed"; return 2
    let rows := rows.map (·.filterMap id)
    if rows.isEmpty || rows.any (·.length ≠ (rows.head?.map List.length).getD 0) then
      IO.println "malformed"; return 2
    let goal := rows.head!
    let ctx := rows.tail
    let constant := match goal with
      | c :: cs => cs.all (· == 0) && decide (c ≤ 0)
      | [] => false
    if constant || GraphArithmetic.close (substitute (ctx.length + 1) (negatedGoal goal :: ctx)) then
      IO.println "primary"; return 0
    if GraphArithmetic.close (negatedGoal goal :: ctx) then IO.println "fallback"; return 0
    IO.println "undecided"
    return 1
  | ["dispatch-summary",path] => do
    -- L3b: a provider's summary (native crust-ir --dispatch-summary): its outcome classes.
    -- M1: a provider with embedded dependencies of its own (a direct callee that dispatches or calls) is decoded
    -- as a caller (decodeCallerCLI); every other text as before.
    let text ← IO.FS.readFile path
    let decoded := if !inputContract text then none
      else if (text.splitOn "\n").any (·.startsWith "provider ") then decodeCallerCLI text
      else decodeFunctionGraph text
    let some P := decoded | IO.println "{\"summary\":\"unsupported\"}"; return 2
    match summaryOf P with
    | none => IO.println "{\"summary\":\"refused\"}"; return 1
    | some S =>
      for cl in S.classes do
        let v := match cl.value with | some z => toString z | none => "void"
        let c := match cl.child with | .preserve => "preserve" | .replace => "replace" | .null => "null"
        let en := if cl.entryNull then "null" else "live"
        IO.println ("{\"value\":\"" ++ v ++ "\",\"child\":\"" ++ c ++ "\",\"entry\":\"" ++ en ++ "\",\"unchanged\":[" ++
          ",".intercalate ((cl.unchanged.mergeSort (· ≤ ·)).map toString) ++ "]}")
      IO.println "{\"summary\":\"accepted\"}"
      return 0
  | ["nullable-summary",path] => do
    -- M1.2: a nullable-entry provider's summary (native crust-ir --nullable-summary), by `nullableSummaryOf` itself:
    -- its null-receiver result values, then its live summary's outcome classes (as dispatch-summary prints them).
    let text ← IO.FS.readFile path
    let decoded := if !inputContract text then none
      else if (text.splitOn "\n").any (·.startsWith "provider ") then decodeCallerCLI text
      else decodeFunctionGraph text
    let some P := decoded | IO.println "{\"summary\":\"unsupported\"}"; return 2
    match nullableSummaryOf P with
    | none => IO.println "{\"summary\":\"refused\"}"; return 1
    | some N =>
      for v in N.nullValues do
        IO.println ("{\"null_value\":\"" ++ (match v with | some z => toString z | none => "void") ++ "\"}")
      for cl in N.live.classes do
        let v := match cl.value with | some z => toString z | none => "void"
        let c := match cl.child with | .preserve => "preserve" | .replace => "replace" | .null => "null"
        let en := if cl.entryNull then "null" else "live"
        IO.println ("{\"value\":\"" ++ v ++ "\",\"child\":\"" ++ c ++ "\",\"entry\":\"" ++ en ++ "\",\"unchanged\":[" ++
          ",".intercalate ((cl.unchanged.mergeSort (· ≤ ·)).map toString) ++ "]}")
      IO.println "{\"summary\":\"accepted\"}"
      return 0
  | ["borrow-exits",path] => do
    let some p := decodeCallerCLI (← CRust.ResourceCFG.readGraph path) | IO.println "{\"verdict\":\"unsupported\"}"; return 2
    if p.receiver.isNone then
      IO.println "{\"verdict\":\"unsupported\"}"
      return 2
    let lines := borrowExitsReport p
    for line in lines do IO.println line
    return if lines.getLast? == some "{\"verdict\":\"accepted\"}" then 0 else 1
  | ["compose-exits",producerFile,consumerFile] => do
    let some f := decodeFunctionGraph (← CRust.ResourceCFG.readGraph producerFile) | IO.println "{\"verdict\":\"unsupported\"}"; return 2
    let some c := decodeFunctionGraph (← CRust.ResourceCFG.readGraph consumerFile) | IO.println "{\"verdict\":\"unsupported\"}"; return 2
    if !(f.pointerResult && consumerProfile c && exitMatchesEntry f c) then
      IO.println "{\"verdict\":\"unsupported\"}"
      return 2
    let lines := composeExitsReport f c
    for line in lines do IO.println line
    return if lines.getLast? == some "{\"verdict\":\"accepted\"}" then 0 else 1
  | ["compose-run",producerFile,consumerFile] => do
    let some f := decodeFunctionGraph (← CRust.ResourceCFG.readGraph producerFile) | IO.println "unsupported"; return 2
    let some c := decodeFunctionGraph (← CRust.ResourceCFG.readGraph consumerFile) | IO.println "unsupported"; return 2
    if !(f.pointerResult && consumerProfile c && exitMatchesEntry f c) then
      IO.println "unsupported"
      return 2
    let start := ExecutionPoint.mk 0 0 (initialStore f) (AllocationHistory.entry (initialStore f) (fun _ => none)) [] 0
    if checkComposition f c (f.blocks.length+1) (c.blocks.length+1) start then
      IO.println "accepted"
      return 0
    IO.println "rejected"
    return 1
  | ["closure-exits",producerFile,consumerFile] => do
    -- L1 contract closure: a factory's or a borrowed provider's returns against a provider's entry
    -- premises (native crust-ir --closure).
    let some f := decodeFunctionGraph (← CRust.ResourceCFG.readGraph producerFile) | IO.println "{\"verdict\":\"unsupported\"}"; return 2
    let some c := decodeFunctionGraph (← CRust.ResourceCFG.readGraph consumerFile) | IO.println "{\"verdict\":\"unsupported\"}"; return 2
    let factory := f.pointerResult && exitMatchesEntry f c
    let borrowed := !f.pointerResult && f.receiver.isSome && entryMatchesEntry f c
    if c.entryRecord.isNone || !(factory || borrowed) then
      IO.println "{\"verdict\":\"unsupported\"}"
      return 2
    let lines := closureExitsReport f c
    for line in lines do IO.println line
    return if lines.getLast? == some "{\"verdict\":\"accepted\"}" then 0 else 1
  | ["compose",factoryFile,consumerFile] => do
    let some f := decodeFunctionGraph (← CRust.ResourceCFG.readGraph factoryFile) | IO.println "unsupported"; return 2
    let some c := decodeFunctionGraph (← CRust.ResourceCFG.readGraph consumerFile) | IO.println "unsupported"; return 2
    if f.pointerResult && c.voidResult && exitMatchesEntry f c then
      IO.println "compatible"
      return 0
    IO.println "incompatible"
    return 1
  | "linked-invocation" :: providerFile :: imageFile :: entryId :: recordId :: memberId :: post => do
    let expected : Option Int ← match post with
      | [] => pure none
      | [z] => do
        let some v := z.toInt? | throw (IO.userError "invalid return postcondition")
        pure (some v)
      | _ => throw (IO.userError "invalid linked invocation arguments")
    let some provider := decodeFunctionGraph (← CRust.ResourceCFG.readGraph providerFile) | IO.println "unsupported"; return 2
    let some p := decodeFunctionGraph (← CRust.ResourceCFG.readGraph imageFile) | IO.println "unsupported"; return 2
    let some entry := entryId.toNat? | return 2
    let some record := recordId.toNat? | return 2
    let some member := memberId.toNat? | return 2
    let s := initialStore p
    if linkedReadBody provider p entry record member && checkLocalBlocks p expected (p.blocks.length+1)
        ⟨0,0,s,AllocationHistory.entry s (fun _ => none),[],0⟩ then
      IO.println "accepted"
      return 0
    IO.println "rejected"
    return 1
  | ["decode-function",path] => do
    if (decodeFunctionGraph (← CRust.ResourceCFG.readGraph path)).isSome then
      IO.println "decoded"
      return 0
    IO.println "unsupported"
    return 2
  | ["arithmetic",path] | ["affine",path] | ["interval",path] => do
    let checker := if args.head? == some "arithmetic" then CInt.checkFile
      else if args.head? == some "interval" then CInt.Boxes.checkFile else CInt.Affine.checkFile
    let some verdicts := checker (← IO.FS.readFile path) | IO.println "unsupported"; return 2
    for v in verdicts do IO.println (if v then "accepted" else "rejected")
    return if verdicts.all id then 0 else 1
  | ["admit-report",program,witness] | ["admit-extents",program,witness] | ["admit-complete",program,witness] => do
    let complete := args.head? == some "admit-complete"
    let some p := parseProgram (← CRust.ResourceCFG.readGraph program) |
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
      | .resize .. | .createSized .. | .replace .. => true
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
    let some p := parseProgram (← CRust.ResourceCFG.readGraph program) | return 2
    let some fs := propose p | return 1
    IO.println (printFacts p fs)
    return 0
  | _ => return 2
