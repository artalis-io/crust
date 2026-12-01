import Std

namespace CRust.ParserCFG

inductive Mode where
  | ready | pending | loan | cancelled | dead
  deriving DecidableEq, Repr

inductive Op where
  | frame | append | replaceAppend | apply | consume | reset | publish | finish | cancel | destroy
  deriving DecidableEq, Repr

structure Ticket where
  parser : Nat
  generation : Nat
  epoch : Nat
  count : Nat
  deriving DecidableEq

structure State where
  parser : Nat
  generation : Nat := 0
  epoch : Nat := 0
  part : Nat := 0
  liveBytes : Nat := 0
  deferred : Nat := 0
  total : Nat := 0
  alive : Bool := true
  cancelled : Bool := false
  ticket : Option Ticket := none
  deriving DecidableEq

def current (s : State) (count : Nat) : Ticket := ⟨s.parser,s.generation,s.epoch,count⟩

def Holds (max id : Nat) (m : Mode) (s : State) : Prop :=
  s.parser = id ∧ s.deferred ≤ s.liveBytes ∧ s.part + (s.liveBytes-s.deferred) ≤ s.total ∧
  s.total ≤ max ∧
  match m with
  | .ready => s.alive = true ∧ s.cancelled = false ∧ s.ticket = none ∧ s.deferred = 0
  | .pending => s.alive = true ∧ s.cancelled = false ∧ s.ticket = none
  | .loan => s.alive = true ∧ s.cancelled = false ∧ 0 < s.deferred ∧
             s.ticket = some (current s s.deferred)
  | .cancelled => s.alive = true ∧ s.cancelled = true ∧ s.ticket = none
  | .dead => s.alive = false ∧ s.cancelled = true ∧ s.ticket = none

-- Each nondeterministic argument is constrained by a separately supplied source
-- branch/contract. In particular zero-limit publication has no p+n premise.
def Guard (max : Nat) (op : Op) (s : State) (n : Nat) : Prop :=
  match op with
  | .append | .replaceAppend => s.total + n ≤ max
  | .consume => n ≤ s.liveBytes
  | .publish => 0 < n ∧ n ≤ s.liveBytes
  -- For destruction n counts all unretired external capabilities. Supplying
  -- this count is an environmental obligation beyond the sequential model.
  | .destroy => n = 0
  | _ => True

def step (op : Op) (s : State) (n : Nat) : State :=
  match op with
  | .frame => s
  | .append => {s with liveBytes := s.liveBytes+n, total := s.total+n, epoch := s.epoch+1}
  | .replaceAppend => {s with liveBytes := s.liveBytes+n, total := s.total+n,
                              generation := s.generation+1, epoch := s.epoch+1}
  | .apply => {s with liveBytes := s.liveBytes-s.deferred, deferred := 0, epoch := s.epoch+1}
  | .consume => {s with liveBytes := s.liveBytes-n, epoch := s.epoch+1}
  | .reset => {s with part := 0}
  | .publish =>
    let t := {s with part := s.part+n, deferred := n, epoch := s.epoch+1}
    {t with ticket := some (current t n)}
  | .finish => {s with ticket := none, epoch := s.epoch+1}
  | .cancel => {s with cancelled := true, ticket := none, epoch := s.epoch+1}
  | .destroy => {s with alive := false, cancelled := true, ticket := none, epoch := s.epoch+1}

def target (m : Mode) (op : Op) : Option Mode :=
  match m, op with
  | _, .frame => some m
  | .ready, .append | .ready, .replaceAppend | .ready, .consume | .ready, .reset => some .ready
  | .pending, .append | .pending, .replaceAppend => some .pending
  | .pending, .apply | .ready, .apply => some .ready
  | .ready, .publish => some .loan
  | .loan, .finish => some .pending
  | .ready, .cancel | .pending, .cancel | .loan, .cancel => some .cancelled
  | .ready, .destroy | .pending, .destroy | .cancelled, .destroy => some .dead
  | _, _ => none

-- A trusted exclusive retirement precondition is needed to interpret destroy in
-- concrete C. Logical cancellation drops the ticket while keeping the owner alive.
def Safe (max : Nat) (op : Op) (s : State) (n : Nat) : Prop :=
  match op with
  | .frame => True
  | .cancel => s.alive = true ∧ s.cancelled = false
  | .destroy => s.alive = true ∧ s.ticket = none ∧ n = 0
  | .finish => s.alive = true ∧ s.ticket = some (current s s.deferred)
  | .publish => s.alive = true ∧ s.ticket = none ∧ s.deferred = 0 ∧ s.part+n ≤ max
  | .apply => s.alive = true ∧ s.ticket = none ∧ s.deferred ≤ s.liveBytes
  | .append | .replaceAppend => s.alive = true ∧ s.ticket = none ∧ s.liveBytes+n ≤ max ∧ s.total+n ≤ max
  | .consume => s.alive = true ∧ s.ticket = none ∧ n ≤ s.liveBytes
  | .reset => s.alive = true ∧ s.ticket = none

-- The live-length bound is independent of the part ledger while publication
-- is pending. Carry it as a second conjunct, including after any appends.
def Invariant (max id : Nat) (m : Mode) (s : State) : Prop :=
  Holds max id m s ∧ s.liveBytes ≤ s.total

variable {max id : Nat}

theorem transfer (edge : target m op = some dest) (inv : Invariant max id m s)
    (guard : Guard max op s n) :
    Safe max op s n ∧ Invariant max id dest (step op s n) := by
  cases m <;> cases op <;> simp [target] at edge <;> subst dest <;>
    simp_all [Invariant, Holds, Guard, Safe, step, current] <;> omega

structure Block where
  mode : Mode
  owner : Nat
  deriving DecidableEq
structure Edge where
  src : Nat
  dst : Nat
  owner : Nat
  op : Op
  deriving DecidableEq

def approve (blocks : List Block) (e : Edge) : Bool :=
  match blocks[e.src]?, blocks[e.dst]? with
  | some a, some b => a.owner == e.owner && b.owner == a.owner && target a.mode e.op == some b.mode
  | _, _ => false

def check (owner nodes sink : Nat) (edges : List Edge) (w : List Block) : Bool :=
  w.length == nodes && w[0]? == some ⟨.ready,owner⟩ && w[sink]? == some ⟨.dead,owner⟩ && edges.all (approve w)

def At (max : Nat) (w : List Block) (pc : Nat) (s : State) : Prop :=
  ∃ a, w[pc]? = some a ∧ Invariant max a.owner a.mode s

theorem edge_safe (ok : approve w e = true) (atSrc : At max w e.src s)
    (g : Guard max e.op s n) : Safe max e.op s n ∧ At max w e.dst (step e.op s n) := by
  rcases atSrc with ⟨a, ha, inv⟩
  unfold approve at ok
  rw [ha] at ok
  cases h : w[e.dst]? with
  | none => simp [h] at ok
  | some b =>
    simp [h] at ok
    obtain ⟨⟨_,ho⟩,ht⟩ := ok
    obtain ⟨safe,post⟩ := transfer ht inv g
    exact ⟨safe,b,h,ho ▸ post⟩

inductive Run (max : Nat) (graph : List Edge) (id : Nat) : Nat → State → Prop where
  | start : Run max graph id 0 {parser := id}
  | next : Run max graph id e.src s → e ∈ graph → Guard max e.op s n →
    Run max graph id e.dst (step e.op s n)

theorem checked_reachable (ok : check id nodes sink graph w = true)
    (run : Run max graph id pc s) : At max w pc s := by
  simp [check] at ok
  induction run with
  | start =>
    exact ⟨⟨.ready,id⟩,ok.1.1.2,by simp [Invariant,Holds]⟩
  | next _ member guard ih =>
    exact (edge_safe (ok.2 _ member) ih guard).2

theorem each_reachable_edge_safe (ok : check id nodes sink graph w = true)
    (run : Run max graph id e.src s) (member : e ∈ graph) (guard : Guard max e.op s n) :
    Safe max e.op s n := by
  have inv := checked_reachable ok run
  simp [check] at ok
  exact (edge_safe (ok.2 _ member) inv guard).1

theorem retired_exit (ok : check id nodes sink graph w = true)
    (run : Run max graph id sink s) : s.alive = false ∧ s.ticket = none := by
  obtain ⟨a,ha,inv⟩ := checked_reachable ok run
  simp [check] at ok
  rw [ok.1.2] at ha
  cases ha
  simp [Invariant,Holds] at inv
  exact ⟨inv.1.2.2.2.2.1, inv.1.2.2.2.2.2.2⟩

theorem epoch_monotone (op : Op) : s.epoch ≤ (step op s n).epoch := by
  cases op <;> simp [step]

theorem stale_ticket (inv : Invariant max id m s) (old : tk.epoch < s.epoch) :
    s.ticket ≠ some tk := by
  cases m <;> simp [Invariant,Holds,current] at inv <;>
    rcases inv with ⟨⟨_,_,_,_,h⟩,_⟩ <;> simp_all <;>
    intro heq <;> cases heq <;> simp_all

theorem replacement_generation : (step .replaceAppend s n).generation = s.generation+1 := rfl

theorem cancelled_with_external_access (external : 0 < n) :
    ¬ Guard max .destroy (step .cancel s k) n := by
  simp [Guard]
  omega

def parseMode : String → Option Mode
  | "ready" => some .ready | "pending" => some .pending | "loan" => some .loan
  | "cancelled" => some .cancelled | "dead" => some .dead | _ => none

def parseOp : String → Option Op
  | "frame" => some .frame | "append" => some .append | "replace" => some .replaceAppend
  | "apply" => some .apply | "consume" => some .consume | "reset" => some .reset
  | "publish" => some .publish | "end" => some .finish | "cancel" => some .cancel
  | "destroy" => some .destroy | _ => none

-- These names identify the precise guard schema supporting an application.
-- They can be inspected without evaluating a witness-supplied expression.
def guardName : Op → String
  | .publish => "positive-prefix"
  | .destroy => "retirement-clear"
  | .consume => "bounded-prefix"
  | .replaceAppend | .append => "total-room"
  | _ => "true"

def premiseName : Op → String
  | .publish => "shared-publication"
  | .finish => "end-publication"
  | .consume | .apply => "bounded-consumption"
  | .append => "stable-append"
  | .replaceAppend => "fresh-generation"
  | .destroy => "exclusive-retirement"
  | .cancel => "contract-expiration"
  | .reset => "new-part"
  | .frame => "unchanged"

def claimsEdge (row : String) (index : Nat) (e : Edge) : Bool :=
  row == s!"{index} {guardName e.op} {premiseName e.op}"

def parseEdge (row : String) : Option Edge := do
  let [s,act,id,d] := row.splitOn " " | none
  return ⟨← s.toNat?, ← d.toNat?, ← id.toNat?, ← parseOp act⟩

def parseBlock (row : String) : Option Block := do
  let [m,id] := row.splitOn " " | none
  return ⟨← parseMode m, ← id.toNat?⟩

def verify (ir facts : String) : Bool := Id.run do
  let header :: edges := ir.trim.splitOn "\n" | return false
  let [nodes,id,exit] := header.splitOn " " | return false
  let some count := nodes.toNat? | return false
  let some owner := id.toNat? | return false
  let some es := edges.mapM parseEdge | return false
  let [states, applications] := facts.trim.splitOn "\n--\n" | return false
  let some w := (states.splitOn "\n").mapM parseBlock | return false
  let claims := applications.splitOn "\n"
  if claims.length != es.length then return false
  if !(es.zipIdx.zip claims).all (fun ((e,i),line) => claimsEdge line i e) then return false
  let some sink := exit.toNat? | return false
  return check owner count sink es w

end CRust.ParserCFG

private def verdict (ir facts : String) : IO Bool := do
  let ok := CRust.ParserCFG.verify (← IO.FS.readFile ir) (← IO.FS.readFile facts)
  IO.println (if ok then "accepted" else "rejected")
  return ok

private def batch : List String → IO UInt32
  | [] => pure 0
  | ir :: facts :: rest => do
    let _ ← verdict ir facts
    batch rest
  | _ => pure 2

def main : List String → IO UInt32
  | "batch" :: rest => batch rest
  | [ir,facts] => do return if ← verdict ir facts then 0 else 1
  | _ => pure 2
