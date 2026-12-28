import Flow
namespace Crust2.Flow
open Crust2.Link
set_option maxHeartbeats 6000000
set_option maxRecDepth 8192

-- The origin, operand tree and source types are authenticated at replay.
-- Check the correspondence of every projected instruction with its site,
-- including the entire inventory of goals and the fixed-size excluded subtrees.
structure Row where
  site : Site
  labels : List String

def compatible (x : Site) (op : Op) : Bool :=
  match op with
  | .unknown => false
  | .nop => ["FunctionDecl","CompoundStmt","DeclStmt","ParmVarDecl","ParenExpr"].contains x.kind ||
      select x == .pointer
  | .val (.bytes _) => select x == .staticSize
  | .val (.provider _) | .ref _ => select x == .reference
  | .val (.num z) => select x == .literal && x.literal == toString z
  | .val _ => false
  | .bind d => select x == .bind && x.node == d
  | .put => select x == .write
  | .invert => select x == .truth
  | .project .. => select x == .project
  | .read => select x == .read
  | .test _ => select x == .branch && x.edges.length == 2
  | .nullCast => select x == .pointer
  | .cmp lt => select x == .compare && x.op == (if lt then "<" else ">")
  | .obtainBytes _ => select x == .acquire
  | .dropBytes _ => select x == .release
  | .exit b => (select x == .exit && x.edges == [-1] && x.inputs.length == (if b then 1 else 0)) ||
    (!b && x.kind == "FunctionDecl")

def exactRows (rows : List Row) (p : List Inst) (uneval : List Nat) :=
  rows.all (fun r => decide (r.labels = generate r.site) && select r.site != .blocked &&
    (if uneval.contains r.site.node then
       ["ParenExpr","UnaryOperator","ImplicitCastExpr","DeclRefExpr"].contains r.site.kind &&
       rows.any (fun a => (select a.site == .staticSize || uneval.contains a.site.node) &&
                  a.site.node < r.site.node && a.site.inputs.contains r.site.node)
     else (p.filter (·.id == r.site.node)).length ==
             (if r.site.kind == "FunctionDecl" && p.getLast?.any (·.id == r.site.node) then 2 else 1))) &&
  p.all (fun i => !uneval.contains i.id && rows.any (fun r => r.site.node == i.id && compatible r.site i.op))

def discharge (rows : List Row) (p : List Inst) (uneval : List Nat) (s : State) (outs : List Outcome) :=
  exactRows rows p uneval && accepts p s outs

theorem packetSound {rows p excluded s outs}
    (ok : discharge rows p excluded s outs = true) :
    (∀ r ∈ rows, r.labels = generate r.site ∧ select r.site ≠ .blocked) ∧
    (∀ i ∈ p, ∃ r ∈ rows, r.site.node = i.id ∧ compatible r.site i.op = true) ∧
    (∃ z, s.band.has z) ∧ (∃ t, Runs p s t) ∧
    ∀ t, Runs p s t → balanced t = true ∧ ∃ a ∈ outs, matchesOut a t = true := by
  obtain ⟨inventory,ok⟩ := Bool.and_eq_true_iff.mp ok
  simp only [exactRows,Bool.and_eq_true,List.all_eq_true,List.any_eq_true,
             decide_eq_true_eq,beq_iff_eq,bne_iff_ne] at inventory
  exact ⟨fun r mem => (inventory.1 r mem).1,
         fun i mem => (inventory.2 i mem).2,allReturns ok⟩

theorem attached {rows p excluded s outs}
    (cover : exactRows rows p excluded = true) (check : accepts p s outs = true) :
    discharge rows p excluded s outs = true := by simp [discharge,cover,check]
end Crust2.Flow
