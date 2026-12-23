import Lean
open Lean
def main (args : List String) : IO Unit := do
  let [x, y] := args | throw (IO.userError "expected two local modules")
  let (a, _) ← readModuleData x
  let (b, _) ← readModuleData y
  IO.println s!"{a.constants.size} vs {b.constants.size}, names {a.constNames == b.constNames}, extras {a.extraConstNames == b.extraConstNames}"
  let mut count := 0
  for c in a.constants, d in b.constants do
    let eq := match c.value? true, d.value? true with
      | none, none => true
      | some e, some f => Expr.equal e f
      | _, _ => false
    unless eq && c.name == d.name && c.levelParams == d.levelParams && c.all == d.all &&
        c.isUnsafe == d.isUnsafe && Expr.equal c.type d.type do
      count := count + 1
      if count < 10 then IO.println s!"{c.name} {d.name} value {eq} type {Expr.equal c.type d.type}"
  IO.println s!"{count} differences"
