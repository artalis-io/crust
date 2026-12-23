import Lean
open Lean
-- Diagnostic only. Serialize selections of existing compiler-produced declarations
-- to inert files outside the cache. Never used as compiler input or for reproduction.
def main (args : List String) : IO Unit := do
  let [x, y, z, dir] := args | throw (IO.userError "expected focus, builds 3 and 8, empty output directory")
  let (a, _) ← readModuleData x
  let (b, _) ← readModuleData y
  let (c, _) ← readModuleData z
  unless a.constNames == b.constNames && a.constNames == c.constNames do
    throw (IO.userError "declaration order mismatch")
  let names := #[3,4,5,7,8,9].map fun n => (`CRust.ResourceCFG.splitEmbedded).str s!"eq_{n}"
  for mask in [:64] do
    let mut constants := a.constants
    for name in names, bit in [:6] do
      let i := a.constNames.idxOf name
      let v := if bit == 5 then b.constants[i]! else c.constants[i]!
      unless !(Expr.equal a.constants[i]!.type v.type) do throw (IO.userError "missing observed variant")
      if mask.testBit bit then constants := constants.set! i v
    saveModuleData (System.FilePath.mk dir / s!"case-{mask}.bin") `ResourceCFG { a with constants }
