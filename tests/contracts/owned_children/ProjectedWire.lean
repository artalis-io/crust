import ResourceCFG
open CRust.ResourceCFG

-- Exercise the ordinary decoder on the same serialized input as the native
-- driver. Compare actual edge histories, including failure at the same PC.
private def installed (p : Program) : Bool := Id.run do
  let some root := p.blocks[0]? | return false
  let some child := p.blocks[1]? | return false
  let some sibling := p.blocks[2]? | return false
  let s := initialStore p
  let h := AllocationHistory.entry s (fun _ => none)
  let some (a,h) := successorWithHistory p s h root.term 0 | return false
  let some (b,hb) := successorWithHistory p a.store h child.term 0 | return false
  let some (failure,hf) := successorWithHistory p a.store h child.term 1 | return false
  let some (_,hs) := successorWithHistory p b.store hb sibling.term 0 | return false
  return !closedEntryProfile p && b.pc == failure.pc && failure.store[2]? == some .null &&
    hf.installed 2 == none && (hf.live 2).isNone &&
    hs.installed 2 == some (.created 0,⟨4,7⟩,.created 1) &&
    hs.installed 1 == some (.created 0,⟨4,2⟩,.created 2)

#eval show IO Unit from do
  let src := include_str "projected.ir"
  let samePC := src.replace "@2 2 5" "@2 2 2"
  unless (parseProgram samePC).any installed do throw (IO.userError "incorrect decoded allocation history")
  for (old,new) in [("field 0 4 2 ",""),("field 0 4 7","field 1 4 7"),
      ("field 0 4 2","field 0 4 7"),("field 0 4 2","field 0 8 2"),
      ("field 0 4 2","field 0 4"),("field 0 4 2","field 0 4 2 3"),
      ("@2 2 5","@2 1 5"), ("try_alloc_sized 0 3 4","try_alloc_with 0 3")] do
    unless (parseProgram (src.replace old new)).isNone do throw (IO.userError s!"accepted {new}")
  let moved := (src.replace "block 0" "slot 5 owner\nblock 0").replace "  export_aggregate"
    "  move 1 5 @4\n  move 2 1 @4\n  move 5 2 @4\n  export_aggregate"
  unless (parseProgram moved).isNone do throw (IO.userError "move erased installation history")
