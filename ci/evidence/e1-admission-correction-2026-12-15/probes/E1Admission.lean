import ResourceCFG
open CRust.ResourceCFG
def probe (path : String) : IO Unit := do
  let text ← IO.FS.readFile path
  let some p := decodeCaller text | IO.println "decode failed"
  let some b := p.blocks[0]? | IO.println "no block"
  let some e := p.entryRecord | IO.println "no entry record"
  let some c := e.child | IO.println "no child"
  match b.term with
  | .dispatch slot recv pr args cur fr test _ _ =>
    let some S := p.dispatchTargets.lookup pr | IO.println "no target"
    for q in entryStarts p do
      match evaluateEffects p q b.ops with
      | none => IO.println "effects failed"
      | some F =>
        if (F.history.live c.slot).isSome then
          let F' := {F with store := F.store.set c.slot .null}
          IO.println s!"inputs={S.inputs.length} consistent={dispatchAdmitted p F slot recv pr args cur fr test} \
ready={receiverReady p F'} child={closureChild p (dispatchStub S) F'} \
agree={childNullIn p F'.store == childNullAt p F'.history} \
inconsistent={dispatchAdmitted p F' slot recv pr args cur fr test}"
  | _ => IO.println "not a dispatch"
#eval probe "/Users/mark/.claude/jobs/f96eef8d/tmp/e1fix/direct-zero.ir"
#eval probe "/Users/mark/.claude/jobs/f96eef8d/tmp/e1fix/direct-one.ir"
