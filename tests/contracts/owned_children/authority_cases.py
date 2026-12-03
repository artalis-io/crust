from pathlib import Path
import argparse
import json
import os
import subprocess
import tempfile
cli = argparse.ArgumentParser(description="Check authority and frame mutations of replayed C certificates")
for flag in ("lean", "modules", "receipts"):
    cli.add_argument("--"+flag, required=True, type=Path)
opts = cli.parse_args()
provider = json.loads((opts.receipts/"provider.json").read_text())["witness"]["certificate"]
caller = json.loads((opts.receipts/"tracked.json").read_text())["witness"]["certificate"]
def run(label, text, expect,mutant=False):
    with tempfile.TemporaryDirectory() as work:
        candidate = Path(work)/(label+".lean")
        candidate.write_text(text)
        proc = subprocess.run([opts.lean,"-DwarningAsError=true",candidate],
                              env=dict(os.environ,LEAN_PATH=str(opts.modules)),text=True,capture_output=True)
    assert (proc.returncode == 0) == expect,(label,proc.stdout,proc.stderr)
    if mutant:
        assert "error:" in proc.stdout and "unknown identifier" not in proc.stdout,(label,proc.stdout)
def change(s,a,b):
 assert s.count(a)==1,(a,s.count(a));return s.replace(a,b)
run('parent_premises',provider+'''
private def parent (allocation : Option AllocationEvidence) (object : Option TypedObject := none) : AllocationHistory :=
  {h with live := fun j => if j == b.receiver then some ⟨b.receiverLifetime,object,allocation⟩ else h.live j}
#guard !(receiverStorage s (parent none) b)
#guard !(receiverStorage s (parent (some ⟨3,4,some 8⟩)) b)
#guard !(receiverStorage s (parent (some ⟨3,16,some 4⟩)) b)
#guard !(receiverStorage s (parent (some ⟨3,16,none⟩)) b)
#guard !(receiverStorage s (parent (some ⟨1,16,some 8⟩)) b)
#guard !(receiverStorage s (parent (some evidence) (some (.scalar ⟨⟨true,32,3⟩,11⟩))) b)
#guard receiverStorage s (parent (some ⟨3,128,some 16⟩)) b
#guard (childEntryProof (code shape installed b) s (h.retire b.child) b).isNone
#guard (childEntryProof (code shape installed b) s ((h.retire b.child).fresh b.child (some evidence) (some (0,projection))) b).isNone
#guard (childEntryProof (code shape installed b) (s ++ [.loan .shared b.child]) h b).isNone
#guard (childEntryProof (code shape installed {b with allocation := ⟨3,128,some 8⟩}) s h {b with allocation := ⟨3,128,some 8⟩}).isNone
#guard (childEntryProof (code shape [] b) s h b).isNone
''',True)
for label,a,b in [
 ('receiver_retired','(f.history.retire b.child.child) (f.cursor+1)','(f.history.retire b.child.receiver) (f.cursor+1)'),
 ('caller_omits_retirement','(f.history.retire b.child.child) (f.cursor+1)','f.history (f.cursor+1)'),
 ('null_fabricated','((relocate f.store b.child.child none).set b.child.child .empty)','((relocate f.store b.child.child none).set b.child.child .null)'),
 ('wrong_provider_projection','def projection : OwnedProjection := ⟨0,0⟩','def projection : OwnedProjection := ⟨0,1⟩'),
 ('wrong_caller_member','consume_child 17 0 0 0 9 0','consume_child 17 0 0 1 9 0'),
 ('incorrect_actual','call_local 17 args place 7','call_local 17 args place 8'),
 ('wrong_return','return_value 15 9','return_value 15 8'),
]:
 run(label,change(caller,a,b),False,True)
print('All source-certificate premise, frame and caller mutations matched.')
