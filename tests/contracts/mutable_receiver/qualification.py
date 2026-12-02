"""Cross-check executable postconditions and the configured source on the same graph."""
import argparse
import json
import os
from pathlib import Path
import subprocess
import sys
import tempfile

here = Path(__file__).resolve().parent
root = here.parents[2]
sys.path[:0] = [str(root/"src/admission"),str(root/"src/contracts")]
from translation import Translation
from typed_memory_correspondence import check
from function_effects import normalize

ap = argparse.ArgumentParser(description=__doc__)
for name in ("driver","lean","clang","kernel","plugin","modules","results"):
    ap.add_argument("--"+name,required=True,type=Path)
args = ap.parse_args()
env = dict(os.environ,LEAN_PATH=str(args.modules))
src = here/"lifecycle.c"
overlay = here/"contracts.json"
rows = [normalize(row) for row in json.loads(overlay.read_bytes())]
receipt = json.loads(subprocess.check_output([args.driver,"--source",src,"--admit-function","lifecycle",
                                              "--contracts",overlay,"--lean",args.lean]))
assert receipt["ownership"] == "native-invocation-checked" and receipt["witness"]["verdict"] == "accepted"
graph = receipt["lowering"]["ir"]
tx = Translation(args.clang,[src],[],[],[],scoped_admission=True)
try:
    ast,_ = tx.parse(src,args.plugin,["lifecycle"],resource_operands=True,layout_operands=True,
                     function_contracts=json.dumps(rows).encode())
    def change(old,new):
        assert graph.count(old) == 1
        return graph.replace(old,new)
    def agrees(g):
        return check(tx,ast,src,"lifecycle",g,declarations=rows)
    agrees(graph)
    faults = {
        "shared write":change("exclusive 1 3 @21","shared 1 3 @21").replace("params exclusive","params shared"),
        "expired actual":change("  call_local 13 args place 3 int 5 4 @21\n  end 3 @21","  end 3 @21\n  call_local 13 args place 3 int 5 4 @21").replace("not_equal_int 5 6","not_equal_int 5 7"),
        "unrelated actual":change("args place 3","args place 5"),
        "conflicting reader":change("exclusive 1 3 @21","shared 1 5 @21\n  exclusive 1 3 @21"),
        "incorrect scalar operand":change("place 3 int 5 4","place 3 int 5 2"),
        "wrong destination":change("store_member 6 0 0 int 32 0","store_member 6 0 1 int 32 32"),
        "receiver retirement":change("store_member 6 0 0 int 32 0 13 0 @10","destroy_with 6 0 @10"),
    }
    # Ordinary safety can still hold for a wrong but in-bounds scalar update.
    # Require the actual behavioral postcondition in both engines.
    with tempfile.TemporaryDirectory() as work:
        test = Path(work)/"Check.lean"
        code = ['import ResourceCFG','open CRust.ResourceCFG',
                'private def zero (wire : String) : Bool := Id.run do',
                '  let some p := decodeFunctionGraph wire | return false',
                '  let s := initialStore p',
                '  return checkLocalBlocks p (some 0) (p.blocks.length+1) ⟨0,0,s,AllocationHistory.entry s (fun _ => none),[],0⟩']
        for label,g in [("original",graph),*faults.items()]:
            ok = label == "original"
            native = subprocess.run([args.kernel,"--expect-return","0"],input=g,text=True,capture_output=True)
            assert (native.returncode == 0) == ok,(label,native.stderr)
            code.append('#guard zero '+json.dumps(g)+' == '+str(ok).lower())
            if not ok:
                try:
                    agrees(g)
                except (ValueError, KeyError, IndexError):
                    pass
                else:
                    raise AssertionError("altered graph accepted against unchanged source: "+label)
        test.write_text('\n'.join(code)+'\n')
        subprocess.run([args.lean,test],env=env,check=True)
    receipt["independently_checked_return_on_all_paths"] = 0
    receipt["adversarial"] = list(faults)
    args.results.write_text(json.dumps(receipt,indent=2)+'\n')
finally:
    tx.close()
