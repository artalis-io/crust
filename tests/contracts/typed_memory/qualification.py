"""Source qualification and differential replay for closed typed memory."""
import argparse
import json
import os
from pathlib import Path
import subprocess
import sys
import tempfile

HERE = Path(__file__).resolve().parent
ROOT = HERE.parents[2]
sys.path[:0] = [str(ROOT/"src/admission"),str(ROOT/"src/contracts")]
from translation import Translation
from typed_memory_correspondence import check

ap = argparse.ArgumentParser()
for arg in ("clang","audit","kernel","driver","lean","modules","results"):
    ap.add_argument("--"+arg,required=True,type=Path)
args = ap.parse_args()
args.results.mkdir(parents=True,exist_ok=True)
env = dict(os.environ,LEAN_PATH=str(args.modules))
with tempfile.TemporaryDirectory() as work:
    folder = Path(work)
    runner = folder/"Run.lean"
    runner.write_text("import ResourceCFG\n")
    ir = folder/"test.ir"

    def agree(graph, expected):
        ir.write_text(graph)
        native = subprocess.run([args.kernel],input=graph,text=True,capture_output=True,timeout=10)
        replay = subprocess.run([args.lean,"--run",runner,"invocation",ir],env=env,
                                text=True,capture_output=True,timeout=60)
        assert native.returncode == replay.returncode == expected, (graph,native.stderr,replay.stdout,replay.stderr)

    for stem,values in [("pair",[23,11]),("triple",[37,29])]:
        name = "inspect_"+stem
        source = HERE/(stem+".c")
        row = dict(function=name,linkage="external",effect="scalar_function",parameter=[],evidence="definition")
        overlay = folder/"function.json"
        overlay.write_text(json.dumps([row]))
        receipt = subprocess.check_output([args.driver,"--source",source,"--admit-function",name,
                                          "--contracts",overlay,"--lean",args.lean],text=True,timeout=420)
        result = json.loads(receipt)
        assert result["status"]=="verified_with_trust" and result["witness"]["verdict"]=="accepted"
        (args.results/(stem+".json")).write_text(receipt)
        graph = result["lowering"]["ir"]
        agree(graph,0)
        dumped = subprocess.check_output([args.kernel,"--dump"],input=graph,text=True)
        assert dumped == graph
        # Derive the copied values from the actual successful and failed CFG paths.
        check_values = folder/"Copies.lean"
        check_values.write_text("import ResourceCFG\nopen CRust.ResourceCFG\n"
            +"private def pg := decodeFunctionGraph "+json.dumps(graph)+"\n"
            +"""private def copies (outcome : Nat) : Option (List Int × Int) := do
  let p ← pg
  let s := initialStore p
  let start : ExecutionPoint := ⟨0,0,s,AllocationHistory.entry s (fun _ => none),[],0⟩
  let first ← nextPoint p start outcome
  let rec finish : Nat → ExecutionPoint → Option (List Int × Int)
    | 0, _ => none
    | fuel+1, q => do
      if let some (f,r) := evaluateReturnAt p q [] then
        let loads := f.definitions.reverse.filterMap fun (_,d) => match d.origin with
          | .field .. => some d.value.z
          | _ => none
        return (loads,r.value.z)
      let [next] ← allNextPoints p q | none
      finish fuel next
  finish (p.blocks.length+1) first
"""+f"#guard copies 0 = some ({values},{values[0 if stem=='pair' else 1]})\n"
            +"#guard copies 1 = some ([],0)\n")
        subprocess.run([args.lean,check_values],env=env,check=True,timeout=90)
        if stem != "pair":
            continue
        def changed(before,after):
            assert before in graph
            return graph.replace(before,after)
        for before,after,code in [
            ("allocator_alignment 0 4\n","",1),("allocator_alignment 0 4","allocator_alignment 0 2",1),
            ("extent_literal 2 8","extent_literal 2 4",1),("0 8 4 4 0 4","0 8 4 4 0 0",2),
            ("int 32 32","int 16 32",2),("int 32 32","int 32 0",2),
            ("store_member 1 0","store_member 0 0",2),("store_member 1 0","store_member 1 1",2),
            ("  store_member 1 0 1 int 32 32 5 2 @14","  define_int 11 @14",1),
            ("5 2 @14","5 22 @14",2),
            ("define_int 19 @13","shared 1 3 @12\n  define_int 19 @13",2),
            ("end 3 @16","store_member 1 0 0 int 32 0 5 0 @16",1)]:
            agree(changed(before,after),code)
        # Reallocate into exactly the same owner slot and try to load its old fields.
        reused = graph.replace("  shared 1 3 @16", "  destroy_with 1 0 @15\n"
            "  try_alloc_sized 1 0 2 @15 6 7\nblock 6\n  shared 1 3 @16").replace(
            "return_value 5 7\nblock 6","return_value 6 1\nblock 7").replace("block 7\n  return\n","block 7\n  return_int 0\n")
        agree(reused,1)
        tx = Translation(args.clang,[source],[],[],[],scoped_admission=True)
        try:
            ast,_ = tx.parse(source,args.audit,[name],resource_operands=True,layout_operands=True,
                             function_contracts=overlay.read_bytes())
            assert check(tx,ast,source,name,graph)
            for before,after in [("5 4 @15","5 0 @15"),("5 7\nblock 6","5 10\nblock 6"),
                    ("0 0 int 32 0 5 4","0 1 int 32 32 5 4"),("allocator_alignment 0 4","allocator_alignment 0 8"),
                    ("  store_member 1 0 0 int 32 0 5 4 @15","  define_int 23 @15")]:
                other = changed(before,after)
                agree(other,0)
                try:
                    check(tx,ast,source,name,other)
                except ValueError:
                    pass
                else:
                    raise AssertionError("source-correspondence accepted "+other)
        finally:
            tx.close()
print("Two source receipts, copied values checked after destruction, semantic and correspondence mutations refused")
