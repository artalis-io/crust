"""Qualify the same source provider against two real callers and corrupt imports."""
import argparse
import json
from pathlib import Path
import subprocess
import os
import tempfile

here = Path(__file__).resolve().parent
parser = argparse.ArgumentParser(description=__doc__)
for tool in ("driver", "lean", "results","modules"):
    parser.add_argument("--"+tool, required=True, type=Path)
opts = parser.parse_args()
opts.results.mkdir(parents=True, exist_ok=True)
original = here/"lifecycle.c"
rows = json.loads((here/"contracts.json").read_text())

def run(source, name, overlay, expected=None):
    cmd = [opts.driver, "--source", source, "--admit-function", name, "--contracts", overlay, "--lean", opts.lean]
    if expected is not None:
        cmd.extend(["--expect-return", str(expected)])
    proc = subprocess.run(cmd, text=True, capture_output=True)
    return proc.returncode, json.loads(proc.stdout)

with tempfile.TemporaryDirectory() as work:
    work = Path(work)
    only = work/"provider.json"
    only.write_text(json.dumps(rows[1:]))
    status, provider = run(original,"assign",only)
    assert status == 0 and provider["witness"]["entry_satisfiable"], provider
    (opts.results/"provider.json").write_text(json.dumps(provider,indent=2)+"\n")
    for label, src in [("original",original),("larger",work/"larger.c")]:
        if src != original:
            src.write_text(original.read_text().replace("malloc(sizeof *p)","malloc(16UL)").replace("23","37"))
        status, caller = run(src,"lifecycle",here/"contracts.json",0)
        assert status == 0 and caller["ownership"] == "native-invocation-checked", caller
        applied = caller["modular_application"]
        assert applied["verdict"] == "accepted" and applied["all_returns"] == 0
        assert applied["graph_sha256"] == provider["witness"]["graph_sha256"]
        assert applied["caller_graph_sha256"] == caller["witness"]["graph_sha256"]
        (opts.results/(label+".json")).write_text(json.dumps(caller,indent=2)+"\n")
    # Replay corrupted caller inputs with the original provider theorem. A
    # type-compatible wrong scalar is detected by the caller postcondition.
    caller = json.loads((opts.results/"original.json").read_text())
    wire = caller["lowering"]["ir"]
    original_witness = caller["modular_application"]["certificate"]
    module = original_witness[:original_witness.index("private def callerWire")]
    module += """
private def accepts (wire : String) : Bool := Id.run do
  let some caller := decodeFunctionGraph wire | return false
  let rules := writeInvoke caller graph 1 place cert
  let s := initialStore caller
  return checkBlocksWith rules.invoke caller (some 0) (caller.blocks.length+1)
    ⟨0,0,s,AllocationHistory.entry s (fun _ => none),[],0⟩
"""
    module += "#guard accepts "+json.dumps(wire)+"\n"
    negatives = [
        ("allocator_alignment 0 4\n",""),
        ("allocator_alignment 0 4","allocator_alignment 0 2"),
        ("extent_literal 2 8","extent_literal 2 4"),
        ("extent_literal 2 8\n",""),
        ("args place 3 int 5 4","args place 3 int 5 2"),
        ("args place 3 int 5 4","args place 5 int 5 4"),
        ("exclusive 1 3 @21","shared 1 5 @21\n  exclusive 1 3 @21"),
        ("store_member 6 0 0 int 32 0","store_member 6 0 1 int 32 32"),
    ]
    for before, after in negatives:
        assert wire.count(before) == 1
        module += "#guard !accepts "+json.dumps(wire.replace(before,after))+"\n"
    checked = work/"Corruptions.lean"
    checked.write_text(module)
    subprocess.run([opts.lean,checked],env=dict(os.environ,LEAN_PATH=str(opts.modules)),check=True)
    too_small = work/"small.c"
    too_small.write_text(original.read_text().replace("malloc(sizeof *p)","malloc(4UL)"))
    status, rejected = run(too_small,"lifecycle",here/"contracts.json",0)
    assert status == 2 and "-Walloc-size" in rejected["reason"], rejected  # configured frontend refusal
    constant = work/"constant.c"
    constant.write_text(original.read_text().replace("receiver->value = value","receiver->value = 23"))
    status, rejected = run(constant,"assign",only)
    assert status == 2 and "mutable-provider replay refused" in rejected["reason"], rejected
