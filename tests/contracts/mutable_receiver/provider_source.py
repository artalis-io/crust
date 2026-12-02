"""Check the configured provider graph separately from closed caller execution."""
import argparse
import json
from pathlib import Path
import subprocess
import sys
import tempfile

here = Path(__file__).resolve().parent
root = here.parents[2]
sys.path[:0] = [str(root/"src/admission"), str(root/"src/contracts")]
from function_effects import normalize
from translation import Translation
from typed_memory_correspondence import check

parser = argparse.ArgumentParser(description=__doc__)
for tool in ("clang", "plugin", "kernel", "lean"):
    parser.add_argument("--"+tool, required=True, type=Path)
args = parser.parse_args()
source = here/"lifecycle.c"
provider = normalize(json.loads((here/"contracts.json").read_bytes())[1])
tx = Translation(args.clang, [source], [], [], [], scoped_admission=True)
try:
    ast, _ = tx.parse(source, args.plugin, ["assign"], layout_operands=True,
                      resource_operands=True, function_contracts=json.dumps([provider]).encode())
    graph = tx.lowered["assign"]["ir"]
    def compare(candidate):
        return check(tx, ast, source, "assign", candidate, declarations=[provider])
    compare(graph)
    native = subprocess.run([args.kernel, "--dump"], input=graph, text=True, capture_output=True, check=True)
    assert native.stdout == graph
    closed = subprocess.run([args.kernel], input=graph, text=True, capture_output=True)
    assert closed.returncode != 0 and "parametric entry requires provider certificate" in closed.stderr
    for original, altered in [
        ("argument_int 1", "define_int 23"),
        ("argument_int 1", "argument_int 0"),
        ("store_member 0 0 0 int 32 0", "store_member 0 0 1 int 32 32"),
        ("return_value 0 0", "return_int 23"),
        ("integer_record 0 8 4 4", "integer_record 0 8 8 4"),
    ]:
        assert graph.count(original) == 1
        try:
            compare(graph.replace(original, altered))
        except (ValueError, KeyError, IndexError):
            continue
        raise AssertionError("altered graph accepted: "+altered)
    store, = [line for line in graph.splitlines() if line.strip().startswith("store_member ")]
    invalid = graph.replace(store,"  set_null 0 @10")
    rejected = subprocess.run([args.kernel,"--dump"],input=invalid,text=True,capture_output=True)
    assert rejected.returncode != 0 and not rejected.stdout
    with tempfile.TemporaryDirectory() as work:
        script = Path(work)/"Decode.lean"
        script.write_text("import ResourceCFG\nopen CRust.ResourceCFG\nprivate def wire := " +
                          json.dumps(graph) + "\n#guard (decodeProviderGraph wire).isSome\n" +
                          "#guard (decodeFunctionGraph wire).isNone\n" +
                          "#guard (decodeProviderGraph " + json.dumps(invalid) + ").isNone\n")
        subprocess.run([args.lean, script], check=True)
finally:
    tx.close()
