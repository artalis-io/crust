"""One benchmark case against one frozen tree. Run under /usr/bin/time -l.

  case.py TREE LEAN cold          compile Ownership + ResourceCFG from source
                                  (old: the former compile_model commands; new: lean_model --rebuild)
  case.py TREE LEAN invocation    witness.replay_invocation on the Stage A acceptance graph
  case.py TREE LEAN certificate   witness._replay_provider_certificate on the owned-children certificate
"""
import json
import os
from pathlib import Path
import subprocess
import sys
import tempfile
import time

tree, lean, case = Path(sys.argv[1]), Path(sys.argv[2]), sys.argv[3]
sys.path[:0] = [str(tree / "src/contracts"), str(tree / "src/admission")]
receipts = Path("/private/tmp/crust-alloc-qual/snapshot/tests/contracts")
new = (tree / "src/contracts/lean_model.py").exists()
start = time.monotonic()
if case == "cold":
    with tempfile.TemporaryDirectory() as work:
        if new:
            os.environ["CRUST_LEAN_MODEL_CACHE"] = work
            import lean_model
            model = lean_model.shared(lean, ("ResourceCFG",), rebuild=True)
            result = model.provenance["artifacts"]
        else:
            import witness
            formal, ownership, model, env, _ = witness.model_environment(lean)
            witness.compile_model(lean, Path(work), formal, ownership, model, env)
            result = {p.name: __import__("hashlib").sha256(p.read_bytes()).hexdigest() for p in sorted(Path(work).glob("*.olean"))}
elif case == "invocation":
    import witness
    graph = json.loads(Path("/private/tmp/crust-infra-qual/snapshot/tests/contracts/allocator_instances/receipts/keel/acquire_pair.receipt.json").read_text())["lowering"]["ir"]
    result = witness.replay_invocation(lean, graph)["verdict"]
elif case == "certificate":
    import witness
    receipt = json.loads((receipts / "owned_children/receipts/additional.json").read_text())
    result = witness._replay_provider_certificate(lean, receipt["lowering"]["ir"], receipt["witness"]["certificate"],
                                                  "OutcomePath.void", None, None)["verdict"]
else:
    raise SystemExit("unknown case")
print(json.dumps({"tree": str(tree), "case": case, "seconds": round(time.monotonic() - start, 2), "result": result}))
