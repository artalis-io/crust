"""Inject graph faults while retaining the admitted C constructor and source locations."""
import argparse
from copy import deepcopy
import json
from pathlib import Path
import subprocess
import sys

here = Path(__file__).resolve().parent
sys.path.insert(0, str(here.parents[2] / "src/contracts"))
from init_correspondence import validate_byte_stores

p = argparse.ArgumentParser()
p.add_argument("--clang", type=Path, required=True)
p.add_argument("--driver", type=Path, required=True)
args = p.parse_args()
ast = json.loads(subprocess.check_output([args.clang, "-std=c11", "-Xclang", "-ast-dump=json",
                                          "-fsyntax-only", here/"provider.c"]))
report = json.loads(subprocess.check_output([args.driver, "--source", here/"provider.c",
                     "--client", here/"client.c", "--contracts", here/"effects.json"]))
provider = report["established"]["constructor"]
graph = provider["ir"]
fields = [field for decl in ast["inner"] if decl.get("kind") == "RecordDecl"
          for field in decl.get("inner", []) if field.get("name") == "data"]
assert len(fields) == 1
child = next(int(line.split()[1]) for line in graph.splitlines() if line.startswith("prefix_result "))
field_slots = {fields[0]["id"]: child}

def check(ir, rows):
    return validate_byte_stores(ast, "packet_new", ir, rows, field_slots)

def expect_failure(ir, rows):
    try:
        check(ir, rows)
    except ValueError:
        return
    raise AssertionError("altered byte-store evidence was accepted")

# Rebuild the instruction-to-source sequence from the published lowering trace.
rows = provider["source_effects"]
assert check(graph, rows)["source_stores"] == 2
lines = graph.splitlines()
idx = next(i for i, line in enumerate(lines) if line.split()[:1] == ["init_bytes"])
view = lines[idx].split()[1]
range_idx = next(i for i, line in enumerate(lines) if line.split()[:2] == ["view_range", view])
for column, altered in ((2, "3"), (3, "2"), (4, "shared")):
    faulty = lines.copy()
    parts = faulty[range_idx].split()
    parts[column] = altered
    faulty[range_idx] = " ".join(parts)
    expect_failure("\n".join(faulty), rows)
faulty = lines.copy()
binding = faulty[idx-1].split()
assert binding[0] == "view_bind"
binding[1] = str(child + 1)
faulty[idx-1] = " ".join(binding)
expect_failure("\n".join(faulty), rows)
# Disappear the same instruction from both serialized CFG and lowering trace.
missing = deepcopy(rows)
site = next(row["source_offset"] for row in rows if row["effect"].startswith("init_bytes"))
indices = {row["block"]: [] for row in rows}
for row in rows:
    indices[row["block"]].append(row)
bad_graph = []
block = None
for line in lines:
    parts = line.split()
    if parts[0] == "block":
        block = int(parts[1])
    elif block is not None:
        row = indices[block].pop(0)
        if row["effect"].startswith("init_bytes") and row["source_offset"] == site:
            missing.remove(row)
            continue
    bad_graph.append(line)
expect_failure("\n".join(bad_graph), missing)
print("Five corrupted byte-store graphs rejected against the original C source")
