"""Independent scalar metadata, indexed writes, and old-value binding faults."""
import argparse
import json
from pathlib import Path
import subprocess
import sys
import tempfile

here = Path(__file__).resolve().parent
sys.path.insert(0,str(here.parents[2] / "src/contracts"))
from init_correspondence import validate_byte_stores
from schema import Unsupported

parser = argparse.ArgumentParser(description=__doc__)
parser.add_argument("--driver", required=True, type=Path)
parser.add_argument("--clang", required=True, type=Path)
args = parser.parse_args()
source = (here / "provider.c").read_text()
overlay = json.loads((here / "effects.json").read_text())
client = here.parent / "conditional/client.c"
index = "p->data[p->length++] = 65;"
terminator = "p->data[p->length] = 0;"
cases = [
    ("verified_with_trust", source),
    ("verified_with_trust", source.replace("length", "used")),
    ("rejected", source.replace("p->length++", "p->length")),
    ("rejected", source.replace(terminator, "")),
    ("unsupported", source.replace("p->length = 0;", "p->length = 0; release_bytes(p->data); release_bytes(p);"
                                   " p = allocate_bytes(sizeof(*p)); if (!p) return 0;")),
    ("rejected", source.replace("p->capacity = 4", "p->capacity = 3")),
    ("rejected", source.replace(index, index + "\n    p->length = 0;")),
    ("rejected", source.replace("p->length = 0;", "p->length = 1;")),
    ("rejected", source.replace("p->capacity = 2;", "")),
    ("unsupported", source.replace("p->capacity = 2;", "p->capacity = 0;")),
    ("unsupported", source.replace("p->data, p->capacity", "p->data, (unsigned short)p->capacity")),
    ("unsupported", source.replace(index, "p->data[++p->length] = 65;")),
    ("unsupported", source.replace(index, "p->data[p->length++] = p->length;")),
]
with tempfile.TemporaryDirectory() as work:
    f = Path(work) / "provider.c"
    spec = Path(work) / "contract.json"
    for i, (status,text) in enumerate(cases):
        f.write_text(text)
        spec.write_text(json.dumps(overlay).replace('"length"', '"used"') if i == 1 else json.dumps(overlay))
        r = subprocess.run([args.driver.resolve(),"--source",f,"--client",client,"--contracts",spec],
                           capture_output=True,text=True,timeout=60)
        result = json.loads(r.stdout)
        assert result["status"] == status and (r.returncode == 0) == (i < 2), (i,result.get("reason"))
        if i == 0:
            constructor = result["established"]["constructor"]
            info = constructor["source_call_correspondence"]["byte_stores"]
            assert info["postincrement_sites"] == 1 and info["metadata_requests"] == 2
            ast = json.loads(subprocess.check_output([args.clang,"-std=c11","-Xclang","-ast-dump=json",
                                                      "-fsyntax-only",f]))

    # Scalar equality and byte-prefix obligations individually hold on this
    # program. Only the optional relationship between the two is false.
    f.write_text(source.replace(terminator, terminator + "\n    p->length = 3;"))
    fields = overlay["resources"]["packet_resource"]["fields"]
    del fields["length"]["equals"]
    spec.write_text(json.dumps(overlay))
    original = f.read_text()
    for text in (source, source.replace("return p;", """
        unsigned char *extra = allocate_bytes(1);
        if (extra) {
            release_bytes(extra);
            p->length = 2;
        }
        return p;""")):
        f.write_text(text)
        result = json.loads(subprocess.check_output([args.driver.resolve(),"--source",f,"--client",client,"--contracts",spec]))
        assert result["status"] == "verified_with_trust"
        ir = result["established"]["constructor"]["ir"]
        assert "initialized_through " in ir and "metadata_result " not in ir
    f.write_text(original)
    fields["length"]["equals"] = 3
    for require, status in ((True, "rejected"), (False, "verified_with_trust")):
        if not require:
            del fields["data"]["initialized_through"]
        spec.write_text(json.dumps(overlay))
        r = subprocess.run([args.driver.resolve(),"--source",f,"--client",client,"--contracts",spec],
                           capture_output=True,text=True,timeout=60)
        result = json.loads(r.stdout)
        assert result["status"] == status and (r.returncode == 0) == (not require), result.get("reason")

def nodes(node):
    yield node
    for child in node.get("inner", []):
        yield from nodes(child)

fields = {n["name"]:n["id"] for n in nodes(ast) if n.get("kind") == "FieldDecl"}
ir = constructor["ir"]
rows = constructor["source_effects"]
words = [r.split() for r in ir.splitlines()]
child = next(int(w[1]) for w in words if w[0] == "prefix_result")
slot, one = next((int(w[1]), int(w[2])) for w in words if w[0] == "metadata_result")
capacity_slot = next(int(w[2]) for w in words if w[0] == "extent_relation")
constants = {}
for n in nodes(ast):
    if n.get("kind") == "BinaryOperator" and n.get("opcode") == "=":
        dst,rhs = n["inner"]
        if dst.get("referencedMemberDecl") in (fields["length"], fields["capacity"]):
            literals = [int(x["value"]) for x in nodes(rhs) if x["kind"] == "IntegerLiteral"]
            assert len(literals) == 1
            constants[rhs["id"]] = literals[0]

def check(graph, trace=rows):
    return validate_byte_stores(ast,"packet_new",graph,trace,{fields["data"]:child},
                                {fields["length"]:slot},constants,{fields["capacity"]:capacity_slot})

assert check(ir)["metadata_index_sites"] == 2
zero = next(int(w[1]) for w in words if w[0] == "extent_literal" and w[2] == "0")
first_window = next(w[1] for w in words if w[0] == "view_range" and w[2] == "0")
request = next(w for w in words if w[0] == "resize_size")
faults = [
    ir.replace(" ".join(request)+"\n",""),
    ir.replace(" ".join(request), f"resize_size {request[1]} {slot}"),
    ir.replace(" ".join(request), f"resize_size 0 {capacity_slot}"),
    ir.replace(f"view_index {first_window} {slot}\n", ""),
    ir.replace(f"view_index {first_window} {slot}\n", f"view_index {first_window} {slot+1}\n"),
    ir.replace("view_range " + first_window + " 0 1", "view_range " + first_window + " 1 1"),
    ir.replace(f"extent_set {one} {slot} @", f"extent_set {zero} {slot} @"),
    ir.replace(f"extent_set {zero} {slot} @",f"extent_set {one} {slot} @"),
]
for bad in faults:
    assert bad != ir
    try:
        check(bad)
    except Unsupported:
        continue
    raise AssertionError("incorrect index, increment or original store escaped independent validation")

# A plausible numerical value cannot survive the destruction of the aggregate
# containing its field. Keep the trace length and block alignment consistent so
# the independent store validator must reject for the lifetime-specific reason.
root, allocator = next(w[1:3] for w in words if w[0] == "aggregate_result")
bind = next(r for r in rows if r["effect"].split()[:3] == ["view_bind",str(child),first_window])
death = f"destroy_with {root} {allocator} @1"
trace = rows.copy()
trace.insert(rows.index(bind), dict(bind, effect=death))
needle = f"view_bind {child} {first_window} @"
bad = ir.replace(needle, death + "\n" + needle, 1)
try:
    check(bad,trace)
except Unsupported as exc:
    assert "pre-store scalar metadata" in str(exc), exc
else:
    raise AssertionError("expired aggregate metadata used as a live byte index")
print(f"{len(cases)+4} source judgments and {len(faults)+1} independent operand or lifetime fault injections passed")
