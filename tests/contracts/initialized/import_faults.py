"""Check that the public client cannot import a stronger or unrelated getter summary."""
from copy import deepcopy
import json
from pathlib import Path
import subprocess
import sys
import tempfile

here = Path(__file__).resolve().parent
sys.path.insert(0, str(here.parents[2] / "src/contracts"))
from borrow_import import check_borrow_import
from schema import Schema, Unsupported

receipt = json.loads(subprocess.check_output([sys.argv[1], "--source", here/"provider.c",
    "--client", here/"client.c", "--contracts", here/"effects.json"]))
spec = Schema(json.loads((here/"effects.json").read_text()))
p = receipt["established"]["constructor"]
getter = receipt["public_contract"]["borrowed_result"]
linkage = p["linkage"]

check_borrow_import(spec, p, getter, linkage)

def refuse(producer, summary):
    try:
        check_borrow_import(spec, producer, summary, linkage)
    except Unsupported:
        return
    raise AssertionError("altered public contract was imported")

for changes in ({"bytes": getter["bytes"] + 1}, {"backing_field": "capacity"},
                {"receiver_parameter": 1}, {"function": spec.roles["consume"]}, {"effect": "exclusive_result"},
                {"signature": linkage[spec.roles["consume"]]}, {"status": "unsupported"}):
    refuse(p, {**getter, **changes})

child = str(p["field_slots"]["data"])
prefix = next(row for row in p["ir"].splitlines() if row.startswith(f"prefix_result {child} "))
for bad in ("", prefix.replace(f"prefix_result {child} ", "prefix_result 999 "), prefix + "\n" + prefix):
    refuse({**p, "ir": p["ir"].replace(prefix, bad)}, getter)

key = prefix.split()[2]
extent = next(row for row in p["ir"].splitlines() if row.startswith(f"extent_literal {key} "))
for bad in ("", extent + "0", extent + "\n" + extent):
    refuse({**p, "ir": p["ir"].replace(extent, bad)}, getter)

# Refusing both directions prevents a nullable provider from being used as a
# guaranteed nonnull provider, even if its successful path proves the prefix.
refuse(p, {**getter, "nullable": True})
nullable_spec = deepcopy(spec)
nullable_spec.functions[nullable_spec.roles["borrow_bytes"]]["nullable"] = True
try:
    check_borrow_import(nullable_spec, p, getter, linkage)
except Unsupported:
    pass
else:
    raise AssertionError("nullable provider treated as unconditionally nonnull")
print("Genuine fixed-prefix contract imported and fifteen altered contracts refused")

# Distinct children can have identical allocators, extents and initialized
# lengths. A swapped field table, even accompanied by a swapped export header,
# cannot bind the caller's loan to the sibling allocation.
overlay = json.loads((here / "effects.json").read_text())
fields = overlay["resources"]["packet_resource"]["fields"]
fields["same_size_sibling"] = {**fields["data"], "count": "sibling_capacity"}
fields["sibling_capacity"] = {"kind": "size"}
multiple = Schema(overlay)
source = (here / "provider.c").read_text().replace(
    "unsigned char *data;", "unsigned char *data; size_t sibling_capacity; unsigned char *same_size_sibling;")
source = source.replace("p->data[0] = 65;", """p->sibling_capacity = 4;
    p->same_size_sibling = allocate_bytes(p->sibling_capacity);
    if (!p->same_size_sibling) { release_bytes(p->data); release_bytes(p); return 0; }
    p->same_size_sibling[0] = 4;
    p->same_size_sibling[1] = 7;
    p->data[0] = 65;""").replace("release_bytes(p->data);\n    release_bytes(p);",
                                 "release_bytes(p->same_size_sibling); release_bytes(p->data);\n    release_bytes(p);")
with tempfile.TemporaryDirectory() as work:
    folder = Path(work)
    producer, contracts = folder/"provider.c", folder/"contract.json"
    producer.write_text(source)
    contracts.write_text(json.dumps(overlay))
    receipt = json.loads(subprocess.check_output([sys.argv[1], "--source", producer,
        "--client", here/"client.c", "--contracts", contracts]))
metadata = receipt["established"]["constructor"]
getter = receipt["public_contract"]["borrowed_result"]
linkage = metadata["linkage"]
table = metadata["field_slots"]
assert check_borrow_import(multiple, metadata, getter, linkage) == table["data"]
swapped = {"data":table["same_size_sibling"], "same_size_sibling":table["data"]}
rows = metadata["ir"].splitlines()
shape = next(i for i, row in enumerate(rows) if row.startswith("aggregate_result "))

def bad_table(producer):
    try:
        check_borrow_import(multiple, producer, getter, linkage)
    except Unsupported:
        return
    raise AssertionError("borrowed result admitted with substituted backing identity")

bad_table({**metadata, "field_slots":swapped})
shape_parts = rows[shape].split()
shape_parts[-2:] = reversed(shape_parts[-2:])
rows[shape] = " ".join(shape_parts)
bad_table({**metadata, "ir":"\n".join(rows) + "\n"})
bad_table({**metadata, "field_slots":swapped, "ir":"\n".join(rows) + "\n"})
print("Equal-range sibling slot substitutions refused")
