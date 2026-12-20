#!/usr/bin/env python3
# mk.py NAME FORM OUT [scalar|void] : FORM = record-shared | record-exclusive | pure
import json, sys
name, form, out = sys.argv[1:4]
res = sys.argv[4] if len(sys.argv) > 4 else "scalar"
inputs = sys.argv[5].split(",") if len(sys.argv) > 5 and sys.argv[5] else []
reg = json.load(open("/Users/mark/artalis.io/src/crust/tests/ownership_adoption/generality/registration.json"))
f = next(x for x in reg["functions"] if x["function"] == name)
prims = json.load(open("/Users/mark/artalis.io/src/crust/tests/ownership_adoption/keel/buf_on_data.json"))[:3]
row = {"function": name, "linkage": f["linkage"], "evidence": "definition"}
if form.startswith("record"):
    row.update(permissions=[{"parameter": 0, "permission": form.split("-")[1]}], effects=[], result={res: True},
               entry={"container": "KlHttpResponse", "first_member": "alloc", "alignment": 8, "descriptor": "alloc",
                      "owned": "hdr_buf", "nullable": False, "extent": "hdr_cap", "scalars": ["hdr_len", "hdr_cap"],
                      "relations": [{"le": ["hdr_len", "hdr_cap"]}]})
    if form.endswith("exclusive"):
        row["entry"]["exit_relations"] = [{"le": ["hdr_len", "hdr_cap"]}]
    if inputs:
        row["inputs"] = [{"parameter": i + 1, "kind": {"b": "byte_source", "s": "size"}[k]} for i, k in enumerate(inputs)]
    rows = prims + [row]
else:
    row.update(permissions=[], effects=[], result={"scalar": True})
    rows = [row]
json.dump(rows, open(out, "w"), indent=1)
