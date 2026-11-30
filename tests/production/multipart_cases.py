"""Destructor qualification against all nullable subsets in the real Keel source."""
import json
from pathlib import Path
import subprocess
import sys
import tempfile

root = Path(__file__).resolve().parents[2]
sys.path.insert(0,str(root/"src/production"))
from multipart import verify_destructor
from translation import Translation

clang,plugin,checkout,*systems = sys.argv[1:]
keel = Path(checkout).resolve()
src = keel/"src/protocols/http/http_body_reader_multipart.c"
spec = json.loads((root/"src/production/multipart.json").read_text())
source = src.read_text()
names = [spec["destructor"],spec["release"],*spec["clear_helpers"]]

def check(path):
    tx = Translation(clang,[path],[keel/"src",keel/"include",src.parent],[keel/"src"],systems)
    try:
        ast,_ = tx.parse(path,plugin,names)
        return verify_destructor(ast,spec)
    finally:
        tx.close()

report = check(src)
assert len(report["cases"]) == 32
for case in report["cases"]:
    assert case["releases"] == [*case["present"],"$parent"]

child = "if (mr->input_buf) kl_free(mr->alloc, mr->input_buf, mr->input_cap);"
parent = "kl_free(mr->alloc, mr, sizeof(*mr));"
clear = "mp_free_str(mr->alloc, &mr->cur_filename, &mr->cur_filename_len);"
mutations = [
    (child,"","outstanding child"),
    (child,child+"\n    "+child,"consumed allocation identity"),
    (child,child.replace("if (mr->input_buf)", "if (mr->hdr)"),"absent slot metadata"),
    (child,child.replace(", mr->input_buf,",", mr->input,"),"framed field"),
    (child,child.replace("mr->input_cap","mr->hdr_cap"),"absent slot metadata"),
    (child,parent+"\n    "+child,"read after destruction"),
    (clear,clear.replace("cur_filename_len","cur_name_len"),"matching owner and extent"),
    ("kl_free(alloc, *p, *len + 1);","kl_free(alloc, *p, *len);","release extent"),
    ("*p = NULL;","*len = 0;","restore empty slot"),
    ("kl_free(alloc, *p, *len + 1);","*p = NULL;","discard a live owner"),
    (parent,"","normal return leaves"),
]
with tempfile.TemporaryDirectory() as tmp:
    # The selected translation profile retains all project includes. Rebase
    # this one relative include for the temporary source copies.
    template = source.replace('"../../allocator_validate.h"','"allocator_validate.h"')
    path = Path(tmp)/"reader.c"
    for old,new,reason in mutations:
        name = "mp_destroy" if "mr->" in old else "mp_free_str"
        start = template.index("static void "+name+"(")
        end = template.index("\n}",start) + 2
        selected = template[start:end]
        assert selected.count(old)==1,old
        path.write_text(template[:start]+selected.replace(old,new)+template[end:])
        try:
            check(path)
        except ValueError as exc:
            assert reason in str(exc),(old,new,reason,str(exc))
        else:
            raise AssertionError((old,new))
print(f"actual destructor verified on 32 presence masks; {len(mutations)} production-source mutations rejected")
