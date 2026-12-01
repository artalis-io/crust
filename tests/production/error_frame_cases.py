from pathlib import Path
import json
import sys
import tempfile
root=Path(__file__).resolve().parents[2]
sys.path.insert(0,str(root/"src/production"))
from error_frame import check_failures
from translation import Translation
clang,plugin,checkout,*systems=sys.argv[1:]
keel=Path(checkout).resolve()
source=keel/"src/protocols/http/http_body_reader_multipart.c"
roles=json.loads((root/"src/production/keel-errors.json").read_text())
spec=json.loads((root/"src/production/multipart.json").read_text())
before,after=source.read_text().split("static KlHttpMultipartEvent mp_fail(",1)
variants=["","mr->cur_name = NULL;", "mr->input_cap = 0;", "mp_destroy(&mr->base);"]
with tempfile.TemporaryDirectory() as tmp:
    path=Path(tmp)/source.name
    for change in variants:
        path.write_text(before+"static KlHttpMultipartEvent mp_fail("+after.replace("mr->last_error = code;",
                        "mr->last_error = code;"+change,1))
        tx=Translation(clang,[path],[source.parent,keel/"include",keel/"src"],[keel/"src"],systems)
        try:
            ast,_=tx.parse(path,plugin,[*roles["functions"],spec["destructor"],spec["release"],*spec["clear_helpers"]])
            try: result=check_failures(ast,spec,roles)
            except ValueError:
                assert change
            else:
                assert not change and result["preserved_presence_masks"]==32
        finally: tx.close()
print("three error helpers preserve all 32 inventories; three adverse cases rejected")
