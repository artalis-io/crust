"""Real-source reserve-helper regressions under the pinned audit and target ABI."""
from pathlib import Path
import sys
import tempfile
import json

root=Path(__file__).resolve().parents[2]
sys.path.insert(0,str(root/"src/production"))
from growth import Reserve, target_size_type
from translation import Translation

clang,audit,checkout,*systems=sys.argv[1:]
keel=Path(checkout).resolve()
src=keel/"src/protocols/http/http_body_reader_multipart.c"
role=json.loads((root/"src/production/growth.json").read_text())

def check(path):
    tx=Translation(clang,[path],[keel/"src",keel/"include",src.parent],[keel/"src"],systems)
    try:
        ast,_=tx.parse(path,audit,[role["helper"],role["resize"]])
        return Reserve(ast,role,tx.size_width(),target_size_type(tx)).check()
    finally:
        tx.close()

assert check(src)["induction_checks"]
before,tail=src.read_text().split("static int mp_grow_buf(",1)
helper,after=tail.split("/* Make room",1)
cases=[
    ("if (additional > SIZE_MAX - cur_len) return -1;", "", "addition overflows"),
    ("new_cap *= 2;", "new_cap *= 1;", "variant fails"),
    ("SIZE_MAX / 2", "SIZE_MAX / 1", "product overflows"),
    ("new_cap = need; break;", "new_cap = 0; break;", "ALLOW"), # guard after the loop returns failure
    ("kl_realloc(alloc, *buf, *cap, new_cap)", "kl_realloc(alloc, *buf, new_cap, new_cap)", "old extent mismatch"),
    ("if (!nb) return -1;", "if (!nb) { *buf = nb; return -1; }", "lost or duplicated"),
    ("*cap = new_cap;", "*cap = need;", "capacity mismatch"),
    ("*buf = nb;", "", "lost or duplicated"),
    ("if (need <= *cap) return 0;", "if (need >= *cap) return 0;", "insufficient capacity"),
]
with tempfile.TemporaryDirectory() as tmp:
    path=Path(tmp)/src.name
    for old,new,reason in cases:
        assert helper.count(old)==1
        path.write_text(before+"static int mp_grow_buf("+helper.replace(old,new)+"/* Make room"+after)
        try:
            check(path)
        except ValueError as e:
            assert reason!="ALLOW" and reason in str(e),(old,str(e),reason)
        else:
            assert reason=="ALLOW",old
print("actual nullable reserve and alternate guarded failure passed; eight mutations rejected")
