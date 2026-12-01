"""Check constructor suffix mutation obligations on real source and real headers."""
import json
from pathlib import Path
import sys
import tempfile

root=Path(__file__).resolve().parents[2]
sys.path.insert(0,str(root/"src/production"))
from construction10 import verify
from translation import Translation

clang,audit,checkout,*systems=sys.argv[1:]
keel=Path(checkout).resolve()
src=keel/"src/protocols/http/http_body_reader_multipart.c"
roles=json.loads((root/"src/production/construction10.json").read_text())
spec=json.loads((root/"src/production/multipart.json").read_text())

def check(path, window=None):
    tx=Translation(clang,[path],[keel/"src",keel/"include",src.parent],[keel/"src"],systems)
    try:
        ast,_=tx.parse(path,audit,[roles["factory"],roles["allocate"],spec["release"],spec["destructor"],*spec["clear_helpers"]])
        return verify(ast,spec,roles,tx.size_width(),window)
    finally:
        tx.close()

assert check(src)["composed_destructor"]=={"present":[],"releases":["$parent"]}
prefix,suffix=src.read_text().rsplit("KlHttpBodyReader *kl_http_body_reader_multipart(",1)
cases=[
    ("kl_malloc(alloc, sizeof(*mr))","kl_malloc(alloc, sizeof(mr))","root size"),
    ("if (!mr) return NULL;","if (mr) return NULL;","failure predicate"),
    ("memset(mr, 0, sizeof(*mr));","memset(mr, 1, sizeof(*mr));","whole zero-fill"),
    ("mr->base.destroy    = mp_destroy;","mr->base.destroy    = mp_on_error;","wrong consumer"),
    ("mr->alloc           = alloc;","mr->alloc = alloc; mr->input_buf = kl_malloc(alloc, 16);","owned field"),
    ("mr->alloc           = alloc;","", "incomplete publication"),
    ("memcpy(mr->delimiter + 4,", "memcpy(mr->delimiter + 7,","out-of-bounds inline copy"),
    ("if (user_data) {","if (alloc) {","configuration guard"),
    ("return &mr->base;", "return NULL;", "first-member transfer"),
]
with tempfile.TemporaryDirectory() as tmp:
    path=Path(tmp)/src.name
    for old,new,reason in cases:
        assert suffix.count(old)==1,old
        path.write_text(prefix+"KlHttpBodyReader *kl_http_body_reader_multipart("+suffix.replace(old,new))
        try:
            check(path)
        except ValueError as ex:
            assert reason in str(ex),(new,reason,str(ex))
        else:
            raise AssertionError(new)
    window=json.loads((root/"src/production/keel-window.json").read_text())
    assert check(src,window)["window_at_publication"]["length"]==0
    path.write_text(prefix+"KlHttpBodyReader *kl_http_body_reader_multipart("+suffix.replace(
        "mr->delimiter_len = 4 + bnd_len;", "mr->input_len = 4 + bnd_len;"))
    try:
        check(path,window)
    except ValueError as exc:
        assert "constructed empty window" in str(exc)
    else:
        raise AssertionError("nonzero length with no backing storage")
print(f"actual factory suffix established destructor entry; {len(cases)} source mutations rejected")
