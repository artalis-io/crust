"""Mutate the actual reserve-to-append control flow in temporary copies of Keel."""
import json
from pathlib import Path
import sys
import tempfile

root=Path(__file__).resolve().parents[2]
sys.path.insert(0,str(root/"src/production"))
from compose_input import verify
from translation import Translation

clang,plugin,checkout,*systems=sys.argv[1:]
keel=Path(checkout).resolve()
source=keel/"src/protocols/http/http_body_reader_multipart.c"
original=source.read_text()
cases=[
    ("additional <= mr->input_cap - mr->input_off - mr->input_len",
     "additional <= mr->input_cap - mr->input_len"),
    ("mr->input_off > 0 &&","mr->input_off >= 0 &&"),
    ("mr->input_off + mr->input_len, additional, limit","mr->input_len, additional, limit"),
    ("mr->input = mr->input_buf + mr->input_off;","mr->input = mr->input_buf;"),
    ("mp_input_reserve(mr, len) < 0","mp_input_reserve(mr, len) > 0"),
    ("memcpy(mr->input + mr->input_len, data, len);","memcpy(mr->input, data, len);"),
    ("mr->input_len += len;","mr->input_len += mr->input_off;"),
    ("len > SIZE_MAX - mr->total_received","len > SIZE_MAX - mr->input_len"),
    ("mr->state == KL_HTTP_MP_S_DONE","mr->state == KL_HTTP_MP_S_BODY"),
    ("KL_HTTP_MP_S_ERROR            /*","KL_HTTP_MP_S_ERROR = KL_HTTP_MP_S_DONE /*"),
    ("mr->state = KL_HTTP_MP_S_ERROR;\n        mr->last_error = KL_HTTP_MP_ERR_INPUT_OVERFLOW;",
     "mr->input_buf = NULL;\n        mr->last_error = KL_HTTP_MP_ERR_INPUT_OVERFLOW;"),
    ("mr->base.on_data    = mp_on_data;","mr->base.on_data    = NULL;"),
]
with tempfile.TemporaryDirectory() as d:
    path=Path(d)/source.name
    def check(text):
        path.write_text(text)
        tx=Translation(clang,[path],[source.parent,keel/"include",keel/"src"],[keel/"src"],systems)
        try:
            return verify(tx,path,plugin)
        finally:
            tx.close()
    report=check(original)
    assert report["local_replays"]["destructor_masks"]==32
    assert len(report["arithmetic_edges"])==14
    # A less efficient helper may *fall through* with room after compaction.
    # The growth contract then permits success without replacement.
    old="if (additional <= mr->input_cap - mr->input_len) return 0;"
    assert original.count(old)==1
    assert check(original.replace(old,""))["status"]=="verified_with_trust"
    for old,new in cases:
        assert old in original,old
        try:
            check(original.replace(old,new,1))
        except (ValueError,KeyError):
            continue
        raise AssertionError("accepted composition mutant: "+new)
print(f"{len(cases)} incorrect production compositions rejected; 2 valid paths checked")
