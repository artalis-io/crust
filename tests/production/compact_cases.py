"""Qualify the actual memmove block under the explicit exclusive window predicate."""
from pathlib import Path
import json
import sys
import tempfile
root=Path(__file__).resolve().parents[2]
sys.path.insert(0,str(root/"src/production"))
from compact import verify_block
from translation import Translation

clang,plugin,checkout,*systems=sys.argv[1:]
keel=Path(checkout).resolve()
src=keel/"src/protocols/http/http_body_reader_multipart.c"
spec=json.loads((root/"src/production/keel-compact.json").read_text())
before,rest=src.read_text().split("static int mp_input_reserve(",1)
region,after=rest.split("static int mp_hdr_reserve(",1)
cases=[("if (mr->input_len > 0) memmove", "mr->input = mr->input_buf; if (mr->input_len > 0) memmove"),
       ("mr->work += mr->input_len;", "if (additional <= mr->input_len) return 0; mr->work += mr->input_len;"),
       ("memmove(mr->input_buf, mr->input, mr->input_len)","memmove(mr->input, mr->input_buf, mr->input_len)"),
       ("mr->input_off = 0;","mr->input_off = mr->input_len;"),
       ("mr->input = mr->input_buf;","mr->input = mr->input;"),
       ("additional <= mr->input_cap - mr->input_len) return 0","additional <= mr->input_cap) return 0"),
       ("mr->work += mr->input_len;","mr->input_cap += mr->input_len;")]
with tempfile.TemporaryDirectory() as tmp:
    path=Path(tmp)/src.name
    for old,new in [("",""),*cases]:
        text=region.replace(old,new,1) if old else region
        assert not old or text!=region
        path.write_text(before+"static int mp_input_reserve("+text+"static int mp_hdr_reserve("+after)
        t=Translation(clang,[path],[src.parent,keel/"include",keel/"src"],[keel/"src"],systems)
        try:
            ast,_=t.parse(path,plugin,[spec["helper"]])
            try: result=verify_block(ast,spec,t.size_width())
            except ValueError:
                assert old,(old,new)
            else:
                assert not old and result["paths"],(old,new)
        finally:
            t.close()
print(f"{len(cases)} compaction mutations rejected")
