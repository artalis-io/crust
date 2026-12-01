"""Reject wrong default options and wrong factory arguments in source copies."""
import argparse
from pathlib import Path
import sys
import tempfile

sys.path.insert(0,str(Path(__file__).resolve().parents[2]/"src/production"))
from hull_limits12 import INNER, FACTORY, OPTIONS, check, verify
from loop12 import signed_int_max
from search_prefix import signed_difference
from translation import Translation

p=argparse.ArgumentParser()
for key in ("hull","clang","audit","system"): p.add_argument("--"+key,required=True)
args=p.parse_args()
hull=Path(args.hull).resolve()
source=hull/"src/hull/cap/body.c"
provider=hull/"vendor/keel/src/protocols/http/http_body_reader_multipart.c"
original=source.read_text()
cases=[
    ("memset(out, 0, sizeof(*out));","memset(out, 0, sizeof(out));"),
    ("out->max_headers_size = HL_MP_DEFAULT_MAX_HEADERS;","out->max_headers_size = SIZE_MAX;"),
    ("out->max_input_buffer = HL_MP_DEFAULT_MAX_INPUT;","out->max_input_buffer = 0;"),
    ("out->max_parts = HL_MP_DEFAULT_MAX_PARTS;","out->max_parts = -1;"),
    ("if (input_unset && g_mp_whole_body_feed &&","if (input_unset && !g_mp_whole_body_feed &&"),
    ("kl_http_body_reader_multipart(alloc, req, &cfg);","kl_http_body_reader_multipart(alloc, req, user_data);"),
    ("hl_cap_multipart_effective_config((const KlHttpMultipartConfig *)user_data,",
     "hl_cap_multipart_effective_config(&cfg,"),
]
with tempfile.TemporaryDirectory() as work:
    inputs=[]
    for i,(before,after) in enumerate(cases):
        assert original.count(before)==1, before
        f=Path(work)/f"case{i}.c"
        f.write_text(original.replace(before,after))
        inputs.append(f)
    tx=Translation(args.clang,[source,provider,*inputs],[hull/"include",hull/"vendor/keel/include",
                                                      hull/"vendor/keel/src"],[],[args.system])
    try:
        report=verify(tx,source,provider,args.audit)
        assert report["native_defaults"]["max_parts"]==1000
        assert report["parser_judgment"]["status"]=="verified_with_trust"
        reference,_=tx.parse(provider,args.audit,[INNER])
        _,_,pm=signed_difference(tx)
        im=signed_int_max(tx)
        for f in inputs:
            try:
                ast,_=tx.parse(f,args.audit,[OPTIONS,FACTORY])
                check(ast,reference,tx.size_width(),pm,im)
            except ValueError:
                continue
            raise AssertionError(f"unrejected default or forwarding mutation {f.name}")
    finally:
        tx.close()
print(f"actual null-route defaults instantiate the parser judgment, {len(cases)} default/forwarding mutations rejected")
