"""Factory entry-to-cut correspondence, including hidden effects and wrong extents."""
import sys
import tempfile
from pathlib import Path
sys.path.insert(0,str(Path(__file__).resolve().parents[2]/"src/production"))
from translation import Translation
from factory12 import verify

clang,plugin,checkout,*systems=sys.argv[1:]
keel=Path(checkout).resolve()
source=keel/"src/protocols/http/http_body_reader_multipart.c"
original=source.read_text()
cases=[
    ("return val + i + nlen;","return needle + nlen;"),
    ("bnd_len > KL_HTTP_MP_MAX_BOUNDARY","bnd_len > 71"),
    ('kl_http_request_header_len(req, "Content-Type", &ct_len)',
     'kl_http_request_header_len(req, "Content-Type", NULL)'),
    ("if (ct_len < prefix_len)", "if (ct_len > prefix_len)"),
    ("ct_len - (size_t)(bp - ct)","ct_len - (size_t)(ct - bp)"),
    ("mp_quote_close(bp, bp_remain)","mp_quote_close(bp, ct_len)"),
    ("bnd_len = (size_t)(end - bp);","bnd_len = (size_t)(end - ct);"),
    ("while (bnd_len < bp_remain","while (bnd_len <= bp_remain"),
    ("size_t bp_remain =", "kl_malloc(alloc, 2); size_t bp_remain ="),
]
with tempfile.TemporaryDirectory() as tmp:
    files=[source]
    for i,(before,after) in enumerate(cases):
        assert original.count(before)==1, before
        path=Path(tmp)/f"factory{i}.c"
        path.write_text(original.replace('#include "../../allocator_validate.h"','#include "allocator_validate.h"').replace(before,after))
        files.append(path)
    tx=Translation(clang,files,[keel/"include",keel/"src",source.parent],[keel/"src"],systems)
    try:
        assert verify(tx,source,plugin)["owned_before_cut"]==0
        for path in files[1:]:
            try: verify(tx,path,plugin)
            except ValueError as err:
                assert "factory prefix" in str(err) or "unknown reference" in str(err) or "boundary limit" in str(err) or "metadata operation" in str(err),err
            else: raise AssertionError(path.name)
    finally: tx.close()
print(f"actual factory prefix accepted, {len(cases)} source corruptions rejected")
