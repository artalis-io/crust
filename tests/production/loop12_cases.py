"""Mutation and substitution tests for the actual parser's inductive judgment."""
from copy import deepcopy
import json
from pathlib import Path
import sys
import tempfile

ROOT=Path(__file__).resolve().parents[2]
sys.path.insert(0,str(ROOT/"src/production"))
from loop12 import METHODS, PULL, Structure, admit_limits, prove_loop_edges, verify
from translation import Translation, validate_operands
from verify import Rejected, body, kids, walk
from unittest.mock import patch

clang,audit,checkout,*systems=sys.argv[1:]
keel=Path(checkout).resolve()
source=keel/"src/protocols/http/http_body_reader_multipart.c"
include=[keel/"include",keel/"src",source.parent]
raw=source.read_text()
rule=(ROOT/"src/production/loop12.ir").read_text()
cases=[
    ("mp_grow_buf(mr->alloc, &mr->hdr, &mr->hdr_cap,","mp_grow_buf(mr->alloc, &mr->input_buf, &mr->hdr_cap,"),
    ("size_t window = mr->input_len < available ? mr->input_len : available;",
     "size_t window = mr->input_len > available ? mr->input_len : available;"),
    ("mr->hdr_len >= k && window >= 4 - k", "mr->hdr_len >= k && window >= 3 - k"),
    ("if (mp_hdr_reserve(mr, take) < 0)", "if (mp_hdr_reserve(mr, take) > 0)"),
    ("memcpy(mr->hdr + mr->hdr_len, mr->input, take);","memcpy(mr->hdr, mr->input, take);"),
    ("mr->input_consumed = take;","mr->input_consumed = 0;"),
    ("mr->hdr_len += take;","mr->hdr_len += window;"),
    ("if (mp_parse_headers(mr) < 0)","if (mp_parse_headers(mr) == 1)"),
    ("mr->parts_begun >= mr->config.max_parts","mr->parts_begun > mr->config.max_parts"),
    ("mr->parts_begun++;","mr->parts_begun += 2;"),
    ("meta->filename_len     = mr->cur_filename_len;","meta->filename_len     = mr->cur_name_len;"),
    ("mr->input_consumed = safe;","mr->input_consumed = safe - 1;"),
    ("mr->current_part_size += body_len;","mr->current_part_size += mr->input_len;"),
    ("mr->delimiter_len = 4 + bnd_len;","mr->delimiter_len = 3 + bnd_len;"),
    ("mr->stream_ended = 1;","mr->current_part_size = SIZE_MAX;"),
    ("mr->base.on_complete = mp_on_complete;","mr->base.on_complete = mp_on_error;"),
    ("mr->input_consumed = skip;","mr->input_consumed = mr->input_len + 1;"),
    ("mr->config.max_headers_size = KL_HTTP_MP_DEFAULT_MAX_HEADERS_SIZE;",
     "mr->config.max_headers_size = 0;"),
]

with tempfile.TemporaryDirectory() as work:
    mutants=[]
    for i,(before,after) in enumerate(cases):
        assert raw.count(before)==1, before
        f=Path(work)/f"case{i}.c"
        f.write_text(raw.replace(before,after))
        mutants.append(f)
    wide=Path(work)/"wide.c"
    guard="bnd_len > KL_HTTP_MP_MAX_BOUNDARY"
    assert raw.count(guard)==1
    wide.write_text(raw.replace(guard,"bnd_len > 71"))
    tx=Translation(clang,[source,wide,*mutants],include,[keel/"src"],systems)
    try:
        # Exercise the actual normal entry point and every imported helper.
        receipt=verify(tx,source,audit)
        assert receipt["function"]==PULL and receipt["source_dependencies"]["destructor_masks"]==32
        assert len(receipt["arithmetic_edges"])>=27
        # A wider but still valid inline prefix must be proved with the actual
        # constructor's bound, rather than replaying a hardcoded 70.
        wider=verify(tx,wide,audit)
        assert wider["source_dependencies"]["guarded_boundary_bytes"]==71
        for path in mutants:
            try:
                ast,_=tx.parse(path,audit,METHODS,literal_array_bounds=True)
                actual=Structure(ast).lower()
            except ValueError:
                continue
            assert actual!=rule,"accepted changed branch/operand in "+path.name
        # These AST inputs leave the C file, operation kinds and offsets intact.
        with patch("translation.validate_operands", wraps=validate_operands) as record:
            ast,_=tx.parse(source,audit,[PULL],literal_array_bounds=True)
            native=record.call_args.args[1]
        for kind in ("ForStmt","CaseStmt","CompoundStmt","CallExpr"):
            bad=deepcopy(ast)
            fn,=[f for f in kids(bad) if f.get("name")==PULL and body(f)]
            expr=next(x for x in walk(body(fn)) if x.get("kind")==kind and len(kids(x))>=2 and kids(x)[0])
            expr["inner"][0],expr["inner"][-1]=expr["inner"][-1],expr["inner"][0]
            try:
                validate_operands(bad,native)
            except ValueError:
                continue
            raise AssertionError("independent traversal accepted corrupt "+kind)
    finally:
        tx.close()

def config(**values):
    return {"max_headers_size":0,"max_total_size":0,"max_input_buffer":0,
            "max_parts":0,"max_part_size":0,**values}
t=receipt["widths"]
M,D,I=t["SIZE_MAX"],t["PTRDIFF_MAX"],t["INT_MAX"]
for v in [config(max_total_size=I),config(max_total_size=I,max_parts=-1),
          config(max_input_buffer=D,max_headers_size=D,max_parts=I),
          config(max_total_size=D,max_parts=I,max_part_size=0)]:
    admit_limits(v,M,D,I)
for v,reason in [(config(),"PTRDIFF_MAX"),(config(max_parts=1),"PTRDIFF_MAX"),
                 (config(max_total_size=D),"signed parts"),(config(max_total_size=I+1),"signed parts"),
                 (config(max_input_buffer=D+1,max_parts=1),"PTRDIFF_MAX"),
                 (config(max_input_buffer=1,max_parts=1,max_headers_size=D+1),"PTRDIFF_MAX")]:
    try: admit_limits(v,M,D,I)
    except Rejected as err: assert reason in str(err),(v,err)
    else: raise AssertionError(v)
assert prove_loop_edges(65535,32767,32767)
print(f"complete structured parser and {len(cases)} source mutants checked; four control/operand corruptions and six unproved configurations rejected")
