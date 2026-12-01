"""Mutate real header handling, including failures and repeated metadata replacement."""
from pathlib import Path
import sys
import tempfile

root=Path(__file__).resolve().parents[2]
sys.path.insert(0,str(root/"src/production"))
from metadata12 import EMPTY, OWNED, Inventory, verify
from translation import Translation

clang,audit,checkout,*systems=sys.argv[1:]
keel=Path(checkout).resolve()
source=keel/"src/protocols/http/http_body_reader_multipart.c"
actual=source.read_text()
changes=[
    ("len > SIZE_MAX - 1","len > SIZE_MAX"),
    ("kl_malloc(alloc, len + 1)","kl_malloc(alloc, len)"),
    ("if (len > 0) memcpy(d, s, len);","if (len > 0) memcpy(d, s, len + 1);"),
    ("d[len] = '\\0';","d[len + 1] = '\\0';"),
    ("kl_free(alloc, *p, *len + 1);","kl_free(alloc, *p, *len);"),
    ("mp_free_str(mr->alloc, &mr->cur_name, &mr->cur_name_len);\n    mp_free_str(mr->alloc, &mr->cur_filename",
     "mp_free_str(mr->alloc, &mr->cur_filename"),
    ("if (!mr->cur_filename) { mr->last_error", "if (!mr->cur_filename) { mr->cur_name = NULL; mr->last_error"),
    ("mr->cur_filename_len = fn_len;","mr->cur_filename_len = name_len;"),
    ("mr->cur_name = mp_strdup(mr->alloc, name_src, name_len);","mr->cur_name = mp_strdup(mr->alloc, name_src, vlen);"),
    ("                mp_free_str(mr->alloc, &mr->cur_ctype, &mr->cur_ctype_len);",
     "                (void)0;"),
    ("mr->cur_ctype_len = val_len;", "mr->cur_ctype_len = line_len;"),
    ("    *len = 0;", "    *len = 7;"),
    ("if (!mr->cur_name) { mr->last_error", "if (!mr->cur_name) { mr->cur_name_len = name_len; mr->last_error"),
    ("len -= line_len + 2;", "len -= line_len;"),
    ("size_t val_len = line_len - name_len - 1;", "size_t val_len = line_len - name_len;"),
    ("mp_quote_close(val + i + 1, vlen - i - 1)", "mp_quote_close(val + i + 1, vlen)"),
    ("return val + i + nlen;", "return needle + nlen;"),
    ("size_t line_len = eol ? (size_t)(eol - buf) : len;",
     "size_t line_len = eol ? (size_t)(buf - eol) : len;"),
]
with tempfile.TemporaryDirectory() as temp:
    path=Path(temp)/source.name
    sources=[source]
    for i,(before,after) in enumerate(changes):
        assert before in actual,before
        path=Path(temp)/f"metadata{i}.c"
        path.write_text(actual.replace(before,after,1))
        sources.append(path)
    tx=Translation(clang,sources,[source.parent,keel/"src",keel/"include"],[keel/"src"],systems)
    try:
        report=verify(tx,source,audit)
        assert report["destructor_masks"]==32 and report["empty_string_lengths_zero"]
        assert report["exits"]["mp_parse_disposition"]["closed_output_masks_by_status"]["error"]==["000","001","100","101"]
        for path, pair in zip(sources[1:],changes):
            try: verify(tx,path,audit)
            except ValueError: continue
            raise AssertionError("accepted mutation "+str(pair))
    finally:
        tx.close()

# Keep ownership loss, mismatched extent and pending exit testable independently
# of the more restrictive C range rule shapes.
engine=Inventory({})
dup=("=", ".cur_name", ("mp_strdup",".alloc","src","n"))
for state,program in [
    ((OWNED,EMPTY,EMPTY),dup),
    ((EMPTY,EMPTY,EMPTY),("seq",dup,("ret","0"))),
    ((("pending","n"),EMPTY,EMPTY),("=",".cur_name_len","different")),
    ((OWNED,EMPTY,EMPTY),("mp_free_str",".alloc",("&",".cur_name"),("&",".cur_filename_len"))),
]:
    try: engine.execute(program,state)
    except ValueError: continue
    raise AssertionError("accepted invalid inventory transition "+str(program))

print(f"actual metadata helpers preserved all 8 string entry masks; {len(changes)} C mutations and 4 independent ledger violations rejected")
