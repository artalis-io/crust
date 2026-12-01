"""Change production loop bounds, provenance and call operands without writing to Keel."""
from unittest.mock import patch
from pathlib import Path
import sys
import tempfile

root=Path(__file__).resolve().parents[2]
sys.path.insert(0,str(root/"src/production"))
from search_prefix import verify
from translation import Translation, validate_operands
from verify import body, kids, walk

clang,plugin,checkout,*systems=sys.argv[1:]
keel=Path(checkout).resolve()
source=keel/"src/protocols/http/http_body_reader_multipart.c"
original=source.read_text()
cases=[
    ("if (nlen == 0) return hay;","if (nlen == 0) return needle;"),
    ("if (nlen > hlen) return NULL;","if (nlen < hlen) return NULL;"),
    ("i <= hlen - nlen; i++","i <= hlen; i++"),
    ("i <= hlen - nlen; i++","i <= hlen - nlen; i--"),
    ("memcmp(h + i, n, nlen)","memcmp(h + i, n, hlen)"),
    ("== 0) return h + i;","== 0) return n + i;"),
    ("mp_memmem(hay, hlen, needle, nlen);","mp_memmem(needle, nlen, hay, hlen);"),
    ("(size_t)(f - hay) + nlen","(size_t)(f - needle) + nlen"),
    ("mr->work += f ?", "mr->input_off += f ?"),
    ("mr->delimiter, mr->delimiter_len);","mr->delimiter, mr->input_len);"),
    ("mr->delimiter, mr->delimiter_len);\n            if (found)",
     "mr->delimiter, mr->delimiter_len);\n            mp_input_reserve(mr,1);\n            if (found)"),
    ("size_t body_len = (size_t)(found - mr->input);","size_t body_len = (size_t)(mr->input - found);"),
    ("switch (mr->state) {","switch (mr->last_error) {"),
    ("mr->config.max_part_size - body_len","mr->config.max_part_size"),
    ("if (found) {\n                size_t body_len", "if (!found) {\n                size_t body_len"),
    ("if (body_len > 0) {", "if (body_len >= 0) {"),
    ("if (mr->input_len == 0) return mp_need_or_eof(mr);\n\n            const char *found",
     "if (mr->input_len == 0) goto retry; retry: ;\n\n            const char *found"),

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
    assert report["status"]=="verified_with_trust" and report["matched_export"]["count"]=="body_len"
    assert report["ptrdiff_max"]==(1<<(report["ptrdiff_width"]-1))-1
    for old,new in cases:
        assert old in original,old
        try:
            check(original.replace(old,new,1))
        except ValueError:
            continue
        raise AssertionError("accepted incorrect search composition: "+new)
# Keep the real source unchanged and redirect the serialized operand of hlen - nlen.
tx=Translation(clang,[source],[source.parent,keel/"include",keel/"src"],[keel/"src"],systems)
try:
    with patch("translation.validate_operands",wraps=validate_operands) as audit:
        ast,_=tx.parse(source,plugin,["mp_memmem"])
        receipt=audit.call_args.args[1]
    fn,=[d for d in kids(ast) if d.get("name")=="mp_memmem" and body(d)]
    subtract,=[n for n in walk(body(fn)) if n.get("opcode")=="-"]
    a,b=[next(q for q in walk(x) if q.get("kind")=="DeclRefExpr") for x in kids(subtract)]
    b["referencedDecl"]=a["referencedDecl"].copy()
    try:
        validate_operands(ast,receipt)
    except ValueError as exc:
        assert "mp_memmem" in str(exc)
    else:
        raise AssertionError("native ledger accepted a redirected needle-length operand")
finally:
    tx.close()
print(f"{len(cases)} source mutations and one unchanged-source search-bound operand fault rejected")
