"""Actual multipart event suffix, with direct C operand and control mutations."""
import json
from pathlib import Path
import sys
import tempfile

root=Path(__file__).resolve().parents[2]
sys.path.insert(0,str(root/"src/production"))
from slice_export import check_exports
from translation import Translation

clang,plugin,checkout,*systems=sys.argv[1:]
keel=Path(checkout).resolve()
src=keel/"src/protocols/http/http_body_reader_multipart.c"
spec=json.loads((root/"src/production/keel-slice-export.json").read_text())
original=src.read_text()
changes=[
    ("mr->input_consumed = safe;", "mr->input_consumed = safe; mr->input_off = 0;", "outside checked package fields"),
    ("if (data_len) *data_len = safe;", "if (data_len) { *data_len = safe; *data_len = safe; }", "overwritten result"),
    ("*data     = mr->input;","*data     = mr->input_buf;","outside checked"),
    ("*data_len = body_len;","*data_len = mr->input_len;","binding"),
    ("mr->input_consumed = safe;","mr->input_consumed = 0;","binding"),
    ("if (data_len) *data_len = safe;","if (data) *data_len = safe;","handoff"),
    ("mr->current_part_size += safe;","mr->current_part_size += mr->input_len;","binding"),
    ("if (body_len > 0) {","if (body_len >= 0) {","length derivation"),
    ("found - mr->input","mr->input - found","pointer distance"),
    ("size_t safe = mr->input_len - (mr->delimiter_len - 1);","size_t safe = mr->input_len + (mr->delimiter_len - 1);","length derivation"),
    ("if (mr->input_len > mr->delimiter_len - 1) {","if (mr->input_len >= mr->delimiter_len - 1) {","length derivation"),
    ("mr->input_consumed = safe;","mr->input_consumed = safe; mp_apply_consume(mr);","unsupported operation"),
    ("mr->current_part_size += safe;","safe = mr->input_cap; mr->current_part_size += safe;","effect before event"),
    ("mr->input_consumed = safe;\n                return KL_HTTP_MP_EVT_PART_DATA;",
     "mr->input_consumed = safe;\n                return KL_HTTP_MP_EVT_PART_END;","missing named"),
]
with tempfile.TemporaryDirectory() as tmp:
    sources=[src]
    for i,(old,new,_) in enumerate(changes):
        assert old in original,old
        path=Path(tmp)/f"handoff{i}.c"
        path.write_text(original.replace(old,new))
        sources.append(path)
    tx=Translation(clang,sources,[keel/"include",keel/"src",src.parent],[keel/"src"],systems)
    try:
        def verify(path):
            ast,_=tx.parse(path,plugin,[spec["function"]],literal_array_bounds=True)
            return check_exports(ast,spec)
        report=verify(src)
        assert len(report["sites"])==2 and all(s["nonnull_masks_checked"]==4 for s in report["sites"])
        for path,(_,_,reason) in zip(sources[1:],changes):
            try:
                verify(path)
            except ValueError as exc:
                assert reason in str(exc),(path.name,reason,str(exc))
            else:
                raise AssertionError(path.name)
    finally:
        tx.close()
print(f"2 direct PART_DATA suffixes passed on 8 out-parameter configurations; {len(changes)} source mutations rejected")
