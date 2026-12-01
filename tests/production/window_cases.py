from pathlib import Path
import json
import sys
import tempfile

root=Path(__file__).resolve().parents[2]
sys.path.insert(0,str(root/"src/production"))
from translation import Translation
from window import check_window, validate_window_ir
from unittest.mock import patch

clang,audit,checkout,*systems=sys.argv[1:]
keel=Path(checkout).resolve()
src=keel/"src/protocols/http/http_body_reader_multipart.c"
spec=json.loads((root/"src/production/keel-window.json").read_text())

def verify(path,corrupt=False):
    tx=Translation(clang,[path],[keel/"include",src.parent,keel/"src"],[keel/"src"],systems)
    try:
        ast,_=tx.parse(path,audit,[spec["helper"]])
        receipt=tx.window_ops[str(path.resolve())][spec["helper"]]
        if corrupt:
            def fault(ops,native,fields):
                damaged=dict(ops)
                key=next(k for k,op in ops.items() if op == ("+=","cursor","count"))
                damaged[key]=("+=","cursor","length")
                validate_window_ir(damaged,native,fields)
            with patch("window.validate_window_ir",fault):
                return check_window(ast,spec,tx.size_width(),receipt)
        return check_window(ast,spec,tx.size_width(),receipt)
    finally:
        tx.close()

assert verify(src)["normal_paths"]==3
try:
    verify(src,True)
except ValueError as exc:
    assert "lowered window IR" in str(exc)
else:
    raise AssertionError("accepted wrong offset operand with unchanged C source")
before,rest=src.read_text().split("static void mp_apply_consume(",1)
helper,after=rest.split("/* mp_memmem",1)
with tempfile.TemporaryDirectory() as tmp:
    for old,new in [
        ("mr->input_off += mr->input_consumed","mr->input_off += mr->input_len"),
        ("mr->input += mr->input_consumed","mr->input += mr->input_cap"),
        ("mr->input_len -= mr->input_consumed","mr->input_len = 0"),
        ("mr->input_consumed = 0;","mr->input_consumed = mr->input_len;"),
        ("mr->input = mr->input_buf;","mr->input = mr->input;"),
        ("mr->input_len = 0;","mr->input_cap = 0;"),
    ]:
        assert helper.count(old)==1
        path=Path(tmp)/src.name
        path.write_text(before+"static void mp_apply_consume("+helper.replace(old,new)+"/* mp_memmem"+after)
        try:
            verify(path)
        except ValueError:
            continue
        raise AssertionError(new)
print("actual helper passed all 3 entry cases; 6 mutations rejected")
