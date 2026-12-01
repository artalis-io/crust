"""Inject wrong bindings, casts, extents and edges into unchanged-source Clang JSON."""
from copy import deepcopy
from pathlib import Path
import sys
from unittest.mock import patch

root=Path(__file__).resolve().parents[2]
sys.path.insert(0,str(root/"src/production"))
from translation import Translation, validate_operands
from verify import body, kids, walk

clang,plugin,checkout,*systems=sys.argv[1:]
keel=Path(checkout).resolve()
src=keel/"src/protocols/http/http_body_reader_buffer.c"
selected=["kl_http_body_reader_buffer","buf_on_data","buf_destroy"]
tx=Translation(clang,[src],[keel/"src",keel/"include"],[keel/"src"],systems)
try:
    with patch("translation.validate_operands",wraps=validate_operands) as validation:
        ast,_=tx.parse(src,plugin,selected)
        receipt=validation.call_args.args[1]
    cases=[(selected[0],"IntegerLiteral","value","8192"),(selected[0],"DeclRefExpr","binding","unlinked"),
           (selected[1],"MemberExpr","name","wrong_offset"),(selected[1],"ImplicitCastExpr","castKind","NoOpFault"),
           (selected[1],"IfStmt","swap",None),(selected[1],"CallExpr","swap",None),
           (selected[2],"MemberExpr","referencedMemberDecl","foreign_field")]
    for name,kind,key,replacement in cases:
        damaged=deepcopy(ast)
        fn=next(f for f in kids(damaged) if f.get("name")==name and body(f))
        node=next(n for n in walk(body(fn)) if n["kind"]==kind and (key!="swap" or len(kids(n))>=2))
        if key=="swap":
            node["inner"][0],node["inner"][1]=node["inner"][1],node["inner"][0]
        elif key=="binding":
            node["referencedDecl"]["id"]=replacement
        else:
            node[key]=replacement
        try:
            validate_operands(damaged,receipt)
        except ValueError as exc:
            assert name in str(exc)
        else:
            raise AssertionError((name,kind,key))
    print(f"{len(cases)} unchanged-source operand/edge faults rejected")
finally:
    tx.close()
