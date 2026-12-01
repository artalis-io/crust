"""Check production dispatch entry and inject unchanged-source frontend faults."""
from copy import deepcopy
import json
from pathlib import Path
import sys
import tempfile
from unittest.mock import patch

root = Path(__file__).resolve().parents[2]
sys.path.insert(0, str(root/"src/production"))
from event_results import check_results
from parser_entry import check_entry
from translation import Translation, validate_operands
from verify import body, kids, walk

clang, plugin, checkout, *systems = sys.argv[1:]
keel = Path(checkout).resolve()
base = keel/"src/protocols/http"
entry = base/"http1_parser_llhttp.c"
multipart = base/"http_body_reader_multipart.c"
callback = {"function":"on_body","context_projections":json.loads(
    (root/"src/production/caller-llhttp.json").read_bytes())}
tx = Translation(clang,[entry,multipart],[keel/"include",keel/"vendor/llhttp",keel/"src"],[keel/"src"],systems)

def rejected(check, message):
    try:
        check()
    except ValueError as exc:
        assert message in str(exc),exc
    else:
        raise AssertionError("accepted injected fault " + message)

try:
    ast,_ = tx.parse(entry,plugin,["llhttp_parse"])
    result = check_entry(ast,"llhttp_parse",callback)
    assert len(result["establishes"]) == 2
    def prefix(a):
        fn, = [f for f in kids(a) if f.get("name") == "llhttp_parse"]
        return kids(body(fn))
    for arg in (0,1,2,3):
        bad = deepcopy(ast)
        statements = prefix(bad)
        if arg == 0:
            statements[1]["opcode"] = "=="
            expected = "request installation"
        else:
            call = next(n for n in walk(statements[2]) if n["kind"] == "CallExpr")
            call["inner"][arg] = call["inner"][0]
            expected = "execution context" if arg == 1 else "unconverted argument"
        rejected(lambda:check_entry(bad,"llhttp_parse",callback),expected)
    # Swap only ordering/role edges. Source, operation kinds, locations, and
    # declaration inventory remain unchanged in the independently captured AST.
    fn = "kl_http_multipart_next"
    with patch("translation.validate_operands",wraps=validate_operands) as validate:
        ast,_ = tx.parse(multipart,plugin,[fn],literal_array_bounds=True)
        receipt = validate.call_args.args[1]
    spec = json.loads((root/"src/production/keel-slice-export.json").read_bytes())
    helpers = json.loads((root/"src/production/keel-errors.json").read_bytes())["functions"]
    assert check_results(ast,spec,helpers)["other_possible_results"] == [1,3,4,5,6]
    for change in ("default","alias","helper","early","guard"):
        bad = deepcopy(ast)
        selected, = [f for f in kids(bad) if f.get("name") == fn and body(f)]
        stmts = kids(body(selected))
        if change == "default":
            zero = next(n for n in walk(stmts[4]) if n.get("kind") == "IntegerLiteral")
            zero["value"] = "1"
            reason = "nonzero default"
        elif change == "alias":
            node = deepcopy(stmts[4])
            stmts[-1]["inner"][-1]["inner"].append(node)
            # Distinct synthetic expression identities as in a second source statement.
            for n in walk(node):
                if "id" in n: n["id"] += "_copy"
            reason = "unaccounted output"
        elif change == "guard":
            stmts[0]["inner"][0]["kind"] = "StmtExpr"
            reason = "control in receiver guard"
        elif change == "early":
            stmts[2]["kind"] = "ReturnStmt"
            reason = "unexpected child count"
        else:
            fail, = [f for f in kids(bad) if f.get("name") == helpers[0] and body(f)]
            ref = next(n for n in walk(body(fail)) if n.get("referencedDecl",{}).get("name") == "KL_HTTP_MP_EVT_ERROR")
            data = next(n for n in walk(body(selected)) if n.get("referencedDecl",{}).get("name") == "KL_HTTP_MP_EVT_PART_DATA")
            ref["referencedDecl"] = data["referencedDecl"]
            reason = "possibly data-producing"
        rejected(lambda:check_results(bad,spec,helpers),reason)
    for kind in ("SwitchStmt","CaseStmt","CompoundStmt","ForStmt"):
        bad = deepcopy(ast)
        selected, = [f for f in kids(bad) if f.get("name") == fn and body(f)]
        n = next(n for n in walk(body(selected)) if n.get("kind") == kind and len(kids(n)) >= 2 and (kind != "ForStmt" or kids(n)[0]))
        n["inner"][0], n["inner"][1] = n["inner"][1], n["inner"][0]
        rejected(lambda:validate_operands(bad,receipt),"independent ordered operand")
finally:
    tx.close()
# Real source regression for a return edge hidden inside an otherwise plausible guard.
with tempfile.TemporaryDirectory() as temp:
    trial = Path(temp)/multipart.name
    original = multipart.read_text()
    before = "if (!br || br->on_data != mp_on_data) {"
    assert original.count(before) == 1
    trial.write_text(original.replace(before,
        "if (__extension__ ({ if (!br) return KL_HTTP_MP_EVT_ERROR; !br; }) || br->on_data != mp_on_data) {"))
    check_tx = Translation(clang,[trial],[keel/"include",keel/"src",multipart.parent],[keel/"src"],systems)
    try:
        changed,_ = check_tx.parse(trial,plugin,[fn,*helpers],literal_array_bounds=True)
        rejected(lambda:check_results(changed,spec,helpers),"control in receiver guard")
    finally:
        check_tx.close()
print("production parse entry passed; four dispatch faults and five event contract faults and four unchanged-source parser edge faults rejected")
