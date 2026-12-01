"""Check a pull consumer's local output lifetime across a discriminated event loop."""
import argparse
import json
import re
import subprocess
from pathlib import Path

from translation import Translation
from verify import body, direct, kids, one, parameters, require, typ, unwrap, walk


def binding(n):
    n = unwrap(n)
    require(n.get("kind") == "DeclRefExpr", "expected direct binding")
    return n["referencedDecl"]["id"]


def call(n, target, arity):
    require(n.get("kind") == "CallExpr", "expected direct call")
    callee, *args = kids(n)
    require(direct(callee)["name"] == target and len(args) == arity, "call role or arity")
    return args


def automatic(decl, typename):
    require(decl.get("kind") == "DeclStmt", "expected output declaration")
    var = one(decl)
    require(var["kind"] == "VarDecl" and typ(var) == typename and "storageClass" not in var,
            "output object must be an automatic of the expected type")
    return var


def zero(n):
    while n.get("kind") == "ParenExpr" or (
            n.get("kind") in {"ImplicitCastExpr", "CStyleCastExpr"} and
            n.get("castKind") in {"IntegralCast", "NullToPointer"}):
        n = one(n)
    return n.get("kind") == "IntegerLiteral" and n["value"] == "0"


def event_values(enum):
    result = {}
    value = -1
    for d in kids(enum):
        require(d["kind"] == "EnumConstantDecl", "unexpected event enum representation")
        value += 1
        if kids(d):
            expr = one(d)
            require(expr.get("kind") == "ConstantExpr" and typ(expr) == "int", "event value")
            value = int(expr["value"])
        require(0 <= value <= 32767 and value not in result.values(), "overlapping or nonportable event values")
        result[d["name"]] = value
    return result


def check_consumer(ast, provider_events):
    funcs = [f for f in kids(ast) if f.get("kind") == "FunctionDecl" and
             f.get("name") == "mp_chunks_drive" and body(f)]
    require(len(funcs) == 1, "ambiguous consumer")
    f, = funcs
    enums = [d for d in kids(ast) if d.get("kind") == "TypedefDecl" and d.get("name") == "KlHttpMultipartEvent"]
    require(len(enums) == 1 and one(enums[0])["kind"] == "EnumType", "event type declaration")
    enum_id = one(enums[0])["decl"]["id"]
    enum, = [d for d in kids(ast) if d.get("id") == enum_id]
    labels = {d["id"]:d["name"] for d in kids(enum) if d["kind"] == "EnumConstantDecl"}
    require(event_values(enum) == provider_events, "provider/consumer event values disagree")
    # A local redeclaration with the same spelling cannot stand in for the imported API.
    symbols = {}
    for name, signature in (("kl_http_multipart_next",
                             "KlHttpMultipartEvent (KlHttpBodyReader *, KlHttpMultipartPartMeta *, const char **, size_t *)"),
                            ("lua_pushlstring", "const char *(lua_State *, const char *, size_t)"),
                            ("hl_lua_async_k_ok", "int (lua_State *)"),
                            ("luaL_error", "int (lua_State *, const char *, ...)")):
        decls = [d for d in kids(ast) if d.get("kind") == "FunctionDecl" and d.get("name") == name]
        require(len(decls) == 1 and not body(decls[0]) and typ(decls[0]) == signature and
                decls[0].get("storageClass","extern") == "extern" and
                decls[0].get("mangledName") in {name,"_"+name}, "unlinked external effect")
        symbols[name] = decls[0]["id"]
    roles = {}
    for name, signature in (("mp_park_and_yield","int (lua_State *, HlMpIter *, lua_KFunction, lua_KContext)"),
                            ("mp_chunks_continue","int (lua_State *, int, lua_KContext)")):
        ids = set()
        defined = False
        for d in kids(ast):
            if d.get("kind") != "FunctionDecl" or d.get("name") != name:
                continue
            require(d.get("storageClass") == "static" and typ(d) == signature and
                    (not ids or d.get("previousDecl") in ids) and
                    not (defined and body(d)), "incompatible continuation linkage")
            ids.add(d["id"])
            defined |= body(d) is not None
        require(defined, "missing local continuation definition")
        roles[name] = ids
    resume, = [d for d in kids(ast) if d.get("id") in roles["mp_chunks_continue"] and body(d)]
    vm_param, status, context = parameters(resume)
    discard_status, discard_context, guard, restart = kids(body(resume))
    for stmt, param in [(discard_status, status),(discard_context, context)]:
        require(stmt["kind"] == "CStyleCastExpr" and stmt["castKind"] == "ToVoid" and
                binding(one(stmt)) == param["id"], "saved continuation argument escapes")
    require(guard["kind"] == "IfStmt" and len(kids(guard)) == 2, "resume guard")
    test, abort = kids(guard)
    require(test["kind"] == "UnaryOperator" and test["opcode"] == "!", "incorrect resume polarity")
    arg, = call(one(test), "hl_lua_async_k_ok", 1)
    require(binding(arg) == vm_param["id"] and
            direct(kids(one(test))[0])["id"] == symbols["hl_lua_async_k_ok"], "unlinked resume check or wrong VM")
    require(abort["kind"] == "ReturnStmt", "abandoned continuation must exit")
    vm, fmt, msg = call(one(abort), "luaL_error", 3)
    require(direct(kids(one(abort))[0])["id"] == symbols["luaL_error"], "unlinked error target")
    def string_literal(expr):
        while expr.get("kind") == "ImplicitCastExpr" and expr.get("castKind") in {"NoOp","ArrayToPointerDecay"}:
            expr = one(expr)
        require(expr["kind"] == "StringLiteral", "suspension failure arguments must be static strings")
        return expr["value"]
    require(binding(vm) == vm_param["id"] and string_literal(fmt) == '"%s: this wait was abandoned"',
            "resume error uses unexpected arguments")
    string_literal(msg)
    require(restart["kind"] == "ReturnStmt", "malformed resume successor")
    fresh = one(restart)
    arg, = call(fresh, "mp_chunks_drive", 1)
    linked = direct(kids(fresh)[0])["id"]
    require(linked == f["id"] and binding(arg) == vm_param["id"], "resume must start a fresh driver invocation")
    state, = parameters(f)
    nodes = list(walk(body(f)))
    require(all(n.get("kind") not in {"GotoStmt", "IndirectGotoStmt", "LabelStmt", "GCCAsmStmt",
                                     "AddrLabelExpr", "StmtExpr"} for n in nodes), "nonlocal edge")
    loop = kids(body(f))[-1]
    require(loop["kind"] == "ForStmt" and kids(loop)[:-1] == [{}, {}, {}, {}], "expected infinite loop")
    block = kids(loop)[-1]
    require(block["kind"] == "CompoundStmt" and len(kids(block)) == 6, "event-loop sequence")
    guard, m, p, l, e, switch = kids(block)
    require(guard["kind"] == "IfStmt" and len(kids(guard)) == 2 and
            kids(guard)[1]["kind"] == "ReturnStmt", "guard may bypass production")
    meta = automatic(m, "KlHttpMultipartPartMeta")
    ptr = automatic(p, "const char *")
    length = automatic(l, "size_t")
    event = automatic(e, "KlHttpMultipartEvent")
    require(not kids(meta) and zero(one(ptr)) and zero(one(length)), "output initialization")
    parser, *outputs = call(one(event), "kl_http_multipart_next", 4)
    require(direct(kids(one(event))[0])["id"] == symbols["kl_http_multipart_next"], "parser linkage")
    inner = unwrap(parser)
    require(inner["kind"] == "MemberExpr" and inner.get("isArrow") and inner["name"] == "inner"
            and typ(inner) == "KlHttpBodyReader *", "unexpected parser receiver")
    iterator = binding(one(inner))
    for expr, var in zip(outputs, (meta, ptr, length)):
        require(expr["kind"] == "UnaryOperator" and expr["opcode"] == "&" and
                binding(one(expr)) == var["id"], "output position, alias or lvalue")
    require(switch["kind"] == "SwitchStmt", "expected event switch")
    tag, cases = kids(switch)
    require(tag.get("castKind") == "IntegralCast" and typ(tag) == "unsigned int" and
            binding(one(tag)) == event["id"], "wrong discriminant")
    require(cases["kind"] == "CompoundStmt", "switch body")
    first, again, *others = kids(cases)

    def label(case):
        require(case["kind"] == "CaseStmt", "case label")
        expr = kids(case)[0]
        if expr.get("castKind") == "IntegralCast":
            expr = one(expr)
        require(expr["kind"] == "ConstantExpr", "expected enumerator")
        ref = one(expr)
        require(ref["kind"] == "DeclRefExpr" and ref["referencedDecl"]["kind"] == "EnumConstantDecl",
                "expected literal event discriminant")
        decl = ref["referencedDecl"]
        require(labels.get(decl["id"]) == decl["name"], "wrong enum declaration")
        return decl["name"]

    require(label(first) == "KL_HTTP_MP_EVT_PART_DATA" and again["kind"] == "ContinueStmt",
            "data case must end its local lifetime")
    cond = kids(first)[1]
    require(cond["kind"] == "IfStmt" and len(kids(cond)) == 2, "malformed data arm")
    check, success = kids(cond)
    require(check["kind"] == "BinaryOperator" and check["opcode"] == "&&", "expected nonempty data guard")
    base, count = kids(check)
    require(binding(base) == ptr["id"] and count["kind"] == "BinaryOperator" and count["opcode"] == ">"
            and binding(kids(count)[0]) == length["id"] and zero(kids(count)[1]), "data guard operands")
    require(success["kind"] == "CompoundStmt" and len(kids(success)) == 2, "unexpected live-loan effect")
    copy, ret = kids(success)
    args = call(copy, "lua_pushlstring", 3)
    require(direct(kids(copy)[0])["id"] == symbols["lua_pushlstring"], "copy primitive linkage")
    require([binding(arg) for arg in args] == [state["id"], ptr["id"], length["id"]],
            "synchronous copy must consume the matching span")
    require(ret["kind"] == "ReturnStmt" and one(ret).get("kind") == "IntegerLiteral"
            and one(ret)["value"] == "1", "expected copied string return")
    # Every read/address of the automatic output places in the whole function is accounted for.
    # This also checks dead-looking arms, loop iterations and references in nested calls.
    for var, refs in ((meta, 1), (ptr, 3), (length, 3)):
        require(sum(n.get("referencedDecl", {}).get("id") == var["id"] for n in nodes) == refs,
                "output escapes or has a use outside its checked event")
    need = [case for case in others if case["kind"] == "CaseStmt" and label(case) == "KL_HTTP_MP_EVT_NEED_DATA"]
    require(len(need) == 1 and kids(need[0])[1]["kind"] == "ReturnStmt", "missing suspension arm")
    park = one(kids(need[0])[1])
    vm, it, cont, ctx = call(park, "mp_park_and_yield", 4)
    require(direct(kids(park)[0])["id"] in roles["mp_park_and_yield"] and
            direct(cont)["id"] in roles["mp_chunks_continue"], "unlinked continuation or park")
    require(binding(vm) == state["id"] and binding(it) == iterator and
            direct(cont)["name"] == "mp_chunks_continue" and zero(ctx), "suspension target or payload")
    return {"function":f["name"], "scope":"loop-local PART_DATA output lifetime",
            "verdict":"verified_with_trust", "data":"immediate synchronous copy or end before iteration",
            "need_data":"no output capability passed to suspension",
            "continuation":"mp_chunks_continue checks the VM, returns an error if abandoned, or enters a fresh driver", "outputs":"three distinct automatics",
            "assumptions":["live exclusive matching parser at advance; no cross-invocation retained output",
                           "parser writes only the named output cells; it never retains their addresses",
                           "PART_DATA result supplies live initialized bytes at the returned base and length",
                           "lua_pushlstring copies or interns independently without reentry before last input read",
                           "external calls obey their C ABI and do not inspect unpassed activation storage",
                           "hl_lua_async_k_ok accurately labels abandoned waits; Lua error transfer obeys its contract"],
            "open":["receiver lifetime after resume", "parser whole-function postcondition", "destruction"]}


def admission(hull, clang, audit, system):
    hull = Path(hull).resolve()
    src = hull / "src/hull/runtime/lua/mod_request.c"
    provider = hull / "vendor/keel/src/protocols/http/http_body_reader_multipart.c"
    tx = Translation(clang, [src,provider], [hull / d for d in ("include","vendor/lua","vendor/keel/include",
                                                       "vendor/sh_arena","vendor/keel/src")], [src.parent], [system])
    try:
        return check_linked(tx,src,provider,audit)
    finally:
        tx.close()


def check_linked(tx,src,provider,audit):
    ast, deps = tx.parse(src, audit, ["mp_chunks_drive","mp_chunks_continue"])
    here = Path(__file__).resolve().parent
    from abi import public_abi
    from event_results import check_results
    from error_frame import check_failures
    export, inventory, errors = [json.loads((here / name).read_bytes()) for name in
                                 ("keel-slice-export.json","multipart.json","keel-errors.json")]
    selected = [export["function"], *errors["functions"], inventory["destructor"],
                inventory["release"], *inventory["clear_helpers"]]
    producer, provider_deps = tx.parse(provider, audit, selected, literal_array_bounds=True)
    check_failures(producer, inventory, errors)
    classify = check_results(producer, export, errors["functions"])
    producer_type, = [d for d in kids(producer) if d.get("kind") == "TypedefDecl" and
                      d.get("name") == export["event_type"]]
    producer_enum, = [d for d in kids(producer) if d.get("id") == one(producer_type)["decl"]["id"]]
    tags = event_values(producer_enum)
    require(tags[export["event"]] == classify["data_value"], "classification discriminator disagreement")
    def output_abi(tu):
        public = public_abi(tu, export["function"])
        aliases = public["typedefs"]
        # The SDK and Clang resource headers spell the same builtin via different
        # aliases. Resolve this single public scalar and retain all record layouts.
        path = set()
        target = aliases["size_t"]
        while target in aliases:
            require(target not in path and target != "size_t", "cyclic scalar typedef")
            path.add(target)
            target = aliases[target]
        # Only eliminate aliases reachable exclusively through the size typedef.
        remaining = {k:v for k,v in aliases.items() if k not in path | {"size_t"}}
        visible = " ".join([public["signature"],str(public["records"]),*remaining.values()])
        require(all(not re.search(r"\b"+re.escape(t)+r"\b", visible) for t in path),
                "intermediate scalar alias is independently exposed")
        for t in path:
            del aliases[t]
        aliases["size_t"] = target
        require(aliases["size_t"] in {"unsigned int","unsigned long","unsigned long long"},
                "unsupported size_t ABI")
        return public
    require(output_abi(ast) == output_abi(producer),
            "event output ABI disagreement")
    from search_prefix import verify as verify_search
    search = verify_search(tx, provider, audit)
    require(search["matched_export"]["count"] == "body_len" and
            search["matched_export"]["event"] == export["event"],
            "search result belongs to a different event handoff")
    report = check_consumer(ast, tags)
    report["provider_search"] = {k:search[k] for k in
        ("scope","matched_export","requires","trusted","ensures","unverified","ptrdiff_max")}
    report.update(provider_discriminators=tags, provider_return_paths=classify, provider_dependencies=provider_deps)

    report.update(configuration=tx.profile, dependencies=deps, native_operands=tx.operand_coverage[str(src)])
    return ast, report


if __name__ == "__main__":
    cli = argparse.ArgumentParser()
    for name in ("hull", "clang", "audit", "system"):
        cli.add_argument("--" + name, required=True)
    try:
        _, result = admission(**vars(cli.parse_args()))
    except (ValueError, KeyError, IndexError, TypeError, OSError, subprocess.SubprocessError) as err:
        print(json.dumps({"status":"unsupported", "reason": str(err)},sort_keys=True))
        raise SystemExit(1)
    print(json.dumps(result, sort_keys=True, indent=2))
