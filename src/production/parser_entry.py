"""Check the straight-line request installation and parser dispatch prefix."""
from verify import body, kids, one, parameters, require, typ


def check_entry(ast, entry, callbacks):
    # The ABI roles describe this integration profile. Declaration IDs establish
    # object identity within one frozen TU and never enter the public receipt.
    require(callbacks["context_projections"] == {
        "context_type":"llhttp_t", "context_field":"data", "payload_type":"LlhttpParser",
        "request_field":"current_req", "request_type":"KlHttpRequest", "receiver_field":"body_reader"},
        "parser entry and checked callback use different projections")
    top = kids(ast)
    def named(kind, name):
        matches = [n for n in top if n["kind"] == kind and n.get("name") == name]
        require(len(matches) == 1, "ambiguous or missing parser role " + name)
        return matches[0]

    fn = named("FunctionDecl", entry)
    require(fn.get("storageClass") == "static" and typ(fn) ==
            "KlHttp1ParseResult (KlHttp1RequestParser *, KlHttpRequest *, const char *, size_t, size_t *)"
            and all(x["kind"] in {"ParmVarDecl","CompoundStmt"} for x in kids(fn))
            and all(not kids(p) for p in parameters(fn)), "unsupported parser entry ABI")
    alias = named("TypedefDecl", "LlhttpParser")
    record_type = one(alias)
    require(record_type["kind"] == "RecordType", "ambiguous parser payload type")
    record, = [n for n in top if n["id"] == record_type["decl"]["id"]]
    members = kids(record)
    require(record["kind"] == "RecordDecl" and record.get("tagUsed") == "struct" and
            members and all(m["kind"] == "FieldDecl" and not kids(m) and
                            not m.get("isBitfield") for m in members) and
            typ(members[0]) == "KlHttp1RequestParser", "parser base must be the initial struct member")
    by_name = {m["name"]:m for m in members}
    def local(stmt, type_name):
        require(stmt["kind"] == "DeclStmt", "expected initialized automatic local")
        d = one(stmt)
        require(d["kind"] == "VarDecl" and typ(d) == type_name and
                not d.get("storageClass") and not d.get("tls"), "unsupported parser local")
        return d, one(d)
    def load(node, decl):
        require(node["kind"] == "ImplicitCastExpr" and node["castKind"] == "LValueToRValue"
                and typ(node) == typ(decl), "expected exact unconverted argument")
        ref = one(node)
        require(ref["kind"] == "DeclRefExpr" and ref["referencedDecl"]["id"] == decl["id"] and
                not kids(ref), "incorrect parser operand binding")
    def field(node, owner, name, expected):
        member = by_name[name]
        require(node["kind"] == "MemberExpr" and node.get("isArrow") and
                node["referencedMemberDecl"] == member["id"] and typ(node) == typ(member) == expected,
                "incorrect parser field projection")
        load(one(node),owner)
    prefix = kids(body(fn))[:3]
    require(len(prefix) == 3, "incomplete parser entry")
    base, req, span, count, _ = parameters(fn)
    payload, recovery = local(prefix[0],"LlhttpParser *")
    require(recovery["kind"] == "CStyleCastExpr" and recovery["castKind"] == "BitCast"
            and typ(recovery) == typ(payload), "unsupported parser base recovery")
    load(one(recovery),base)
    store = prefix[1]
    require(store["kind"] == "BinaryOperator" and store["opcode"] == "=", "missing request installation")
    dest, value = kids(store)
    field(dest,payload,"current_req","KlHttpRequest *")
    load(value,req)
    _, call = local(prefix[2],"llhttp_errno_t")
    require(call["kind"] == "CallExpr", "missing parser dispatch")
    target, ctx, data, length = kids(call)
    require(target["kind"] == "ImplicitCastExpr" and target["castKind"] == "FunctionToPointerDecay",
            "indirect parser dispatch")
    execute = named("FunctionDecl","llhttp_execute")
    target = one(target)
    require(target["kind"] == "DeclRefExpr" and target["referencedDecl"]["id"] == execute["id"]
            and typ(execute) == "llhttp_errno_t (llhttp_t *, const char *, size_t)"
            and not body(execute) and all(n["kind"]=="ParmVarDecl" and not kids(n) for n in kids(execute)),
            "uncontracted parser execution target")
    require(ctx["kind"] == "UnaryOperator" and ctx["opcode"] == "&", "incorrect execution context")
    field(one(ctx),payload,"llhttp","llhttp_t")
    load(data,span)
    load(length,count)
    return {"scope":"first three statements through entry to external execute",
            "function":entry,"status":"verified_with_trust","successor":callbacks["function"],
            "establishes":["payload.current_req == parameter[1]",
                           "execute receives &payload.llhttp, parameter[2], parameter[3]"],
            "assumptions":["self points at the first member of a live exclusively accessible LlhttpParser",
                           "the request and input span are live and disjoint from the parser",
                           "dispatch into the checked callback requires llhttp.data == payload, the checked callback installation, synchronous delivery of a bounded input subspan, and no intervening reassignment of current_req",
                           "the request reader satisfies the linked forwarding contract on dispatch"],
            "unchecked":"execute internals, parser suffix, routing, persisted request lifetime and retirement"}
