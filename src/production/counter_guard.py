"""Discharge a bounded unsigned addition from its dominating short-circuit guard."""
from multipart import record
from verify import body, kids, one, require, typ, walk


def checked_counters(ast, fn, spec, sites):
    top = kids(ast)
    native, = [d for d in top if d.get("kind") == "TypedefDecl" and d.get("name") == "size_t"]
    require(typ(native) in {"unsigned int", "unsigned long", "unsigned long long"},
            "counter arithmetic requires native unsigned size_t")

    def size_type(t):
        return (t.get("typeAliasDeclId") == native["id"] and t.get("qualType") == "size_t"
                and t.get("desugaredQualType") == typ(native))

    def field(rec, name):
        decl, = [m for m in kids(rec) if m.get("kind") == "FieldDecl" and m.get("name") == name]
        require(not decl.get("isBitfield") and not kids(decl), "unsupported counter field")
        return decl

    reader = record(top, spec["concrete"])
    config = field(reader, "config")
    counter = field(reader, spec["counter"])
    limit = field(record(top, typ(config)), "max_part_size")
    require(all(size_type(d["type"]) for d in (limit, counter)), "counter fields use incompatible types")
    nodes = list(walk(body(fn)))
    locals_by_name = {}
    for name in [spec["object"], *spec["count_bindings"]]:
        d, = [d for d in nodes if d.get("kind") == "VarDecl" and d.get("name") == name]
        locals_by_name[name] = d
    owner = locals_by_name[spec["object"]]
    require(typ(owner) == spec["concrete"] + " *", "unexpected counter receiver type")
    offsets = {r["cut_byte_offset"]: r["count"] for r in sites}
    checked = []
    for block in (n for n in nodes if n.get("kind") == "CompoundStmt"):
        for index, update in enumerate(kids(block)):
            if update.get("kind") != "CompoundAssignOperator":
                continue
            pos = update["range"]["begin"].get("offset")
            if pos not in offsets:
                continue
            count_name = offsets[pos]
            n = locals_by_name[count_name]
            require(index > 0 and size_type(n["type"]) and update["opcode"] == "+=" and
                    all(size_type(update[k]) for k in ("type", "computeLHSType", "computeResultType")),
                    "counter update must use native unsigned arithmetic")

            def operand(x):
                kind = x["kind"]
                t = x.get("type", {})
                if kind == "ParenExpr":
                    return operand(one(x))
                if kind == "ImplicitCastExpr":
                    v = one(x)
                    if x["castKind"] == "LValueToRValue" and t == v["type"]:
                        return operand(v)
                    if (x["castKind"] == "IntegralCast" and size_type(t) and
                            v["kind"] == "IntegerLiteral" and typ(v) == "int" and v["value"] == "0"):
                        return "zero"
                if kind == "DeclRefExpr":
                    decl = x["referencedDecl"]
                    if decl["id"] == owner["id"] and typ(x) == typ(owner):
                        return "owner"
                    if decl["id"] == n["id"] and size_type(t):
                        return "count"
                if kind == "MemberExpr":
                    base = operand(one(x))
                    for decl, receiver, arrow, role in ((config, "owner", True, "config"),
                                                        (counter, "owner", True, "used"),
                                                        (limit, "config", False, "limit")):
                        if (x.get("referencedMemberDecl") == decl["id"] and base == receiver and
                                x.get("isArrow") == arrow and t == decl["type"]):
                            return role
                if kind == "BinaryOperator":
                    op = x["opcode"]
                    if ((op == "-" and size_type(t)) or (op in {"&&", "||", ">"} and typ(x) == "int")):
                        return (op, *(operand(v) for v in kids(x)))
                raise ValueError("unmodeled counter guard operand")

            guard = kids(block)[index - 1]
            require(guard["kind"] == "IfStmt" and len(kids(guard)) == 2 and
                    kids(guard)[1]["kind"] == "ReturnStmt", "counter guard must immediately exit")
            expected = ("&&", (">", "limit", "zero"),
                        ("||", (">", "count", "limit"), (">", "used", ("-", "limit", "count"))))
            require(operand(kids(guard)[0]) == expected and
                    tuple(operand(v) for v in kids(update)) == ("used", "count"),
                    "counter guard does not establish representable addition")
            checked.append(count_name)
    require(sorted(checked) == sorted(spec["count_bindings"]), "incomplete counter guard coverage")
    return {"guarded_counts": sorted(checked),
            "positive_limit":"fallthrough gives count <= limit and used <= limit - count; used + count <= limit <= SIZE_MAX",
            "zero_limit_residual":"When max_part_size == 0 the caller or parser invariant must establish count <= SIZE_MAX - used.",
            "frame":"exclusive initialized reader and stable operands from guard through immediately following update"}
