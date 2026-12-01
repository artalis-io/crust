"""Connect direct event handoffs to all normally returning discriminator expressions."""
from counter_guard import checked_counters
from slice_export import check_exports, export_preconditions
from verify import body, direct, kids, one, parameters, require, typ, unwrap, walk


def check_results(ast, spec, helpers):
    exports = check_exports(ast,spec)
    top = kids(ast)
    enum_type, = [d for d in top if d["kind"] == "TypedefDecl" and d.get("name") == spec["event_type"]]
    enum = one(enum_type)
    require(enum["kind"] == "EnumType", "unsupported event discriminator")
    declaration, = [d for d in top if d["id"] == enum["decl"]["id"]]
    tags = {}
    value = -1
    for d in kids(declaration):
        require(d["kind"] == "EnumConstantDecl", "unsupported event declaration")
        if kids(d):
            initializer = one(d)
            require(initializer["kind"] == "ConstantExpr" and typ(initializer) == "int",
                    "unsupported event discriminator initializer")
            value = int(initializer["value"])
        else:
            value += 1
        require(value not in tags.values() and 0 <= value <= 32767, "ambiguous or unrepresentable event discriminator")
        tags[d["id"]] = value
    event, = [d for d in kids(declaration) if d["name"] == spec["event"]]
    summaries = {}
    for name in [*helpers,spec["function"]]:
        fn, = [f for f in top if f.get("kind") == "FunctionDecl" and f.get("name") == name and body(f)]
        require(typ(fn).startswith(spec["event_type"]+" ("), "incorrect discriminator return type")
        rows = []
        for ret in walk(body(fn)):
            if ret.get("kind") != "ReturnStmt":
                continue
            val = unwrap(one(ret),("IntegralCast",))
            if val["kind"] == "CallExpr":
                require(one(ret)["id"] == val["id"] and typ(val) == spec["event_type"],
                        "converted event result from helper")
                callee = direct(kids(val)[0])
                require(callee["id"] in summaries and event["id"] not in summaries[callee["id"]],
                        "uncertified or possibly data-producing return call")
                rows.extend(summaries[callee["id"]])
            else:
                require(val["kind"] == "DeclRefExpr" and val["referencedDecl"]["id"] in tags
                        and (one(ret)["id"] == val["id"] or
                             one(ret)["kind"] == "ImplicitCastExpr" and one(one(ret))["id"] == val["id"]
                             and typ(one(ret)) == spec["event_type"]),
                        "return must select a checked event without intervening conversions")
                rows.append(val["referencedDecl"]["id"])
        summaries[fn["id"]] = set(rows)
    require(rows.count(event["id"]) == len(exports["sites"]), "uncovered data-producing return")
    # All ordinary entries either return after clearing both outputs, or fall
    # through a second pair of clears before the parser loop. Enumerate uses
    # by declaration identity, including syntactically unreachable references.
    statements = kids(body(fn))
    require(len(statements) == 6 and statements[0]["kind"] == "IfStmt" and
            len(kids(statements[0])) == 2 and statements[-1]["kind"] == "ForStmt",
            "uncovered parser entry to output initialization")
    require(all(n.get("kind") in {"BinaryOperator","UnaryOperator","ImplicitCastExpr","MemberExpr",
                                  "DeclRefExpr","ParenExpr"} for n in walk(kids(statements[0])[0])),
            "unmodeled control in receiver guard")
    require(kids(statements[0])[1]["kind"] == "CompoundStmt" and
            statements[1]["kind"] == "DeclStmt" and statements[2]["kind"] == "CallExpr" and
            all(n.get("kind") not in {"StmtExpr","ReturnStmt","SwitchStmt","ForStmt","IfStmt"}
                for st in statements[1:3] for n in walk(st)), "uncovered entry before output reset")
    early = kids(kids(statements[0])[1])
    require(len(early) == 3 and early[-1]["kind"] == "ReturnStmt", "unguarded output on invalid receiver")
    params = {p["name"]:p for p in parameters(fn)}
    for i,role in enumerate(("output_view","output_length")):
        out = params[spec[role]]["id"]
        def refs(tree):
            return {n["id"] for n in walk(tree) if n.get("referencedDecl",{}).get("id") == out}
        covered = set()
        for guard in (early[i],statements[3+i]):
            require(guard["kind"] == "IfStmt" and len(kids(guard)) == 2, "missing guarded output reset")
            cond,store = kids(guard)
            require(unwrap(cond)["kind"] == "DeclRefExpr" and refs(cond) and
                    store["kind"] == "BinaryOperator" and store["opcode"] == "=", "incorrect reset guard")
            dst,rhs = kids(store)
            require(dst["kind"] == "UnaryOperator" and dst["opcode"] == "*" and
                    unwrap(one(dst))["kind"] == "DeclRefExpr" and refs(dst), "reset of incorrect output")
            while rhs["kind"] == "ParenExpr" or (rhs["kind"] in {"ImplicitCastExpr","CStyleCastExpr"}
                                                  and rhs["castKind"] in {"NullToPointer","IntegralCast"}):
                rhs = one(rhs)
            require(rhs["kind"] == "IntegerLiteral" and rhs["value"] == "0", "nonzero default output")
            covered.update(refs(guard))
        # check_exports verified all statements after the counter update, up to
        # and including each terminal data return. No output escapes there.
        offsets = {s["cut_byte_offset"] for s in exports["sites"]}
        matched = set()
        for block in walk(body(fn)):
            if block.get("kind") != "CompoundStmt": continue
            for j,st in enumerate(kids(block)):
                loc = st.get("range",{}).get("begin",{}).get("offset")
                if st.get("kind") == "CompoundAssignOperator" and loc in offsets:
                    require(loc not in matched and kids(block)[-1]["kind"] == "ReturnStmt",
                            "ambiguous output handoff location")
                    matched.add(loc)
                    for node in kids(block)[j:]: covered.update(refs(node))
        require(matched == offsets and covered == refs(body(fn)), "unaccounted output use or escape")
    arithmetic = checked_counters(ast, fn, spec, exports["sites"])
    return {"counter_arithmetic":arithmetic, "scope":"discriminator on defined executions reaching an explicit return",
            "function":spec["function"],"data_handoffs":len(exports["sites"]),
            "checked_return_helpers":helpers,"data_value":tags[event["id"]],
            "non_data_outputs":"null and zero for supplied disjoint output places on defined normal returns",
            "other_possible_results":sorted(tags[i] for i in set(rows) if i != event["id"]),
            "assumptions":export_preconditions(arithmetic["zero_limit_residual"]),
            "unchecked":"parser predecessor invariants, output-place aliasing at caller, and effects of external aliases to output places (excluded by their exclusive frame)"}
