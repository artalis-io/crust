"""Compare the C and CFG event traces for both outcomes of one nullable allocation.

Events identify scalar definitions by execution order. No heap contents, values
of loads, permissions or ownership judgments are inferred by this validator.
"""
import re
from schema import need
from translation import sha


def check(tx, ast, source, name, graph, *, external=None):
    body_fn, = [f for f in ast["inner"] if f["kind"] == "FunctionDecl" and f.get("name") == name
                and any(c["kind"] == "CompoundStmt" for c in f.get("inner", []))]
    body, = [c for c in body_fn["inner"] if c["kind"] == "CompoundStmt"]
    data = source.read_bytes()
    need(sha(data) == tx.files[str(source)], "source changed during store correspondence")
    facts = tx.checked_store_layouts(source, ast, [name])[name]
    types = tx.integer_profile()
    bits = types["int"][1].bit_length() + 1
    int_align = tx.record_layouts()["struct crust_int_alignment_probe"][0][2][1]
    layouts = tx.record_layouts(source)
    decls = {d["id"]: d for d in ast["inner"] if "id" in d}

    def line(n):
        pos = n["range"]["begin"]
        need("offset" in pos and "spellingLoc" not in pos, "unsupported macro evaluation site")
        return data.count(b"\n", 0, pos["offset"]) + 1

    def child(n):
        value, = n["inner"]
        return value

    def ref(n):
        while n["kind"] == "ParenExpr" or n.get("castKind") in ("LValueToRValue","FunctionToPointerDecay"):
            n = child(n)
        need(n["kind"] == "DeclRefExpr", "expected direct binding")
        return n["referencedDecl"]["id"]

    def call(n, primitive):
        need(n["kind"] == "CallExpr" and len(n["inner"]) == 2, "expected direct unary call")
        callee, arg = n["inner"]
        decl = decls[ref(callee)]
        need(decl["kind"] == "FunctionDecl" and decl["name"] == primitive and
             decl.get("storageClass") != "static" and any(c["kind"] == "BuiltinAttr" and c.get("implicit")
             for c in decl.get("inner", [])), "allocator primitive declaration mismatch")
        for other in decls.values():
            if other["kind"] != "FunctionDecl" or other.get("name") != primitive:
                continue
            parameters = [c for c in other.get("inner", []) if c["kind"] == "ParmVarDecl"]
            # The only admissible alloc_size parameter in this unary prototype
            # is the size argument. Clang validates the index and its type.
            attrs = [c for c in other.get("inner", []) if c["kind"] != "ParmVarDecl"]
            need(len(parameters) == 1 and other.get("storageClass") != "static" and
                 other.get("mangledName") == decl.get("mangledName") and
                 all(c["kind"] == "WarnUnusedResultAttr" or
                     (primitive == "malloc" and c["kind"] == "AllocSizeAttr") or
                     (c.get("implicit") and c["kind"] in ("BuiltinAttr","AllocSizeAttr","NoThrowAttr","RestrictAttr"))
                     for c in attrs), "unsupported allocator redeclaration, definition or linkage")
        return arg

    # Function entries follow first evaluated call-site order in the caller.
    # Resolve each direct designator by declaration ID even if two internal
    # providers compute the same result. Allocator declarations have no body.
    providers = []
    def collect(n):
        for c in n.get("inner", []):
            collect(c)
        if n.get("kind") == "CallExpr":
            target = ref(n["inner"][0])
            decl = decls[target]
            if any(c["kind"] == "CompoundStmt" for c in decl.get("inner", [])) and target not in providers:
                providers.append(target)
    collect(body)

    class MoreChoices(Exception):
        pass

    def choice(choices):
        value = next(choices, None)
        if value is None:
            raise MoreChoices()
        return value

    def source_path(present, choices):
        loans = {}
        events, locals_ = [], {}
        owner = record = None
        fields = []
        header = None

        def member(n):
            need(n["kind"] == "MemberExpr" and n["isArrow"] and ref(child(n)) == owner,
                 "incorrect typed access base")
            idx = fields.index(n["referencedMemberDecl"])
            f = facts[n["id"]]
            need(f["parent"] == record["id"] and f["field"] == fields[idx] and
                 f["bit_offset"] == header[3][idx]*8, "member declaration or offset mismatch")
            return idx

        def scalar(n):
            need(n["type"]["qualType"] == "int", "unsupported converted scalar type")
            if n["kind"] == "CallExpr":
                callee, *actuals = n["inner"]
                target = ref(callee)
                if external and target == external["declaration"]:
                    actual, = actuals
                    if actual.get("castKind") == "NoOp":
                        actual = child(actual)
                    if actual.get("castKind") == "NullToPointer":
                        node = child(actual)
                        while node["kind"] == "ParenExpr":
                            node = child(node)
                        if node["kind"] == "CStyleCastExpr" and node.get("castKind") == "NullToPointer" and node["type"]["qualType"] == "void *":
                            node = child(node)
                        need(node["kind"] == "IntegerLiteral" and int(node["value"]) == 0,
                             "unsupported null pointer constant")
                        actual_id = len(events)
                        events.append(("null",line(n)))
                    else:
                        declaration = ref(actual)
                        need(owner is not None and record["id"] == external["record_declaration"],
                             "imported actual differs from live allocation declaration")
                        actual_id = "owner" if declaration == owner else loans[declaration]
                    events.append(("external",target,actual_id,line(n)))
                else:
                    events.append(("call",providers.index(target),tuple(scalar(a) for a in actuals),line(n)))
            elif n["kind"] == "BinaryOperator" and n["opcode"] == "!=":
                left,right = n["inner"]
                def contains_call(expr):
                    return expr.get("kind") == "CallExpr" or any(contains_call(c) for c in expr.get("inner", []))
                need((not contains_call(left) or right["kind"] == "IntegerLiteral") and
                     (not contains_call(right) or left["kind"] == "IntegerLiteral"),
                     "unsequenced comparison operands outside admitted profile")
                events.append(("ne",scalar(left),scalar(right),line(n)))
            elif n["kind"] == "IntegerLiteral":
                events.append(("literal",int(n["value"]),line(n)))
            else:
                need(n.get("castKind") == "LValueToRValue", "unsupported scalar conversion")
                v = child(n)
                if v["kind"] == "DeclRefExpr":
                    return locals_[ref(v)]
                events.append(("load",member(v),line(v)))
            return len(events)-1

        def visit(n):
            nonlocal owner,record,fields,header
            k = n["kind"]
            if k == "CompoundStmt":
                return any(visit(c) for c in n.get("inner", []))
            if k == "DeclStmt":
                v = child(n)
                need(v["kind"] == "VarDecl" and not v.get("storageClass"), "unsupported automatic declaration")
                value = child(v)
                if value.get("castKind") == "NoOp":
                    need(owner is not None and ref(child(value)) == owner and
                         v["type"]["qualType"] == "const struct "+record["name"]+" *",
                         "incorrect shared initializer")
                    loans[v["id"]] = len(events)
                    events.append(("shared",line(v)))
                elif value.get("castKind") != "BitCast":
                    need(v["type"]["qualType"] == "int","unsupported local scalar type or qualifier")
                    locals_[v["id"]] = scalar(value)
                else:
                    need(owner is None, "correspondence supports one allocated record")
                    owner = v["id"]
                    allocation = child(value)
                    request = call(allocation,"malloc")
                    need(request["kind"] == "UnaryExprOrTypeTraitExpr" and request["name"] == "sizeof" , "unsupported allocation request")
                    if "argType" in request:
                        need(not request.get("inner"), "unexpected sizeof operand")
                        tag = request["argType"]["qualType"]
                    else:
                        expr = child(request)
                        while expr["kind"] == "ParenExpr":
                            expr = child(expr)
                        need(expr["kind"] == "UnaryOperator" and expr["opcode"] == "*" and
                             ref(child(expr)) == owner, "incorrect sizeof source binding")
                        tag = expr["type"]["qualType"]
                    need(v["type"]["qualType"] == tag + " *", "allocation record type mismatch")
                    record, = [d for d in decls.values() if d.get("tagUsed") == "struct" and
                               "struct " + d.get("name","") == tag and d.get("completeDefinition")]
                    fs = record["inner"]
                    need(all(f["kind"] == "FieldDecl" and f.get("name") and not f.get("isBitfield") and
                             f["type"]["qualType"] == "int" and not f.get("inner") for f in fs),
                         "unsupported record representation")
                    fields = [f["id"] for f in fs]
                    (size,align,offsets), = layouts[tag]
                    need(len(offsets) == len(fields) and all(v%8 == 0 for v in [size,align,int_align,*offsets]),
                         "invalid complete record layout")
                    header = (size//8,align//8,int_align//8,[off//8 for off in offsets])
                    events.append(("alloc",line(allocation)))
            elif k == "BinaryOperator":
                dst,rhs = n["inner"]
                need(n["opcode"] == "=" and facts[n["id"]]["operand"] == rhs["id"], "unbound store operand")
                i = member(dst)
                events.append(("store",i,scalar(rhs),line(dst)))
            elif k == "IfStmt":
                test,yes,*no = n["inner"]
                if test["type"]["qualType"] == "int" and test.get("opcode") != "!":
                    events.append(("branch",scalar(test)))
                    return any(visit(c) for c in ([yes] if choice(choices) else no))
                neg = test["kind"] == "UnaryOperator" and test["opcode"] == "!"
                need(ref(child(test) if neg else test) == owner, "branch tests another resource")
                events.append(("test",line(test)))
                return any(visit(c) for c in ([yes] if present != neg else no))
            elif k == "CallExpr":
                ptr = call(n,"free")
                need(ptr.get("castKind") == "BitCast" and ref(child(ptr)) == owner, "release operand mismatch")
                events.append(("free",line(n)))
            elif k == "GenericSelectionExpr":
                control,typ,assoc = n["inner"]
                need(typ["kind"] == "PointerType" and assoc.get("associationKind") == "default"
                     and assoc.get("selected") and child(assoc).get("castKind") == "ToVoid"
                     and child(child(assoc)).get("kind") == "IntegerLiteral" and child(child(assoc)).get("value") == "0", "unsupported loan end marker")
                pos = n["range"]["begin"].get("expansionLoc", n["range"]["begin"])
                events.append(("end",loans[ref(control)],data.count(b"\n",0,pos["offset"])+1))
            elif k == "ReturnStmt":
                expr = child(n)
                while expr["kind"] == "ConditionalOperator":
                    cond,yes,no = expr["inner"]
                    if cond["type"]["qualType"] == "int":
                        events.append(("branch",scalar(cond)))
                        taken = choice(choices)
                    else:
                        need(ref(cond) == owner,"conditional tests another resource")
                        events.append(("test",line(cond)))
                        taken = present
                    expr = yes if taken else no
                if expr.get("opcode") == "||":
                    def truth(term):
                        if term.get("opcode") == "||":
                            lhs,rhs = term["inner"]
                            return truth(lhs) or truth(rhs)
                        events.append(("branch",scalar(term)))
                        return choice(choices)
                    events.append(("return_int",int(truth(expr))))
                else:
                    events.append(("return",scalar(expr)))
                return True
            else:
                raise ValueError("unaccounted executable source operation " + k)
            return False
        need(visit(body), "incomplete closed function path")
        return events,header

    paths = []
    def explore(present, choices):
        try:
            events,header = source_path(present, iter(choices))
        except MoreChoices:
            need(len(choices) < 8, "too many independent source branch choices")
            for flag in (False,True):
                explore(present, choices + (flag,))
        else:
            paths.append((present,choices,events,header))
    for present in (False,True):
        explore(present, ())
    layouts_seen = [header for _,_,_,header in paths if header is not None]
    need(all(h == layouts_seen[0] for h in layouts_seen), "allocation varies by path")
    layout = layouts_seen[0] if layouts_seen else None
    blocks,headers = [],[]
    for raw in graph.splitlines():
        words = raw.split()
        if words == ["block",str(len(blocks))]:
            blocks.append([])
        elif blocks:
            blocks[-1].append(words)
        else:
            headers.append(words)
    external_entry = None
    if external:
        imported, = [h for h in headers if h[:1] == ["local_entry"]]
        need(len(imported) == 5 and imported[2:4] == ["params","nullable_shared"] and not providers,
             "expected one external resource-only declaration")
        external_entry,formal = int(imported[1]),int(imported[4])
        need(0 < external_entry == len(blocks)-1 and blocks[-1] == [["return"]] and
             ["slot",str(formal),"loan"] in headers and headers.index(imported) == 2,
             "incorrect external relocation or formal place")
        headers.remove(imported)
    entry_rows = [h for h in headers if h[:1] == ["local_entry"]]
    entries = [int(h[1]) for h in entry_rows]
    need(entries == sorted(set(entries)) and len(entries) == len(providers) and
         headers[2:2+len(entries)] == entry_rows, "local declarations differ from selected call targets")
    headers = headers[:2] + headers[2+len(entries):]

    for ordinal,(target,pc) in enumerate(zip(providers,entries)):
        decl = decls[target]
        *params,code = decl["inner"]
        need(len(params) <= 1 and entry_rows[ordinal][2:] == ([] if params else ["params"]), "incorrect formal signature")
        need(decl.get("storageClass") == "static" and not decl.get("inline") and
             not decl.get("variadic") and not decl.get("previousDecl") and
             sum(d.get("name") == decl["name"] and d["kind"] == "FunctionDecl" for d in decls.values()) == 1 and
             decl["type"]["qualType"] == ("int (int)" if params else "int (void)") and
             all(p["kind"] == "ParmVarDecl" and p["type"]["qualType"] == "int" and not p.get("inner") for p in params)
             and code["kind"] == "CompoundStmt",
             "unsupported local function declaration")
        expected = [["argument_int","@"+str(line(p))] for p in params]
        local = {p["id"]: i for i,p in enumerate(params)}
        def definition(expr):
            need(expr["type"]["qualType"] == "int", "unsupported local return conversion")
            if expr["kind"] == "IntegerLiteral":
                expected.append(["define_int",str(int(expr["value"])),"@"+str(line(expr))])
                return len(expected)-1
            need(expr.get("castKind") == "LValueToRValue", "unsupported local expression")
            return local[ref(child(expr))]
        statements = code.get("inner", [])
        need(statements and statements[-1]["kind"] == "ReturnStmt", "unsupported local control flow")
        for stmt in statements[:-1]:
            need(stmt["kind"] == "DeclStmt", "unsupported local executable effect")
            v = child(stmt)
            need(v["kind"] == "VarDecl" and v["type"]["qualType"] == "int" and
                 not v.get("storageClass"), "unsupported local variable")
            local[v["id"]] = definition(child(v))
        result = definition(child(statements[-1]))
        expected.append(["return_value",str(pc),str(result)])
        end = entries[ordinal+1] if ordinal+1 < len(entries) else len(blocks)
        need(blocks[pc:end] == [expected,[["return"]]], "local definition differs from called declaration")

    record_id = "0"
    if external:
        records = [d["id"] for d in ast["inner"] if d.get("kind") == "RecordDecl" and
                   d.get("completeDefinition") and not d.get("isImplicit")]
        record_id = str(records.index(external["record_declaration"]))
    if layout is None:
        need(not external and headers == [["crust-ir","1"],["scalar_function","int",str(bits)]],
             "unexpected resource prerequisites in scalar-only function")
        offsets,base,family,key = [],None,None,None
    else:
        size,align,int_align_bytes,offsets = layout
        kinds = [row[2] for row in headers[6:] if len(row) == 3 and row[0] == "slot"]
        family = kinds.index("allocator")
        base,key = str(family+1),str(family+2)
        need(kinds == ["loan"]*family + ["allocator","owner","symbol"] + ["loan"]*(len(kinds)-family-3),
             "unexpected invocation slot kinds")
        family = str(family)
        need(headers[:6] == [["crust-ir","1"],["scalar_function","int",str(bits)],
             ["integer_record",record_id,*map(str,[size,align,int_align_bytes,*offsets])],
             ["allocator_alignment",family,str(int_align_bytes)],["size_bits",str(tx.size_width())],
             ["extent_literal",key,str(size)]], "configured record, extent or allocator premise differs")
        need(headers[6:] == [["slot",str(n),k] for n,k in enumerate(kinds)], "unexpected invocation slots")

    def graph_path(present, choices):
        places = {}
        events,defs = [],{}
        pc = 0
        while True:
            ops = blocks[pc]
            j = 0
            while j < len(ops):
                w = ops[j]
                op = w[0]
                if op in ("try_alloc_sized","present","edges","branch_value"):
                    need(j == len(ops)-1, "misplaced control transfer")
                    if op == "edges":
                        _,target = w
                    elif op == "branch_value":
                        _,b,i,yes,no = w
                        events.append(("branch",defs[(b,i)]))
                        target = yes if choice(choices) else no
                    else:
                        need(w[:-3] == (["present",base] if op == "present" else ["try_alloc_sized",base,family,key]),
                             "wrong guarded resource")
                        events.append(("test" if op == "present" else "alloc",int(w[-3].removeprefix("@"))))
                        target = w[-2] if present else w[-1]
                    need(pc < int(target) < len(blocks), "unsupported control edge")
                    pc = int(target)
                    break
                if op == "return_int":
                    need(j == len(ops)-1 and len(w) == 2, "malformed integer exit")
                    events.append(("return_int",int(w[1])))
                    return events
                if op == "return_value":
                    _,block,index = w
                    events.append(("return",defs[(block,index)]))
                    need(j == len(ops)-1, "operations following return")
                    return events
                loc = int(w[-1].removeprefix("@"))
                if op == "define_int":
                    defs[(str(pc),str(j))] = len(events)
                    events.append(("literal",int(w[1]),loc))
                elif op == "not_equal_int":
                    _,a,b,c,d,_ = w
                    defs[(str(pc),str(j))] = len(events)
                    events.append(("ne",defs[a,b],defs[c,d],loc))
                elif op == "set_null":
                    _,slot,_ = w
                    places[slot] = len(events)
                    events.append(("null",loc))
                elif op == "end":
                    _,loan,_ = w
                    events.append(("end",places.pop(loan),loc))
                elif op == "call_local" and external:
                    _,target,args,kind,slot,_ = w
                    need([target,args,kind] == [str(external_entry),"args","place"],"incorrect imported argument")
                    defs[(str(pc),str(j))] = len(events)
                    events.append(("external",external["declaration"],places[slot],loc))
                elif op == "call_local":
                    args = () if w[2:-1] == ["args"] else (defs[tuple(w[2:-1])],)
                    defs[(str(pc),str(j))] = len(events)
                    events.append(("call",entries.index(int(w[1])),args,loc))
                elif op == "store_member":
                    idx = int(w[3])
                    need(w[:7] == ["store_member",base,record_id,str(idx),"int",str(bits),str(offsets[idx]*8)],
                         "wrong store place")
                    events.append(("store",idx,defs[tuple(w[7:9])],loc))
                elif op == "shared":
                    _,backing,loan,site = w
                    if external and ops[j+1:j+3] == [["call_local",str(external_entry),"args","place",loan,site],["end",loan,site]]:
                        need(backing == base and ops[j+1] == ["call_local",str(external_entry),"args","place",loan,site]
                             and ops[j+2] == ["end",loan,site], "imported argument or call-site mismatch")
                        j += 1
                        defs[(str(pc),str(j))] = len(events)
                        events.append(("external",external["declaration"],"owner",loc))
                        j += 2
                        continue
                    if ops[j+1][:1] != ["load_member"]:
                        need(backing == base,"incorrect loan backing")
                        places[loan] = len(events)
                        events.append(("shared",loc))
                        j += 1
                        continue
                    load,end = ops[j+1:j+3]
                    idx = int(load[3])
                    need(backing == base and load == ["load_member",loan,record_id,str(idx),"int",str(bits),
                         str(offsets[idx]*8),site] and end == ["end",loan,site], "incorrect load authority or projection")
                    j += 1
                    defs[(str(pc),str(j))] = len(events)
                    events.append(("load",idx,loc))
                    j += 1
                elif op == "destroy_with":
                    need(w[1:-1] == [base,family], "incorrect release base or allocator")
                    events.append(("free",loc))
                else:
                    raise ValueError("unaccounted typed invocation operation " + op)
                j += 1
            else:
                raise ValueError("missing control transfer")
    need(all(graph_path(present,iter(choices)) == expected for present,choices,expected,_ in paths),
         "source and CFG execution sites, operands or control flow differ")
    if layout is None:
        return "scalar definitions, local call bindings and returns compared to source"
    checked = "both nullable paths, allocation family, complete record layout, scalar definitions, loads, stores and returns checked"
    return checked + (", including internal scalar callees and call-result bindings" if providers else "")
