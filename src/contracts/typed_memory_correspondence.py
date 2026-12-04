"""Compare the C and CFG event traces for both outcomes of one nullable allocation.

Events identify scalar definitions by execution order. No heap contents, values
of loads, permissions or ownership judgments are inferred by this validator.
"""
import re
from schema import need
from translation import sha

# Supported integer member types and their graph spellings. Signed and unsigned
# counterparts share storage and alignment (C11 6.2.5p6); each is probed anyway.
INTEGER_MEMBERS = {"int": "int", "unsigned int": "uint", "long": "long", "unsigned long": "ulong",
                   "long long": "llong", "unsigned long long": "ullong"}


def member_type(field):
    """The graph spelling of a typed-record member: an integer type or `ptr`."""
    ty = field["type"]
    plain = ty.get("desugaredQualType", ty["qualType"])
    if plain in INTEGER_MEMBERS:
        return INTEGER_MEMBERS[plain]
    # An unqualified pointer to an object type. Function pointers spell "(*)".
    if plain.endswith("*") and "(" not in plain and not re.search(r"\*\s*(const|volatile|restrict)", plain):
        return "ptr"
    return None


def check(tx, ast, source, name, graph, *, external=None, declarations=(), local_bindings=None):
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

    relational = [d["parameter"] for d in declarations if d["function"] == name and
                  isinstance(d.get("parameter"),dict) and "consume_member" in d["parameter"]]
    def consumption(body_fn, clause):
        body, = [c for c in body_fn["inner"] if c["kind"] == "CompoundStmt"]
        params = [n for n in body_fn["inner"] if n["kind"] == "ParmVarDecl"]
        need(len(params) == 1 and clause["exclusive"] == 0 and clause["return"] == "void" and
             body_fn.get("storageClass") == "static" and not body_fn.get("previousDecl") and
             not body_fn.get("inline") and set(n["kind"] for n in body_fn["inner"]) == {"ParmVarDecl","CompoundStmt"},
             "unsupported exclusive provider declaration")
        param, = params
        pointer = param["type"]["qualType"]
        need(re.fullmatch(r"struct [A-Za-z_]\w* \*",pointer) and
             body_fn["type"]["qualType"] == "void ("+pointer+")", "unsupported receiver type")
        record, = [d for d in decls.values() if d.get("tagUsed") == "struct" and
                   d.get("completeDefinition") and pointer == "struct "+d.get("name","")+" *"]
        fields = record["inner"]
        need(all(n["kind"] == "FieldDecl" and n.get("name") and not n.get("isBitfield") and
                 not n.get("inner") for n in fields), "unsupported owned receiver declaration")
        index, = [i for i,f in enumerate(fields) if f["name"] == clause["consume_member"]]
        field = fields[index]
        statements = body.get("inner",[])
        need([n["kind"] for n in statements] == ["CallExpr","ReturnStmt"] and
             not statements[-1].get("inner"), "unaccounted cleanup provider operation")
        argument = call(statements[0],"free")
        need(argument.get("castKind") == "BitCast" and argument["type"]["qualType"] == "void *",
             "unsupported release conversion")
        load = child(argument)
        need(load.get("castKind") == "LValueToRValue" and load["type"] == field["type"],
             "release requires a pointer field load")
        member = child(load)
        need(member["kind"] == "MemberExpr" and member.get("isArrow") and
             member["referencedMemberDecl"] == field["id"] and ref(child(member)) == param["id"],
             "release differs from declared ownership projection")
        need(all(n["type"]["qualType"] == "int *" for n in fields), "unsupported pointer record representation")
        (size,align,offsets), = layouts[pointer[:-2]]
        need(size > 0 and align > 0 and size%8 == 0 and align%8 == 0 and
             len(offsets) == len(fields) and offsets[0] == 0 and
             all(a < b and a%align == 0 for a,b in zip(offsets,list(offsets[1:])+[size])),
             "unsupported receiver access layout")
        return record,field,index,line(statements[0]),size//8,align//8
    if relational:
        record,field,index,site,extent,alignment = consumption(body_fn,relational[0])
        expected = ["crust-ir 1", f"scalar_function int {bits}", "formal_entry 0 void params exclusive 0",
                    f"consume_child 0 0 0 {index} 1 2","slot 0 loan","slot 1 owner","slot 2 allocator",
                    "block 0",f"destroy_with 1 2 @{site}","return","block 1","return"]
        need([row.split() for row in graph.splitlines()] == [row.split() for row in expected],
             "projected release graph differs from its operand, declaration or interface")
        return {"source_sha256":sha(data),"graph_sha256":sha(graph.encode()),
                "record_offset":record["loc"]["offset"],"field_offset":field["loc"]["offset"],
                "receiver_parameter":0,"member_ordinal":index,"receiver_bytes":extent,"receiver_alignment":alignment}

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

    receivers = {d["function"]:d["parameter"]["exclusive"] for d in declarations
                 if d.get("effect") == "scalar_function" and isinstance(d.get("parameter"),dict)}
    void_providers = {d["function"] for d in declarations if isinstance(d.get("parameter"),dict)
                      and d["parameter"].get("return") == "void"}
    child_methods = {d["function"]:d["parameter"] for d in declarations
                     if isinstance(d.get("parameter"),dict) and "consume_member" in d["parameter"]}
    aggregate = bool(child_methods) and name not in child_methods
    projections = {}
    child_extents = {}
    def record_layout(tag):
        record, = [d for d in decls.values() if d.get("tagUsed") == "struct" and
                   "struct " + d.get("name","") == tag and d.get("completeDefinition")]
        fs = record["inner"]
        need(all(f["kind"] == "FieldDecl" and f.get("name") and not f.get("isBitfield") and
                 (f["type"]["qualType"] == "int *" if aggregate else member_type(f) is not None) and
                 not f.get("inner") for f in fs),
             "unsupported record representation")
        fields = [f["id"] for f in fs]
        (size,align,offsets), = layouts[tag]
        need(len(offsets) == len(fields) and all(v%8 == 0 for v in [size,align,int_align,*offsets]),
             "invalid complete record layout")
        # Member widths and alignments come from a separate probe compilation of
        # the unchanged source, never from the lowerer.
        kinds = ["int" if aggregate else member_type(f) for f in fs]
        spelled = [f["type"]["qualType"] for f in fs]
        widths = tx.type_sizes(source, spelled)
        aligns = tx.type_alignments(source, spelled)
        pointer_bits = types["pointer_bytes"]*8
        members = [(k,widths[s]*8,aligns[s]) for k,s in zip(kinds,spelled)]
        need(all(bits == pointer_bits if k == "ptr" else bits in (16,32,64) for k,bits,_ in members),
             "unsupported member width")
        header = (size//8,align//8,int_align//8,[off//8 for off in offsets],members,pointer_bits)
        return record,header

    receiver_records = {}
    allocation_sizes = set()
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
            f = facts.get(n["id"])
            # Plain int members also carry the audit's independent layout facts.
            need(f is not None or header[4][idx][0] != "int", "missing member layout facts")
            need(f is None or (f["parent"] == record["id"] and f["field"] == fields[idx] and
                 f["bit_offset"] == header[3][idx]*8), "member declaration or offset mismatch")
            return idx

        def strip(n, casts):
            while n["kind"] == "ParenExpr" or (n["kind"] == "ImplicitCastExpr" and n.get("castKind") in casts):
                n = child(n)
            return n

        def null_constant(n):
            n = strip(n, ("NullToPointer","BitCast","NoOp"))
            if n["kind"] == "CStyleCastExpr" and n.get("castKind") == "NullToPointer" and n["type"]["qualType"] == "void *":
                n = strip(child(n), ())
            return n["kind"] == "IntegerLiteral" and int(n["value"]) == 0

        def pointer_constant(n):
            # A null pointer constant, a string literal, or the address of a
            # file-scope object. The representation confers no authority.
            if null_constant(n):
                return False
            n = strip(n, ("BitCast","NoOp"))
            if n.get("castKind") == "ArrayToPointerDecay":
                array = strip(child(n), ())
                if array["kind"] == "StringLiteral":
                    return True
                target = decls.get(ref(array))
                need(target is not None and target["kind"] == "VarDecl", "pointer operand is not a file-scope object")
                return True
            need(n["kind"] == "UnaryOperator" and n["opcode"] == "&", "unsupported pointer member operand")
            target = decls.get(ref(child(n)))
            need(target is not None and target["kind"] == "VarDecl", "pointer operand is not a file-scope object")
            return True

        def pointer_test(n):
            if n["kind"] != "BinaryOperator" or n["opcode"] != "!=":
                return None
            for load,other in (n["inner"], n["inner"][::-1]):
                if load.get("castKind") == "LValueToRValue" and null_constant(other):
                    v = strip(child(load), ())
                    if (v["kind"] == "MemberExpr" and v.get("isArrow") and owner is not None and
                            v.get("referencedMemberDecl") in fields and header[4][fields.index(v["referencedMemberDecl"])][0] == "ptr"):
                        return member(v)
            return None

        live = {}
        def projected(n):
            while n.get("castKind") == "LValueToRValue" or n["kind"] == "ParenExpr":
                n = child(n)
            need(n["kind"] == "MemberExpr" and n["isArrow"] and ref(child(n)) == owner,
                 "incorrect projected owner operand")
            return fields.index(n["referencedMemberDecl"])

        def root(n):
            need(n["kind"] == "UnaryOperator" and n["opcode"] == "*" and
                 n["type"]["qualType"] == "int", "unsupported scalar subobject")
            return projected(child(n))
        def scalar(n, discarded=False):
            expected_type = "void" if discarded else "int"
            need(n["type"]["qualType"] == expected_type, "unsupported converted scalar type")
            if n["kind"] == "CallExpr":
                callee, *actuals = n["inner"]
                target = ref(callee)
                need(discarded == (decls[target]["name"] in void_providers), "call result kind mismatch")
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
                    pos = receivers.get(decls[target]["name"])
                    if decls[target]["name"] in child_methods:
                        need(discarded and len(actuals) == 1 and ref(actuals[0]) == owner,
                             "projected consumption requires the actual receiver")
                        receiver_records[target] = record
                        events.append(("childcall",providers.index(target),line(n)))
                    elif pos is None:
                        events.append(("call",providers.index(target),tuple(scalar(a) for a in actuals),line(n)))
                    else:
                        need(len(actuals) == 2 and owner and ref(actuals[pos]) == owner,
                             "exclusive argument must be the current owner base")
                        pure = [actuals[1-pos]]
                        while pure:
                            expr = pure.pop()
                            need(expr["kind"] in ("IntegerLiteral","ParenExpr","ImplicitCastExpr","DeclRefExpr",
                                                  "MemberExpr","BinaryOperator") and
                                 (expr["kind"] != "BinaryOperator" or expr["opcode"] == "!=") and
                                 "volatile" not in expr["type"]["qualType"], "effectful mutable call argument")
                            pure.extend(expr.get("inner", []))
                        receiver_records[target] = record
                        events.append(("mutcall",providers.index(target),scalar(actuals[1-pos]),line(n)))
            elif not aggregate and pointer_test(n) is not None:
                events.append(("ptest",pointer_test(n),line(n)))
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
                events.append(("root_load",root(v),line(v)) if aggregate else ("load",member(v),line(v)))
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
                    if request["kind"] == "IntegerLiteral":
                        # A direct operand has already got the allocator parameter type.
                        # Implicit casts and arbitrary expressions are outside this literal case.
                        requested = int(request["value"])
                        need(0 < requested <= 0xffffffff, "unsupported allocation literal")
                        tag = v["type"]["qualType"].removesuffix(" *")
                    else:
                        requested = None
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
                    record,header = record_layout(tag)
                    allocation_sizes.add(header[0] if requested is None else requested)
                    fields = [f["id"] for f in record["inner"]]
                    events.append(("alloc",line(allocation)))
            elif k == "BinaryOperator":
                dst,rhs = n["inner"]
                if aggregate:
                    need(n["opcode"] == "=", "unsupported aggregate assignment")
                    if dst["kind"] == "MemberExpr":
                        idx = projected(dst)
                        need(rhs.get("castKind") == "BitCast" and rhs["type"] == dst["type"], "wrong allocation result conversion")
                        allocation = child(rhs)
                        request = call(allocation,"malloc")
                        need(request["kind"] == "UnaryExprOrTypeTraitExpr" and request["name"] == "sizeof" and
                             root(child(request)) == idx, "wrong projected allocation extent operand")
                        live[idx] = choice(choices)
                        child_extents[idx] = bits//8
                        events.append(("child_alloc",idx,line(allocation)))
                    else:
                        events.append(("root_store",root(dst),scalar(rhs),line(dst)))
                    return False
                need(n["opcode"] == "=", "unbound store operand")
                i = member(dst)
                kind = header[4][i][0]
                if kind == "ptr":
                    events.append(("pstore",i,pointer_constant(rhs),line(dst)))
                elif kind == "int":
                    need(facts[n["id"]]["operand"] == rhs["id"], "unbound store operand")
                    events.append(("store",i,scalar(rhs),line(dst)))
                else:
                    # An int operand converted to the member's integer type.
                    need(rhs.get("castKind") == "IntegralCast" and child(rhs)["type"]["qualType"] == "int",
                         "unsupported converted member operand")
                    events.append(("store",i,scalar(child(rhs)),line(dst)))
            elif k == "IfStmt":
                test,yes,*no = n["inner"]
                if test["type"]["qualType"] == "int" and test.get("opcode") != "!":
                    events.append(("branch",scalar(test)))
                    return any(visit(c) for c in ([yes] if choice(choices) else no))
                neg = test["kind"] == "UnaryOperator" and test["opcode"] == "!"
                operand = child(test) if neg else test
                if aggregate and operand.get("castKind") == "LValueToRValue" and child(operand)["kind"] == "MemberExpr":
                    idx = projected(operand)
                    events.append(("child_test",idx,line(test)))
                    return any(visit(c) for c in ([yes] if live[idx] != neg else no))
                need(ref(operand) == owner, "branch tests another resource")
                events.append(("test",line(test)))
                return any(visit(c) for c in ([yes] if present != neg else no))
            elif k == "CallExpr":
                if decls[ref(n["inner"][0])]["name"] in void_providers:
                    scalar(n, discarded=True)
                    return False
                ptr = call(n,"free")
                if aggregate and ptr.get("castKind") == "BitCast" and child(child(ptr))["kind"] == "MemberExpr":
                    events.append(("child_free",projected(child(ptr)),line(n)))
                    return False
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
    standalone = name in receivers
    if standalone:
        need(not providers and external is None, "unsupported nested mutable provider")
        receiver = body_fn["inner"][receivers[name]]
        tag = receiver["type"]["qualType"]
        need(tag.endswith(" *"), "expected receiver pointer")
        record,header = record_layout(tag[:-2])
        providers.append(body_fn["id"])
        receiver_records[body_fn["id"]] = record
    else:
        for present in (False,True):
            explore(present, ())
    layouts_seen = [header for _,_,_,header in paths if header is not None]
    need(all(h == layouts_seen[0] for h in layouts_seen), "allocation varies by path")
    layout = layouts_seen[0] if layouts_seen else None
    if standalone:
        layout = header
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
    entry_rows = [h for h in headers if h[:1] == ["formal_entry" if standalone else "local_entry"]]
    entries = [int(h[1]) for h in entry_rows]
    need(entries == sorted(set(entries)) and len(entries) == len(providers) and
         headers[2:2+len(entries)] == entry_rows, "local declarations differ from selected call targets")
    headers = headers[:2] + headers[2+len(entries):]

    for ordinal,(target,pc) in enumerate(zip(providers,entries)):
        decl = decls[target]
        *params,code = decl["inner"]
        pos = receivers.get(decl["name"])
        if decl["name"] in child_methods:
            rec,field,index,site,extent,alignment = consumption(decl,child_methods[decl["name"]])
            need(rec["id"] == receiver_records[target]["id"], "provider and caller receiver declarations differ")
            premise, = [h for h in headers if h[:2] == ["consume_child",str(pc)]]
            loan = entry_rows[ordinal][-1]
            need(entry_rows[ordinal][2:] == ["void","params","exclusive",loan] and
                 premise[2:5] == ["0","0",str(index)] and len(premise) == 7 and
                 blocks[pc:] == [[["destroy_with",*premise[5:],"@"+str(site)],["return"]],[["return"]]],
                 "callee release, consuming premise or return differs from configured source")
            headers.remove(premise)
            projected_import = (loan,premise[5],premise[6])
            continue
        if pos is None:
            need(len(params) <= 1 and entry_rows[ordinal][2:] == ([] if params else ["params"]), "incorrect formal signature")
            signature = "int (int)" if params else "int (void)"
            types_ = ["int"]*len(params)
            expected = [["argument_int","@"+str(line(p))] for p in params]
            local = {p["id"]:i for i,p in enumerate(params)}
        else:
            need(target in receiver_records and layout is not None, "no source-bound receiver layout")
            record = receiver_records[target]
            types_ = ["int","int"]
            types_[pos] = "struct "+record["name"]+" *"
            signature = ("void" if decl["name"] in void_providers else "int")+" ("+", ".join(types_)+")"
            formals = entry_rows[ordinal][2:]
            if decl["name"] in void_providers:
                need(formals[:1] == ["void"], "missing void result declaration")
                formals = formals[1:]
            need(len(formals) == 4 and formals[0] == "params", "incorrect receiver signature")
            loan = formals[2+pos]
            need(formals == (["params","exclusive",loan,"int"] if pos == 0 else
                             ["params","int","exclusive",loan]) and ["slot",loan,"loan"] in headers,
                 "incorrect exclusive formal")
            arg = params[1-pos]
            expected = [["argument_int",*(["1"] if pos == 0 else []),"@"+str(line(arg))]]
            local = {arg["id"]:0}
        need(decl.get("storageClass") == "static" and not decl.get("inline") and
             not decl.get("variadic") and not decl.get("previousDecl") and
             sum(d.get("name") == decl["name"] and d["kind"] == "FunctionDecl" for d in decls.values()) == 1 and
             decl["type"]["qualType"] == signature and len(params) == len(types_) and
             all(p["kind"] == "ParmVarDecl" and p["type"]["qualType"] == ty and not p.get("inner") for p,ty in zip(params,types_))
             and code["kind"] == "CompoundStmt",
             "unsupported local function declaration")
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
            if pos is not None and stmt["kind"] == "BinaryOperator" and stmt["opcode"] == "=":
                dst,rhs = stmt["inner"]
                need(dst["kind"] == "MemberExpr" and dst["isArrow"] and ref(child(dst)) == params[pos]["id"],
                     "incorrect mutable destination")
                idx = [f["id"] for f in record["inner"]].index(dst["referencedMemberDecl"])
                operand = definition(rhs)
                expected.append(["store_member",loan,"0",str(idx),"int",str(bits),str(layout[3][idx]*8),
                                 str(pc),str(operand),"@"+str(line(dst))])
                continue
            need(stmt["kind"] == "DeclStmt", "unsupported local executable effect")
            v = child(stmt)
            need(v["kind"] == "VarDecl" and v["type"]["qualType"] == "int" and
                 not v.get("storageClass"), "unsupported local variable")
            local[v["id"]] = definition(child(v))
        if decl["name"] in void_providers:
            need(not statements[-1].get("inner"), "void return carries a scalar")
            expected.append(["return"])
        else:
            result = definition(child(statements[-1]))
            expected.append(["return_value",str(pc),str(result)])
        end = entries[ordinal+1] if ordinal+1 < len(entries) else len(blocks)
        need(blocks[pc:end] == [expected,[["return"]]], "local definition differs from called declaration")

    if local_bindings is not None:
        local_bindings.update((decls[target]["name"],pc) for target,pc in zip(providers,entries))

    if standalone:
        size,align,int_alignment,offsets,members,_ = layout
        need(all(m[0] == "int" for m in members), "typed records are not admitted for standalone providers")
        need(entries == [0] and loan == "0" and headers == [
             ["crust-ir","1"],["scalar_function","int",str(bits)],
             ["integer_record","0",*map(str,[size,align,int_alignment,*offsets])],["slot","0","loan"]],
             "unexpected standalone provider entry, layout or allocator premise")
        return "source-checked exclusive formal, scalar definitions, stores and return"

    record_id = "0"
    members, pointer_bits = [], 0
    if external:
        records = [d["id"] for d in ast["inner"] if d.get("kind") == "RecordDecl" and
                   d.get("completeDefinition") and not d.get("isImplicit")]
        record_id = str(records.index(external["record_declaration"]))
    if aggregate:
        need(len(providers) == 1 and layout is not None, "expected one source-bound aggregate provider")
        g, = [h for h in headers if h[:1] == ["aggregate_storage"]]
        base,family,*children = g[1:]
        kinds = {h[1]:h[2] for h in headers if h[:1] == ["slot"]}
        extents = {h[1]:int(h[2]) for h in headers if h[:1] == ["extent_literal"]}
        need(kinds[base] == "owner" and kinds[family] == "allocator" and
             all(kinds[c] == "owner" for c in children) and len(children) == len(set(children)) and
             projected_import[2] == family and kinds[projected_import[1]] == "owner" and
             kinds[projected_import[0]] == "loan" and projected_import[1] not in [base,*children] and
             ["allocator_alignment",family,str(max(layout[1],layout[2]))] in headers and
             ["size_bits",str(tx.size_width())] in headers and
             all(h[0] in ("crust-ir","scalar_function","aggregate_storage","allocator_alignment",
                          "size_bits","slot","extent_literal") for h in headers),
             "aggregate interface or allocation guarantees differ")
        for ops in blocks:
            w = ops[-1]
            if w[0] == "try_alloc_sized" and w[1] != base:
                need(w[1] in children and w[2] == family and w[4:7] == ["field",base,"0"] and
                     len(w) == 11 and w[1] not in projections and int(w[7]) not in projections.values() and
                     extents[w[3]] == child_extents[int(w[7])], "invalid allocated field declaration or extent")
                projections[w[1]] = int(w[7])
        need(set(projections) == set(children), "missing projected allocation")
    elif layout is None:
        need(not external and headers == [["crust-ir","1"],["scalar_function","int",str(bits)]],
             "unexpected resource prerequisites in scalar-only function")
        offsets,base,family,key = [],None,None,None
    else:
        size,align,int_align_bytes,offsets,members,pointer_bits = layout
        allocation_size, = allocation_sizes
        typed = any(m[0] != "int" or m[1] != bits for m in members)
        record_row = (["typed_record",record_id,*map(str,[size,align,pointer_bits]),
                       *[f"{k}:{b}:{o}:{a}" for (k,b,a),o in zip(members,offsets)]] if typed else
                      ["integer_record",record_id,*map(str,[size,align,int_align_bytes,*offsets])])
        guarantee = max(align,int_align_bytes) if typed else int_align_bytes
        kinds = [row[2] for row in headers[6:] if len(row) == 3 and row[0] == "slot"]
        family = kinds.index("allocator")
        base,key = str(family+1),str(family+2)
        need(kinds == ["loan"]*family + ["allocator","owner","symbol"] + ["loan"]*(len(kinds)-family-3),
             "unexpected invocation slot kinds")
        family = str(family)
        need(headers[:6] == [["crust-ir","1"],["scalar_function","int",str(bits)],
             record_row,
             ["allocator_alignment",family,str(guarantee)],["size_bits",str(tx.size_width())],
             ["extent_literal",key,str(allocation_size)]], "configured record, extent or allocator premise differs")
        need(headers[6:] == [["slot",str(n),k] for n,k in enumerate(kinds)], "unexpected invocation slots")

    def graph_path(present, choices):
        places = {}
        live = {}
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
                    elif aggregate:
                        slot = w[1]
                        result = present
                        if slot == base:
                            need((w[:-3] == ["present",base] if op == "present" else
                                  w[:-3] == ["try_alloc_sized",base,family,w[3]] and extents[w[3]] in allocation_sizes),
                                 "wrong receiver allocation or presence operand")
                            events.append(("test" if op == "present" else "alloc",int(w[-3][1:])))
                        else:
                            idx = projections[slot]
                            if op == "try_alloc_sized":
                                live[idx] = choice(choices)
                            else:
                                need(w[:-3] == ["present",slot], "wrong child presence operand")
                            result = live[idx]
                            events.append(("child_test" if op == "present" else "child_alloc",idx,int(w[-3][1:])))
                        target = w[-2] if result else w[-1]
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
                elif op == "exclusive":
                    _,backing,loan,site = w
                    call,end = ops[j+1:j+3]
                    need(backing == base and end == ["end",loan,site] and call[0] == "call_local" and
                         call[-1] == site, "exclusive loan must enclose its own call")
                    entry = entries.index(int(call[1]))
                    pos = receivers[decls[providers[entry]]["name"]]
                    if aggregate:
                        need(call[2:-1] == ["args","place",loan] and kinds[loan] == "loan",
                             "incorrect ownership receiver argument")
                        events.append(("childcall",entry,loc))
                        j += 3
                        continue
                    if pos == 0:
                        need(len(call)==9 and call[2:6]==["args","place",loan,"int"], "incorrect mutable actuals")
                        arg = defs[tuple(call[6:8])]
                    else:
                        need(len(call)==6 and call[4]==loan, "incorrect mutable actuals")
                        arg = defs[tuple(call[2:4])]
                    if decls[providers[entry]]["name"] not in void_providers:
                        defs[(str(pc),str(j+1))] = len(events)
                    events.append(("mutcall",entry,arg,loc))
                    j += 3
                    continue
                elif op == "call_local" and external:
                    _,target,args,kind,slot,_ = w
                    need([target,args,kind] == [str(external_entry),"args","place"],"incorrect imported argument")
                    defs[(str(pc),str(j))] = len(events)
                    events.append(("external",external["declaration"],places[slot],loc))
                elif op == "call_local":
                    args = () if w[2:-1] == ["args"] else (defs[tuple(w[2:-1])],)
                    defs[(str(pc),str(j))] = len(events)
                    events.append(("call",entries.index(int(w[1])),args,loc))
                elif op in ("store_root","load_root") and aggregate:
                    idx = projections[w[1]]
                    need(w[2:8] == [base,"0",str(idx),"int",str(bits),str(layout[2])],
                         "incorrect scalar root, type or alignment")
                    if op == "store_root":
                        events.append(("root_store",idx,defs[tuple(w[8:-1])],loc))
                    else:
                        need(len(w) == 9, "unexpected scalar load operand")
                        defs[(str(pc),str(j))] = len(events)
                        events.append(("root_load",idx,loc))
                elif op == "store_member":
                    idx = int(w[3])
                    kind,width,_ = members[idx]
                    need(kind != "ptr" and w[:7] == ["store_member",base,record_id,str(idx),kind,str(width),str(offsets[idx]*8)],
                         "wrong store place")
                    events.append(("store",idx,defs[tuple(w[7:9])],loc))
                elif op == "store_pointer":
                    idx = int(w[3])
                    need(members[idx][0] == "ptr" and len(w) == 7 and
                         w[:5] == ["store_pointer",base,record_id,str(idx),str(offsets[idx]*8)] and
                         w[5] in ("null","nonnull"), "wrong pointer store place or representation")
                    events.append(("pstore",idx,w[5] == "nonnull",loc))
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
                    if ops[j+1][:1] == ["test_pointer"]:
                        test,end = ops[j+1:j+3]
                        idx = int(test[3])
                        need(backing == base and members[idx][0] == "ptr" and
                             test == ["test_pointer",loan,record_id,str(idx),str(offsets[idx]*8),site] and
                             end == ["end",loan,site], "incorrect pointer test authority or projection")
                        j += 1
                        defs[(str(pc),str(j))] = len(events)
                        events.append(("ptest",idx,loc))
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
                    kind,width,_ = members[idx]
                    need(backing == base and kind != "ptr" and load == ["load_member",loan,record_id,str(idx),kind,str(width),
                         str(offsets[idx]*8),site] and end == ["end",loan,site], "incorrect load authority or projection")
                    j += 1
                    defs[(str(pc),str(j))] = len(events)
                    events.append(("load",idx,loc))
                    j += 1
                elif op == "destroy_with":
                    if aggregate and w[1] != base:
                        need(w[2:-1] == [family], "incorrect child allocator")
                        events.append(("child_free",projections[w[1]],loc))
                    else:
                        need(w[1:-1] == [base,family], "incorrect release base or allocator")
                        events.append(("free",loc))
                else:
                    raise ValueError("unaccounted typed invocation operation " + op)
                j += 1
            else:
                raise ValueError("missing control transfer")
    need(all(graph_path(present,iter(choices)) == expected for present,choices,expected,_ in paths),
         "source and CFG execution sites, operands or control flow differ")
    if aggregate:
        return {"source_sha256":sha(data),"graph_sha256":sha(graph.encode()),
                "record_offset":rec["loc"]["offset"],"field_offset":field["loc"]["offset"],
                "feasible_source_paths":len(paths)}
    if layout is None:
        return "scalar definitions, local call bindings and returns compared to source"
    checked = "both nullable paths, allocation family, complete record layout, scalar definitions, loads, stores and returns checked"
    return checked + (", including internal scalar callees and call-result bindings" if providers else "")
