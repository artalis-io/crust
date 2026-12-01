"""Compare the C and CFG event traces for both outcomes of one nullable allocation.

Events identify scalar definitions by execution order. No heap contents, values
of loads, permissions or ownership judgments are inferred by this validator.
"""
import re
from schema import need
from translation import sha


def check(tx, ast, source, name, graph):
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
            need(other.get("storageClass") != "static" and other.get("mangledName") == decl.get("mangledName")
                 and all(c["kind"] == "ParmVarDecl" or (c.get("implicit") and c["kind"] in
                 ("BuiltinAttr","AllocSizeAttr","NoThrowAttr","RestrictAttr")) for c in other.get("inner", [])),
                 "unsupported allocator redeclaration, definition or linkage")
        return arg

    def source_path(present):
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
            if n["kind"] == "IntegerLiteral":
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
                value = child(v)
                if value.get("castKind") != "BitCast":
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
                neg = test["kind"] == "UnaryOperator" and test["opcode"] == "!"
                need(ref(child(test) if neg else test) == owner, "branch tests another resource")
                events.append(("test",line(test)))
                return any(visit(c) for c in ([yes] if present != neg else no))
            elif k == "CallExpr":
                ptr = call(n,"free")
                need(ptr.get("castKind") == "BitCast" and ref(child(ptr)) == owner, "release operand mismatch")
                events.append(("free",line(n)))
            elif k == "ReturnStmt":
                events.append(("return",scalar(child(n))))
                return True
            else:
                raise ValueError("unaccounted executable source operation " + k)
            return False
        need(visit(body) and header is not None, "incomplete closed function path")
        return events,header

    success,layout = source_path(True)
    failure,failed_layout = source_path(False)
    need(layout == failed_layout, "allocation varies by path")
    blocks,headers = [],[]
    for raw in graph.splitlines():
        words = raw.split()
        if words == ["block",str(len(blocks))]:
            blocks.append([])
        elif blocks:
            blocks[-1].append(words)
        else:
            headers.append(words)
    size,align,int_align_bytes,offsets = layout
    need(headers[:6] == [["crust-ir","1"],["scalar_function","int",str(bits)],
         ["integer_record","0",*map(str,[size,align,int_align_bytes,*offsets])],
         ["allocator_alignment","0",str(int_align_bytes)],["size_bits",str(tx.size_width())],
         ["extent_literal","2",str(size)]], "configured record, extent or allocator premise differs")
    kinds = ["allocator","owner","symbol"] + ["loan"]*(len(headers)-9)
    need(headers[6:] == [["slot",str(n),k] for n,k in enumerate(kinds)], "unexpected invocation slots")

    def graph_path(present):
        events,defs = [],{}
        pc = 0
        while True:
            ops = blocks[pc]
            j = 0
            while j < len(ops):
                w = ops[j]
                op = w[0]
                if op in ("try_alloc_sized","present","edges"):
                    need(j == len(ops)-1, "misplaced control transfer")
                    if op == "edges":
                        _,target = w
                    else:
                        need(w[:-3] == (["present","1"] if op == "present" else ["try_alloc_sized","1","0","2"]),
                             "wrong guarded resource")
                        events.append(("test" if op == "present" else "alloc",int(w[-3].removeprefix("@"))))
                        target = w[-2] if present else w[-1]
                    need(pc < int(target) < len(blocks), "unsupported control edge")
                    pc = int(target)
                    break
                if op == "return_value":
                    _,block,index = w
                    events.append(("return",defs[(block,index)]))
                    need(j == len(ops)-1, "operations following return")
                    return events
                loc = int(w[-1].removeprefix("@"))
                if op == "define_int":
                    defs[(str(pc),str(j))] = len(events)
                    events.append(("literal",int(w[1]),loc))
                elif op == "store_member":
                    idx = int(w[3])
                    need(w[:7] == ["store_member","1","0",str(idx),"int",str(bits),str(offsets[idx]*8)],
                         "wrong store place")
                    events.append(("store",idx,defs[tuple(w[7:9])],loc))
                elif op == "shared":
                    _,backing,loan,site = w
                    load,end = ops[j+1:j+3]
                    idx = int(load[3])
                    need(backing == "1" and load == ["load_member",loan,"0",str(idx),"int",str(bits),
                         str(offsets[idx]*8),site] and end == ["end",loan,site], "incorrect load authority or projection")
                    j += 1
                    defs[(str(pc),str(j))] = len(events)
                    events.append(("load",idx,loc))
                    j += 1
                elif op == "destroy_with":
                    need(w[1:-1] == ["1","0"], "incorrect release base or allocator")
                    events.append(("free",loc))
                else:
                    raise ValueError("unaccounted typed invocation operation " + op)
                j += 1
            else:
                raise ValueError("missing control transfer")
    need(graph_path(True) == success and graph_path(False) == failure,
         "source and CFG execution sites, operands or control flow differ")
    return "both nullable paths, allocation family, complete record layout, scalar definitions, loads, stores and returns checked"
