"""Independent operand/sequence comparison for straight-line consume-only providers."""
import re
from schema import need


def check(ast, name, declarations, graph):
    funcs = [n for n in ast["inner"] if n["kind"] == "FunctionDecl"]
    body_fn, = [f for f in funcs if f.get("name") == name and
                any(n["kind"] == "CompoundStmt" for n in f.get("inner", []))]
    params = [n["id"] for n in body_fn["inner"] if n["kind"] == "ParmVarDecl"]
    body, = [n for n in body_fn["inner"] if n["kind"] == "CompoundStmt"]
    signatures = {row["function"]:row for row in declarations}

    def positions(row):
        p = row["parameter"]
        return [p] if type(p) is int else p

    entry = positions(signatures[name])
    shared = entry["shared"] if isinstance(entry, dict) else []
    entry = entry["consume"] if isinstance(entry, dict) else entry
    integers = {"_Bool","char","signed char","unsigned char","short","unsigned short",
                "int","unsigned int","long","unsigned long","long long","unsigned long long"}

    def canonical(node):
        ty = node["type"]
        return ty.get("desugaredQualType",ty["qualType"])

    def record_leaf(spelling, visited=frozenset(), opaque=False):
        if spelling in visited:
            return False
        records = [d for d in ast["inner"] if d["kind"] == "RecordDecl" and d.get("tagUsed") == "struct"]
        matches = [d for d in records if d.get("name") and "struct "+d["name"] == spelling]
        if not matches:
            aliases = [n for n in ast["inner"] if n["kind"] == "TypedefDecl" and n.get("name") == spelling]
            if len(aliases) != 1:
                return False
            nodes = list(aliases[0].get("inner", []))
            ids = set()
            while nodes:
                ty = nodes.pop()
                if ty["kind"] == "RecordType":
                    ids.add(ty["decl"]["id"])
                elif ty["kind"] in ("ElaboratedType","TypedefType"):
                    nodes.extend(ty.get("inner", []))
            # Clang redeclaration chains are ordered within the translation unit.
            for d in records:
                if d.get("previousDecl") in ids:
                    ids.add(d["id"])
            matches = [d for d in records if d["id"] in ids]
        complete = [d for d in matches if d.get("completeDefinition")]
        if not complete:
            return opaque and bool(matches)
        if len(complete) != 1:
            return False
        fields = complete[0].get("inner", [])
        for field in fields:
            if field["kind"] != "FieldDecl" or field.get("inner") or field.get("isBitfield") or not field.get("name"):
                return False
            if canonical(field) in integers | {"double","float","long double"}:
                continue
            if not record_leaf(field["type"]["qualType"],visited | {spelling}):
                return False
        return bool(fields)

    def consume_base(node):
        ty = canonical(node)
        return ty.endswith(" *") and (ty[:-2] in integers | {"void"} or record_leaf(ty[:-2],opaque=True))

    if signatures[name]["effect"] == "consume":
        formals = [p for p in body_fn["inner"] if p["kind"] == "ParmVarDecl"]
        need(isinstance(entry,list) and all(consume_base(formals[pos]) for pos in entry),
             "unsupported consuming base declaration")
    if not isinstance(entry,list) or any(n["kind"] not in ("CallExpr","CStyleCastExpr","ReturnStmt")
                                          for n in body.get("inner", [])):
        return "native/JSON operand audit only"

    def reference(node):
        while node["kind"] in ("ParenExpr", "ImplicitCastExpr"):
            if node["kind"] == "ImplicitCastExpr":
                need(node["castKind"] in ("LValueToRValue","FunctionToPointerDecay"), "unvalidated conversion")
            node, = node["inner"]
        return node.get("referencedDecl", {}).get("id")

    expected, cleanup, kinds, slots = [], [], [], {}
    for position in sorted([*entry,*shared]):
        base = len(kinds)
        kinds.append("owner")
        expected.append(f"alloc {base}")
        if position in shared:
            kinds.append("loan")
            expected.append(f"shared {base} {base + 1}")
            cleanup.extend([f"end {base + 1}",f"destroy {base}"])
        else:
            slots[params[position]] = base
    nodes = body.get("inner", [])
    for i,stmt in enumerate(nodes):
        if stmt["kind"] == "ReturnStmt":
            if stmt.get("inner") or i != len(nodes)-1:
                return "native/JSON operand audit only"
        elif stmt["kind"] == "CStyleCastExpr":
            need(stmt["castKind"] == "ToVoid" and reference(stmt["inner"][0]) in set(params)-slots.keys(),
                 "discard does not resolve to an ordinary parameter")
        else:
            target, *actuals = stmt["inner"]
            defs = [f for f in funcs if f["id"] == reference(target)]
            need(len(defs)==1 and defs[0]["name"] in signatures, "unbound direct callee")
            effect = positions(signatures[defs[0]["name"]])
            if not isinstance(effect, list):
                return "native/JSON operand audit only"
            for j,arg in enumerate(actuals):
                source = arg
                if j in effect and arg.get("kind") == "ImplicitCastExpr" and arg.get("castKind") == "BitCast":
                    formal = [n for n in defs[0].get("inner",[]) if n["kind"] == "ParmVarDecl"][j]
                    need(canonical(formal) == canonical(arg) == "void *","unsupported resource conversion target")
                    source, = arg["inner"]
                    param = next((p for p in body_fn["inner"] if p.get("id") == reference(source)),None)
                    need(param and canonical(param) == canonical(source) and consume_base(param),
                         "conversion does not preserve a declared unqualified base")
                binding = reference(source)
                if j in effect:
                    need(binding in slots, "consumed argument does not resolve to an owning formal")
                    expected.append("destroy " + str(slots[binding]))
                else:
                    need(binding in set(params)-slots.keys(), "unexpected ordinary argument binding")
    operations = [re.sub(r" @\d+$", "", line.strip()) for line in graph.splitlines() if line.startswith("  ")]
    blocks = [line for line in graph.splitlines() if line.startswith("block ")]
    header = graph.splitlines()[:graph.splitlines().index("block 0")] if "block 0" in blocks else []
    need(header == ["crust-ir 1", *[f"slot {i} {kind}" for i,kind in enumerate(kinds)]],
         "incorrect entry resource frame")
    need(blocks in (["block 0"], ["block 0","block 1"]) and
         operations == expected + (cleanup + ["return"])*len(blocks), "source operation order or consumed CFG operand differs")
    return "straight-line calls, parameter bindings, discards and return compared to CFG"


def check_inspection(ast, name, contract, bound, layouts, int_range):
    """Compare direct C returns and their null-test paths with the serialized CFG.

    This checks translation only. Entry permissions and the truth of the
    declared resource postcondition are independent replay obligations.
    """
    def descendants(n):
        yield n
        for child in n.get("inner", []):
            yield from descendants(child)

    def strip(n, casts):
        while n["kind"] == "ParenExpr" or (n["kind"] == "ImplicitCastExpr" and n["castKind"] in casts):
            n, = n["inner"]
        return n

    fn, = [f for f in ast["inner"] if f["kind"] == "FunctionDecl" and f.get("name") == name
           and any(n["kind"] == "CompoundStmt" for n in f.get("inner", []))]
    params = [n for n in fn["inner"] if n["kind"] == "ParmVarDecl"]
    position = contract["parameter"]["source"]
    param = params[position]["id"]
    need(bound["source"] == position and bound["parameter_decl"] == param, "incorrect inspected parameter")
    records = [r for r in descendants(ast) if r.get("id") == bound["record_decl"] and r.get("completeDefinition")]
    need(len(records) == 1, "unresolved inspection record")
    fields = [f for f in records[0]["inner"] if f["kind"] == "FieldDecl"]
    ordinal = bound["ordinal"]
    need(type(ordinal) is int and 0 <= ordinal < len(fields), "invalid inspection member ordinal")
    field = fields[ordinal]
    def canonical(node):
        ty = node["type"]
        return ty.get("desugaredQualType",ty["qualType"])
    member_type = canonical(field)
    names = {"int":"int","unsigned int":"uint","long":"long","unsigned long":"ulong",
             "long long":"llong","unsigned long long":"ullong"}
    need(member_type in names, "unsupported provider field type")
    token = names[member_type]
    if isinstance(int_range, dict):
        limits = int_range[member_type]
    else:
        need(token == "int", "missing configured integer profile")
        limits = int_range
    need(field["id"] == bound["field_decl"] and field["name"] == contract["parameter"]["member"] and
         bound["type"] == token, "incorrect inspection declaration")
    body, = [n for n in fn["inner"] if n["kind"] == "CompoundStmt"]
    need(bound["member"] == field["name"] and bound["on_null"] == contract["parameter"]["on_null"]
         and bound["width_bits"] == limits[1].bit_length() + int(limits[0] < 0),
         "inspection contract or target int width differs")
    member_uses = [n for n in descendants(body) if n["kind"] == "MemberExpr"
                   and n.get("referencedMemberDecl") == field["id"]]
    need(bool(member_uses) and all(layouts.get(n["id"]) == {
        "parent": records[0]["id"], "field": field["id"], "bit_offset": bound["offset_bits"]
    } for n in member_uses), "inspection projection differs from configured C member layout")
    header, *lines = bound["ir"].splitlines()
    projection = f'0 {ordinal} {token} {bound["width_bits"]} {bound["offset_bits"]}'
    need(header == "crust-ir 1" and lines[:2] == [
        f'nullable_shared {position} 0 {projection} {contract["parameter"]["on_null"]}', "slot 0 loan"],
        "inspection CFG entry differs from declaration")
    blocks = []
    for line in lines[2:]:
        if line == f"block {len(blocks)}":
            blocks.append([])
        else:
            need(bool(blocks) and line.startswith("  "), "unexpected inspection CFG record")
            blocks[-1].append(re.sub(r" @\d+\b", "", line.strip()).split())

    def is_param(n):
        return strip(n, {"LValueToRValue"}).get("referencedDecl", {}).get("id") == param

    def source_trace(n, present, out):
        kind = n["kind"]
        if kind == "CompoundStmt":
            return any(source_trace(child, present, out) for child in n.get("inner", []))
        if kind == "IfStmt":
            cond, yes, *no = n["inner"]
            cond = strip(cond, set())
            negated = cond["kind"] == "UnaryOperator" and cond["opcode"] == "!"
            need(is_param(cond["inner"][0] if negated else cond), "unvalidated inspection condition")
            out.append("test")
            branch = [yes] if present != negated else no
            return bool(branch) and source_trace(branch[0], present, out)
        need(kind == "ReturnStmt" and len(n.get("inner", [])) == 1, "unvalidated inspection statement")
        value = strip(n["inner"][0], set())
        while value["kind"] == "ConditionalOperator":
            cond,yes,no = value["inner"]
            need(canonical(value) == member_type and is_param(cond),"unsupported conditional result")
            out.append("test")
            value = strip(yes if present else no,set())
        need(canonical(value) == member_type, "return conversion differs from declared field type")
        if value.get("castKind") == "IntegralCast":
            value, = value["inner"]
            need(value["kind"] == "IntegerLiteral" and value["value"] == "0",
                 "unsupported literal conversion")
        if value["kind"] == "IntegerLiteral":
            out.append("return_int " + value["value"])
        else:
            need(value.get("castKind") == "LValueToRValue", "missing typed scalar load")
            member = strip(value["inner"][0], set())
            need(member.get("isArrow") and member.get("referencedMemberDecl") == field["id"]
                 and is_param(member["inner"][0]), "inspection load differs from declared place")
            out.extend(["read", "return_load"])
        return True

    for present in (False, True):
        expected, actual = [], []
        need(source_trace(body, present, expected), "missing inspection return")
        pc, visited, loaded = 0, set(), None
        while True:
            need(0 <= pc < len(blocks) and pc not in visited and blocks[pc], "invalid inspection control flow")
            visited.add(pc)
            *instructions, end = blocks[pc]
            for i, words in enumerate(instructions):
                need(words == ("read_field 0 " + projection).split(), "inspection load operand mismatch")
                actual.append("read")
                loaded = [str(pc), str(i)]
            if end[:2] == ["present", "0"] and len(end) == 4:
                actual.append("test")
                pc = int(end[2 if present else 3])
            elif end[:1] == ["edges"] and len(end) == 2:
                pc = int(end[1])
            else:
                if end[:1] == ["return_value"]:
                    need(end[1:] == loaded, "incorrect inspection return definition")
                    actual.append("return_load")
                else:
                    actual.append(" ".join(end))
                break
        need(expected == actual, "inspection source and CFG paths differ")
    return "nullable parameter paths, member loads and returned definitions compared to CFG"


def external_consumptions(ast, name, declarations, reported):
    """Recover the external trust boundary from actual call declarations."""
    funcs = {node["id"]:node for node in ast["inner"] if node["kind"] == "FunctionDecl"}
    body, = [child for fn in funcs.values() if fn.get("name") == name for child in fn.get("inner", [])
             if child["kind"] == "CompoundStmt"]
    contracts = {row["function"]:row for row in declarations}
    actual = {}
    pending = [body]
    while pending:
        node = pending.pop()
        pending.extend(node.get("inner", []))
        if node["kind"] != "CallExpr":
            continue
        target = node["inner"][0]
        while target["kind"] == "ParenExpr" or (target["kind"] == "ImplicitCastExpr" and
                                                target.get("castKind") == "FunctionToPointerDecay"):
            target, = target["inner"]
        declaration = funcs.get(target.get("referencedDecl",{}).get("id"))
        need(target["kind"] == "DeclRefExpr" and declaration, "unresolved external call")
        callee = declaration["name"]
        row = contracts.get(callee,{})
        need(row.get("evidence") == "assumed" and row.get("effect") == "consume",
             "external call lacks a bound consume assumption")
        actual[callee] = dict(function=callee,type=declaration["type"]["qualType"],
                              linkage=row["linkage"],parameters=row["parameter"])
    need(isinstance(reported,list) and all(isinstance(item,str) and
         "=crust.trust.destroy " in item for item in reported) and
         {item.partition("=")[0] for item in reported} == set(actual),
         "reported external trust differs from executed source calls")
    return [actual[name] for name in sorted(actual)]
