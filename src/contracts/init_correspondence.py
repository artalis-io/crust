"""Cross-check constant-offset byte stores against the serialized constructor CFG."""
from collections import defaultdict

from schema import need


def strip(node):
    while node.get("kind") in {"ImplicitCastExpr", "ParenExpr"}:
        if node["kind"] == "ImplicitCastExpr":
            need(node["castKind"] in {"LValueToRValue", "NoOp"}, "unsupported byte access conversion")
        children = node.get("inner", [])
        need(len(children) == 1, "ambiguous byte access")
        node = children[0]
    return node


def validate_byte_stores(ast, entry_function_name, graph_ir, evidence_rows, field_slots):
    """The field declaration/slot map and native AST remain shared inputs."""
    expected = {}
    functions = [node for node in ast["inner"] if node.get("kind") == "FunctionDecl"
                 and node.get("name") == entry_function_name]
    pending = [body for fn in functions for body in fn.get("inner", [])
               if body.get("kind") == "CompoundStmt"]
    need(len(pending) == 1, "expected a unique constructor definition")
    while pending:
        node = pending.pop()
        children = node.get("inner", [])
        pending.extend(children)
        if node.get("kind") != "BinaryOperator" or node.get("opcode") != "=":
            continue
        lhs = strip(children[0])
        if lhs.get("kind") != "ArraySubscriptExpr":
            continue
        base, index = map(strip, lhs["inner"])
        field = base.get("referencedMemberDecl")
        need(base.get("kind") == "MemberExpr" and field in field_slots,
             "write requires a uniquely bound byte field")
        need(index.get("kind") == "IntegerLiteral" and lhs["type"]["qualType"] == "unsigned char",
             "expected fixed single-byte store")
        loc = lhs["range"]["begin"]
        offset = loc.get("expansionLoc", loc)["offset"]
        need(offset not in expected, "colliding byte store locations")
        expected[offset] = (field_slots[field], int(index["value"]), 1, "exclusive")

    blocks = defaultdict(list)
    ranges = {}
    current = None
    for line in graph_ir.splitlines():
        parts = line.split()
        if parts[0] == "block":
            current = int(parts[1])
        elif current is not None:
            blocks[current].append(parts)
        elif parts[0] == "view_range":
            slot, start, width = map(int, parts[1:4])
            need(slot not in ranges, "duplicate interval declaration")
            ranges[slot] = start, width, parts[4]

    # Align each source record with its exact serialized instruction ordinal,
    # including repeated sites produced by path splitting.
    covered = set()
    rows_by_block = defaultdict(list)
    for row in evidence_rows:
        rows_by_block[row["block"]].append(row)
    for block, instructions in blocks.items():
        rows = rows_by_block[block]
        need(len(rows) == len(instructions), "constructor instruction trace length differs")
        for i, words in enumerate(instructions):
            row = rows[i]
            if words[0] != "init_bytes":
                need(row["effect"].split()[0] != "init_bytes", "missing byte write in serialized graph")
                continue
            site = row["source_offset"]
            need(row["function"] == entry_function_name and row["kind"] == "ArraySubscriptExpr"
                 and site in expected and i > 0, "CFG write lacks corresponding source store")
            view = int(words[1])
            bind = instructions[i-1]
            need(bind[0] == "view_bind" and int(bind[2]) == view and view in ranges,
                 "byte write lacks its field interval")
            need((int(bind[1]), *ranges[view]) == expected[site], "byte write differs from source operands")
            covered.add(site)
    need(covered == set(expected), "omitted constructor byte store")
    return {"source_stores": len(covered),
            "scope": "constructor indexed-store coverage, field slot, byte offset, width and permission"}
