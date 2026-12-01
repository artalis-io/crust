"""Cross-check constant-offset byte stores against the serialized constructor CFG."""
from collections import defaultdict

from abi import CHARACTER_TYPES
from schema import need


def strip(node):
    while node.get("kind") in {"ImplicitCastExpr", "ParenExpr"}:
        if node["kind"] == "ImplicitCastExpr":
            need(node["castKind"] in {"LValueToRValue", "NoOp"}, "unsupported byte access conversion")
        children = node.get("inner", [])
        need(len(children) == 1, "ambiguous byte access")
        node = children[0]
    return node


def validate_byte_stores(ast, entry_function_name, graph_ir, evidence_rows, field_slots, metadata=None, constants=None, capacity=None):
    """The field declaration/slot map and native AST remain shared inputs."""
    expected = {}
    metadata = metadata or {}
    constants = constants or {}
    fields = {**(capacity or {}), **metadata}
    calls = {}
    updates = {}
    indexed = {}
    def site(node):
        loc = node["range"]["begin"]
        return loc.get("expansionLoc", loc)["offset"]
    functions = [node for node in ast["inner"] if node.get("kind") == "FunctionDecl"
                 and node.get("name") == entry_function_name]
    pending = [body for fn in functions for body in fn.get("inner", [])
               if body.get("kind") == "CompoundStmt"]
    need(len(pending) == 1, "expected a unique constructor definition")
    while pending:
        node = pending.pop()
        children = node.get("inner", [])
        pending.extend(children)
        if node.get("kind") == "CallExpr" and len(children) == 3:
            arg = children[2]
            while arg["kind"] == "ParenExpr":
                arg, = arg["inner"]
            if arg["kind"] == "ImplicitCastExpr" and arg.get("castKind") == "LValueToRValue":
                member = strip(arg)
                calls[site(node)] = fields.get(member.get("referencedMemberDecl"))
        if node.get("kind") != "BinaryOperator" or node.get("opcode") != "=":
            continue
        lhs = strip(children[0])
        if lhs.get("kind") == "MemberExpr" and lhs.get("referencedMemberDecl") in fields:
            updates[site(lhs)] = (fields[lhs["referencedMemberDecl"]], constants.get(children[1]["id"]))
        if lhs.get("kind") != "ArraySubscriptExpr":
            continue
        base, index = map(strip, lhs["inner"])
        field = base.get("referencedMemberDecl")
        need(base.get("kind") == "MemberExpr" and field in field_slots,
             "write requires a uniquely bound byte field")
        need(lhs["type"]["qualType"] in CHARACTER_TYPES and
             base["type"]["qualType"] == lhs["type"]["qualType"] + " *", "expected single-byte store")
        increment = index["kind"] == "UnaryOperator" and index.get("opcode") == "++" and index.get("isPostfix")
        if increment:
            member = strip(index["inner"][0])
        else:
            member = index
        if member.get("kind") == "MemberExpr":
            field_id = member.get("referencedMemberDecl")
            need(field_id in metadata, "unknown scalar index field")
            start = None
            indexed[site(lhs)] = (metadata[field_id], site(member) if increment else None)
        else:
            need(index.get("kind") == "IntegerLiteral","expected literal or scalar metadata byte index")
            start = int(index["value"])
        loc = lhs["range"]["begin"]
        offset = loc.get("expansionLoc", loc)["offset"]
        need(offset not in expected, "colliding byte store locations")
        expected[offset] = (field_slots[field], start, 1, "exclusive")

    blocks = defaultdict(list)
    ranges = {}
    index_slots = {}
    request_slots = {}
    root = None
    current = None
    literals = {}
    bits = None
    for line in graph_ir.splitlines():
        parts = line.split()
        if parts[0] == "block":
            current = int(parts[1])
        elif current is not None:
            blocks[current].append(parts)
        elif parts[0] == "aggregate_result":
            need(root is None, "duplicate constructor root")
            root = int(parts[1])
        elif parts[0] == "extent_literal":
            literals[int(parts[1])] = int(parts[2])
        elif parts[0] == "size_bits":
            bits = int(parts[1])
        elif parts[0] == "resize_size":
            pc, metadata_slot = map(int, parts[1:])
            need(pc not in request_slots, "duplicate resize size binding")
            request_slots[pc] = metadata_slot
        elif parts[0] == "view_index":
            slot, metadata_slot = map(int, parts[1:])
            need(slot not in index_slots, "duplicate view index metadata")
            index_slots[slot] = metadata_slot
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
            slot = indexed[site][0] if site in indexed else None
            need(index_slots.get(view) == slot, "view index differs from source metadata field")
            owner, start, width, permission = expected[site]
            actual, byte_width, access = ranges[view]
            need(int(bind[1]) == owner and (byte_width,access) == (width,permission)
                 and (start is None or start == actual), "byte write differs from source operands")
            covered.add(site)
    need(covered == set(expected), "omitted constructor byte store")
    observed_requests = set()
    for block, instructions in blocks.items():
        term = instructions[-1]
        if term[0] != "try_resize":
            continue
        row = rows_by_block[block][-1]
        expected_slot = calls.get(row["source_offset"]) if row["function"] == entry_function_name else None
        need(request_slots.get(block) == expected_slot, "resize size differs from source metadata field")
        if expected_slot is not None:
            observed_requests.add(block)
    need(request_slots.keys() == observed_requests,"resize size binding on unrelated operation")
    tracked = set(metadata.values()) | set(request_slots.values())
    if tracked:
        # This is a must-value analysis: dropping disagreeing values at a join
        # can only reject an otherwise valid path. Both nullable edges participate.
        need(root is not None, "missing constructor root for metadata")
        incoming = {0: {}}
        work = [0]
        while work:
            block = work.pop()
            state = incoming[block].copy()
            instructions, rows = blocks[block], rows_by_block[block]
            increments = {}
            for i, words in enumerate(instructions):
                source = rows[i]["source_offset"]
                if words[0] in ("destroy","destroy_with","export_aggregate","set_null","try_alloc_with","try_alloc_sized") and int(words[1]) == root:
                    state.clear()
                if words[0] in ("move","try_resize"):
                    need(root not in map(int,words[1:3]), "metadata transfer across root movement unsupported")
                if words[0] == "init_bytes" and source in indexed:
                    slot, increment_site = indexed[source]
                    offset = ranges[int(words[1])][0]
                    need(slot in state and state[slot] == offset,
                         "byte offset differs from pre-store scalar metadata")
                    if increment_site is not None:
                        need(bits in (16,32,64) and offset < 2**bits - 1,
                             "metadata increment is not representable")
                        need(i+3 < len(instructions) and instructions[i+1][:2] == ["end",words[1]]
                             and instructions[i+2][0] == "write" and instructions[i+3][0] == "extent_set"
                             and rows[i+3]["source_offset"] == increment_site,
                             "missing sequenced metadata update")
                        increments[i+3] = (slot, offset+1)
                if words[0] == "extent_set" and int(words[2]) in tracked:
                    dest = int(words[2])
                    native = increments.get(i) or updates.get(source)
                    need(native is not None and native[0] == dest
                         and rows[i]["function"] == entry_function_name,
                         "unresolved source metadata update")
                    need(native[1] is not None, "metadata assignment requires an independently evaluated integer constant")
                    need(literals.get(int(words[1])) == native[1],
                         "metadata update differs from original C value")
                    state[dest] = native[1]
            end = instructions[-1]
            if block in request_slots:
                slot = request_slots[block]
                need(slot in state and literals.get(int(end[4])) == state[slot],
                     "resize extent differs from reaching size_t metadata")
            if end[0] == "edges":
                edges = end[1:]
            elif end[0] in ("present","try_alloc_with","try_alloc_sized","try_resize"):
                edges = end[-2:]
            else:
                need(end[0] == "return","unsupported metadata control flow")
                edges = []
            for pc in map(int,edges):
                before = incoming.get(pc)
                after = state.copy() if before is None else {k:v for k,v in before.items() if state.get(k) == v}
                if before != after:
                    incoming[pc] = after
                    work.append(pc)
    return {"source_stores": len(covered), "metadata_index_sites":len(indexed), "metadata_requests":len(request_slots),
            "postincrement_sites":sum(site is not None for _,site in indexed.values()),
            "scope": "constructor indexed-store coverage, field slot, byte offset, width and permission"}
