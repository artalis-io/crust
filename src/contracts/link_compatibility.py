"""Configured-source evidence for the restricted external read-only interface.

Results contain TU-local declaration identities and must stay with their ASTs.
A correspondence is neither a provider certificate nor permission to execute.
"""


def configured_interface(tx, source, ast, symbol):
    descriptor = tx.link_interfaces.get(symbol)
    if not descriptor:
        raise ValueError("missing external interface")
    top = ast["inner"]
    functions = [d for d in top if d.get("kind") == "FunctionDecl" and d.get("name") == symbol]
    records = [d for d in top if d.get("kind") == "RecordDecl" and
               d.get("name") == descriptor["record"] and d.get("completeDefinition")]
    if len(functions) != 1 or len(records) != 1:
        raise ValueError("ambiguous external interface declaration")
    fn, record = functions[0], records[0]
    if (fn["id"] != descriptor["declaration"] or record["id"] != descriptor["record_declaration"]
            or record.get("tagUsed") != "struct"):
        raise ValueError("interface is bound to the wrong declaration")
    members = [(d["id"], d["name"]) for d in record["inner"] if d["kind"] == "FieldDecl"]
    fields = descriptor["fields"]
    if members != [(f["declaration"], f["name"]) for f in fields]:
        raise ValueError("interface field mapping differs from configured AST")
    layout = (descriptor["record_width"], descriptor["record_alignment"], [f["offset"] for f in fields])
    bits = tx.integer_profile()["int"][1].bit_length() + 1
    probes = tx.record_layouts().get("struct crust_int_alignment_probe", [])
    if len(probes) != 1 or len(probes[0][2]) != 2:
        raise ValueError("configured integer alignment unavailable")
    align = probes[0][2][1]
    if (tx.record_layouts(source).get("struct " + descriptor["record"]) != [layout]
            or bits != descriptor["int_width"] or align != descriptor["int_alignment"]
            or any(f["width"] != bits for f in fields)):
        raise ValueError("interface layout differs from configured target")
    return descriptor


def correspond(caller, provider):
    if caller["definition"] or not provider["definition"]:
        raise ValueError("expected external declaration and provider definition")
    for key in ("function", "result", "parameters", "record"):
        if caller[key] != provider[key]:
            raise ValueError("incompatible declaration: " + key)
    left, right = caller["fields"], provider["fields"]
    if [(f["name"], f["type"]) for f in left] != [(f["name"], f["type"]) for f in right]:
        raise ValueError("incompatible ordered member declarations")
    for key in ("target", "abi", "data_layout", "calling_convention", "int_width",
                "int_alignment", "record_width", "record_alignment"):
        if caller[key] != provider[key]:
            raise ValueError("incompatible configured ABI: " + key)
    for a, b in zip(left, right):
        if (a["offset"], a["width"]) != (b["offset"], b["width"]):
            raise ValueError("incompatible member layout")
    return [(a["declaration"], b["declaration"]) for a, b in zip(left, right)]


def relocate_reader(module, entry, provider, source_projection, target_projection):
    """Relocate the certified provider's CFG suffix. Lean checks the result independently."""
    prefix, unresolved = module.rsplit(f"block {entry}\n", 1)
    if unresolved.split() != ["return"]:
        raise ValueError("provider entry is already defined")
    headers = [line.split() for line in prefix.splitlines() if line.startswith("local_entry ")]
    (header,) = headers
    if header[:4] != ["local_entry", str(entry), "params", "nullable_shared"] or len(header) != 5:
        raise ValueError("incompatible resource entry")
    formal = header[4]
    blocks = []
    destinations = set()
    for line in provider.splitlines():
        words = line.split()
        if words[:1] == ["block"]:
            if words != ["block", str(len(blocks))]:
                raise ValueError("noncanonical provider block")
            blocks.append([])
        elif blocks:
            blocks[-1].append(words)
            if words[0] == "present":
                destinations.update(map(int, words[-2:]))
            if words[0] == "edges":
                destinations.update(map(int, words[1:]))
    result = [prefix.rstrip()]
    for pc, block in enumerate(blocks):
        result.append(f"block {entry+pc}")
        for words in block:
            op = words[0]
            if op == "read_field":
                if words[1:-1] != ["0", *source_projection]:
                    raise ValueError("provider read uses another declaration")
                words = ["load_member",formal,*target_projection,words[-1]]
            elif pc and pc not in destinations:
                words = ["return"]
            elif op == "present" and words[1] == "0":
                words = [op,formal,words[2],*(str(entry+int(v)) for v in words[3:])]
            elif op == "edges":
                words = [op,*(str(entry+int(v)) for v in words[1:])]
            elif op == "return_value":
                words = [op,str(entry+int(words[1])),words[2]]
            elif op != "return_int":
                raise ValueError("unsupported imported operation")
            result.append("  " + " ".join(words))
    return "\n".join(result) + "\n"
