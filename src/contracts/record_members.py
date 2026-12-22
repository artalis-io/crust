"""Typed-record member facts shared by the source-correspondence checkers.

Everything here is derived from Clang's JSON AST and from separate probe
compilations of the unchanged source (`Translation.record_layouts`,
`type_sizes`, `type_alignments`), never from the C++ lowerer.
"""
import re

from schema import need

# Supported integer member types and their graph spellings. Signed and unsigned
# counterparts share storage and alignment (C11 6.2.5p6); each is probed anyway.
INTEGER_MEMBERS = {"int": "int", "unsigned int": "uint", "long": "long", "unsigned long": "ulong",
                   "long long": "llong", "unsigned long long": "ullong"}


def member_type(field, descriptor_types=()):
    """The graph spelling of a typed-record member: an integer type, `ptr`, or
    `desc` for a pointer to the descriptor type of a declared allocator interface."""
    ty = field["type"]
    plain = ty.get("desugaredQualType", ty["qualType"])
    if ty["qualType"] in descriptor_types or plain in descriptor_types:
        return "desc"
    if plain in INTEGER_MEMBERS:
        return INTEGER_MEMBERS[plain]
    # An unqualified pointer to an object type. Function pointers spell "(*)".
    if plain.endswith("*") and "(" not in plain and not re.search(r"\*\s*(const|volatile|restrict)", plain):
        return "ptr"
    return None


def record_layout(tx, source, ast, tag, descriptor_types=()):
    """The configured layout row of a complete named struct, derived independently.

    Returns (header row, members, record declaration id, field ids), where members
    are (kind, bits, offset bytes, alignment bytes) in declaration order. An
    all-`int` record keeps the legacy `integer_record` spelling.
    """
    record, = [d for d in ast["inner"] if d.get("kind") == "RecordDecl" and d.get("tagUsed") == "struct" and
               "struct " + d.get("name", "") == tag and d.get("completeDefinition")]
    fields = record.get("inner", [])
    need(fields and all(f["kind"] == "FieldDecl" and f.get("name") and not f.get("isBitfield") and
                        not f.get("inner") and member_type(f, descriptor_types) is not None for f in fields),
         "unsupported record representation")
    (size, align, offsets), = tx.record_layouts(source)[tag]
    probe, = tx.record_layouts()["struct crust_int_alignment_probe"]
    profile = tx.integer_profile()
    int_bits = profile["int"][1].bit_length() + 1
    pointer_bits = profile["pointer_bytes"] * 8
    int_align = probe[2][1]
    need(len(offsets) == len(fields) and all(v % 8 == 0 for v in [size, align, int_align, *offsets]),
         "invalid complete record layout")
    spelled = [f["type"]["qualType"] for f in fields]
    widths, aligns = tx.type_sizes(source, spelled), tx.type_alignments(source, spelled)
    members = [(member_type(f, descriptor_types), widths[s] * 8, o // 8, aligns[s])
               for f, s, o in zip(fields, spelled, offsets)]
    need(all(bits == pointer_bits if kind in ("ptr", "desc") else bits in (16, 32, 64) for kind, bits, _, _ in members),
         "unsupported member width")
    if all(kind == "int" and bits == int_bits for kind, bits, _, _ in members):
        row = ["integer_record", "0", str(size // 8), str(align // 8), str(int_align // 8),
               *[str(o // 8) for o in offsets]]
    else:
        row = ["typed_record", "0", str(size // 8), str(align // 8), str(pointer_bits),
               *[f"{k}:{b}:{o}:{a}" for k, b, o, a in members]]
    return row, members, record["id"], [f["id"] for f in fields]


def designator_struct(ast, spelling):
    """The fields of `struct X` when every one is a named function pointer, else None."""
    if not spelling.startswith("struct ") or spelling.endswith("*") or "[" in spelling:
        return None
    tag = spelling[len("struct "):]
    defs = [d for d in ast["inner"] if d.get("kind") == "RecordDecl" and d.get("tagUsed") == "struct" and
            d.get("name") == tag and d.get("completeDefinition")]
    if len(defs) != 1:
        return None
    fields = [c for c in defs[0].get("inner", []) if c["kind"] != "FullComment"]
    if not fields or not all(f["kind"] == "FieldDecl" and f.get("name") and not f.get("isBitfield") and
                             re.fullmatch(r"[^()]*\(\*\)\(.*\)", f["type"]["qualType"]) for f in fields):
        return None
    return fields


def container_layout(tx, source, record, type_name, descriptor_types, owned_ids, ast=None):
    """The configured layout row of a consumed-record provider's container.

    `record` is the container's RecordDecl node (possibly anonymous, named by the
    typedef `type_name`). Nested record and array members stay outside the modeled
    inventory: they get no member row, and only the record's size and alignment
    cover their bytes. `owned_ids` are the contract's owned members, spelled `own`.
    Offsets, sizes and alignments come from separate probe compilations of the
    unchanged source. Returns (row, members, field ids of modeled members, all
    fields as (id, name, offset bytes, type), in declaration order).
    """
    # Documentation comments carry no semantics; every other child must be a named field.
    fields = [c for c in record.get("inner", []) if c["kind"] != "FullComment"]
    need(fields and all(f["kind"] == "FieldDecl" and f.get("name") and not f.get("isBitfield") and
                        all(c["kind"] == "FullComment" for c in f.get("inner", [])) for f in fields),
         "unsupported record representation")
    offsets = tx.member_offsets(source, type_name, [f["name"] for f in fields])
    size, = tx.type_sizes(source, [type_name]).values()
    align, = tx.type_alignments(source, [type_name]).values()
    profile = tx.integer_profile()
    pointer_bits = profile["pointer_bytes"] * 8
    every = [(f["id"], f["name"], offsets[f["name"]], f["type"].get("desugaredQualType", f["type"]["qualType"]))
             for f in fields]

    def unmodeled(f):
        plain = f["type"].get("desugaredQualType", f["type"]["qualType"])
        # P5: nested records and arrays; C9: enums and function pointers (unmodeled storage: no cell, evidence or
        # authority; no access admitted).
        return (plain.startswith(("struct ", "union ", "enum ")) and not plain.endswith("*") or "[" in plain or
                re.search(r"\(\*(const|volatile| )*\)\(", plain) is not None)

    # Exported-record construction (`ast` given): a nested struct of function pointers is
    # flattened into write-only designator members, at offsets from a separate probe.
    flat = {}
    if ast is not None:
        for f in fields:
            inner = designator_struct(ast, f["type"].get("desugaredQualType", f["type"]["qualType"]))
            if inner is not None:
                flat[f["id"]] = inner
    if flat:
        result = []
        for f in fields:
            if f["id"] in flat:
                inner = flat[f["id"]]
                paths = [f["name"] + "." + g["name"] for g in inner]
                where = tx.member_offsets(source, type_name, paths)
                spelled = [g["type"]["qualType"] for g in inner]
                widths, aligns = tx.type_sizes(source, spelled), tx.type_alignments(source, spelled)
                result += [((f["id"], g["id"]), "fn", widths[t] * 8, where[p], aligns[t])
                           for g, p, t in zip(inner, paths, spelled)]
            elif not unmodeled(f):
                result.append((f["id"], None, None, None, None))
            else:
                raise ValueError("unsupported nested member of an exported record")
        plain = [f for f in fields if f["id"] not in flat]
        spelled = [f["type"]["qualType"] for f in plain]
        widths, aligns = tx.type_sizes(source, spelled), tx.type_alignments(source, spelled)
        by_id = {f["id"]: f for f in plain}
        members, ids = [], []
        for key, kind, bits, offset, malign in result:
            if kind is None:
                f = by_id[key]
                kind = member_type(f, descriptor_types)
                need(kind is not None, "unsupported record representation")
                if f["id"] in owned_ids:
                    need(kind == "ptr", "owned member is not a data pointer")
                    kind = "own"
                bits, offset, malign = widths[f["type"]["qualType"]] * 8, offsets[f["name"]], aligns[f["type"]["qualType"]]
            members.append((kind, bits, offset, malign))
            ids.append(key)
        need(all(bits == pointer_bits if kind in ("ptr", "desc", "own", "fn") else bits in (16, 32, 64)
                 for kind, bits, _, _ in members), "unsupported member width")
        row = ["typed_record", "0", str(size), str(align), str(pointer_bits),
               *[f"{k}:{b}:{o}:{a}" for k, b, o, a in members]]
        return row, members, ids, every

    modeled = [f for f in fields if not unmodeled(f)]
    need(all(member_type(f, descriptor_types) is not None for f in modeled), "unsupported record representation")
    spelled = [f["type"]["qualType"] for f in modeled]
    widths, aligns = tx.type_sizes(source, spelled), tx.type_alignments(source, spelled)
    members = []
    for f, s in zip(modeled, spelled):
        kind = member_type(f, descriptor_types)
        if f["id"] in owned_ids:
            need(kind == "ptr", "owned member is not a data pointer")
            kind = "own"
        members.append((kind, widths[s] * 8, offsets[f["name"]], aligns[s]))
    need(all(bits == pointer_bits if kind in ("ptr", "desc", "own") else bits in (16, 32, 64)
             for kind, bits, _, _ in members), "unsupported member width")
    row = ["typed_record", "0", str(size), str(align), str(pointer_bits),
           *[f"{k}:{b}:{o}:{a}" for k, b, o, a in members]]
    return row, members, [f["id"] for f in modeled], every
