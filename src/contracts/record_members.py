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
