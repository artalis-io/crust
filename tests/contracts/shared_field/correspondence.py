"""Inject a different real field declaration into an otherwise unchanged AST."""
import json
from pathlib import Path
import sys

HERE = Path(__file__).resolve().parent
sys.path.insert(0, str(HERE.parents[2] / "src/admission"))
from translation import Translation, validate_operands


def nodes(root):
    yield root
    for child in root.get("inner", []):
        yield from nodes(child)


source = HERE / "inspection.c"
clang, plugin = map(Path, sys.argv[1:])
tx = Translation(clang, [source], [], [], [], scoped_admission=True)
try:
    ast, _ = tx.parse(source, plugin.resolve(), ["inspect"], resource_operands=True)
    observed = json.loads((tx.work / "syntax-receipt.json").read_bytes())["expressions"]
    assert validate_operands(ast, observed)["inspect"]["MemberExpr"] == 1
    member, = [n for n in nodes(ast) if n.get("kind") == "MemberExpr"]
    fields = {n["name"]: n for n in nodes(ast) if n.get("kind") == "FieldDecl"}
    original, alternate = fields["accepted"], fields["deferred"]
    assert original["type"] == alternate["type"] and member["referencedMemberDecl"] == original["id"]
    member.update(name=alternate["name"], referencedMemberDecl=alternate["id"])
    try:
        validate_operands(ast, observed)
    except ValueError as error:
        assert "operand or control-edge mismatch" in str(error)
    else:
        raise AssertionError("same-typed field substitution accepted")
finally:
    tx.close()

# Compare altered serialized operations with the original, unaltered C AST.
sys.path.insert(0, str(HERE.parents[2] / "src/contracts"))
from standalone_correspondence import check_inspection

row = {"function": "inspect", "linkage": "external", "effect": "inspect_shared",
       "evidence": "definition", "parameter": {"source": 0, "member": "accepted", "on_null": 0}}
tx = Translation(clang, [source], [], [], [], scoped_admission=True)
try:
    ast, _ = tx.parse(source, plugin.resolve(), ["inspect"], resource_operands=True, layout_operands=True,
                      function_contracts=json.dumps([row]).encode())
    bound = tx.bound_inspections["inspect"]
    graph = bound["ir"]
    def compare(candidate):
        return check_inspection(ast, "inspect", row, candidate, tx.layouts[str(source)]["inspect"],
                                tx.integer_profile()["int"])
    compare(bound)
    for bits, offset in [(32, 32), (16, 0)]:
        altered = dict(bound, width_bits=bits, offset_bits=offset,
                       ir=graph.replace("int 32 0", f"int {bits} {offset}"))
        try:
            compare(altered)
        except ValueError:
            pass
        else:
            raise AssertionError("altered projection and layout summary accepted against original source")
    for old, new in [
        ("present 0", "present 1"),
        (" 2 1\n", " 1 2\n"),
        ("read_field 0 0 0", "read_field 0 0 1"),
        ("read_field 0 0 0", "read_field 0 1 0"),
        ("return_int 0", "return_int 1"),
        ("return_value 3 0", "return_value 3 1"),
        ("return_value 3 0", "return_int 0"),
        (next(line + "\n" for line in graph.splitlines() if "read_field" in line), ""),
    ]:
        assert old in graph, old
        try:
            compare(dict(bound, ir=graph.replace(old, new)))
        except ValueError:
            pass
        else:
            raise AssertionError(f"source correspondence accepted {old!r} -> {new!r}")
    # Change the reported declaration and all corresponding graph operands
    # together, leaving both the C source and the public contract unchanged.
    other, = [n for n in nodes(ast) if n.get("kind") == "FieldDecl" and n.get("name") == "deferred"]
    alternate = dict(bound, field_decl=other["id"], ordinal=1, member="deferred", offset_bits=32,
                     ir=graph.replace("0 0 int 32 0", "0 1 int 32 32"))
    try:
        compare(alternate)
    except ValueError:
        pass
    else:
        raise AssertionError("matching altered graph and field summary accepted against original source")
finally:
    tx.close()

# Distinguish the assignment conversion from its input and a later same-valued
# store. The target supplies ABI measurements; the JSON AST supplies bindings.
from tempfile import TemporaryDirectory
from translation import validate_assignment_layouts

with TemporaryDirectory() as work:
    stores = Path(work) / "assign.c"
    stores.write_text("struct pair { int x, y; };\n"
                      "void set(struct pair *p, short n) { p->x = n; p->y = n; }\n")
    tx = Translation(clang, [stores], [], [], [], scoped_admission=True)
    try:
        ast, _ = tx.parse(stores, plugin.resolve(), ["set"], resource_operands=True, layout_operands=True)
        layouts = tx.checked_store_layouts(stores, ast, ["set"])
        rows = [(site, fact) for site, fact in layouts["set"].items()
                if fact.get("kind") == "member_assignment"]
        assert len(rows) == 2
        (site, first), (second_site, second) = sorted(rows, key=lambda pair: pair[1]["ordinal"])
        by_id = {node["id"]: node for node in nodes(ast) if "id" in node}
        from translation import validate_store_abi
        dump = tx.record_layouts(stores)
        for key in ("record_bits", "record_align_bits", "align_bits", "width_bits"):
            changed = {"set": dict(layouts["set"], **{site: dict(first, **{key: 1})})}
            try:
                validate_store_abi(ast, changed, dump, first["width_bits"], first["align_bits"])
            except ValueError as error:
                assert "layout mismatch" in str(error)
            else:
                raise AssertionError(f"altered {key} accepted")
        from translation import checked_store_ranges
        ranges = checked_store_ranges([(site, first), (second_site, second), (site, first)])
        assert [r["member_ordinal"] for r in ranges] == [0, 1, 0]
        for other in [dict(second, record_bits=second["record_bits"] * 2),
                      dict(second, ordinal=first["ordinal"]),
                      dict(first, align_bits=1),
                      dict(second, bit_offset=first["bit_offset"]),
                      dict(second, record_align_bits=1),
                      dict(second, bit_offset=second["record_bits"]),
                      dict(second, bit_offset=second["bit_offset"] + 1)]:
            try:
                checked_store_ranges([(site, first), (second_site, other)])
            except ValueError:
                pass
            else:
                raise AssertionError("unjustified typed storage interval")
        # A coordinated producer can supply identities for a real assignment
        # whose expression types are outside the ordinary int-store profile.
        from copy import deepcopy
        for operand in ["destination", "operand"]:
            changed_ast = deepcopy(ast)
            changed_node, = [node for node in nodes(changed_ast) if node.get("id") == first[operand]]
            changed_node["type"] = {"qualType": "unsigned int"}
            try:
                validate_assignment_layouts(changed_ast, layouts, ["set"])
            except ValueError:
                pass
            else:
                raise AssertionError("same-width incompatible assignment operand accepted")
        rhs = by_id[first["operand"]]
        assert rhs["castKind"] == "IntegralCast"
        assert first["align_bits"] > 0 and first["width_bits"] <= first["record_bits"]
        try:
            validate_assignment_layouts(ast, {}, ["set"])
        except ValueError as error:
            assert "partition" in str(error)
        else:
            raise AssertionError("missing selected function accepted")
        omitted = dict(layouts["set"])
        del omitted[site]
        try:
            validate_assignment_layouts(ast, {"set": omitted}, ["set"])
        except ValueError as error:
            assert "missing member assignment" in str(error)
        else:
            raise AssertionError("assignment with both operands omitted was accepted")
        for delta in [{"field":second["field"]}, {"operand":second["operand"]},
                      {"operand":rhs["inner"][0]["id"]}, {"bit_offset":second["bit_offset"]},
                      {"base":second["base"]}, {"ordinal":second["ordinal"]}]:
            altered = {"set": dict(layouts["set"], **{site: dict(first, **delta)})}
            try:
                validate_assignment_layouts(ast, altered, ["set"])
            except ValueError:
                pass
            else:
                raise AssertionError(f"altered member assignment accepted: {delta}")
    finally:
        tx.close()
