"""Independent source binding of a producer-to-consumer composition.

The Lean composition (`checkComposition`) relates the producer's exit
declarations to the consumer's entry declarations by layout offsets and kinds.
This check binds that relation to the source, independently of the lowerer:

  * both contracts name the same container, which resolves to the same record
    declaration: the same `RecordDecl` when both functions are in one
    translation unit, otherwise an identical member list (names, types,
    offsets), size and alignment from separate probe compilations;
  * the producer's result and the consumer's receiver are pointers to the
    container's first member, at offset 0, of the same type;
  * the descriptor, owned and extent members are the same named members in both
    contracts, and each graph's ordinal for each of them designates exactly
    that member's declaration in its own configured layout;
  * the producer's exit alignment is a multiple of the consumer's premise.

Matching names or offsets alone is not accepted as compatibility.
"""
from schema import need


def _qual(node):
    return node["type"].get("desugaredQualType", node["type"]["qualType"])


def _container(ast, name):
    named = [d for d in ast["inner"] if d.get("kind") == "TypedefDecl" and d.get("name") == name]
    tagged = [d for d in ast["inner"] if d.get("kind") == "RecordDecl" and d.get("tagUsed") == "struct" and
              d.get("name") == name and d.get("completeDefinition")]
    need(len(named) + len(tagged) == 1, f"container {name} is not uniquely declared")
    if named:
        target, = [c for c in named[0].get("inner", []) if c["kind"] == "RecordType"]
        record_id, type_name = target["decl"]["id"], name
    else:
        record_id, type_name = tagged[0]["id"], "struct " + name
    record, = [d for d in ast["inner"] if d.get("kind") == "RecordDecl" and d.get("id") == record_id and
               d.get("completeDefinition")]
    return record, type_name


def _where(ast, node):
    """Stable identity of a top-level declaration: its declaring file and source offsets.

    Clang's JSON omits a location's file when it equals the previous one, so the
    file is recovered by replaying the top-level declarations in order."""
    current = None
    for decl in ast["inner"]:
        for pos in (decl.get("loc", {}), decl.get("range", {}).get("begin", {}), decl.get("range", {}).get("end", {})):
            if "file" in pos:
                current = pos["file"]
        if decl is node:
            r = node["range"]
            begin, end = r["begin"].get("offset"), r["end"].get("offset")
            need(current is not None and begin is not None and end is not None,
                 "container declaration has no stable source location")
            return (current, node.get("loc", {}).get("offset"), begin, end)
    raise ValueError("container declaration is not a top-level declaration")


def _function(ast, name):
    fn, = [f for f in ast["inner"] if f.get("kind") == "FunctionDecl" and f.get("name") == name and
           any(c["kind"] == "CompoundStmt" for c in f.get("inner", []))]
    return fn


def _headers(graph):
    out = {}
    for line in graph.splitlines():
        words = line.split()
        if words and words[0] in ("exit_record", "exit_descriptor", "exit_child", "owned_extent", "owned_field",
                                  "entry_record", "entry_descriptor", "entry_child"):
            out.setdefault(words[0], []).append(words[1:])
    return out


def check(producer, consumer):
    """Each side: dict(tx, source, ast, row, graph, layout) where `layout` is
    container_layout(...) of that side and `row` its normalized contract row."""
    p_spec, c_spec = producer["row"]["parameter"], consumer["row"]["parameter"]
    need(producer["row"]["effect"] == "exported_record" and consumer["row"]["effect"] == "consumed_record",
         "composition requires an exported-record producer and a consumed-record consumer")
    for key in ("container", "first_member", "descriptor", "owned", "extent"):
        need(p_spec[key] == c_spec[key], f"producer and consumer contracts name different {key} members")
    need(p_spec["alignment"] % c_spec["alignment"] == 0, "producer exit alignment below the consumer premise")

    need(producer["source"] == consumer["source"] and
         producer["tx"].compile_args(isolated=False) == consumer["tx"].compile_args(isolated=False) and
         producer["tx"].profile == consumer["tx"].profile,
         "cross-translation-unit composition is unsupported: producer and consumer are not in one configured "
         "translation unit")
    p_record, p_type = _container(producer["ast"], p_spec["container"])
    c_record, c_type = _container(consumer["ast"], c_spec["container"])
    need(_where(producer["ast"], p_record) == _where(consumer["ast"], c_record),
         "the contracts' containers are different declarations")
    same_unit = True
    p_fields = [f for f in p_record.get("inner", []) if f.get("kind") == "FieldDecl"]
    c_fields = [f for f in c_record.get("inner", []) if f.get("kind") == "FieldDecl"]
    names = [f["name"] for f in p_fields]
    offsets_p = producer["tx"].member_offsets(producer["source"], p_type, names)
    offsets_c = consumer["tx"].member_offsets(consumer["source"], c_type, names)
    need(offsets_p == offsets_c, "member offsets differ between producer and consumer configurations")

    # First member: the producer's result and the consumer's receiver.
    first = p_fields[0]
    need(first["name"] == p_spec["first_member"] and offsets_p[first["name"]] == 0,
         "the first member is not the contract's")
    # The same type in its written (typedef) or desugared spelling.
    spellings = {first["type"]["qualType"] + " *", _qual(first) + " *"}
    p_fn, c_fn = _function(producer["ast"], producer["row"]["function"]), _function(consumer["ast"], consumer["row"]["function"])
    c_params = [x for x in c_fn["inner"] if x["kind"] == "ParmVarDecl"]
    need(any(p_fn["type"]["qualType"].startswith(sp + "(") for sp in spellings) and len(c_params) == 1 and
         (c_params[0]["type"]["qualType"] in spellings or _qual(c_params[0]) in spellings),
         "the producer's result and the consumer's receiver are not the container's first member")

    # Each graph's member ordinals designate exactly the contract's member declarations.
    by_name = {f["name"]: f["id"] for f in p_fields}
    _, _, p_ids, _ = producer["layout"]
    _, _, c_ids, _ = consumer["layout"]
    ph, ch = _headers(producer["graph"]), _headers(consumer["graph"])
    p_desc = int(ph["exit_descriptor"][0][0])
    p_child, p_cap = ph["exit_child"][0]
    p_owned = [int(row[2]) for row in ph["owned_field"] if row[0] == p_child]
    c_desc = int(ch["entry_descriptor"][0][0])
    c_child, c_cap = ch["entry_child"][0][:2]
    c_owned = [int(row[2]) for row in ch["owned_field"] if row[0] == c_child]
    c_by_name = {f["name"]: f["id"] for f in c_fields}
    for label, p_ord, c_ord in (("descriptor", p_desc, c_desc), ("extent", int(p_cap), int(c_cap)),
                                ("owned", p_owned[0] if p_owned else -1, c_owned[0] if c_owned else -1)):
        member = p_spec[label]
        need(0 <= p_ord < len(p_ids) and p_ids[p_ord] == by_name[member],
             f"the producer graph's {label} ordinal is not member {member}")
        need(0 <= c_ord < len(c_ids) and c_ids[c_ord] == c_by_name[member],
             f"the consumer graph's {label} ordinal is not member {member}")
    return {"container": p_spec["container"], "same_translation_unit": same_unit,
            "first_member": first["name"], "members": {k: p_spec[k] for k in ("descriptor", "owned", "extent")},
            "producer_alignment": p_spec["alignment"], "consumer_alignment": c_spec["alignment"]}
