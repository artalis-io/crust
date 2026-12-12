"""Independent source binding of an L1 contract closure (a producer's returns against a consumer's entry).

The Lean closure (`closureAt`, `entryMatchesEntry`, `exitMatchesEntry`) relates the
producer's record to the consumer's entry premises member by member, through the
configured layouts' offsets. This check binds that relation to the source,
independently of the lowerer, as the composition binding does
(`composition_correspondence.py`), for the pairs L1 composes:

  * the producer is an exported-record construction (a factory) or a borrowed-record
    provider; the consumer is a borrowed-record or consumed-record provider;
  * both are in one configured translation unit, and both contracts name the same
    container, which resolves to the same record declaration;
  * the producer's result (a factory) or receiver (a borrowed provider), and the
    consumer's receiver, are pointers to the container's first member, at offset 0;
  * the descriptor, owned and extent members are the same named members in both
    contracts, and each graph's ordinal for each designates exactly that member's
    declaration in its own configured layout;
  * every scalar member the consumer premises (E8; the members its relations, E9, and
    initialized prefix, E10, name) is the same named member in the consumer's graph
    (its `entry_scalar` ordinal) and is modeled in the producer's layout: the member the
    closure reads at the producer's return is that declaration, never an equal offset or
    spelling alone;
  * the producer's alignment (exit or entry) is a multiple of the consumer's premise.

It binds declarations only. That the program calls the consumer with the producer's
record, once, with nothing intervening, is not established.
"""
from schema import need
from composition_correspondence import _container, _function, _headers, _qual, _where

PRODUCERS = ("exported_record", "borrowed_record")
CONSUMERS = ("borrowed_record", "consumed_record")


def _scalar_headers(graph):
    return [line.split()[1:] for line in graph.splitlines() if line.startswith("entry_scalar ")]


def _receiver(ast, row):
    fn = _function(ast, row["function"])
    params = [x for x in fn["inner"] if x["kind"] == "ParmVarDecl"]
    index = row["parameter"].get("receiver", 0)
    need(0 <= index < len(params), f"{row['function']} has no receiver formal {index}")
    return fn, params[index]


def check(producer, consumer):
    """Each side: dict(tx, source, ast, row, graph, layout) as composition_correspondence.check takes."""
    p_row, c_row = producer["row"], consumer["row"]
    p_spec, c_spec = p_row["parameter"], c_row["parameter"]
    need(p_row["effect"] in PRODUCERS and c_row["effect"] in CONSUMERS,
         "closure requires an exported-record or borrowed-record producer and a borrowed-record or consumed-record "
         "consumer")
    for key in ("container", "first_member", "descriptor", "owned", "extent"):
        need(p_spec[key] == c_spec[key], f"producer and consumer contracts name different {key} members")
    need(c_spec["alignment"] > 0 and p_spec["alignment"] % c_spec["alignment"] == 0,
         "producer alignment below the consumer premise")
    need(producer["source"] == consumer["source"] and
         producer["tx"].compile_args(isolated=False) == consumer["tx"].compile_args(isolated=False) and
         producer["tx"].profile == consumer["tx"].profile,
         "cross-translation-unit closure is unsupported: producer and consumer are not in one configured "
         "translation unit")
    p_record, p_type = _container(producer["ast"], p_spec["container"])
    c_record, c_type = _container(consumer["ast"], c_spec["container"])
    need(_where(producer["ast"], p_record) == _where(consumer["ast"], c_record),
         "the contracts' containers are different declarations")
    p_fields = [f for f in p_record.get("inner", []) if f.get("kind") == "FieldDecl"]
    c_fields = [f for f in c_record.get("inner", []) if f.get("kind") == "FieldDecl"]
    names = [f["name"] for f in p_fields]
    offsets_p = producer["tx"].member_offsets(producer["source"], p_type, names)
    offsets_c = consumer["tx"].member_offsets(consumer["source"], c_type, names)
    need(offsets_p == offsets_c, "member offsets differ between producer and consumer configurations")

    # First member: the producer's result or receiver, and the consumer's receiver.
    first = p_fields[0]
    need(first["name"] == p_spec["first_member"] and offsets_p[first["name"]] == 0,
         "the first member is not the contract's")
    spellings = {first["type"]["qualType"] + " *", _qual(first) + " *"}
    if p_row["effect"] == "exported_record":
        p_fn = _function(producer["ast"], p_row["function"])
        p_first = any(p_fn["type"]["qualType"].startswith(sp + "(") for sp in spellings)
    else:
        _, p_param = _receiver(producer["ast"], p_row)
        p_first = p_param["type"]["qualType"] in spellings or _qual(p_param) in spellings
    _, c_param = _receiver(consumer["ast"], c_row)
    need(p_first and (c_param["type"]["qualType"] in spellings or _qual(c_param) in spellings),
         "the producer's record and the consumer's receiver are not the container's first member")

    # Each graph's member ordinals designate exactly the contracts' member declarations.
    by_name = {f["name"]: f["id"] for f in p_fields}
    c_by_name = {f["name"]: f["id"] for f in c_fields}
    _, _, p_ids, _ = producer["layout"]
    _, _, c_ids, _ = consumer["layout"]
    ph, ch = _headers(producer["graph"]), _headers(consumer["graph"])
    if p_row["effect"] == "exported_record":
        p_desc = int(ph["exit_descriptor"][0][0])
        p_child, p_cap = ph["exit_child"][0][:2]
    else:
        p_desc = int(ph["entry_descriptor"][0][0])
        p_child, p_cap = ph["entry_child"][0][:2]
    p_owned = [int(row[2]) for row in ph.get("owned_field", []) if row[0] == p_child]
    c_desc = int(ch["entry_descriptor"][0][0])
    c_child, c_cap = ch["entry_child"][0][:2]
    c_owned = [int(row[2]) for row in ch.get("owned_field", []) if row[0] == c_child]
    for label, p_ord, c_ord in (("descriptor", p_desc, c_desc), ("extent", int(p_cap), int(c_cap)),
                                ("owned", p_owned[0] if p_owned else -1, c_owned[0] if c_owned else -1)):
        member = p_spec[label]
        need(0 <= p_ord < len(p_ids) and p_ids[p_ord] == by_name[member],
             f"the producer graph's {label} ordinal is not member {member}")
        need(0 <= c_ord < len(c_ids) and c_ids[c_ord] == c_by_name[member],
             f"the consumer graph's {label} ordinal is not member {member}")

    # The consumer's premised scalars: its graph's ordinals, in contract order, designate them, and each is
    # modeled in the producer's layout (the member the closure reads there).
    scalars = list(c_spec.get("scalars", []))
    c_scalars = _scalar_headers(consumer["graph"])
    need(len(c_scalars) == len(scalars), "the consumer graph's entry scalars are not the contract's")
    for name, (ordinal, _) in zip(scalars, c_scalars):
        need(name in by_name, f"premised scalar {name} is not a member of the container")
        o = int(ordinal)
        need(0 <= o < len(c_ids) and c_ids[o] == c_by_name[name], f"the consumer graph's scalar ordinal is not member {name}")
        need(by_name[name] in p_ids, f"premised scalar {name} is not modeled in the producer's layout")
    named = {n for r in c_spec.get("relations", []) for n in r["le"] + ([r["if_positive"]] if "if_positive" in r else [])}
    if c_spec.get("initialized"):
        named.add(c_spec["initialized"])
    need(named <= set(scalars), "a relation or the initialized prefix names a member that is not a premised scalar")
    return {"container": p_spec["container"], "same_translation_unit": True, "first_member": first["name"],
            "members": {k: p_spec[k] for k in ("descriptor", "owned", "extent")}, "scalars": scalars,
            "producer_effect": p_row["effect"], "consumer_effect": c_row["effect"],
            "producer_alignment": p_spec["alignment"], "consumer_alignment": c_spec["alignment"]}
