"""Normalize standalone permission/result clauses to existing checked effects."""
import re
from schema import ident, need


def entry_scalars_valid(entry):
    """Symbolic scalar entry values (M2b): `scalars` names distinct members other than the first,
    descriptor and owned members; `relations` are `{"le": [a, b]}` or `{"le": [a, b], "if_positive": x}`
    over declared scalars, with a != b and no repetition."""
    if not isinstance(entry, dict):
        return False
    scalars = entry.get("scalars", [])
    if "scalars" in entry and not (isinstance(scalars, list) and scalars and
                                   all(isinstance(x, str) and x for x in scalars) and
                                   len(set(scalars)) == len(scalars) and
                                   not set(scalars) & {entry.get("first_member"), entry.get("descriptor"),
                                                       entry.get("owned")}):
        return False
    # M4: `exit_relations` (the same form, declared as exit obligations) and `initialized` (a declared
    # scalar bounding the owned child's initialized prefix).
    for key in ("relations", "exit_relations"):
        relations = entry.get(key, [])
        if key in entry:
            if not (isinstance(relations, list) and relations):
                return False
            seen = []
            for r in relations:
                if not (isinstance(r, dict) and set(r) in ({"le"}, {"le", "if_positive"}) and
                        isinstance(r["le"], list) and len(r["le"]) == 2 and
                        all(isinstance(x, str) and x in scalars for x in r["le"]) and r["le"][0] != r["le"][1] and
                        ("if_positive" not in r or (isinstance(r["if_positive"], str) and r["if_positive"] in scalars)) and
                        r not in seen):
                    return False
                seen.append(r)
    if "initialized" in entry and not (isinstance(entry["initialized"], str) and entry["initialized"] in scalars):
        return False
    # L3c: the receiver's interface, {"slots": {FIELD: PROVIDER}}: distinct non-negative provider ids.
    if "interface" in entry:
        iface = entry["interface"]
        slots = iface.get("slots") if isinstance(iface, dict) else None
        if not (isinstance(iface, dict) and set(iface) - {"providers", "factory"} == {"slots"} and isinstance(slots, dict) and
                slots and all(isinstance(k, str) and k and type(v) is int and v >= 0 for k, v in slots.items()) and
                len(set(slots.values())) == len(slots)):
            return False
        # Each dispatched provider pinned to its exact qualified evidence: the definition's name and linkage,
        # its translation unit's content digest and its verified graph's digest.
        pins = iface.get("providers", [])
        hexes = lambda x: isinstance(x, str) and re.fullmatch(r"[0-9a-f]{64}", x) is not None
        if not (isinstance(pins, list) and all(
                isinstance(p, dict) and
                set(p) == {"id", "function", "linkage", "source_sha256", "graph_sha256", "contract_sha256"} and
                type(p["id"]) is int and p["id"] in slots.values() and isinstance(p["function"], str) and
                re.fullmatch(r"[A-Za-z_]\w*", p["function"]) and p["linkage"] in ("internal", "external") and
                hexes(p["source_sha256"]) and hexes(p["graph_sha256"]) and hexes(p["contract_sha256"]) for p in pins) and
                len({p["id"] for p in pins}) == len(pins)):
            return False
        # L3d: the factory whose export established this interface (imported provenance).
        if "factory" in iface and not (isinstance(iface["factory"], str) and
                                       re.fullmatch(r"[A-Za-z_]\w*", iface["factory"])):
            return False
    # L3d: a receiver reached by a stable read-only access path from formal 0: member steps (an optional
    # explicit designation of a `void *` member's object type), the last one nullable or not.
    if "path" in entry:
        path = entry["path"]
        steps = path.get("steps") if isinstance(path, dict) else None
        if not (isinstance(path, dict) and set(path) == {"steps", "nullable"} and isinstance(path["nullable"], bool)
                and isinstance(steps, list) and 1 <= len(steps) <= 8 and all(
                    isinstance(x, dict) and set(x) - {"designates", "within", "accessor"} == {"member"} and
                    isinstance(x["member"], str) and re.fullmatch(r"[A-Za-z_]\w*", x["member"]) and
                    (("designates" not in x) or (isinstance(x["designates"], str) and
                                                 re.fullmatch(r"[A-Za-z_]\w*", x["designates"]))) and
                    # S1-B: a bound accessor reads a designated step only
                    (("accessor" not in x) or ("designates" in x and isinstance(x["accessor"], str) and
                                               re.fullmatch(r"[A-Za-z_]\w*", x["accessor"]))) and
                    (("within" not in x) or names_valid(x["within"]))
                    for x in steps) and "designates" not in steps[-1]):
            return False
        # E2: declared member writes on path objects (`level` below the path's length), and value formals.
        if "accesses" in entry:
            accesses, seen = entry["accesses"], set()
            if not (isinstance(accesses, list) and 1 <= len(accesses) <= 16):
                return False
            for x in accesses:
                if not (isinstance(x, dict) and set(x) - {"within"} == {"level", "member", "access"} and
                        type(x["level"]) is int and 0 <= x["level"] < len(steps) and isinstance(x["member"], str) and
                        re.fullmatch(r"[A-Za-z_]\w*", x["member"]) and x["access"] in ("write", "read") and
                        ("within" not in x or names_valid(x["within"]))):
                    return False
                key = (x["level"], tuple(x.get("within", [])), x["member"])
                if key in seen:
                    return False
                seen.add(key)
        # S2: imported read-only calls of a path object (by its level), each named once.
        if "imports" in entry:
            imports = entry["imports"]
            if not (isinstance(imports, list) and 1 <= len(imports) <= 4 and all(
                    isinstance(x, dict) and set(x) == {"function", "argument"} and isinstance(x["function"], str) and
                    re.fullmatch(r"[A-Za-z_]\w*", x["function"]) and type(x["argument"]) is int and
                    0 <= x["argument"] < len(steps) for x in imports) and
                    len({x["function"] for x in imports}) == len(imports)):
                return False
    # M1: direct calls of qualified providers. Each: its pinned identity (function, linkage, unit, verified graph and
    # effective contract digests), a target id distinct from every other target id, and the access-path level whose
    # value is the call's first argument (the path's length: the receiver itself).
    if "calls" in entry:
        calls, ids = entry["calls"], set()
        pins_ = (entry.get("interface") or {}).get("providers") or []
        if not (isinstance(calls, list) and 1 <= len(calls) <= 16 and "path" in entry):
            return False
        for x in calls:
            # M1.2: an optional `nullable`: the pinned callee is a nullable-entry provider (`call_nullable`)
            if not (isinstance(x, dict) and set(x) - {"nullable"} == {"id", "function", "linkage", "source_sha256",
                                                                      "graph_sha256", "contract_sha256", "argument"} and
                    x.get("nullable", True) is True and
                    type(x["id"]) is int and x["id"] >= 0 and type(x["argument"]) is int and
                    0 <= x["argument"] <= len(entry["path"]["steps"]) and
                    isinstance(x["function"], str) and re.fullmatch(r"[A-Za-z_]\w*", x["function"]) and
                    x["linkage"] in ("internal", "external") and
                    all(isinstance(x[k], str) and re.fullmatch(r"[0-9a-f]{64}", x[k])
                        for k in ("source_sha256", "graph_sha256", "contract_sha256")) and
                    x["id"] not in ids and all(p.get("id") != x["id"] for p in pins_)):
                return False
            ids.add(x["id"])
    # S1-C: an entry condition: the null state of a `void *` member of formal 0's object, read through a bound
    # accessor and designating a record; it decides the source's test of that value (requires the access path).
    if "condition" in entry:
        x = entry["condition"]
        if not (isinstance(x, dict) and set(x) == {"member", "designates", "accessor", "null"} and
                all(isinstance(x[k], str) and re.fullmatch(r"[A-Za-z_]\w*", x[k])
                    for k in ("member", "designates", "accessor")) and isinstance(x["null"], bool)):
            return False
    if "accesses" in entry or "imports" in entry or "condition" in entry:
        if "path" not in entry:
            return False
    if "values" in entry:
        values = entry["values"]
        if not (isinstance(values, list) and values and "accesses" in entry and
                all(type(v) is int and v >= 1 for v in values) and len(set(values)) == len(values)):
            return False
    return True


def names_valid(names):
    # E2: one embedded struct member name (the configured `offsetof` designators admit one nesting level).
    return (isinstance(names, list) and len(names) == 1 and
            all(isinstance(n, str) and re.fullmatch(r"[A-Za-z_]\w*", n) for n in names))


# M5: trusted caller premises a byte-source formal may declare, each separately: a readable region
# (initialized, valid throughout the invocation) of at least the value of a declared `size` formal;
# non-overlap with the receiver's record and owned child; no interfering writes.
SOURCE_PREMISES = ("region", "disjoint", "unshared")


def source_premises_valid(x, inputs):
    if not set(x) & set(SOURCE_PREMISES):
        return True
    sizes = {y["parameter"] for y in inputs if isinstance(y, dict) and y.get("kind") == "size"}
    region = x.get("region")
    return (x.get("kind") == "byte_source" and
            ("region" not in x or (isinstance(region, dict) and set(region) == {"length"} and
                                   type(region["length"]) is int and region["length"] in sizes)) and
            all(x[k] is True for k in ("disjoint", "unshared") if k in x))


def normalize(row):
    if not isinstance(row, dict) or "permissions" not in row:
        return row
    need(set(row) - {"entry", "inputs"} == {"function","linkage","evidence","permissions","effects","result"} and
         ("inputs" not in row or "entry" in row), "unsupported standalone contract clause")
    premises, effects, result = row["permissions"], row["effects"], row["result"]
    if "entry" in row:
        # A consumed-record provider: the standalone consume clause for one owned
        # receiver, plus the entry premises E1-E7 that describe the record it owns.
        entry = row["entry"]
        if isinstance(entry,dict) and isinstance(entry.get("owned"),list):
            if entry["owned"]:
                import growth
                return growth.normalize(row)
            need(isinstance(premises,list) and len(premises)==1 and isinstance(premises[0],dict) and
                 type(premises[0].get("parameter")) is int and isinstance(result,dict), "loan signature")
            mode = premises[0].get("permission")
            name, record = ident(row["function"]),ident(entry["container"])
            obj = dict(designation="direct",container=record,owned=[],
                       requires=["live","aligned","stable","compatible"],ensures=["identity","unchanged"])
            ops, post = [], {"void":True}
            if "type" in result:
                member, ty, default = ident(result["nonzero"]), result["type"], result["else"]
                need(mode=="shared" and ty in ("u64","i32") and type(default) is int and
                     0<=default<2**31, "scalar selection")
                obj["initialized"] = dict(member=member,type=ty)
                ops = [dict(read=member)]
                post = {"nonzero":member,"type":ty,"else":default}
            else:
                need(result.get("void") is True,"void frame")
            canonical = dict(function=name,linkage="internal",evidence="definition",
                             permissions=[dict(parameter=0,permission=mode)],entry=obj,effects=ops,result=post)
            need(mode in ("shared","exclusive") and canonical==row, "unsupported component combination")
            return canonical
        # DC1/DC2: a direct record. The receiver is the record itself (no embedded first member); only a
        # borrowed (shared or exclusive) receiver; none of the clauses outside the formally covered subset
        # (DirectRecord.lean: no interface or dispatch, no calls, no access path or entry condition).
        direct = isinstance(entry, dict) and entry.get("designation") == "direct"
        if isinstance(entry, dict) and "designation" in entry:
            need(direct, "unsupported record designation")
            need(not {"first_member", "interface", "path", "accesses", "values", "imports", "calls", "condition"} &
                 set(entry), "unsupported direct-record clause")
            need(isinstance(premises, list) and len(premises) == 1 and isinstance(premises[0], dict) and
                 premises[0].get("permission") in ("shared", "exclusive"),
                 "a direct record is a borrowed receiver only")
            if "predicate" in entry:
                need(isinstance(entry["predicate"], str) and 0 < len(entry["predicate"]) <= 512,
                     "invalid field predicate")
            entry = {k: v for k, v in entry.items() if k not in ("designation", "predicate")}
        names = ("container", "first_member", "descriptor", "owned", "extent") if not direct else \
            ("container", "descriptor", "owned", "extent")
        valid_entry = (isinstance(entry, dict) and
                       set(entry) - {"scalars", "relations", "exit_relations", "initialized", "interface", "path",
                                     "accesses", "values", "imports", "calls", "condition"} ==
                       {*names, "alignment", "nullable"} and
                       ("scalars" in entry or not {"relations", "exit_relations", "initialized"} & set(entry)) and
                       entry_scalars_valid(entry) and
                       all(isinstance(entry[k], str) and entry[k] for k in names) and
                       len({entry[k] for k in names[1:]}) == len(names) - 1 and
                       type(entry["alignment"]) is int and 0 < entry["alignment"] <= 4096 and
                       entry["alignment"] & (entry["alignment"] - 1) == 0 and type(entry["nullable"]) is bool and
                       result in ({"void": True}, {"scalar": True}) and next(iter(result.values())) is True and
                       row["evidence"] == "definition")
        # Provider signature (M2a): further formals, in signature order after the receiver,
        # each a `size` (a size_t value) or a `byte_source` (a pointer value). Neither implies
        # ownership, initialization, an accessible extent, non-aliasing or a length; a scalar
        # result is an `int`. Only non-default parts are recorded, so the normalized form of a
        # one-formal void provider is unchanged.
        inputs = row.get("inputs", [])
        valid_entry = valid_entry and isinstance(inputs, list) and all(
            isinstance(x, dict) and {"parameter", "kind"} <= set(x) <= {"parameter", "kind", *SOURCE_PREMISES} and
            type(x["parameter"]) is int and x["kind"] in ("size", "byte_source") for x in inputs) and \
            [x["parameter"] for x in inputs] == list(range(1, len(inputs) + 1)) and ("inputs" not in row or inputs) and \
            all(source_premises_valid(x, inputs) for x in inputs)
        signature = {**({"inputs": [{k: x[k] for k in ("parameter", "kind", *SOURCE_PREMISES) if k in x}
                                    for x in inputs]} if inputs else {}),
                     **({"result": "scalar"} if result == {"scalar": True} else {})}
        # A borrowed receiver: the caller keeps ownership and lends the record, shared
        # (reads only) or exclusive; no effect on the receiver is consumed or produced.
        if isinstance(premises, list) and len(premises) == 1 and isinstance(premises[0], dict) and \
                premises[0].get("permission") in ("shared", "exclusive"):
            need(valid_entry and premises == [{"parameter": 0, "permission": premises[0]["permission"]}] and
                 effects == [], "unsupported borrowed-receiver entry contract")
            designated = entry | {"designation": "direct"} if direct else entry
            if direct and "predicate" in row["entry"]:
                designated["predicate"] = row["entry"]["predicate"]
            return {key: row[key] for key in ("function", "linkage", "evidence")} | dict(
                effect="borrowed_record", parameter={"receiver": 0, "mode": premises[0]["permission"], **designated,
                                                     **signature})
        # M4: exit obligations are checked at a borrowed provider's returns only.
        need(valid_entry and premises == [{"parameter": 0, "permission": "owned"}] and effects == [{"consume": 0}] and
             not {"exit_relations", "initialized"} & set(entry), "unsupported consumed-record entry contract")
        return {key: row[key] for key in ("function", "linkage", "evidence")} | dict(
            effect="consumed_record", parameter={"receiver": 0, **entry, **signature})
    need(isinstance(premises,list) and isinstance(effects,list) and isinstance(result,dict),
         "malformed standalone contract")
    modes = {}
    owned_members = set()
    for arg in premises:
        if isinstance(arg,dict) and set(arg) == {"parameter","member","permission"}:
            index = arg["parameter"]
            need(type(index) is int and index >= 0 and arg["permission"] == "owned",
                 "expected ownership premise on a receiver member")
            projection = (index,ident(arg["member"]))
            need(projection not in owned_members, "duplicate owned member premise")
            owned_members.add(projection)
            continue
        need(isinstance(arg,dict) and set(arg) == {"parameter","permission"} and
             type(arg["parameter"]) is int and arg["parameter"] >= 0 and
             arg["parameter"] not in modes and arg["permission"] in ("owned","shared","nullable_shared","exclusive"),
             "invalid or repeated parameter permission")
        modes[arg["parameter"]] = arg["permission"]
    exclusive = [i for i,mode in modes.items() if mode == "exclusive"]
    if owned_members:
        need(len(owned_members) == 1 and len(modes) == 1 and len(effects) == 1 and
             result == {"void":True} and result["void"] is True and row["evidence"] == "definition",
             "unsupported projected resource effects")
        receiver, member = next(iter(owned_members))
        need(exclusive == [receiver], "projected consumption requires exclusive receiver permission")
        effect = effects[0]
        need(type(effect) is dict and set(effect) == {"consume"} and
             type(effect["consume"]) is dict and set(effect["consume"]) == {"parameter","member"} and
             type(effect["consume"]["parameter"]) is int and
             effect["consume"] == {"parameter":receiver,"member":member},
             "consumed projection lacks matching owned member premise")
        return {key:row[key] for key in ("function","linkage","evidence")} | dict(
            effect="scalar_function",parameter={"exclusive":receiver,"consume_member":member,"return":"void"})
    if exclusive:
        need(len(exclusive) == len(modes) == 1 and effects == [{"write":exclusive[0]}] and
             type(effects[0]["write"]) is int and set(result) in ({"scalar"},{"void"}) and
             next(iter(result.values())) is True and row["evidence"] == "definition",
             "unsupported exclusive method effects")
        return {key:row[key] for key in ("function","linkage","evidence")} | dict(
            effect="scalar_function",parameter={"exclusive":exclusive[0], **({"return":"void"} if "void" in result else {})})
    consumed = []
    for op in effects:
        need(isinstance(op,dict) and set(op) == {"consume"} and type(op["consume"]) is int and
             modes.get(op["consume"]) == "owned" and op["consume"] not in consumed,
             "consume requires a distinct owning premise")
        consumed.append(op["consume"])
    base = {key:row[key] for key in ("function","linkage","evidence")}
    if result == {"void":True} and result["void"] is True:
        need(consumed and set(consumed) == {i for i in modes if modes[i]=="owned"} and
             "nullable_shared" not in modes.values(), "unsupported outgoing owner frame")
        shared = [i for i,mode in modes.items() if mode == "shared"]
        need(not shared or row["evidence"] == "definition", "unsupported external shared premise")
        return dict(base,effect="consume",parameter={"consume":consumed,"shared":shared} if shared else consumed)
    if set(result) == {"member_of","member","on_null"}:
        index = result["member_of"]
        need(type(index) is int and modes == {index:"nullable_shared"} and not effects and
             isinstance(result["member"],str) and type(result["on_null"]) is int,
             "field result requires a nullable shared input and a preserved frame")
        return dict(base,effect="inspect_shared",parameter=dict(source=index,member=result["member"],on_null=result["on_null"]))
    need(not effects and not modes and result == {"scalar":True} and result["scalar"] is True,
         "unsupported result or outgoing resource effect")
    return dict(base,effect="scalar_function",parameter=[])
