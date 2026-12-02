"""Normalize standalone permission/result clauses to existing checked effects."""
from schema import need


def normalize(row):
    if not isinstance(row, dict) or "permissions" not in row:
        return row
    need(set(row) == {"function","linkage","evidence","permissions","effects","result"},
         "unsupported standalone contract clause")
    premises, effects, result = row["permissions"], row["effects"], row["result"]
    need(isinstance(premises,list) and isinstance(effects,list) and isinstance(result,dict),
         "malformed standalone contract")
    modes = {}
    for arg in premises:
        need(isinstance(arg,dict) and set(arg) == {"parameter","permission"} and
             type(arg["parameter"]) is int and arg["parameter"] >= 0 and
             arg["parameter"] not in modes and arg["permission"] in ("owned","shared","nullable_shared","exclusive"),
             "invalid or repeated parameter permission")
        modes[arg["parameter"]] = arg["permission"]
    exclusive = [i for i,mode in modes.items() if mode == "exclusive"]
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
