"""Extract portable coverage and trust fields from a successful production receipt."""

def inventory(result):
    reviewed=("status","scope","function","destructor","checked_helpers","functions","trusted_primitive",
              "assumptions","requires","trusted","requires_resize_hook","entry_assumptions","mutation_assumptions",
              "trust","assumed_primitives","public_contracts","open","unverified","exits",
              "ensures","postconditions","normal_paths","abstract_exits","paths","preserved_presence_masks",
              "independently_checked_window_operations","initialized_empty_slots","window_at_publication")
    row={key:result[key] for key in reviewed if key in result}
    if "cases" in result: row["presence_masks"]=len(result["cases"])
    if "sites" in result:
        row["return_sites"]=[{k:v for k,v in site.items() if k!="cut_byte_offset"} for site in result["sites"]]
    if "client" in result:
        client=result["client"]
        row["client"]={key:client[key] for key in ("function","status","assumptions","ensures",
            "method_precondition","paths","normal_paths","open_obligations_at_exit") if key in client}
    if "providers" in result:
        row["method_assumptions"]={provider["factory"]:provider["method_proof"]["assumptions"]
                                   for provider in result["providers"] if "method_proof" in provider}
    row["audit_functions"]=sorted({name for unit in result.get("audit",result.get("audited_ast_events",{})).values()
                                   for name in unit})
    return row


def m11_inventory(name, report):
    """Pin additional semantic judgments independently of paths and compiler node IDs."""
    if name == "llhttp-entry":
        return {"forwarding":inventory(report), "entry":report["client"]["entry_prefix"]}
    transient = {"dependencies","provider_dependencies","configuration","native_operands",
                 "audit","validated_ast_operands"}
    return {key:value for key,value in report.items() if key not in transient}
