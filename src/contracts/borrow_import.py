"""Check the public fixed-range borrow judgment at the provider/client boundary."""
from schema import need


def check_borrow_import(spec, constructor, getter, linkage):
    name = spec.roles["borrow_bytes"]
    contract = spec.functions[name]
    field = contract["field"]
    storage = spec.fields[field]
    need(getter.get("function") == name and getter.get("status") == "verified"
         and getter.get("effect") == "shared_result_from_receiver"
         and getter.get("signature") == linkage[name]
         and getter.get("backing_field") == field
         and type(getter.get("receiver_parameter")) is int and getter["receiver_parameter"] == 0,
         "borrowed result differs from the verified provider binding")
    need(getter.get("nullable") is contract.get("nullable", False),
         "borrowed result has a different nullability from the imported contract")
    prefix = storage["initialized_prefix"]
    need(type(getter.get("bytes")) is int and getter["bytes"] == prefix,
         "borrowed result length differs from the imported public prefix")

    # Bind the public guarantee to the checked export of this particular child.
    # Additional bytes initialized on one path do not strengthen its interface.
    header = []
    for line in constructor["ir"].splitlines():
        words = line.split()
        if words[:1] == ["block"]:
            break
        header.append(words)
    # The wire ABI allocates sorted family slots, the root, then direct owners
    # in contract declaration order. Recompute the public field's identity
    # without using the lowering-produced field lookup as its own evidence.
    families = sorted({effect["family"] for effect in spec.primitives.values()})
    root = len(families)
    owners = [name for name, desc in spec.fields.items() if desc["kind"] == "owned_bytes"]
    declared_slots = {name: root + 1 + i for i, name in enumerate(owners)}
    need(constructor.get("field_slots") == declared_slots and
         all(type(slot) is int for slot in constructor["field_slots"].values()),
         "constructor field binding differs from the public package layout")
    aggregate = ["aggregate_result", str(root), str(families.index(spec.family)),
                 *(str(declared_slots[name]) for name in owners)]
    need([w for w in header if w[:1] == ["aggregate_result"]] == [aggregate],
         "borrowed result has an inconsistent aggregate owner binding")
    child = declared_slots[field]
    prefixes = [w for w in header if w[:2] == ["prefix_result", str(child)]]
    need(len(prefixes) == 1 and len(prefixes[0]) == 4 and prefixes[0][3] == str(prefix),
         "borrowed result has no matching constructor prefix for its backing allocation")
    extent_token = prefixes[0][2]
    definitions = [w for w in header if w[:2] == ["extent_literal", extent_token]]
    need(definitions == [["extent_literal", extent_token, str(storage["extent"])]],
         "borrowed result has an inconsistent backing extent")
    return child
