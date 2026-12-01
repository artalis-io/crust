"""Checked data-only contracts for nullable resource construction."""
import re

class Unsupported(ValueError):
    pass

class Violation(ValueError):
    pass

def need(test, message):
    if not test:
        raise Unsupported(message)

def obligation(test, message):
    if not test:
        raise Violation(message)

def keys(obj, names):
    need(type(obj) is dict and set(obj) == set(names.split()), "unexpected contract fields: " + repr(obj))

def ident(name):
    need(type(name) is str and re.fullmatch(r"[a-zA-Z_][a-zA-Z0-9_]*", name), "invalid identifier")
    return name

def items(table):
    need(type(table) is dict and 0 < len(table) <= 64, "invalid declaration table")
    return [(ident(k), v) for k, v in table.items()]

class Schema:
    def __init__(self, spec):
        keys(spec, "version primitives resources functions")
        need(type(spec["version"]) is int and spec["version"] in (1, 2, 4), "unsupported contract version")
        self.version = spec["version"]
        self.primitives = dict(items(spec["primitives"]))
        for p in self.primitives.values():
            if isinstance(p, dict) and p.get("effect") == "resize_nullable_positive":
                keys(p, "effect family on_live_failure")
                need(self.version == 4 and p["on_live_failure"] in ("preserve", "consume"),
                     "unsupported conditional byte allocation policy")
                ident(p["family"])
                continue
            sized = (isinstance(p,dict) and p.get("effect")=="allocate_nullable" and
                     self.version==2 and "size_policy" in p)
            keys(p, "effect family size_policy" if sized else "effect family")
            if sized:
                need(p["size_policy"] in ("positive","zero_allowed"), "unknown allocation size policy")
            need(p["effect"] in (("allocate_nullable","release","replace_positive") if self.version == 2 else ("allocate_nullable","release")), "unknown primitive effect")
            ident(p["family"])
        resources = dict(items(spec["resources"]))
        need(len(resources) == 1, "one exported resource per verification unit")
        self.name, resource = next(iter(resources.items()))
        keys(resource, "record family fields")
        self.record = ident(resource["record"])
        self.family = ident(resource["family"])
        self.fields = dict(items(resource["fields"]))
        self.interface = None
        for entry in self.fields.values():
            kind = entry.get("kind")
            if kind == "owned_bytes":
                keys(entry, "kind count extent initialized_prefix" +
                     (" initialized_through" if "initialized_through" in entry else ""))
                if "initialized_through" in entry:
                    bound = self.fields.get(ident(entry["initialized_through"]), {})
                    need(bound.get("kind") == "scalar",
                         "initialized-through obligation requires independent scalar metadata")
                need(self.version == 4 and type(entry["extent"]) is int and
                     type(entry["initialized_prefix"]) is int and 0 < entry["initialized_prefix"] <= entry["extent"],
                     "invalid initialized byte contract")
                need(self.fields.get(entry["count"]) == {"kind":"size"}, "missing byte capacity")
                continue
            if kind == "first_member":
                keys(entry, "kind record")
                need(self.version == 2 and self.interface is None, "one first-member interface per verified mutable package")
                self.interface = ident(entry["record"])
                need(self.interface != self.record, "recursive first-member interface")
                continue
            need(kind in ("owned_array", "scalar", "size", "callback"), "unsupported field obligation")
            keys(entry, {"owned_array":("kind count" + (" element" if "element" in entry else "") + (" initialized_through" if "initialized_through" in entry else "")), "scalar":("kind" if self.version in (2,4) and "equals" not in entry else "kind equals"), "size":"kind",
                         "callback":"kind from_parameter"}[kind])
            if kind == "owned_array":
                if "initialized_through" in entry:
                    anchor = ident(entry["initialized_through"])
                    need(self.version == 2 and entry.get("element") == "byte" and self.fields.get(anchor,{}).get("kind") == "scalar",
                         "typed initialized-prefix obligation needs a byte child and scalar field")
                if "element" in entry:
                    need(self.version == 2 and entry["element"] == "byte", "unknown array element representation")
                need(self.fields.get(entry["count"]) == {"kind":"size"}, "missing count field")
            if kind == "scalar" and "equals" in entry:
                need(type(entry["equals"]) is int and (entry["equals"] >= 0 if self.version == 4 else entry["equals"] == 0),
                     "unsupported scalar equality postcondition")
            if kind == "callback":
                need(type(entry["from_parameter"]) is int and entry["from_parameter"] >= 0, "bad callback source")
        self.functions = dict(items(spec["functions"]))
        need(not self.primitives.keys() & self.functions.keys(), "overlapping call roles")
        self.roles = {}
        self.return_rooms = []
        for name, f in self.functions.items():
            role = f["effect"]
            if self.version == 4 and role == "borrow_bytes":
                keys(f, "effect resource field" + (" nullable" if "nullable" in f else "") +
                     (" parameters" if "parameters" in f else ""))
                need(f.get("parameters", []) in ([], ["size"]), "unsupported borrowed-result scalar parameters")
                if "nullable" in f:
                    need(type(f["nullable"]) is bool, "borrowed-result nullability must be Boolean")
                need(f["resource"] == self.name and self.fields.get(f["field"], {}).get("kind") == "owned_bytes"
                     and role not in self.roles, "invalid borrowed-result contract")
                self.roles[role] = name
                continue
            need(role in (("construct","consume","client","mutate") if self.version==2 else ("construct","consume","client")) and role not in self.roles, "invalid entry roles")
            self.roles[role] = name
            fields = {"construct":"effect resource parameters", "consume":"effect resource evidence",
                      "client":"effect parameters", "mutate":"effect resource parameters"}[role]
            if role == "construct" and "remaining_bytes" in f:
                fields += " remaining_bytes"
                claims = f["remaining_bytes"]
                need(self.version == 2 and type(claims) is list and 0 < len(claims) <= 128,
                     "invalid constructor remaining-byte postconditions")
                places = set()
                for claim in claims:
                    keys(claim,"allocation offset minimum")
                    owner, offset = ident(claim["allocation"]), ident(claim["offset"])
                    need(self.fields.get(owner,{}).get("kind") == "owned_array" and
                         self.fields.get(offset,{}).get("kind") in ("size","scalar") and
                         (owner,offset) not in places and type(claim["minimum"]) is int and
                         0 <= claim["minimum"] <= 2**20, "invalid constructor remaining-byte operands")
                    places.add((owner,offset))
                    self.return_rooms.append((owner,offset,claim["minimum"]))
            keys(f, fields)
            if role != "client":
                need(f["resource"] == self.name, "undeclared resource")
            if role == "consume":
                need(f["evidence"] in ("definition","assumed"), "invalid consumer evidence mode")
            else:
                need(type(f["parameters"]) is list and all(t in (("int","size","package","callback") if self.version==2 else (("size",) if self.version == 4 and role == "client" else ("int","callback"))) for t in f["parameters"]),
                     "unsupported entry parameter")
        if self.version==2:
            anchors = {d["initialized_through"] for d in self.fields.values() if "initialized_through" in d}
            need(all(name in anchors for name,d in self.fields.items() if d == {"kind":"scalar"}),
                 "independent scalar requires a declared resource postcondition")
            need("mutate" not in self.roles or self.functions[self.roles["mutate"]]["parameters"] == ["package","size"],
                 "mutable operation requires exclusive receiver and size argument")
            need(all("package" not in self.functions[self.roles[r]]["parameters"] for r in ("construct","client")),
                 "client and factory import no implicit package")
            need(len({f["count"] for f in self.fields.values() if f["kind"]=="owned_array"})==
                 sum(f["kind"]=="owned_array" for f in self.fields.values()),"shared extent fields unsupported")
        if self.version == 4:
            need(set(self.roles) == {"construct","consume","client","borrow_bytes"}, "incomplete initialized-resource contracts")
            need(self.functions[self.roles["consume"]]["evidence"] == "definition", "verified disposal required")
            need(not self.functions[self.roles["construct"]]["parameters"] and all(t == "size" for t in self.functions[self.roles["client"]]["parameters"]),
                 "empty-inventory profile requires zero-argument constructor and scalar-only client")
            need(all(v["kind"] in ("size","owned_bytes","scalar") for v in self.fields.values()),
                 "unsupported initialized-package field kind")
            anchored = {v["initialized_through"] for v in self.fields.values() if "initialized_through" in v}
            need(all(name in anchored for name,v in self.fields.items() if v == {"kind":"scalar"}),
                 "independent scalar requires a declared resource postcondition")
            counts=[v["count"] for v in self.fields.values() if v["kind"]=="owned_bytes"]
            capacities={n for n,v in self.fields.items() if v["kind"]=="size"}
            need(set(counts)==capacities and len(counts)==len(capacities),
                 "every byte owner requires a distinct checked capacity")
        else:
            required = {"construct","consume","client"}
            extra = {"mutate"} if self.version == 2 else set()
            need(required <= set(self.roles) <= required | extra, "incomplete entry roles")
        for field in self.fields.values():
            if field["kind"] == "callback":
                params = self.functions[self.roles["construct"]]["parameters"]
                i = field["from_parameter"]
                need(i < len(params) and params[i] == "callback", "callback source outside signature")
        need(any(f["kind"] in ("owned_array","owned_bytes") for f in self.fields.values()), "missing owned field")
        need(any(p["effect"] == "allocate_nullable" and p["family"] == self.family
                 for p in self.primitives.values()), "resource needs a compatible allocation family")
