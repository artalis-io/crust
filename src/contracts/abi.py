"""Resolve declarations and ABI types on the fixed native C11 profile."""
from schema import need

CHARACTER_TYPES = ("char", "signed char", "unsigned char")
BYTE_POINTERS = {t + " *" for t in CHARACTER_TYPES}

def kids(n):
    return [c for c in n.get("inner", []) if c.get("kind") != "FullComment"]

def only(n):
    c = kids(n)
    need(len(c) == 1, "expected one AST operand")
    return c[0]

def typ(n):
    return n.get("type", {}).get("qualType", "")

def body(n):
    return next((c for c in kids(n) if c["kind"] == "CompoundStmt"), None)

def params(n):
    return [c for c in kids(n) if c["kind"] == "ParmVarDecl"]

def tree(n):
    yield n
    for c in kids(n):
        yield from tree(c)

def check_function_declaration(decl, name, *, primitive=False, internal=False):
    """Match the C binding being checked to the externally assumed symbol."""
    need(not decl.get("variadic") and decl.get("mangledName") in (name, "_" + name),
         "unsupported linkage: " + name)
    if internal:
        need(decl.get("storageClass")=="static", "expected an internal definition: " + name)
    else:
        need(decl.get("storageClass")!="static" and not decl.get("inline"),
             "expected ordinary external linkage: " + name)
    allowed = {"ParmVarDecl", "CompoundStmt"}
    if primitive:
        allowed.update(("BuiltinAttr","WarnUnusedResultAttr","AllocSizeAttr",
                        "RestrictAttr","NoThrowAttr","LeafAttr"))
    need(all(c["kind"] in allowed for c in kids(decl)), "unsupported declaration effect: " + name)
    need(all(not kids(c) for c in params(decl)), "unsupported argument effects")


class ABI:
    def __init__(self, ast, spec, provider, native_size):
        top = kids(ast)
        need(not any(n["kind"] == "FileScopeAsmDecl" for n in top), "unmodeled file-scope assembly")
        self.spec = spec
        self.types = {}
        for n in top:
            if n["kind"] == "TypedefDecl":
                self.types[n["name"]] = n
        self.by_name = {}
        self.by_id = {}
        for n in top:
            if n["kind"] == "FunctionDecl":
                self.by_name.setdefault(n["name"], []).append(n)
                self.by_id[n["id"]] = n
        records = [r for r in top if r["kind"] == "RecordDecl" and r.get("name") == spec.record
                   and r.get("completeDefinition")]
        # A caller may see only the public tag. The private definition is
        # required in every provider that seals or opens this representation.
        if spec.interface and not provider:
            need(not records, "projected clients must use an opaque private representation")
            need(any(n["kind"] == "RecordDecl" and n.get("tagUsed") == "struct"
                     and n.get("name") == spec.interface and not n.get("completeDefinition")
                     for n in top), "missing public struct declaration")
            need(not any(n["kind"] == "RecordDecl" and n.get("name") == spec.interface
                         and n.get("completeDefinition") for n in top), "public projection must be opaque to client")
        else:
            need((len(records)==1 and records[0]["tagUsed"]=="struct") or
             (not provider and not records and any(n["kind"]=="RecordDecl" and n.get("tagUsed")=="struct"
                  and n.get("name")==spec.record for n in top)), "expected matching resource record")
        self.record_id=records[0]["id"] if records else None
        fields = kids(records[0]) if records else []
        need(all(c["kind"]=="FieldDecl" and not c.get("isBitfield") and not kids(c) for c in fields),
             "unsupported record attributes, storage, or field declaration")
        self.fields = {c["id"]:c for c in fields}
        self.field_types = {c["name"]:self.canon(typ(c)) for c in fields}
        self.layout = list(self.field_types.items())
        need(not records or self.field_types.keys() == spec.fields.keys(), "unaccounted record field")
        self.parent_type = "struct " + spec.record + " *"
        self.public_type = "struct " + spec.interface + " *" if spec.interface else self.parent_type
        if spec.interface and provider:
            interfaces = [n for n in top if n["kind"] == "RecordDecl" and n.get("name") == spec.interface
                          and n.get("completeDefinition")]
            need(len(interfaces) == 1 and interfaces[0].get("tagUsed") == "struct",
                 "expected a unique complete interface record")
            self.interface_id = interfaces[0]["id"]
            payload = kids(interfaces[0])
            need(payload and all(c["kind"] == "FieldDecl" and not c.get("isBitfield") and
                 not kids(c) and typ(c) in ("int", "unsigned int") for c in payload),
                 "opaque interface payload must contain only plain integers")
            need(fields and spec.fields[fields[0]["name"]]["kind"] == "first_member",
                 "public projection requires the first field of the private allocation")
        self.size = self.canon("size_t") if "size_t" in self.types else native_size
        need(self.size==native_size, "size_t disagrees with compiler builtin type")
        need(self.size in ("unsigned long", "unsigned int", "unsigned long long"), "unknown size_t")
        for name,t in self.field_types.items():
            f=spec.fields[name]
            if f["kind"] == "owned_bytes" or f.get("element") == "byte":
                need(t in BYTE_POINTERS, "field type incompatible with obligation: " + name)
                continue
            need(t == {"owned_array":"void **","size":self.size,"scalar":self.size,
                       "callback":"callback", "first_member":"struct " + str(spec.interface)}[f["kind"]], "field type incompatible with obligation: " + name)
        self.signatures = {}
        wanted = [spec.roles["construct"], spec.roles["consume"]]
        if "borrow_bytes" in spec.roles:
            wanted.append(spec.roles["borrow_bytes"])
            need(provider or not records, "initialized-resource client must use an opaque declaration")
        if "mutate" in spec.roles:
            wanted.append(spec.roles["mutate"])
        wanted += list(spec.primitives) if provider else [spec.roles["client"]]
        for name in wanted:
            decls = self.by_name.get(name, [])
            # Extra allocator families may occur only in another configuration.
            if name in spec.primitives and not decls:
                continue
            need(bool(decls), "missing declaration: " + name)
            sigs = set()
            chain = set()
            for f in decls:
                need(not chain or f.get("previousDecl") in chain, "inconsistent redeclaration: " + name)
                chain.add(f["id"])
                check_function_declaration(f, name, primitive=name in spec.primitives)
                result = self.canon(typ(f).split("(", 1)[0].strip())
                sigs.add((result,tuple(self.canon(c["type"].get("desugaredQualType",typ(c))) for c in params(f))))
            need(len(sigs)==1, "incompatible redeclarations "+name+": "+repr(sigs))
            self.signatures[name] = next(iter(sigs))
            if name in spec.primitives:
                need(not any(body(f) for f in decls), "primitive contract hides a local definition")
                expected = {"resize_nullable_positive": ("void *",("void *", self.size)), "allocate_nullable": ("void *",(self.size,)), "replace_positive": ("void *",("void *", self.size)),
                            "release": ("void",("void *",))}[spec.primitives[name]["effect"]]
            else:
                role = spec.functions[name]["effect"]
                if role == "borrow_bytes":
                    field = spec.functions[name]["field"]
                    if provider:
                        self.byte_view_type = "const " + self.field_types[field]
                    else:
                        self.byte_view_type = self.signatures[name][0]
                    need(self.byte_view_type.removeprefix("const ") in BYTE_POINTERS and
                         self.byte_view_type.startswith("const "), "expected a const character view")
                    expected = (self.byte_view_type, (self.public_type,) + tuple(self.signature_type(t) for t in spec.functions[name].get("parameters", [])))
                else:
                    expected = ({"construct":self.public_type,"client":"void","consume":"void","mutate":"int"}[role],
                                (self.public_type,) if role == "consume" else tuple(self.signature_type(t) for t in spec.functions[name]["parameters"]))
            need(self.signatures[name]==expected, "contract disagrees with ABI: " + name)
        self.entry = self.definition(spec.roles["construct" if provider else "client"])
        if not provider:
            need(all(body(f) is None for role in ("consume","construct","mutate","borrow_bytes") if role in spec.roles
                     for f in self.by_name[spec.roles[role]]), "client must import external producer and consumer")

    def signature_type(self,role):
        return {"package":self.public_type, "size":self.size}.get(role,role)

    def definition(self,name):
        defs = [n for n in self.by_name.get(name,[]) if body(n) is not None]
        need(len(defs)==1, "expected one definition: " + name)
        return defs[0]

    def canon(self,t,seen=()):
        if t in self.types:
            need(t not in seen and len(seen)<12, "invalid type alias")
            d=self.types[t]
            need(not any(c["kind"].endswith("Attr") for c in kids(d)), "attributed type alias")
            return self.canon(typ(d), (*seen,t))
        if t == "void (*)(void *)":
            return "callback"
        if t.endswith(" *"):
            base=self.canon(t[:-2].strip(),seen)
            return "callback" if base=="void (void *)" else base+" *"
        return t
