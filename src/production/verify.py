"""Path interpreter for a two-allocation existential package over Clang 22 C11 AST.

Inputs are the unmodified AST and an explicit binding of contract roles to declarations.
A successful return is immediately tested against the destructor using its actual memory
and callback bindings. Each run begins with a fresh store and a finite path-choice prefix.
"""
from dataclasses import dataclass, field
import re


class Rejected(ValueError):
    pass


class ObligationFailure(Rejected):
    """A concrete obligation failed on a path represented by the checked IR."""


def oblige(ok, message):
    if not ok:
        raise ObligationFailure(message)


def require(ok, message):
    if not ok:
        raise Rejected(message)


def kids(n):
    return [k for k in n.get("inner", []) if k.get("kind") != "FullComment"]


def one(n):
    items = kids(n)
    require(len(items) == 1, "unexpected child count: " + n["kind"])
    return items[0]


def typ(n):
    return n.get("type", {}).get("qualType", "")


def walk(n):
    yield n
    for child in kids(n):
        yield from walk(child)


def parameters(f):
    return [p for p in kids(f) if p["kind"] == "ParmVarDecl"]


def body(f):
    return next((p for p in kids(f) if p["kind"] == "CompoundStmt"), None)


def unwrap(n, casts=("LValueToRValue", "FunctionToPointerDecay", "NoOp")):
    while n["kind"] == "ParenExpr" or (n["kind"] == "ImplicitCastExpr" and n.get("castKind") in casts):
        n = one(n)
    return n


def direct(n):
    n = unwrap(n)
    require(n["kind"] == "DeclRefExpr" and n["referencedDecl"]["kind"] == "FunctionDecl",
            "expected direct function declaration")
    return n["referencedDecl"]


NULL = ("null", "")
VOID = ("void", "")
UNDEF = ("uninitialized", "")


class Choice(Exception):
    pass


@dataclass
class Allocation:
    domain: tuple
    size: tuple
    live: bool = True
    fields: dict = field(default_factory=dict)


class Profile:
    def __init__(self, ast, spec):
        self.spec = spec
        expected = {"factory", "destructor", "interface", "concrete", "projection",
                    "destructor_member", "allocator_type", "allocator_parameter",
                    "allocator_field", "child", "child_size", "allocator_validation",
                    "required_allocator_ops", "allocate", "release"}
        require(set(spec) == expected, "unsupported overlay schema")
        require(all(isinstance(spec[k], str) and re.fullmatch(r"[A-Za-z_][A-Za-z_0-9]*", spec[k])
                    for k in expected - {"required_allocator_ops"}), "invalid overlay identifier")
        ops = spec["required_allocator_ops"]
        require(isinstance(ops, list) and len(ops) == 3 and all(isinstance(o,str) for o in ops) and len(set(ops)) == 3,
                "allocator requires malloc, resize and release operation fields")
        require(len({spec[k] for k in ("factory","destructor","allocate","release","allocator_validation")}) == 5,
                "overlapping function roles")
        self.top = kids(ast)
        require(all(n["kind"] != "FileScopeAsmDecl" for n in self.top), "file-scope assembly")
        self.functions = {}
        for f in self.top:
            if f["kind"] == "FunctionDecl":
                self.functions.setdefault(f["name"], []).append(f)
        for role in ("factory","destructor","allocate","release","allocator_validation"):
            fs = self.functions.get(spec[role], [])
            require(fs and all(not any(k["kind"].endswith("Attr") for k in kids(f)) for f in fs),
                    "missing or attributed declaration: " + role)
            for f in fs:
                for p in parameters(f):
                    require(not kids(p) and "[" not in typ(p), "unsupported parameter effects")
        self.factory = self.definition("factory")
        self.dtor = self.definition("destructor")
        self.validator = self.definition("allocator_validation")
        require(self.dtor.get("storageClass") == "static" and self.validator.get("storageClass") == "static",
                "destructor and predicate need internal linkage")
        require(self.factory.get("storageClass") != "static" and not self.factory.get("inline"),
                "factory needs an externally linkable definition")
        alloc = spec["allocator_type"] + " *"
        view = spec["interface"] + " *"
        require(typ(self.dtor) == f"void ({view})", "wrong destructor type")
        require(typ(self.factory).startswith(view+"("), "wrong factory return type")
        for role, sig in (("allocate", f"void *({alloc}, size_t)"),
                          ("release", f"void ({alloc}, void *, size_t)")):
            fs = self.functions[spec[role]]
            require(all(typ(f) == sig and body(f) is None and f.get("storageClass") != "static"
                        for f in fs), "primitive signature or linkage: "+role)
        self.allocparam = next((p for p in parameters(self.factory) if p["name"] == spec["allocator_parameter"]), None)
        require(self.allocparam and typ(self.allocparam) == alloc, "wrong factory allocator parameter")
        # The allocator ABI uses native size_t. An attributed, signed, or
        # non-native surrogate is outside the symbolic-size profile.
        sizes = [n for n in self.top if n["kind"] == "TypedefDecl" and n["name"] == "size_t"]
        require(len(sizes) == 1 and one(sizes[0])["kind"] == "BuiltinType" and
                typ(sizes[0]) in ("unsigned int","unsigned long","unsigned long long"),
                "size_t requires a direct unsigned native typedef")
        self.size_type = typ(sizes[0])
        self.records = {k:self.record(spec[k]) for k in ("allocator_type","interface","concrete")}
        rfields = self.fields("concrete")
        require(rfields and rfields[0]["name"] == spec["projection"] and typ(rfields[0]) == spec["interface"],
                "interface is not first member of enclosing struct")
        byfield = {f["name"]:typ(f) for f in rfields}
        for role, ty in (("allocator_field",alloc), ("child","char *"), ("child_size","size_t")):
            require(byfield.get(spec[role]) == ty, "package field type: "+role)
        for f in rfields[1:]:
            require(f["name"] in (spec["allocator_field"],spec["child"]) or typ(f) == "size_t",
                    "unmodeled record field")
        vfields = self.fields("interface")
        require(all("(*)(" in typ(f) for f in vfields), "interface payload must contain only callbacks")
        vf = {f["name"]:typ(f) for f in vfields}
        require(vf.get(spec["destructor_member"]) == f"void (*)({view})", "invalid interface destructor")
        self.member_ids = {f["id"] for role in self.records for f in self.fields(role)}
        self.validate_predicate()
        # JSON node IDs only have meaning inside one Clang invocation. Preorder
        # indices within the audited definitions give reproducible trace labels.
        self.points = {}
        for f in (self.factory,self.dtor):
            for index,node in enumerate(walk(body(f))):
                if "id" in node:
                    self.points[node["id"]] = f["name"] + "/" + str(index)

    def definition(self, role):
        defs = [f for f in self.functions[self.spec[role]] if body(f) is not None]
        require(len(defs) == 1, "missing unique definition: "+role)
        return defs[0]

    def record(self, name):
        aliases = [n for n in self.top if n["kind"] == "TypedefDecl" and n["name"] == name]
        require(len(aliases) == 1, "expected unique record typedef: "+name)
        alias = one(aliases[0])
        require(alias["kind"] == "RecordType" and not kids(alias) and
                alias.get("decl",{}).get("kind") == "RecordDecl" and
                typ(aliases[0]) == "struct "+name,
                "expected a direct unqualified record typedef without alignment attributes")
        ids = {alias["decl"]["id"]}
        for n in self.top:
            if n.get("previousDecl") in ids:
                ids.add(n["id"])
        defs = [n for n in self.top if n.get("id") in ids and n.get("completeDefinition")]
        require(len(defs) == 1 and defs[0]["tagUsed"] == "struct", "incomplete or overlapping layout: "+name)
        require(all(f["kind"] == "FieldDecl" and f.get("name") and not f.get("isBitfield")
                    and not kids(f) for f in kids(defs[0])), "unsupported record layout")
        return defs[0]

    def fields(self, role):
        return kids(self.records[role])

    def validate_predicate(self):
        f = self.validator
        require(typ(f) == f"int (const {self.spec['allocator_type']} *)", "allocator predicate type")
        p, = parameters(f)
        def tests(n):
            n = unwrap(n)
            if n["kind"] == "BinaryOperator" and n["opcode"] == "&&":
                a,b = kids(n)
                return tests(a)+tests(b)
            if n["kind"] == "DeclRefExpr" and n["referencedDecl"]["id"] == p["id"]:
                return ["pointer"]
            if n["kind"] == "MemberExpr" and n.get("isArrow") and n["referencedMemberDecl"] in self.member_ids:
                require(tests(one(n)) == ["pointer"], "predicate uses foreign allocator")
                return [n["name"]]
            raise Rejected("allocator predicate has unmodeled effects")
        ret = one(body(f))
        require(ret["kind"] == "ReturnStmt", "allocator predicate needs one return")
        checked = tests(one(ret))
        fields = self.fields("allocator_type")
        members = {m["name"]:typ(m) for m in fields}
        ops = self.spec["required_allocator_ops"]
        require(checked[:1] == ["pointer"] and sorted(checked[1:]) == sorted(ops),
                "allocator predicate must establish nonnull allocator and all required ops")
        require([members.get(m) for m in ops] == ["void *(*)(void *, size_t)",
                "void *(*)(void *, void *, size_t, size_t)", "void (*)(void *, void *, size_t)"],
                "allocator operation signature")


class Run:
    def __init__(self, profile, choices):
        self.p = profile
        self.s = profile.spec
        self.comparisons = []
        self.choices = iter(choices)
        self.env = {}
        self.heap = {}
        self.trace = []
        self.events = []
        self.releases = []
        self.recovered = None
        self.valid = False
        self.phase = "factory"
        self.returned = None
        for i,p in enumerate(parameters(profile.factory)):
            require(typ(p).endswith(" *"), "only simple pointer input parameters")
            self.env[p["id"]] = ("domain" if p == profile.allocparam else "input", str(i))

    def event(self,n,op,**details):
        self.events.append(dict(point=self.p.points[n["id"]],operation=op,**details))

    def choose(self, description):
        try:
            outcome = next(self.choices)
        except StopIteration:
            raise Choice()
        self.trace.append(description + ("=yes" if outcome else "=no"))
        return outcome

    def allocation(self, base):
        oblige(base in self.heap and self.heap[base].live, "dereference of invalid allocation base")
        return self.heap[base]

    def address(self, n):
        require(n["kind"] == "MemberExpr" and n["referencedMemberDecl"] in self.p.member_ids,
                "unknown member declaration")
        if n.get("isArrow"):
            v = self.expr(one(n))
            require(v[0] == "base" and typ(one(n)) == self.s["concrete"]+" *", "member of invalid base")
            self.allocation(v[1])
            return v[1], (n["name"],)
        base,path = self.address(one(n))
        require(path == (self.s["projection"],), "unmodeled nested projection")
        return base, path+(n["name"],)

    def readable(self, value):
        if value[0] in ("base","view","recover","fresh"):
            self.allocation(value[1])
        return value

    def scalar(self,v):
        require(v[0] == "size", "expected pure size expression")
        return v[1]

    def truth(self,v):
        if v == NULL: return False
        if v[0] == "bool": return v[1]
        if v[0] == "base":
            self.allocation(v[1])
            return True
        if v[0] == "size" and v[1].isdigit(): return int(v[1]) != 0
        if v[0] in ("size","predicate"):
            answer = self.choose("scalar-branch")
            if v[0] == "predicate":
                self.comparisons.append((*v[1],answer))
            return answer
        raise Rejected("unsupported predicate")

    def expr(self,n):
        k = n["kind"]
        if k in ("ImplicitCastExpr","CStyleCastExpr"):
            src = one(n)
            v = self.expr(src)
            cast = n["castKind"]
            if cast in ("LValueToRValue","FunctionToPointerDecay","NoOp"):
                require(k == "ImplicitCastExpr", "explicit identity/qualifier casts unsupported")
                return self.readable(v)
            if cast == "ToVoid":
                require(v[0] == "input", "discarded tracked value")
                return VOID
            if cast == "NullToPointer":
                require(v == NULL or v == ("size","0"), "nonzero fabricated pointer")
                return NULL
            if cast == "PointerToIntegral":
                require(v[0] == "input" and typ(src) == "void *" and typ(n) == "size_t",
                        "only opaque payload may decode to size")
                return ("size","arg"+v[1])
            if cast == "IntegralCast":
                require(v[0] == "size" and v[1].isdigit() and int(v[1]) <= 65535 and typ(n) == "size_t",
                        "unsupported numeric conversion")
                return v
            if cast == "BitCast":
                if k == "ImplicitCastExpr" and typ(src) == "void *" and typ(n) in (
                        "char *",self.s["concrete"]+" *") and (v == NULL or v[0] == "fresh"):
                    if v != NULL and typ(n) != "char *":
                        require(self.heap[v[1]].size == ("size","sizeof."+self.s["concrete"]),
                                "typed object has incompatible allocation size")
                    return v
                if k == "ImplicitCastExpr" and typ(n) == "void *" and v[0] in ("base","null"): return v
                if (self.phase == "destructor" and typ(n) == self.s["concrete"]+" *"
                    and typ(src) == self.s["interface"]+" *" and v[0] == "view"):
                    self.allocation(v[1])
                    require(self.recovered is None,"second enclosing-object recovery")
                    self.recovered = (typ(n)[:-2], self.p.dtor["name"])
                    self.event(n,"recover",base=v[1],concrete=self.recovered[0])
                    return ("recover",v[1])
            raise Rejected("unsupported cast "+cast+" to "+typ(n))
        if k == "ParenExpr": return self.expr(one(n))
        if k == "IntegerLiteral": return ("size", n["value"])
        if k == "UnaryExprOrTypeTraitExpr":
            require(n["name"] == "sizeof" and n["type"].get("desugaredQualType",typ(n)) == self.p.size_type and not kids(n) and
                    n.get("argType",{}).get("qualType") == self.s["concrete"] and
                    n["argType"].get("desugaredQualType") == "struct "+self.s["concrete"],
                    "unsupported sizeof or foreign record")
            return ("size","sizeof."+self.s["concrete"])
        if k == "DeclRefExpr":
            ref = n["referencedDecl"]
            if ref["kind"] == "FunctionDecl": return ("fn",ref["id"])
            require(ref["id"] in self.env, "untracked storage")
            v = self.env[ref["id"]]
            require(v != UNDEF, "uninitialized local")
            return self.readable(v)
        if k == "MemberExpr":
            b,path = self.address(n)
            fields = self.heap[b].fields
            require(path in fields, "uninitialized member: "+".".join(path))
            v = fields[path]
            return self.readable(v)
        if k == "UnaryOperator":
            if n["opcode"] == "!": return ("bool",not self.truth(self.expr(one(n))))
            if n["opcode"] == "&":
                b,path = self.address(one(n))
                require(path == (self.s["projection"],), "interior pointer is not registered projection")
                return ("view",b)
            raise Rejected("unsupported unary operator")
        if k == "BinaryOperator":
            a,b = kids(n)
            if n["opcode"] == "&&":
                return ("bool",self.truth(self.expr(a)) and self.truth(self.expr(b)))
            if n["opcode"] == ">":
                l = self.scalar(self.expr(a))
                r = self.scalar(self.expr(b))
                if l.isdigit() and r.isdigit(): return ("bool",int(l)>int(r))
                return ("predicate",(l,r))
            raise Rejected("unsupported scalar expression")
        if k == "CallExpr": return self.call(n)
        raise Rejected("unsupported expression "+k)

    def call(self,n):
        callee,*args = kids(n)
        ref = direct(callee)
        name = ref["name"]
        require(any(f["id"] == ref["id"] for f in self.p.functions.get(name,[])),
                "non-file-scope callee")
        # All arguments must be side-effect free. Otherwise the C order is unspecified.
        require(not any(x["kind"] == "CallExpr" for a in args for x in walk(a)), "nested effectful argument")
        values = [self.expr(a) for a in args]
        if name == self.s["allocator_validation"]:
            require(self.phase == "factory" and len(values) == 1 and values[0][0] == "domain",
                    "invalid allocator predicate argument")
            self.valid = self.choose("valid-domain")
            return ("bool",self.valid)
        require(values and values[0][0] == "domain" and self.valid, "allocation domain not established")
        if name == self.s["allocate"]:
            require(self.phase == "factory" and len(values) == 2, "invalid allocation")
            size = self.scalar(values[1])
            if not self.choose("allocate."+str(len(self.heap))):
                self.event(n,"allocate_null",allocator=values[0][1],size=size)
                return NULL
            base = "r"+str(len(self.heap))
            self.heap[base] = Allocation(values[0],("size",size))
            self.event(n,"allocate",base=base,allocator=values[0][1],size=size)
            return ("fresh",base)
        if name == self.s["release"]:
            require(len(values) == 3 and values[1][0] == "base", "release requires allocation base")
            base = values[1][1]
            alloc = self.allocation(base)
            oblige(alloc.domain == values[0] and alloc.size == values[2], "release allocator or size mismatch")
            for v in alloc.fields.values():
                if v[0] == "base" and self.heap[v[1]].live:
                    raise ObligationFailure("parent release before child")
            alloc.live = False
            self.releases.append({"base":base,"allocator":"arg"+values[0][1],"size":values[2][1]})
            self.event(n,"release",**self.releases[-1])
            self.trace.append("release."+base)
            return VOID
        raise Rejected("unmodeled external effect "+name)

    def store(self,n,v):
        k = n["kind"]
        if k in ("VarDecl","DeclRefExpr"):
            var = n if k == "VarDecl" else n["referencedDecl"]
            i = var["id"]
            require(k == "VarDecl" or i in self.env, "external storage")
            old = self.env.get(i,UNDEF)
            require(old[0] in ("uninitialized","size","null"), "overwrite of live binding")
            if typ(n) == "size_t": self.scalar(v)
            else:
                require(typ(n) == self.s["concrete"]+" *" and v[0] in ("fresh","recover","null"),
                        "unsupported pointer initialization or copying")
                if v[0] != "null": v = ("base",v[1])
            self.env[i] = v
            return
        require(k == "MemberExpr" and self.phase == "factory", "escaped write or callback replacement")
        base,path = self.address(n)
        fields = self.heap[base].fields
        oblige(path not in fields, "overwritten package field")
        if path == (self.s["allocator_field"],): require(v[0] == "domain", "invalid saved allocator")
        elif path == (self.s["child"],):
            require(v[0] in ("fresh","null"), "child must be newly allocated")
            if v[0] == "fresh": v = ("base",v[1])
        elif len(path)==2 and path[0] == self.s["projection"]:
            require(v[0] == "fn", "callback target must be statically bound")
            funcs = [f for fs in self.p.functions.values() for f in fs if f["id"]==v[1]]
            require(len(funcs)==1 and funcs[0].get("storageClass") == "static" and body(funcs[0]) is not None,
                    "callback target lacks internal definition")
            if path[1] == self.s["destructor_member"]:
                require(v[1] == self.p.dtor["id"], "incompatible destructor target")
        else: self.scalar(v)
        fields[path] = v
        details = {"base":base,"member":".".join(path),"value_kind":v[0]}
        if v[0] == "fn":
            details["target"] = next(f["name"] for fs in self.p.functions.values() for f in fs if f["id"] == v[1])
        else:
            details["value"] = v[1]
        self.event(n,"initialize_member",**details)

    def stmt(self,n):
        k = n["kind"]
        if k == "CompoundStmt":
            for item in kids(n):
                if self.returned is not None: break
                self.stmt(item)
        elif k == "DeclStmt":
            var = one(n)
            require(var["kind"] == "VarDecl" and "storageClass" not in var and
                    "tls" not in var, "only initialized automatic locals")
            self.store(var,self.expr(one(var)))
        elif k == "IfStmt":
            cond,yes,*no = kids(n)
            require(len(no)<=1,"unsupported conditional")
            if self.truth(self.expr(cond)): self.stmt(yes)
            elif no: self.stmt(no[0])
        elif k == "BinaryOperator" and n["opcode"] == "=":
            lhs,rhs = kids(n)
            require(not any(x["kind"] == "CallExpr" for x in walk(lhs)), "effectful assignment place")
            self.store(lhs,self.expr(rhs))
        elif k == "ReturnStmt":
            self.returned = self.expr(one(n)) if kids(n) else VOID
        else:
            require(self.expr(n) == VOID, "unconsumed expression effect")

    def execute(self, method=None, after_method=False):
        s = self.s
        self.stmt(body(self.p.factory))
        live = {b for b,a in self.heap.items() if a.live}
        if self.returned == NULL:
            oblige(not live, "null return leaks allocation")
            return {"outcome":"null","trace":self.trace,"effects":self.events},None,None
        require(self.returned and self.returned[0]=="view", "factory must transfer checked interface view")
        parent = self.returned[1]
        obj = self.allocation(parent)
        fields = obj.fields
        child = fields.get((s["child"],), UNDEF)
        require(child[0]=="base" and live=={parent,child[1]} and parent!=child[1], "incomplete ownership tree")
        cap = self.allocation(child[1])
        oblige(fields.get((s["child_size"],))==cap.size, "stored child size mismatch")
        oblige(fields.get((s["allocator_field"],))==obj.domain==cap.domain, "stored allocator mismatch")
        require(fields.get((s["projection"],s["destructor_member"]))==("fn",self.p.dtor["id"]),
                "missing installed destructor")
        for f in self.p.fields("concrete")[1:]:
            require((f["name"],) in fields,"uninitialized concrete field "+f["name"])
        for f in self.p.fields("interface"):
            require((s["projection"],f["name"]) in fields,"uninitialized interface field "+f["name"])
        invariant = {}
        if method is not None:
            from invariant import establish
            invariant["mutable_invariant"] = establish(self,fields,method)
        if after_method:
            # Quantify over the size and initialized prefix that a verified
            # exclusive method can leave behind. Keep the remaining frame.
            cap.size = ("size", "post_extent")
            fields[(s["child_size"],)] = cap.size
            fields[(method["used"],)] = ("size", "post_used")
        order = [child[1],parent]
        release_order = [{"base":b,"allocator":"arg"+self.heap[b].domain[1],"size":self.heap[b].size[1]} for b in order]
        self.phase = "destructor"
        self.env = {parameters(self.p.dtor)[0]["id"]:self.returned}
        self.returned = None
        self.releases = []
        self.trace.append("seal-and-dispatch")
        self.stmt(body(self.p.dtor))
        require(self.returned in (None,VOID) and not any(a.live for a in self.heap.values()),
                "destructor does not discharge complete package")
        oblige(self.releases==release_order and self.recovered is not None,
                "destructor release sequence or enclosing-object recovery mismatch")
        layout = " ".join(s[k] for k in ("interface","concrete","projection","destructor"))
        actual_member = (s["projection"],s["destructor_member"])
        installed_id = fields[actual_member][1]
        installed_fn = next(f["name"] for fs in self.p.functions.values() for f in fs if f["id"]==installed_id)
        installed = " ".join((s["interface"],s["concrete"],actual_member[0],installed_fn))
        recovered = " ".join((s["interface"],self.recovered[0],s["projection"],self.recovered[1]))
        certificate = ["layout "+layout,"installed "+installed,"recovered "+recovered]
        for op,events in (("owns",release_order),("release",self.releases)):
            certificate.extend(op+" "+" ".join(e[k] for k in ("base","allocator","size")) for e in events)
        return {"outcome":"package","trace":self.trace,"effects":self.events,**invariant},release_order,"\n".join(certificate)+"\n"


def verify(ast, overlay, method=None):
    p = Profile(ast,overlay)
    # Audit every selected body, even dead branches. All modeled casts/operators
    # are checked on execution; declarations with implicit effects are forbidden.
    kinds = {"CompoundStmt","ReturnStmt","IfStmt","DeclStmt","VarDecl","CallExpr","DeclRefExpr",
             "MemberExpr","ImplicitCastExpr","CStyleCastExpr","ParenExpr","UnaryOperator",
             "BinaryOperator","IntegerLiteral","UnaryExprOrTypeTraitExpr"}
    for f in (p.factory,p.dtor,p.validator):
        for n in walk(body(f)):
            k = n["kind"]
            if k == "CallExpr":
                ref = direct(kids(n)[0])
                allowed = {overlay["allocator_validation"],overlay["allocate"],overlay["release"]} if f is p.factory else {overlay["release"]} if f is p.dtor else set()
                require(ref["name"] in allowed, "unsupported reachable or unreachable call "+ref["name"])
            if k == "UnaryOperator":
                require(n["opcode"] in ("!","&"), "unmodeled unary expression")
            if k == "BinaryOperator":
                require(n["opcode"] in ("=",">","&&"), "unmodeled binary expression")
            if k == "VarDecl":
                require("storageClass" not in n and "tls" not in n, "nonautomatic local")
            if k == "UnaryExprOrTypeTraitExpr":
                require(n.get("name")=="sizeof" and not kids(n) and "argType" in n,
                        "expression or variably modified sizeof")
            require(n["kind"] in kinds,"unsupported AST node "+n["kind"])
            require(not any(q in typ(n).split() for q in ("volatile","_Atomic")),"unsupported qualified access")
    paths,certificates,orders = [],[],[]
    work = [()]
    while work:
        choices = work.pop()
        require(len(choices)<=14,"path bound exceeded")
        try:
            path,order,certificate = Run(p,choices).execute(method)
        except Choice:
            work.extend((choices+(True,),choices+(False,)))
            continue
        paths.append(path)
        if certificate:
            certificates.append(certificate)
            orders.append(order)
    post_checks = []
    if method:
        work = [()]
        while work:
            choices = work.pop()
            require(len(choices) <= 14, "post-method destructor path budget exceeded")
            try:
                _,_,cert = Run(p,choices).execute(method,after_method=True)
            except Choice:
                work.extend((choices+(True,),choices+(False,)))
                continue
            if cert:
                post_checks.append(cert)
    require(certificates and any(x["outcome"]=="null" for x in paths), "vacuous factory or destructor")
    return dict(factory=overlay["factory"], interface=overlay["interface"], concrete=overlay["concrete"],
                implementation_destructor=overlay["destructor"], projection=overlay["projection"],
                destructor_member=overlay["destructor_member"], release_order=orders,
                paths=paths,package_checks=certificates, **({"post_method_checks":post_checks} if method else {}))
