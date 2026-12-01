"""Exclusive package openings with an initialized prefix and an exact child extent.

Scalar proofs use integer affine inequalities. Each branch retains its own
allocation identity, extent and initialized prefix. Every normal exit must close.
"""
from copy import deepcopy
from dataclasses import dataclass
from functools import reduce
from math import gcd

from verify import Profile, Rejected, body, direct, kids, oblige, one, parameters, require, typ, walk


@dataclass(frozen=True)
class Linear:
    # Entry variables are initialized length, capacity, limit and input length.
    v: tuple

    def __add__(self, other):
        return Linear(tuple(a+b for a,b in zip(self.v,other.v)))

    def times(self, factor):
        return Linear(tuple(factor*a for a in self.v))

    def __sub__(self, other):
        return self + other.times(-1)

    def constant(self):
        require(not any(self.v[:-1]), "nonconstant factor or divisor")
        return self.v[-1]


def literal(n):
    return Linear((0,0,0,0,n))


USED, CAP, LIMIT, COUNT = [Linear(tuple(int(j == i) for j in range(5))) for i in range(4)]
ZERO, ONE = literal(0), literal(1)


def possible(constraints):
    """Eliminate variables in sums >= 0. An empty relaxation implies infeasibility."""
    rows = {c.v for c in constraints}
    if not rows:
        return True
    dimensions = {len(row) for row in rows}
    require(len(dimensions) == 1, "mixed affine coordinate dimensions")
    for i in range(dimensions.pop()-1):
        pos = [r for r in rows if r[i] > 0]
        neg = [r for r in rows if r[i] < 0]
        rows = {r for r in rows if r[i] == 0}
        require(len(pos)*len(neg) < 10000, "affine proof budget")
        for a in pos:
            for b in neg:
                raw = tuple(-b[i]*x+a[i]*y for x,y in zip(a,b))
                scale = reduce(gcd,raw[:-1],0)
                if scale:
                    # ax + k >= 0 for integral x permits flooring k/scale.
                    raw = tuple(x//scale for x in raw)
                rows.add(raw)
        if any(not any(r[:-1]) and r[-1] < 0 for r in rows):
            return False
    return all(r[-1] >= 0 for r in rows)


@dataclass
class Opening:
    facts: list
    place: dict
    base: str = "entry-child"
    extent: Linear = CAP
    prefix: Linear = USED
    replacements: int = 0
    copied: bool = False

    def entails(self, nonnegative, reason):
        require(not possible(self.facts + [nonnegative.times(-1)-ONE]),
                "unestablished " + reason)

    def assume(self, fact):
        if possible(self.facts + [fact]):
            out = deepcopy(self)
            out.facts.append(fact)
            return [out]
        return []


class Method:
    def __init__(self, ast, overlay, precondition, size_bits):
        self.m = overlay["mutable_method"]
        require(set(self.m) == {"target","member","used","limit","resize"}, "mutable method role schema")
        spec = {k:v for k,v in overlay.items() if k != "mutable_method"}
        self.p = p = Profile(ast,spec)
        self.spec = spec
        self.native = p.size_type
        require(size_bits in (32,64), "unsupported target size_t width")
        self.maximum = literal(2**size_bits-1)
        self.fn = [f for f in p.functions.get(self.m["target"],[]) if body(f) is not None]
        require(len(self.fn)==1, "missing mutable method body")
        self.fn = self.fn[0]
        view = spec["interface"]+" *"
        require(self.fn.get("storageClass")=="static" and typ(self.fn)==f"int ({view}, const char *, size_t)"
                and all(n["kind"] in ("ParmVarDecl","CompoundStmt") for n in kids(self.fn))
                and all(not kids(p) for p in parameters(self.fn)), "mutable method signature")
        iface = {n["name"]:typ(n) for n in p.fields("interface")}
        require(iface.get(self.m["member"])==f"int (*)({view}, const char *, size_t)",
                "mutable method public slot type")
        self.fields = {f["id"]:f["name"] for f in p.fields("concrete")}
        types = {n["name"]:typ(n) for n in p.fields("concrete")}
        self.used,self.cap,self.limit,self.child,self.allocator = (
            self.m["used"],spec["child_size"],self.m["limit"],spec["child"],spec["allocator_field"])
        require(len({self.used,self.cap,self.limit})==3 and types.get(self.used)==types.get(self.limit)=="size_t",
                "invariant scalar fields must be distinct native sizes")
        self.resizers = p.functions.get(self.m["resize"],[])
        require(self.resizers and all(body(f) is None and f.get("storageClass","extern")=="extern" and
                f.get("mangledName") in (self.m["resize"], "_"+self.m["resize"]) and
                typ(f)==f"void *({spec['allocator_type']} *, void *, size_t, size_t)" and
                all(n["kind"]=="ParmVarDecl" and not kids(n) for n in kids(f)) for f in self.resizers),
                "resize declaration requires linked sized primitive")
        self.self_id,self.data_id,self.count_id = [p["id"] for p in parameters(self.fn)]
        self.pre = precondition
        require(precondition in ("unrestricted","positive-limit","representable-append"), "unknown mutable entry contract")
        self.exits = []
        self.visits = 0

    def audit_body(self):
        """Admit operations in the whole definition, including infeasible arms."""
        kinds = {"CompoundStmt","ReturnStmt","IfStmt","DeclStmt","VarDecl","CallExpr",
                 "DeclRefExpr","MemberExpr","ImplicitCastExpr","CStyleCastExpr","ParenExpr",
                 "UnaryOperator","BinaryOperator","CompoundAssignOperator","IntegerLiteral"}
        operators = {"BinaryOperator":{"=","&&",">","<",">=","<=","+","-","*","/"},
                     "CompoundAssignOperator":{"+="}, "UnaryOperator":{"!","-"}}
        resize_ids = {decl["id"] for decl in self.resizers}
        fnbody = body(self.fn)
        locals_ = {n["id"] for n in walk(fnbody) if n["kind"]=="VarDecl"}
        locals_.update(p["id"] for p in parameters(self.fn))
        accessible = {self.child,self.allocator,self.cap,self.used,self.limit}
        builtins = {"__builtin___memcpy_chk","__builtin_object_size"}
        for n in walk(fnbody):
            k = n["kind"]
            require(k in kinds, "unsupported method AST node: "+k)
            require(not any(q in typ(n).split() for q in ("volatile","_Atomic")),
                    "unsupported qualified method access")
            if k in operators:
                require(n["opcode"] in operators[k], "unsupported method operator")
            if k=="VarDecl":
                require(not n.get("storageClass") and not n.get("tls") and
                        typ(n) in ("size_t",self.spec["concrete"]+" *","char *"),
                        "unsupported mutable local")
            if k=="DeclRefExpr":
                decl=n["referencedDecl"]
                require(decl["id"] in locals_ or decl["id"] in resize_ids or
                        (decl["kind"]=="FunctionDecl" and decl["name"] in builtins),
                        "unknown variable, function or escape in method")
            if k=="MemberExpr":
                require(n.get("isArrow") and self.fields.get(n.get("referencedMemberDecl")) in accessible,
                        "method access outside invariant fields")
            if k=="CallExpr":
                fn=kids(n)[0]
                if fn.get("castKind")=="BuiltinFnToFnPtr":
                    decl=one(fn).get("referencedDecl",{})
                    require(decl.get("kind")=="FunctionDecl" and decl.get("name") in builtins,
                            "unsupported method builtin")
                else:
                    require(direct(fn)["id"] in resize_ids,"unsupported method call")
            if k=="CStyleCastExpr":
                require(n.get("castKind")=="BitCast" and typ(n)==self.spec["concrete"]+" *" and
                        typ(one(n))==self.spec["interface"]+" *","unchecked enclosing recovery in method")
            if k=="ImplicitCastExpr":
                require(n.get("castKind") in {"LValueToRValue","IntegralCast","BitCast",
                        "FunctionToPointerDecay","BuiltinFnToFnPtr"}, "unsupported implicit conversion")

    def slot(self, n, s):
        if n["kind"] == "DeclRefExpr":
            key = n["referencedDecl"]["id"]
            require(key in s.place, "unknown variable or escape in method")
            return key
        require(n["kind"]=="MemberExpr" and n.get("isArrow") and
                n.get("referencedMemberDecl") in self.fields and self.value(one(n),s)=="parent",
                "method requires a field of the exclusively opened base")
        key = self.fields[n["referencedMemberDecl"]]
        require(key in s.place, "mutation or access of framed package component")
        return key

    def sized(self, a, s):
        require(isinstance(a,Linear), "expected native unsigned size")
        s.entails(a,"nonnegative size arithmetic")
        s.entails(self.maximum-a,"nonwrapping size arithmetic")
        return a

    def value(self,n,s):
        k = n["kind"]
        if k == "ParenExpr":
            return self.value(one(n),s)
        if k == "ImplicitCastExpr":
            inner = one(n)
            cast = n["castKind"]
            if cast=="LValueToRValue":
                return self.value(inner,s)
            if cast=="IntegralCast" and typ(n) in ("size_t",self.native):
                return self.sized(self.value(inner,s),s)
            if cast=="BitCast" and (typ(inner),typ(n)) in (
                    ("const char *","const void *"),("char *","const void *"),("char *","void *")):
                return self.value(inner,s)
            raise Rejected("unsupported mutable method conversion")
        if k=="CStyleCastExpr":
            require(n.get("castKind")=="BitCast" and typ(n)==self.spec["concrete"]+" *"
                    and self.value(one(n),s)=="interface", "unchecked enclosing recovery in method")
            return "parent"
        if k=="IntegerLiteral":
            require(typ(n) in ("int",self.native,"size_t"), "unsupported integer literal type")
            return literal(int(n["value"]))
        if k in ("MemberExpr","DeclRefExpr"):
            value = s.place[self.slot(n,s)]
            require(value is not None, "uninitialized method place")
            require(not isinstance(value,tuple) or value[0] not in {"base","offset"} or value[1]==s.base,
                    "read of an invalidated child capability")
            return value
        if k=="UnaryOperator" and n["opcode"]=="-" and typ(n)=="int" and one(n)["kind"]=="IntegerLiteral":
            return literal(-int(one(n)["value"]))
        require(k=="BinaryOperator", "unsupported method expression: "+k)
        left,right=kids(n)
        a,b=self.value(left,s),self.value(right,s)
        op=n["opcode"]
        if typ(n)=="char *" and op=="+":
            require(a==("base",s.base) and isinstance(b,Linear), "foreign byte-offset base")
            s.entails(b,"nonnegative offset")
            s.entails(s.extent-b,"offset within child")
            return ("offset",s.base,b)
        require(isinstance(a,Linear) and isinstance(b,Linear) and typ(n) in ("size_t",self.native),
                "unsupported scalar arithmetic type")
        if op=="+": return self.sized(a+b,s)
        if op=="-": return self.sized(a-b,s)
        if op=="*": return self.sized(a.times(b.constant()),s)
        if op=="/":
            divisor=b.constant()
            require(divisor>0,"invalid constant division")
            return self.sized(literal(a.constant()//divisor),s)
        raise Rejected("unsupported scalar operation: "+op)

    def branch(self,n,s):
        if n["kind"]=="ParenExpr":
            return self.branch(one(n),s)
        if n["kind"]=="UnaryOperator" and n["opcode"]=="!":
            v=self.value(one(n),s)
            require(v=="null" or v==("base",s.base), "unsupported pointer null test")
            return ([s],[]) if v=="null" else ([],[s])
        require(n["kind"]=="BinaryOperator","unsupported method condition")
        a,b=kids(n)
        if n["opcode"]=="&&":
            yes,no=self.branch(a,s)
            result=[]
            for each in yes:
                t,f=self.branch(b,each)
                result.extend(t)
                no.extend(f)
            return result,no
        x,y=self.value(a,s),self.value(b,s)
        require(isinstance(x,Linear) and isinstance(y,Linear),"non-scalar comparison")
        op=n["opcode"]
        require(op in ("<",">","<=",">="),"unsupported comparison")
        d=(x-y) if op.startswith(">") else (y-x)
        if op in ("<",">"): d=d-ONE
        return s.assume(d),s.assume(d.times(-1)-ONE)

    def resize(self,n,s):
        if n["kind"]=="ImplicitCastExpr" and n.get("castKind")=="BitCast" and typ(n)=="char *":
            n=one(n)
        require(n["kind"]=="CallExpr" and typ(n)=="void *","expected typed nullable child replacement")
        fn,*args=kids(n)
        require(direct(fn)["id"] in {f["id"] for f in self.resizers} and len(args)==4,
                "unknown resource-transforming primitive")
        alloc,old,old_size,new_size=[self.value(a,s) for a in args]
        oblige(alloc=="allocator" and old==("base",s.base),"resize allocator or base mismatch")
        s.entails(old_size-s.extent,"old size matches extent")
        s.entails(s.extent-old_size,"old size matches extent")
        s.entails(new_size-ONE,"positive replacement size")
        s.entails(new_size-s.prefix,"replacement preserves initialized prefix")
        success=deepcopy(s)
        success.replacements+=1
        success.base="replacement-"+str(success.replacements)
        success.extent=new_size
        return [(s,"null"),(success,("base",success.base))]

    def copy(self,n,s):
        fn,*args=kids(n)
        # The SDK fortification operand is unevaluated and must inspect precisely
        # the same pure destination, mode 0. Other builtin signatures fail closed.
        require(fn.get("castKind")=="BuiltinFnToFnPtr","unsupported byte copy call")
        callee=one(fn)
        require(callee["kind"]=="DeclRefExpr" and callee["referencedDecl"]["name"]=="__builtin___memcpy_chk"
                and len(args)==4,"expected checked byte-copy intrinsic")
        dest,source,count,limit=args
        p=self.value(dest,s)
        require(isinstance(p,tuple) and p[:2]==("offset",s.base) and self.value(source,s)=="input",
                "copy requires exclusive child and separate input span")
        off=p[2]
        nbytes=self.value(count,s)
        require(nbytes==COUNT and not s.copied,"contract requires one transfer of the input span")
        require(limit["kind"]=="CallExpr" and len(kids(limit))==3,"unsupported fortification extent")
        f,obj,mode=kids(limit)
        require(f.get("castKind")=="BuiltinFnToFnPtr" and one(f)["kind"]=="DeclRefExpr" and
                one(f)["referencedDecl"]["name"]=="__builtin_object_size" and self.value(obj,s)==p and
                self.value(mode,s)==ZERO,"unsupported object extent or side effects")
        s.entails(s.extent-off-nbytes,"destination byte range fits live extent")
        s.entails(off-s.prefix,"append starts at initialized frontier")
        s.entails(s.prefix-off,"append starts at initialized frontier")
        s.prefix=off+nbytes
        s.copied=True

    def close(self,s,ret):
        require(ret in (ZERO,literal(-1)), "unsupported method result")
        oblige(s.place[self.child]==("base",s.base) and s.place[self.allocator]=="allocator",
               "method failed to restore unique child and allocator")
        c=s.place[self.cap]
        u=s.place[self.used]
        require(isinstance(c,Linear) and isinstance(u,Linear) and s.place[self.limit]==LIMIT,
                "method changed invariant field type or framed limit")
        for obligation in [s.extent-c,c-s.extent,s.prefix-u,u,s.extent-u]:
            s.entails(obligation,"package extent or initialized prefix on method exit")
        for bounded in s.assume(LIMIT-ONE):
            bounded.entails(LIMIT-c,"positive configured limit bounds capacity")
        if self.pre == "representable-append":
            s.entails(USED + COUNT - u, "public byte budget on return")
        if ret==ZERO:
            require(s.copied,"success requires appending the input")
            s.entails(u-USED-COUNT,"successful final length")
            s.entails(USED+COUNT-u,"successful final length")
        self.exits.append({
            "return": ret.constant(),
            "child_replacements": s.replacements,
            "input_appended": s.copied,
            "invariant_closed": True,
            "owned_base": s.base,
            "extent_coefficients": list(c.v),
            "used_coefficients": list(u.v),
            "initialized_prefix_coefficients": list(s.prefix.v),
        })

    def stmt(self,n,s):
        self.visits+=1
        require(self.visits<4096,"method proof budget")
        k=n["kind"]
        if k=="CompoundStmt":
            states=[s]
            for child in kids(n):
                states=[out for st in states for out in self.stmt(child,st)]
            return states
        if k=="IfStmt":
            require(len(kids(n)) in (2,3), "unexpected condition effects")
            cond,then,*otherwise=kids(n)
            yes,no=self.branch(cond,s)
            taken=[v for st in yes for v in self.stmt(then,st)]
            return taken+([v for st in no for v in self.stmt(otherwise[0],st)] if otherwise else no)
        if k=="ReturnStmt":
            self.close(s,self.value(one(n),s))
            return []
        if k=="DeclStmt":
            d=one(n)
            require(d["kind"]=="VarDecl" and d.get("storageClass","auto")=="auto" and
                    typ(d) in ("size_t",self.spec["concrete"]+" *","char *") and len(kids(d))<=1,
                    "unsupported mutable local")
            if typ(d)=="char *":
                outcomes=self.resize(one(d),s)
                for st,result in outcomes: st.place[d["id"]]=result
                return [st for st,_ in outcomes]
            s.place[d["id"]]=self.value(one(d),s) if kids(d) else None
        elif k=="CallExpr":
            self.copy(n,s)
        elif k in ("BinaryOperator","CompoundAssignOperator") and n["opcode"] in ("=","+="):
            dest,source=kids(n)
            key=self.slot(dest,s)
            require(key not in (self.data_id,self.self_id,self.count_id,self.allocator,self.limit),
                    "mutation of framed method binding")
            v=self.value(source,s)
            if n["opcode"]=="+=":
                require(typ(dest)=="size_t" and isinstance(v,Linear) and isinstance(s.place[key],Linear),
                        "unsupported compound assignment")
                v=self.sized(s.place[key]+v,s)
            s.place[key]=v
        else:
            raise Rejected("unsupported exclusive method statement: "+k)
        return [s]

    def check(self):
        self.audit_body()
        place={self.self_id:"interface",self.count_id:COUNT,self.data_id:"input",
               self.used:USED,self.cap:CAP,self.limit:LIMIT,self.allocator:"allocator",
               self.child:("base","entry-child")}
        facts=[USED,CAP-ONE,CAP-USED,LIMIT,COUNT]
        facts+=[self.maximum-v for v in (USED,CAP,LIMIT,COUNT)]
        if self.pre == "representable-append":
            facts.append(self.maximum - USED - COUNT)
        bounded=Opening(facts+[LIMIT-ONE,LIMIT-CAP],place.copy())
        states=[bounded]
        if self.pre != "positive-limit":
            states.append(Opening(facts+[ZERO-LIMIT],place.copy()))
        for s in states:
            require(not self.stmt(body(self.fn),s),"method exits without closing invariant")
        require(self.exits,"no certified method exit")
        return {"status":"verified_with_trust","target":self.m["target"],"member":self.m["member"],
                "precondition":self.pre,"exits":self.exits,
                "coefficient_basis":["entry_used","entry_capacity","entry_limit","input_length","constant"],
                "assumptions":["input is a valid readable span of count bytes, disjoint from package and allocator storage, throughout call",
                  "positive-size resize failure retains old allocation; success replaces it, preserves its initialized prefix, and cannot reenter",
                  "SDK checked memcpy and object-size builtins obey the pinned Clang target semantics on normal return"]}


def check_method(ast, overlay, precondition, *, size_bits):
    return Method(ast,overlay,precondition,size_bits).check()
