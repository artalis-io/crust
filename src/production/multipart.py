"""Conditional destruction judgment over independent nullable owned fields.

Entry supplies a closed inventory, a proven first-member origin and no loans.
The interpreter enumerates pointer presence and retains symbolic allocation sizes.
"""
import argparse
from itertools import product
import json
from pathlib import Path
import re
import subprocess

from translation import Translation, sha
from verify import ObligationFailure, body, direct, kids, one, parameters, require, oblige, typ, walk


def ident(value):
    return isinstance(value, str) and re.fullmatch(r"[A-Za-z_]\w*", value)


def record(top, name):
    aliases = [n for n in top if n.get("kind") == "TypedefDecl" and n.get("name") == name]
    require(len(aliases) == 1, "ambiguous record typedef")
    t = one(aliases[0])
    require(t["kind"] == "RecordType" and typ(aliases[0]) == "struct "+name, "expected ordinary named record")
    ids = {t["decl"]["id"]}
    for n in top:
        if n.get("previousDecl") in ids:
            ids.add(n["id"])
    defs = [n for n in top if n.get("id") in ids and n.get("completeDefinition")]
    require(len(defs) == 1 and defs[0]["tagUsed"] == "struct", "missing complete struct")
    return defs[0]


class Contract:
    def __init__(self, ast, spec):
        self.spec = spec
        names = {"destructor","concrete","interface","projection","allocator_type","allocator_field","release"}
        require(set(spec) == names | {"slots","clear_helpers","nonowning_fields"} and
                all(ident(spec[k]) for k in names), "invalid destruction contract")
        slots = spec["slots"]
        require(isinstance(slots,list) and 1 <= len(slots) <= 8, "owner slot budget")
        self.slots = {}
        for slot in slots:
            require(set(slot) == {"owner","size","add"} and ident(slot["owner"]) and ident(slot["size"])
                    and type(slot["add"]) is int and 0 <= slot["add"] <= 255, "unsupported slot extent")
            self.slots[slot["owner"]] = (slot["size"],slot["add"])
        require(len(self.slots) == len(slots) == len({size for size,_ in self.slots.values()}),
                "overlapping ownership or metadata slots")
        self.top = kids(ast)
        self.concrete = spec["concrete"]
        decl = record(self.top,self.concrete)
        fields = kids(decl)
        require(all(f["kind"]=="FieldDecl" and not f.get("isBitfield") and
                    not any(n["kind"].endswith("Attr") for n in kids(f)) for f in fields),
                "unsupported attributed or overlapping record layout")
        self.fields = {f["id"]:f["name"] for f in fields}
        types = {f["name"]:typ(f) for f in fields}
        require(fields[0]["name"] == spec["projection"] and typ(fields[0]) == spec["interface"] and
                types.get(spec["allocator_field"]) == spec["allocator_type"]+" *", "package origin or domain type")
        for owner,(size,_) in self.slots.items():
            require(types.get(owner) == "char *" and types.get(size) == "size_t", "invalid typed ownership slot")
        frame = spec["nonowning_fields"]
        require(isinstance(frame,list) and len(set(frame)) == len(frame) and all(ident(x) for x in frame) and
                not set(frame) & (set(self.slots) | {spec["allocator_field"]}), "overlapping ownership and frame")
        ptr_fields = {name for name,ty in types.items() if "*" in ty}
        require(ptr_fields == set(self.slots) | set(frame) | {spec["allocator_field"]},
                "unclassified or missing immediate pointer field")
        size_alias = [n for n in self.top if n["kind"] == "TypedefDecl" and n.get("name") == "size_t"]
        require(len(size_alias) == 1 and one(size_alias[0])["kind"] == "BuiltinType" and
                typ(size_alias[0]) in ("unsigned long","unsigned long long","unsigned int"), "native size_t required")
        helpers = spec["clear_helpers"]
        require(isinstance(helpers,list) and all(ident(h) for h in helpers) and
                len(set([spec["release"],spec["destructor"],*helpers])) == 2 + len(helpers), "invalid helper roles")
        domain = spec["allocator_type"]+" *"
        self.release = self.function(spec["release"],f"void ({domain}, void *, size_t)",False)
        self.destructor = self.function(spec["destructor"],f"void ({spec['interface']} *)",True)
        self.helpers = {}
        for name in helpers:
            h = self.function(name,f"void ({domain}, char **, size_t *)",True)
            self.helpers[h["id"]] = h
        for f in [self.destructor,*self.helpers.values()]:
            allowed = {self.release["id"]}
            if f is self.destructor:
                allowed.update(self.helpers)
            for n in walk(body(f)):
                if n["kind"] == "CallExpr":
                    require(direct(kids(n)[0])["id"] in allowed,"unknown or recursive cleanup call")
                if n["kind"] == "UnaryOperator":
                    require(n["opcode"] in ("*","&"),"unsupported unary operator")
                if n["kind"] == "BinaryOperator":
                    require(n["opcode"] in ("=","+"),"unsupported binary operator")

    def function(self,name,sig,internal):
        decls = [n for n in self.top if n["kind"] == "FunctionDecl" and n["name"] == name]
        require(len(decls) == 1, "expected one declaration of "+name)
        f = decls[0]
        require(typ(f) == sig and (body(f) is not None) == internal and
                f.get("storageClass","extern") == ("static" if internal else "extern") and
                all(k["kind"] in ("ParmVarDecl","CompoundStmt") for k in kids(f))
                and all(not kids(p) for p in parameters(f)), "unmodeled function declaration: "+name)
        if not internal:
            require(f.get("mangledName") in (name,"_"+name), "unmodeled external linkage")
        else:
            for n in walk(body(f)):
                require(n["kind"] in {"CompoundStmt","DeclStmt","VarDecl","IfStmt","CallExpr","MemberExpr",
                        "ImplicitCastExpr","CStyleCastExpr","IntegerLiteral","BinaryOperator","UnaryOperator",
                        "DeclRefExpr","ParenExpr","UnaryExprOrTypeTraitExpr"} and
                        not any(q in typ(n).split() for q in ("volatile","_Atomic")), "unsupported destruction syntax")
        return f


PARENT = ("parent",)
VIEW = ("interface",)
DOMAIN = ("allocator",)
NULL = ("null",)
ZERO = ("number",0)
PARENT_SIZE = ("parent_size",)


class Destruction:
    def __init__(self, c, present):
        self.c = c
        self.parent = True
        self.f = {c.spec["allocator_field"]: DOMAIN}
        self.live = {}
        self.released = []
        for owner,(size,add) in c.slots.items():
            self.f[size] = ("extent",size,0) if owner in present else ("uninitialized",)
            self.f[owner] = ("base",owner) if owner in present else NULL
            if owner in present:
                self.live[owner] = ("extent",size,add)

    def ref(self,n,env):
        if n["kind"] == "ParenExpr":
            return self.ref(one(n),env)
        if n["kind"] == "MemberExpr":
            require(n.get("isArrow") and n.get("referencedMemberDecl") in self.c.fields and
                    self.value(one(n),env) == PARENT and self.parent, "invalid concrete projection")
            field = self.c.fields[n["referencedMemberDecl"]]
            require(field in self.f, "access to framed field")
            return field
        if n["kind"] == "UnaryOperator" and n.get("opcode") == "*":
            address = self.value(one(n),env)
            require(address[0] == "address" and self.parent,"invalid field address")
            return address[1]
        raise ValueError("unsupported field place")

    def value(self,n,env):
        k = n["kind"]
        if k == "DeclRefExpr":
            binding = n["referencedDecl"]["id"]
            require(binding in env, "unknown binding")
            value = env[binding]
            if value in (VIEW,PARENT) or value[0] == "address":
                oblige(self.parent,"read after destruction of the enclosing allocation")
            return value
        if k == "ParenExpr":
            return self.value(one(n),env)
        if k == "IntegerLiteral":
            value = int(n["value"])
            require(typ(n) == "int" and 0 <= value <= 255, "unsupported constant")
            return ("number",value)
        if k == "UnaryOperator" and n.get("opcode") == "&":
            return ("address",self.ref(one(n),env))
        if k in ("MemberExpr","UnaryOperator"):
            val = self.f[self.ref(n,env)]
            oblige(val[0] != "uninitialized","read of absent slot metadata before initialization")
            oblige(val[0] != "base" or val[1] in self.live, "read of consumed allocation identity")
            return val
        if k in ("ImplicitCastExpr","CStyleCastExpr"):
            arg = one(n)
            v = self.value(arg,env)
            cast = n["castKind"]
            if k == "ImplicitCastExpr" and cast == "LValueToRValue":
                return v
            if cast == "NullToPointer" and v in (ZERO,NULL):
                return NULL
            if k == "ImplicitCastExpr" and cast == "IntegralCast" and typ(n) == "size_t" and v[0] == "number":
                return v
            if cast == "BitCast":
                if k == "CStyleCastExpr" and v == VIEW and typ(arg) == self.c.spec["interface"]+" *" and typ(n) == self.c.concrete+" *":
                    return PARENT
                if k == "ImplicitCastExpr" and typ(n) == "void *" and v[0] in ("base","parent","null"):
                    return v
            raise ValueError("unsupported destructor conversion")
        if k == "UnaryExprOrTypeTraitExpr":
            arg = one(n)
            while arg["kind"] == "ParenExpr":
                arg = one(arg)
            require(n.get("name") == "sizeof" and arg["kind"] == "UnaryOperator" and arg["opcode"] == "*" and
                    typ(arg) == self.c.concrete and self.value(one(arg),env) == PARENT,"expected enclosing sizeof")
            return PARENT_SIZE
        if k == "BinaryOperator" and n["opcode"] == "+" and typ(n) == "size_t":
            a,b = (self.value(v,env) for v in kids(n))
            require(a[0] == "extent" and b[0] == "number", "unsupported release extent expression")
            return ("extent",a[1],a[2]+b[1])
        raise ValueError("unsupported destructor operand: "+k)

    def stmt(self,n,env,allow_helpers):
        k = n["kind"]
        if k == "CompoundStmt":
            for st in kids(n):
                self.stmt(st,env,allow_helpers)
        elif k == "DeclStmt":
            var = one(n)
            require(var["kind"] == "VarDecl" and not var.get("storageClass") and not var.get("tls") and
                    typ(var) == self.c.concrete+" *" and self.value(one(var),env) == PARENT, "invalid recovered local")
            env[var["id"]] = PARENT
        elif k == "IfStmt":
            arms = kids(n)
            require(len(arms) in (2,3),"unsupported branch")
            test = self.value(arms[0],env)
            require(test == NULL or test[0] == "base", "branch must test a nullable owned slot")
            if test != NULL:
                self.stmt(arms[1],env,allow_helpers)
            elif len(arms) == 3:
                self.stmt(arms[2],env,allow_helpers)
        elif k == "BinaryOperator" and n["opcode"] == "=":
            lhs,rhs = kids(n)
            key = self.ref(lhs,env)
            v = self.value(rhs,env)
            if key in self.c.slots:
                require(v == NULL, "reset must write a null pointer")
                oblige(key not in self.live, "reset would discard a live owner")
            else:
                require(key in {size for size,_ in self.c.slots.values()} and v == ZERO, "invalid scalar reset")
            self.f[key] = v
        elif k == "CallExpr":
            fn,*args = kids(n)
            target = direct(fn)["id"]
            vals = [self.value(a,env) for a in args]
            if target == self.c.release["id"]:
                domain,base,size = vals
                oblige(domain == DOMAIN and self.parent,"release without live allocator provenance")
                if base == PARENT:
                    oblige(size == PARENT_SIZE and not self.live,"wrong parent extent or outstanding child")
                    self.parent = False
                    self.released.append("$parent")
                else:
                    oblige(base[0] == "base" and self.live.get(base[1]) == size,"invalid child base or release extent")
                    del self.live[base[1]]
                    self.released.append(base[1])
            else:
                require(allow_helpers and target in self.c.helpers, "unknown or recursive cleanup call")
                domain,owner,size = vals
                require(domain == DOMAIN and owner[0] == size[0] == "address" and
                        owner[1] in self.c.slots and self.c.slots[owner[1]][0] == size[1],
                        "helper requires matching owner and extent places")
                f = self.c.helpers[target]
                bindings = dict(zip((p["id"] for p in parameters(f)),vals))
                self.stmt(body(f),bindings,False)
                oblige(self.f[owner[1]] == NULL and self.f[size[1]] == ZERO,"helper failed to restore empty slot")
        else:
            raise ValueError("unsupported destructor statement: "+k)


def verify_destructor(ast,spec):
    c = Contract(ast,spec)
    cases = []
    for mask in product((False,True),repeat=len(c.slots)):
        present = [name for name,bit in zip(c.slots,mask) if bit]
        execution = Destruction(c,present)
        execution.stmt(body(c.destructor),{parameters(c.destructor)[0]["id"]:VIEW},True)
        oblige(not execution.parent and not execution.live,"normal return leaves resource obligations")
        cases.append({"present":present,"releases":execution.released})
    return {"status":"verified_with_trust","scope":"destructor from a closed exclusive package",
            "destructor":spec["destructor"],"checked_helpers":spec["clear_helpers"],"contract":spec,"cases":cases,
            "assumptions":["The incoming interface is the designated first member of its live, aligned concrete parent.",
            "There are no outstanding loans or external callbacks. Every owned allocation is listed. Other fields hold no ownership obligations.",
            "Nullable slots are initialized to null or distinct live allocation bases from the indicated live allocator. Each active allocation has exactly its slot's symbolic extent, including a representable bias.",
            "The named release primitive reclaims the given live base with its matching allocator and extent, without retaining aliases, reentry or nonlocal exit."]}


def main():
    parser = argparse.ArgumentParser(description=__doc__)
    for key in ("clang","audit","source","overlay"):
        parser.add_argument("--"+key,required=True)
    parser.add_argument("-I",action="append",default=[])
    parser.add_argument("--headers",action="append",default=[])
    parser.add_argument("--system",action="append",default=[])
    args = parser.parse_args()
    try:
        raw = Path(args.overlay).read_bytes()
        require(len(raw) <= 16384,"oversized overlay")
        spec = json.loads(raw)
        selected = [spec["destructor"],spec["release"],*spec["clear_helpers"]]
        tx = Translation(args.clang,[args.source],args.I,args.headers,args.system)
        try:
            ast,deps = tx.parse(args.source,args.audit,selected)
            report = verify_destructor(ast,spec)
            report.update(dependencies=deps,configuration=tx.profile,overlay_sha256=sha(raw),audit=tx.audit_events)
        finally:
            tx.close()
    except ObligationFailure as exc:
        print(json.dumps({"status":"rejected","diagnostic":"CR853","reason":str(exc)}))
        return 1
    except (ValueError,TypeError,KeyError,IndexError,OSError,RecursionError,subprocess.SubprocessError) as exc:
        print(json.dumps({"status":"unsupported","diagnostic":"CR850","reason":str(exc)}))
        return 1
    print(json.dumps(report,sort_keys=True,indent=2))
    return 0


if __name__ == "__main__":
    raise SystemExit(main())
