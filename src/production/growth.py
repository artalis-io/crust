"""Symbolic reserve-helper verification for a nullable owned byte slot and sized hook."""
import argparse
from dataclasses import dataclass
import json
import re
import subprocess
from pathlib import Path
from method import Linear, possible
from translation import Translation, sha
from verify import body, direct, kids, one, parameters, require, typ, walk


def imm(n):
    return Linear((0,0,0,0,0,n))


USED, ADD, CAP, LIMIT, INDUCTION = [Linear(tuple(int(i==j) for i in range(6))) for j in range(5)]
Z, ONE = imm(0),imm(1)
NULL, DOMAIN, BUFFER, SIZE = "null","allocator","*buffer","*capacity"


@dataclass
class State:
    env: dict
    facts: list
    owned: str
    extent: Linear
    replaced: bool = False
    flow: str = "next"

    def copy(self):
        return State(self.env.copy(),self.facts.copy(),self.owned,self.extent,self.replaced,self.flow)

    def prove(self, term, reason):
        require(isinstance(term,Linear) and not possible(self.facts+[Z-term-ONE]),reason)

    def assuming(self,*facts):
        if not possible(self.facts+list(facts)):
            return []
        new=self.copy()
        new.facts.extend(facts)
        return [new]


def target_size_type(tx):
    macros=subprocess.check_output([*tx.compile_args(),"-dM","-E","-"],input="",text=True,
                                   cwd=tx.work,env=tx.env,timeout=10)
    m=re.search(r"^#define __SIZE_TYPE__ (.+)$",macros,re.MULTILINE)
    require(m is not None,"missing native size type")
    tokens=sorted(m[1].split())
    for name in ("unsigned int","unsigned long","unsigned long long"):
        words=name.split()
        if tokens==sorted(words) or ("long" in words and tokens==sorted([*words,"int"])):
            return name
    raise ValueError("unsupported compiler size type")


class Reserve:
    def __init__(self,ast,role,width,native):
        require(set(role)=={"allocator","helper","resize"} and role["helper"]!=role["resize"],"bad reserve schema")
        require(width in (32,64),"unsupported target size")
        self.maximum=imm((1<<width)-1)
        fs=[f for f in kids(ast) if f["kind"]=="FunctionDecl"]
        self.fn,=[f for f in fs if f["name"]==role["helper"]]
        r,=[f for f in fs if f["name"]==role["resize"]]
        self.resize=r["id"]
        self.resize_name=r["name"]
        domain=role["allocator"]+" *"
        require(self.fn.get("storageClass")=="static" and body(self.fn) and
                typ(self.fn)==f"int ({domain}, char **, size_t *, size_t, size_t, size_t)",
                "incompatible reserve helper")
        require(typ(r)==f"void *({domain}, void *, size_t, size_t)" and body(r) is None and
                r.get("storageClass","extern")=="extern" and r.get("mangledName") in (r["name"],"_"+r["name"]) and
                all(x["kind"]=="ParmVarDecl" and not kids(x) for x in kids(r)), "invalid resize declaration")
        aliases=[d for d in kids(ast) if d.get("name")=="size_t" and d["kind"]=="TypedefDecl"]
        require(len(aliases)==1 and one(aliases[0])["kind"]=="BuiltinType","native size_t required")
        self.native=typ(aliases[0])
        require(self.native==native,"declared size_t does not match the driver size type")
        self.ps=[p["id"] for p in parameters(self.fn)]
        self.exits=[]
        self.loop_proofs=0
        self.steps=0

    def place(self,n):
        if n["kind"]=="DeclRefExpr":
            return n["referencedDecl"]["id"]
        require(n.get("opcode")=="*" and n["kind"]=="UnaryOperator","invalid place")
        p=one(n)
        require(p.get("castKind")=="LValueToRValue" and one(p)["kind"]=="DeclRefExpr","unknown slot address")
        idx=one(p)["referencedDecl"]["id"]
        require(idx in self.ps[1:3],"unknown slot provenance")
        return BUFFER if idx==self.ps[1] else SIZE

    def value(self,n,s):
        k=n["kind"]
        if k=="ParenExpr":
            return self.value(one(n),s)
        if k=="ImplicitCastExpr":
            src=one(n)
            cast=n["castKind"]
            if cast=="LValueToRValue":
                return self.value(src,s)
            if cast=="BitCast" and typ(n)=="void *" and typ(src)=="char *":
                return self.value(src,s)
            require(cast=="IntegralCast" and typ(n) in ("size_t",self.native) and src["kind"]=="IntegerLiteral",
                    "unsupported scalar conversion")
            v=self.value(src,s)
            require(0<=v.constant()<=self.maximum.constant(),"literal conversion changes value")
            return v
        if k=="IntegerLiteral":
            require(typ(n) in ("size_t",self.native,"int"),"unsupported literal type")
            return imm(int(n["value"]))
        if k=="UnaryOperator" and n.get("opcode")=="-":
            require(typ(n)=="int" and one(n)["kind"]=="IntegerLiteral" and int(one(n)["value"])==1,
                    "unmodeled negation")
            return imm(-1)
        if k=="DeclRefExpr" or k=="UnaryOperator":
            key=self.place(n)
            require(key in s.env,"unknown value")
            v=s.env[key]
            require(v not in ("entry","new") or s.owned==v,"stale allocation binding")
            return v
        require(k=="BinaryOperator" and typ(n) in ("size_t",self.native),"unsupported arithmetic")
        a,b=[self.value(x,s) for x in kids(n)]
        require(isinstance(a,Linear) and isinstance(b,Linear),"non-scalar arithmetic")
        op=n["opcode"]
        if op=="+":
            v=a+b
        elif op=="-":
            v=a-b
        else:
            require(op=="/" and b.constant()>0,"unsupported reserve arithmetic")
            v=imm(a.constant()//b.constant())
        s.prove(v,"subtraction underflows")
        s.prove(self.maximum-v,"addition overflows")
        return v

    def split(self,n,s):
        op=n.get("opcode")
        if op=="!":
            v=self.value(one(n),s)
            require(v in (NULL,s.owned),"invalid null test")
            return ([s],[]) if v==NULL else ([],[s])
        require(n["kind"]=="BinaryOperator","unsupported condition")
        a,b=kids(n)
        if op=="&&":
            yes,no=self.split(a,s)
            out=[]
            for p in yes:
                t,f=self.split(b,p)
                out+=t
                no+=f
            return out,no
        a,b=self.value(a,s),self.value(b,s)
        require(isinstance(a,Linear) and isinstance(b,Linear),"non-scalar comparison")
        d=a-b
        if op=="==":
            return s.assuming(d,Z-d),s.assuming(d-ONE)+s.assuming(Z-d-ONE)
        require(op in (">","<=", "<",">="),"unsupported comparison")
        if op in ("<","<="):
            d=Z-d
        if op in ("<",">"):
            d=d-ONE
        return s.assuming(d),s.assuming(Z-d-ONE)

    def resize_call(self,n,s):
        require(not s.replaced and n.get("castKind")=="BitCast" and typ(n)=="char *","expected typed resize")
        call=one(n)
        require(call["kind"]=="CallExpr" and typ(call)=="void *","unexpected child initialization")
        fn,*args=kids(call)
        require(direct(fn)["id"]==self.resize and len(args)==4,"unknown primitive")
        allocator,base,old,new=[self.value(a,s) for a in args]
        require(allocator==DOMAIN and base==s.owned,"wrong allocator or old base")
        s.prove(old-s.extent,"old extent mismatch")
        s.prove(s.extent-old,"old extent mismatch")
        s.prove(new-ONE,"zero-size replacement")
        s.prove(new-CAP,"resize discards previously available bytes")
        ok=s.copy()
        ok.owned="new"
        ok.extent=new
        ok.replaced=True
        return [(s,NULL),(ok,"new")]

    def stmt(self,n,s):
        self.steps+=1
        require(self.steps<4096,"reserve proof budget")
        k=n["kind"]
        if k=="CompoundStmt":
            states=[s]
            for op in kids(n):
                states=[p for st in states for p in (self.stmt(op,st) if st.flow=="next" else [st])]
            return states
        if k=="IfStmt":
            cond,t,*f=kids(n)
            require(len(f)<=1,"unexpected branch")
            yes,no=self.split(cond,s)
            return [p for st in yes for p in self.stmt(t,st)]+[p for st in no for p in (self.stmt(f[0],st) if f else [st])]
        if k=="WhileStmt":
            cond,loop=kids(n)
            writes=[self.place(kids(v)[0]) for v in walk(loop)
                    if v["kind"] in ("CompoundAssignOperator","BinaryOperator") and v.get("opcode") in ("=","*=")]
            require(writes and len(set(writes))==1 and all(x["kind"] not in
                    ("DeclStmt","CallExpr","ReturnStmt","WhileStmt") for x in walk(loop)),"unsupported loop frame")
            key=writes[0]
            require(key in s.env and key not in [*self.ps,SIZE,BUFFER] and isinstance(s.env[key],Linear),
                    "loop must update one local size")
            s.prove(s.env[key]-ONE,"positive induction entry required")
            # Generalize the current local, keeping all facts about immutable
            # entry values. Check one arbitrary iteration and both exit edges.
            st=s.copy()
            st.env[key]=INDUCTION
            st.facts.extend((INDUCTION-ONE,self.maximum-INDUCTION))
            go,exits=self.split(cond,st)
            for state in go:
                for p in self.stmt(loop,state):
                    if p.flow=="break":
                        p.flow="next"
                        exits.append(p)
                    else:
                        require(p.flow=="next","unsupported loop flow")
                        value=p.env[key]
                        p.prove(value-INDUCTION-ONE,"loop variant fails to decrease")
                        p.prove(self.maximum-value,"loop bound not preserved")
            self.loop_proofs+=1
            return exits
        if k=="BreakStmt":
            s.flow="break"
        elif k=="DeclStmt":
            v=one(n)
            require(v["kind"]=="VarDecl" and v.get("storageClass","auto")=="auto" and not v.get("tls"),
                    "expected initialized local")
            if typ(v)=="char *":
                pairs=self.resize_call(one(v),s)
                for st,value in pairs:
                    st.env[v["id"]]=value
                return [st for st,value in pairs]
            require(typ(v)=="size_t","unsupported local type")
            s.env[v["id"]]=self.value(one(v),s)
        elif k in ("BinaryOperator","CompoundAssignOperator"):
            l,r=kids(n)
            key=self.place(l)
            require(key in s.env and key not in self.ps,"write outside reserve frame")
            value=self.value(r,s)
            if n["opcode"]=="*=":
                require(typ(l)=="size_t" and isinstance(s.env[key],Linear),"invalid induction multiplication")
                value=s.env[key].times(value.constant())
                s.prove(value,"negative product")
                s.prove(self.maximum-value,"product overflows")
            else:
                require(n["opcode"]=="=","unmodeled assignment")
            require(type(value) is type(s.env[key]),"incompatible slot value")
            s.env[key]=value
        elif k=="ReturnStmt":
            ret=self.value(one(n),s).constant()
            require(ret in (0,-1) and s.env[BUFFER]==s.owned,"return lost or duplicated allocation")
            s.prove(s.env[SIZE]-s.extent,"capacity mismatch")
            s.prove(s.extent-s.env[SIZE],"capacity mismatch")
            if ret==0:
                s.prove(s.extent-USED-ADD,"insufficient capacity on success")
                for limited in s.assuming(LIMIT-ONE):
                    limited.prove(LIMIT-USED-ADD,"success beyond configured limit")
            else:
                require(not s.replaced,"failure changed ownership")
            s.flow="return"
            self.exits.append((ret,s.replaced))
        else:
            raise ValueError("unsupported reserve statement "+k)
        return [s]

    def check(self):
        fn=body(self.fn)
        allowed={"CompoundStmt","WhileStmt","IfStmt","BreakStmt","ReturnStmt","DeclStmt","VarDecl",
                 "ImplicitCastExpr","CallExpr","UnaryOperator","BinaryOperator","CompoundAssignOperator",
                 "DeclRefExpr","IntegerLiteral","ParenExpr"}
        loops=0
        for n in walk(fn):
            k=n["kind"]
            require(k in allowed and not any(q in typ(n).split() for q in ("volatile","_Atomic")),"unknown reserve effect")
            if k=="WhileStmt":
                loops+=1
            if k=="CallExpr":
                require(direct(kids(n)[0])["id"]==self.resize,"unmodeled call")
            if k in ("UnaryOperator","BinaryOperator","CompoundAssignOperator"):
                require(n.get("opcode") in {"!","*","-","+","/","*=","=","==","<",">","<=",">=","&&"},
                        "unsupported reserve operator")
        require(loops<=1,"multiple induction variables unsupported")
        facts=[CAP-USED, USED, ADD, LIMIT, *[self.maximum-v for v in (USED,ADD,CAP,LIMIT)]]
        for base,restriction in ((NULL,Z-CAP),("entry",CAP-ONE)):
            env=dict(zip(self.ps,[DOMAIN,"buffer-address","size-address",USED,ADD,LIMIT]))
            env.update({SIZE:CAP,BUFFER:base})
            s=State(env,facts+[restriction],base,CAP)
            states=self.stmt(fn,s)
            require(states and all(p.flow=="return" for p in states),"open reserve exit")
        require({(0,True),(-1,False),(0,False)}<=set(self.exits),"vacuous conditional reserve")
        return {"status":"verified_with_trust","function":self.fn["name"],"abstract_exits":len(self.exits),
                "trusted_primitive":self.resize_name,"induction_checks":self.loop_proofs,"variant":"SIZE_MAX - positive induction local",
                "requires":["exclusive distinct initialized writable owner and size slots; no outstanding child loans",
                "null with zero extent or live disjoint byte allocation from this live allocator of positive stored extent; used <= extent"],
                "requires_resize_hook":["null input with old extent zero may allocate or fail on positive size",
                "failure retains old base, extent and bytes; success consumes old lifetime and returns unique aligned live storage with original prefix",
                "no reentry, retention or unrelated mutation"],
                "ensures":["error preserves the initial allocation and capacity",
                "success establishes capacity >= used + additional and satisfies a positive logical input limit",
                "installed owner is the current generation, and stored capacity equals its extent"]}


def main():
    parser=argparse.ArgumentParser(description=__doc__)
    for key in ("source","overlay","clang","audit"):
        parser.add_argument("--"+key,required=True)
    parser.add_argument("-I",action="append",default=[])
    for key in ("headers","system"):
        parser.add_argument("--"+key,action="append",default=[])
    args=parser.parse_args()
    raw=Path(args.overlay).read_bytes()
    roles=json.loads(raw)
    tx=Translation(args.clang,[args.source],args.I,args.headers,args.system)
    try:
        ast,deps=tx.parse(args.source,args.audit,[roles["helper"],roles["resize"]])
        report=Reserve(ast,roles,tx.size_width(),target_size_type(tx)).check()
        report.update(configuration=tx.profile,dependencies=deps,overlay_sha256=sha(raw),audit=tx.audit_events,validated_ast_operands=tx.operand_coverage)
        print(json.dumps(report,sort_keys=True,indent=2))
        return 0
    except (ValueError,KeyError,TypeError,IndexError) as e:
        print(json.dumps({"status":"unsupported","reason":str(e)}))
        return 1
    finally:
        tx.close()


if __name__=="__main__":
    raise SystemExit(main())
