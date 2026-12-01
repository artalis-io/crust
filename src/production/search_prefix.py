"""Verify byte-search provenance and its substitution at a multipart output cut."""
import argparse
import json
from pathlib import Path
import re
import subprocess

from counter_guard import checked_counters
from growth import target_size_type
from method import CAP, COUNT, USED, ONE, ZERO, literal, possible
from multipart import record
from slice_export import check_exports
from translation import Translation
from verify import body, kids, one, parameters, require, typ, walk

HERE=Path(__file__).resolve().parent


def signed_difference(tx):
    defines=subprocess.check_output([*tx.compile_args(),"-dM","-E","-"],input="",text=True,
                                    cwd=tx.work,env=tx.env,timeout=10)
    macros=dict(re.findall(r"^#define (__PTRDIFF_(?:TYPE|WIDTH|MAX)__) (.+)$",defines,re.M))
    bits=int(macros["__PTRDIFF_WIDTH__"])
    maximum=re.fullmatch(r"([0-9]+)(?:L|LL)?",macros["__PTRDIFF_MAX__"])
    words=macros["__PTRDIFF_TYPE__"].split()
    require(bits in (32,64) and maximum and int(maximum[1])==(1<<(bits-1))-1,"unknown ptrdiff_t range")
    require("unsigned" not in words and set(words)<=set(("int","long","signed")),"unknown ptrdiff_t type")
    name=" ".join(["long"]*words.count("long")) or "int"
    return name,bits,int(maximum[1])


def imply(label,facts,goals):
    require(possible(facts),"vacuous search path "+label)
    for g in goals:
        require(not possible([*facts,ZERO-g-ONE]),"unestablished search obligation "+label)


def arithmetic(size_bits,difference_max):
    h,n,i=CAP,COUNT,USED
    maximum=literal((1<<size_bits)-1)
    require(difference_max<=maximum.constant(),"ptrdiff_t exceeds supported size domain")
    entry=[h,n,maximum-h,maximum-n]
    loop=[*entry,n-ONE,h-n,i,h-n-i]
    imply("readable comparison",loop,[h-i-n,h-i-ONE,maximum-i-ONE])
    imply("increment and variant",loop,[i+ONE,(h-n+ONE)-i-ONE])
    matched=[*loop,literal(difference_max)-h]
    imply("difference and sum",matched,[literal(difference_max)-i,h-i-n,maximum-i-n])
    imply("positive matched prefix",[*matched,i-ONE],[i-ONE,h-i])
    # A positive per-part cap discharges the counter obligation once its actual
    # short-circuit guard has fallen through. Unlimited counters need a caller bound.
    current=USED
    count=COUNT
    limit=CAP
    imply("positive cap counter", [limit-ONE, maximum-limit, count-ONE,limit-count,
                                   current,limit-count-current],[maximum-current-count])
    return ["zero needle returns original hay","long needle returns null",
            "positive iteration compares bytes in both initialized spans",
            "SIZE_MAX - i is nonnegative and strictly decreases on every back edge",
            "matched offset and offset plus needle length bounded by hay length",
            "ptrdiff_t distance representable under the wrapper input bound",
            "positive configured part limit bounds the matched output counter"]


class Source:
    def __init__(self,ast,size_type,diff_type):
        self.top=kids(ast)
        self.locals={}
        self.targets={}
        self.members={}
        self.size_type=size_type
        self.diff_type=diff_type

    def definition(self,name,signature):
        f,=[f for f in self.top if f.get("name")==name and f.get("kind")=="FunctionDecl" and body(f)]
        require(typ(f)==signature and f.get("storageClass")=="static" and
                all(n["kind"] in ("ParmVarDecl","CompoundStmt") for n in kids(f)) and
                all(not kids(p) for p in parameters(f)),"unsupported search ABI")
        self.targets[f["id"]]=name
        return f

    def bind(self,fn,roles):
        ps=parameters(fn)
        require(len(ps)==len(roles),"search parameter roles")
        self.locals=dict(zip([p["id"] for p in ps],roles))

    def decl(self,stmt,role,ty):
        require(stmt.get("kind")=="DeclStmt","expected local definition")
        v=one(stmt)
        require(v["kind"]=="VarDecl" and typ(v)==ty and not v.get("storageClass") and not v.get("tls"),
                "incorrect automatic search binding")
        val=self.expr(one(v))
        self.locals[v["id"]]=role
        return val

    def expr(self,node):
        k,t=node["kind"],typ(node)
        children=kids(node)
        if k=="DeclRefExpr":
            d=node["referencedDecl"]["id"]
            require(d in self.locals or d in self.targets,"foreign search operand")
            return self.locals.get(d,self.targets.get(d))
        if k=="IntegerLiteral":
            require(t=="int" and node["value"]=="0","unexpected search integer")
            return "0"
        if k=="MemberExpr":
            d=node["referencedMemberDecl"]
            require(node.get("isArrow") and d in self.members and self.members[d][1]==t and
                    self.expr(one(node))=="mr","unknown search field")
            return self.members[d][0]
        if k=="ParenExpr":
            return self.expr(one(node))
        if k in ("CStyleCastExpr","ImplicitCastExpr"):
            v=one(node)
            before=typ(v)
            a=self.expr(v)
            c=node["castKind"]
            if c=="LValueToRValue":
                require(k=="ImplicitCastExpr" and t==before,"qualified search read")
            elif c=="FunctionToPointerDecay":
                require(k=="ImplicitCastExpr" and v.get("referencedDecl",{}).get("id") in self.targets,
                        "unresolved call")
            elif c=="NullToPointer":
                require((a=="0" and before=="int" and t=="void *") or
                        (a=="NULL" and before=="void *" and t=="const void *"),"unknown null origin")
                return "NULL"
            elif c=="BitCast":
                require(k=="ImplicitCastExpr" and {t,before}=={"const char *","const void *"},
                        "cast changes search provenance")
            elif c=="NoOp":
                require(k=="ImplicitCastExpr" and before=="char *" and t=="const char *","unknown view conversion")
            elif c=="ArrayToPointerDecay":
                require(k=="ImplicitCastExpr" and a=="delimiter" and re.fullmatch(r"char\[\d+\]",before)
                        and t=="char *","unsupported array projection")
            elif c=="IntegralCast":
                if a=="0":
                    require(t=="size_t" and before=="int","unsupported zero conversion")
                else:
                    require(k=="CStyleCastExpr" and t=="size_t" and
                            v.get("type",{}).get("desugaredQualType",before)==self.diff_type,
                            "search distance conversion")
                    return "size("+a+")"
            else:
                raise ValueError("unsupported search conversion "+c)
            return a
        args=[self.expr(v) for v in children]
        if k in ("BinaryOperator","CompoundAssignOperator"):
            require(len(args)==2,"binary search operand count")
            if node["opcode"]=="-" and any("*" in typ(v) for v in children):
                require(all("*" in typ(v) for v in children) and
                        node["type"].get("desugaredQualType",t)==self.diff_type,"invalid pointer subtraction type")
            return "("+args[0]+node["opcode"]+args[1]+")"
        if k=="CallExpr":
            return args[0]+"("+",".join(args[1:])+")"
        if k=="UnaryOperator":
            require(node.get("opcode")=="++" and len(args)==1 and t=="size_t","unexpected search mutation")
            return "++"+args[0]
        if k=="ConditionalOperator":
            a,b,c=args
            return a+"?"+b+":"+c
        raise ValueError("unsupported search expression "+k)

    def guard(self,stmt,result_test,expected):
        require(stmt["kind"]=="IfStmt" and len(kids(stmt))==2,"unknown search branch")
        cond,arm=kids(stmt)
        require(self.expr(cond)==result_test and arm["kind"]=="ReturnStmt" and
                self.expr(one(arm))==expected,"incorrect search branch, result or offset")

    def check(self):
        leaf=self.definition("mp_memmem","const void *(const void *, size_t, const void *, size_t)")
        wrapper=self.definition("mp_find","const char *(KlHttpMultipartReader *, const char *, size_t, const char *, size_t)")
        compares=[f for f in self.top if f.get("name")=="memcmp" and f["kind"]=="FunctionDecl"]
        require(compares,"missing byte-comparison primitive")
        for f in compares:
            ps=parameters(f)
            require(not body(f) and f.get("storageClass","extern")=="extern" and
                    f.get("mangledName") in ("memcmp","_memcmp") and
                    typ(f)=="int (const void *, const void *, __size_t)" and
                    all(n["kind"] in ("ParmVarDecl","BuiltinAttr") for n in kids(f)) and
                    len(ps)==3 and all(not kids(p) for p in ps) and
                    ps[2]["type"].get("desugaredQualType",typ(ps[2]))==self.size_type,
                    "uncontracted byte-comparison target")
            self.targets[f["id"]]="cmp"
        self.bind(leaf,["hay","hlen","needle","nlen"])
        empty,short,h,n,loop,end=kids(body(leaf))
        self.guard(empty,"(nlen==0)","hay")
        self.guard(short,"(nlen>hlen)","NULL")
        require(self.decl(h,"h","const char *")=="hay" and self.decl(n,"n","const char *")=="needle",
                "reversed search buffers")
        require(loop["kind"]=="ForStmt","missing bounded search loop")
        start,hidden,test,step,iteration=loop["inner"]
        require(not hidden and self.decl(start,"i","size_t")=="0" and
                self.expr(test)=="(i<=(hlen-nlen))" and self.expr(step)=="++i" and
                iteration["kind"]=="CompoundStmt","invalid loop initialization, comparison or step")
        self.guard(one(iteration),"(cmp((h+i),n,nlen)==0)","(h+i)")
        require(end["kind"]=="ReturnStmt" and self.expr(one(end))=="NULL","invalid no-match return")
        concrete=record(self.top,"KlHttpMultipartReader")
        members={f["name"]:f for f in kids(concrete) if f["kind"]=="FieldDecl"}
        for name in ("work","input","input_len","delimiter","delimiter_len","state"):
            d=members[name]
            ty=typ(d)
            require(not kids(d) and not d.get("isBitfield") and
                    (re.fullmatch(r"char\[[1-9]\d*\]",ty) if name=="delimiter" else
                     ty=={"input":"char *","state":"KlHttpMultipartParserState"}.get(name,"size_t")),"unexpected search field layout")
            self.members[d["id"]]=(name,ty)
        self.bind(wrapper,["mr","hay","hlen","needle","nlen"])
        local,work,ret=kids(body(wrapper))
        require(self.decl(local,"f","const char *")=="mp_memmem(hay,hlen,needle,nlen)" and
                self.expr(work)=="(work+=f?(size((f-hay))+nlen):hlen)" and
                ret["kind"]=="ReturnStmt" and self.expr(one(ret))=="f","wrapper changed provenance or byte count")
        self.body_handoff()
        return int(re.fullmatch(r"char\[(\d+)\]",typ(members["delimiter"]))[1])

    def body_handoff(self):
        fn,=[f for f in self.top if f.get("name")=="kl_http_multipart_next" and body(f)]
        ns=list(walk(body(fn)))
        root,=[v for v in ns if v.get("kind")=="VarDecl" and v.get("name")=="mr"]
        require(typ(root)=="KlHttpMultipartReader *" and not root.get("storageClass"),"private parser binding")
        self.locals={root["id"]:"mr"}
        alias,=[v for v in self.top if v.get("name")=="KlHttpMultipartParserState" and v["kind"]=="TypedefDecl"]
        enum_id=one(alias)["decl"]["id"]
        enum,=[v for v in self.top if v.get("id")==enum_id and v["kind"]=="EnumDecl"]
        # The admitted protocol declaration has implicit, successive distinct tags.
        require(all(v["kind"]=="EnumConstantDecl" and not kids(v) for v in kids(enum)),"aliased parser discriminant")
        tag,=[v for v in kids(enum) if v["name"]=="KL_HTTP_MP_S_BODY"]
        case,=[v for v in ns if v.get("kind")=="CaseStmt" and
               any(r.get("referencedDecl",{}).get("id")==tag["id"] for r in walk(kids(v)[0]))]
        parents={child["id"]:p for p in ns for child in kids(p) if child.get("id")}
        cases=parents[case["id"]]
        switch=parents[cases["id"]]
        require(cases["kind"]=="CompoundStmt" and switch["kind"]=="SwitchStmt" and
                len(kids(switch))==2 and kids(switch)[1]["id"]==cases["id"],"orphan BODY case")
        chooser=kids(switch)[0]
        require(chooser["kind"]=="ImplicitCastExpr" and chooser["castKind"]=="IntegralCast" and
                typ(chooser)=="unsigned int" and self.expr(one(chooser))=="state","incorrect state discriminant")
        label,block=kids(case)
        require(label["kind"]=="ImplicitCastExpr" and label["castKind"]=="IntegralCast" and
                one(label)["kind"]=="ConstantExpr" and one(one(label))["kind"]=="DeclRefExpr" and
                block["kind"]=="CompoundStmt" and not any(x.get("kind") in
                {"CaseStmt","DefaultStmt","LabelStmt","GotoStmt","IndirectGotoStmt"} for x in walk(block)),
                "unsupported control entry into BODY")
        first,found,branch,*_=kids(block)
        require(first["kind"]=="IfStmt" and len(kids(first))==2 and
                self.expr(kids(first)[0])=="(input_len==0)" and kids(first)[1]["kind"]=="ReturnStmt",
                "missing nonempty-window guard")
        require(self.decl(found,"found","const char *")=="mp_find(mr,input,input_len,delimiter,delimiter_len)",
                "search does not cover the exact initialized cursor and delimiter")
        require(branch["kind"]=="IfStmt" and len(kids(branch))==2 and self.expr(kids(branch)[0])=="found",
                "missing positive-match test")
        local,emit,*_=kids(kids(branch)[1])
        require(one(local).get("name")=="body_len" and self.decl(local,"count","size_t")=="size((found-input))" and
                emit["kind"]=="IfStmt" and self.expr(kids(emit)[0])=="(count>0)",
                "distance or nonempty-prefix operand mismatch")
        require(any(n.get("kind")=="ReturnStmt" and any(r.get("referencedDecl",{}).get("name")==
                "KL_HTTP_MP_EVT_PART_DATA" for r in walk(n)) for n in walk(kids(emit)[1])),
                "missing matched output return")


def verify(tx,source,audit):
    native=target_size_type(tx)
    diff,bits,bound=signed_difference(tx)
    ast,deps=tx.parse(source,audit,["mp_memmem","mp_find","kl_http_multipart_next"],literal_array_bounds=True)
    sized,=[v for v in kids(ast) if v.get("name")=="size_t" and v["kind"]=="TypedefDecl"]
    require(typ(sized)==native and one(sized)["kind"]=="BuiltinType","unestablished size_t ABI")
    extent=Source(ast,native,diff).check()
    export=json.loads((HERE/"keel-slice-export.json").read_bytes())
    require(export["match_pointer"]=="found" and export["cursor"]=="input" and
            export["object"]=="mr" and export["delimiter_length"]=="delimiter_len" and
            export["window_length"]=="input_len" and export["function"]=="kl_http_multipart_next" and
            export["count_bindings"]==["body_len","safe"],"incompatible output bindings")
    result=check_exports(ast,export)
    fn,=[f for f in kids(ast) if f.get("name")==export["function"] and body(f)]
    counters=checked_counters(ast,fn,export,result["sites"])
    matched,=[row for row in result["sites"] if row["count"]=="body_len"]
    return {"status":"verified_with_trust","scope":"two search definitions and matched BODY search to handoff",
            "functions":["mp_memmem","mp_find"],"successor":"kl_http_multipart_next BODY positive matched PART_DATA exit",
            "ptrdiff_width":bits,"ptrdiff_max":bound,"inline_delimiter_capacity":extent,
            "counter_guards":counters,"checked_edges":arithmetic(tx.size_width(),bound),"matched_export":matched,
            "requires":["live exclusive parser and initialized work counter; no outstanding view",
                        "readable initialized character spans, including valid same-array hay origin when nonnull and empty",
                        "mp_find requires hlen <= PTRDIFF_MAX for pointer subtraction on its matched branch",
                        "at BODY entry the private reader satisfies the destruction inventory; state, cursor, input_len, delimiter_len, max_part_size, current_part_size and work are initialized; input and delimiter spans remain stable and disjoint from work",
                        "BODY 1 <= delimiter_len <= inline delimiter capacity and input_len <= PTRDIFF_MAX",
                        "the matched handoff has valid independent output places and no conflicting loan; an unlimited max_part_size requires current_part_size + input_len <= SIZE_MAX"],
            "trusted":["pinned Clang lowering and C11 implementation; memcmp synchronously reads exactly its permitted byte spans without retention or writes"],
            "ensures":["matched result has original hay provenance and offset i satisfying i + nlen <= hlen",
                       "loop increment and wrapper difference are representable; profiling counter may wrap",
                       "on positive matched PART_DATA return the live cursor prefix has the computed length"],
            "unverified":["factory delimiter initialization across all predecessors","bound on input_len throughout unbounded parser executions",
                          "other parser states, failure exits and functional matching correctness"],
            "dependencies":deps,"configuration":tx.profile,"audit":tx.audit_events,"validated_ast_operands":tx.operand_coverage}


def main():
    p=argparse.ArgumentParser(description=__doc__)
    for key in ("source","clang","audit"):
        p.add_argument("--"+key,required=True,type=Path)
    p.add_argument("-I",action="append",default=[])
    for key in ("headers","system"):
        p.add_argument("--"+key,action="append",default=[])
    args=p.parse_args()
    tx=Translation(args.clang,[args.source],args.I,args.headers,args.system)
    try:
        print(json.dumps(verify(tx,args.source,args.audit),sort_keys=True,indent=2))
        return 0
    except (ValueError,KeyError,TypeError,IndexError) as e:
        print(json.dumps({"status":"unsupported","reason":str(e)}))
        return 1
    finally:
        tx.close()


if __name__=="__main__":
    raise SystemExit(main())
