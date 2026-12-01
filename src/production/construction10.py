"""Check a factory CFG suffix beginning at a bounded-span guard and fresh allocation."""
import argparse
import json
from pathlib import Path
import re
from multipart import Contract, record, verify_destructor
from translation import Translation, sha
from verify import body, direct, kids, one, parameters, require, typ, walk


def peel(n, casts=("LValueToRValue","FunctionToPointerDecay")):
    while n["kind"] == "ParenExpr" or (n["kind"]=="ImplicitCastExpr" and n["castKind"] in casts):
        n=one(n)
    return n


def ref(n):
    n=peel(n)
    require(n["kind"]=="DeclRefExpr","expected binding")
    return n["referencedDecl"]["id"]


def number(n):
    n=peel(n)
    if n["kind"]=="ImplicitCastExpr" and n["castKind"]=="IntegralCast":
        n=one(n)
    require(n["kind"] in ("IntegerLiteral","CharacterLiteral") and 0<=int(n["value"])<=65535,
            "expected nonnegative bounded literal")
    return int(n["value"])


def null_exit(n):
    require(n["kind"]=="ReturnStmt","expected null exit")
    n=peel(one(n))
    while n["kind"] in ("ImplicitCastExpr","CStyleCastExpr") and n["castKind"]=="NullToPointer":
        n=peel(one(n))
    require(number(n)==0,"expected null result")


def verify(ast,spec,roles,width,window=None):
    c=Contract(ast,spec)
    require(set(roles)=={"factory","allocate","allocator_parameter","options_parameter","options_field",
                         "span","count","destructor_slot"},"unsupported factory overlay")
    functions={f["id"]:f for f in c.top if f["kind"]=="FunctionDecl"}
    fn,=[f for f in functions.values() if f["name"]==roles["factory"] and body(f)]
    require(typ(fn).startswith(spec["interface"]+" *(") and not fn.get("storageClass"),"wrong factory signature")
    alloc=c.function(roles["allocate"],"void *("+spec["allocator_type"]+" *, size_t)",False)
    bindings={p["name"]:p for p in parameters(fn)}
    domain=bindings[roles["allocator_parameter"]]
    options=bindings[roles["options_parameter"]]
    require(typ(domain)==spec["allocator_type"]+" *" and typ(options)=="void *","invalid factory parameters")
    stmts=kids(body(fn))
    cuts=[i for i,s in enumerate(stmts) if s["kind"]=="DeclStmt" and
          any(n["kind"]=="DeclRefExpr" and n["referencedDecl"]["id"]==alloc["id"] for n in walk(s))]
    require(len(cuts)==1 and cuts[0]>0,"ambiguous allocation cut")
    cut=cuts[0]
    # This judgment has an explicit block entry. No claim is made about callers
    # reaching it with valid parser locals or an empty ownership context.
    for node in stmts[:cut]:
        if node["kind"]=="DeclStmt":
            for v in kids(node):
                bindings[v["name"]]=v
    span,count=(bindings[roles[k]] for k in ("span","count"))
    require(typ(span)=="const char *" and typ(count)=="size_t","expected borrowed span at cut")
    guard=stmts[cut-1]
    require(guard["kind"]=="IfStmt" and len(kids(guard))==2,"missing span-length guard")
    cond,stop=kids(guard)
    null_exit(stop)
    require(cond.get("opcode")=="||","incomplete span-length guard")
    zero,upper=kids(cond)
    require(zero.get("opcode")=="==" and upper.get("opcode")==">" and
            ref(kids(zero)[0])==ref(kids(upper)[0])==count["id"] and number(kids(zero)[1])==0,
            "unexpected span bound operands")
    limit=number(kids(upper)[1])
    require(limit>0 and width in (32,64),"unsupported span bound")
    var=one(stmts[cut])
    require(var["kind"]=="VarDecl" and typ(var)==spec["concrete"]+" *" and not var.get("storageClass"),"invalid root slot")
    root=var["id"]

    def root_size(n):
        require(n["kind"]=="UnaryExprOrTypeTraitExpr" and n["name"]=="sizeof","expected sizeof root")
        ptr=peel(one(n))
        require(ptr.get("opcode")=="*" and typ(ptr)==spec["concrete"] and ref(one(ptr))==root,"foreign root size")

    call=one(var)
    require(call["kind"]=="ImplicitCastExpr" and call["castKind"]=="BitCast","expected typed allocation")
    call=one(call)
    require(call["kind"]=="CallExpr" and len(kids(call))==3,"unexpected parent creation")
    target,a,size=kids(call)
    require(direct(target)["id"]==alloc["id"] and ref(a)==domain["id"],"incompatible allocator")
    root_size(size)
    check=stmts[cut+1]
    require(check["kind"]=="IfStmt" and len(kids(check))==2,"missing allocation failure cleanup")
    cond,stop=kids(check)
    require(cond.get("opcode")=="!" and ref(one(cond))==root,"wrong allocation failure predicate")
    null_exit(stop)
    concrete=record(c.top,spec["concrete"])
    public,=[r for r in c.top if r["kind"]=="RecordDecl" and r.get("completeDefinition") and
              r.get("name")==spec["interface"] and r.get("tagUsed")=="struct"]
    aliases=[d for d in c.top if d.get("name")==spec["interface"] and d["kind"]=="TypedefDecl"]
    require(aliases and all(typ(d)=="struct "+spec["interface"] and one(d)["kind"]=="RecordType"
                            for d in aliases),"unsupported public interface type")
    require(all(f["kind"]=="FieldDecl" and not kids(f) for f in kids(public)),"unsupported interface layout")
    root_fields={n["name"]:n for n in kids(concrete) if n["kind"]=="FieldDecl"}
    options_type=typ(root_fields[roles["options_field"]])
    config=record(c.top,options_type)
    require(all(x["kind"]=="FieldDecl" and typ(x) in ("int","size_t") and not kids(x)
                for x in kids(config)),"options aggregate may carry ownership or hidden effects")
    field_ids={f["id"]:f for r in (concrete,public,config) for f in kids(r) if f["kind"]=="FieldDecl"}
    public_names={f["name"] for f in kids(public) if f["kind"]=="FieldDecl"}
    def path(n):
        if n["kind"]=="MemberExpr" and n.get("referencedMemberDecl") in field_ids:
            field=field_ids[n["referencedMemberDecl"]]["name"]
            if n.get("isArrow"):
                require(ref(one(n))==root,"field of unrelated object")
                return (field,)
            return path(one(n))+(field,)
        raise ValueError("unmodeled parent projection")

    def destination(n):
        if n["kind"]=="ImplicitCastExpr" and n["castKind"]=="BitCast" and typ(n) in ("void *","const void *"):
            n=one(n)
        if n.get("opcode")=="+":
            a,b=kids(n)
            require(a.get("castKind")=="ArrayToPointerDecay","expected inline destination array")
            arr=one(a)
            shape=re.fullmatch(r"char\[(\d+)\]",typ(arr))
            require(shape is not None and len(path(arr))==1,"unsupported destination extent")
            return (path(arr),number(b),int(shape[1]))
        require(ref(n)==root,"foreign storage base")
        return ("root",)

    def builtin(n,name,arity):
        require(n["kind"]=="CallExpr" and len(kids(n))==arity+1,"unexpected intrinsic call")
        fn,*args=kids(n)
        require(fn.get("castKind")=="BuiltinFnToFnPtr" and one(fn)["referencedDecl"]["name"]==name,
                "foreign intrinsic")
        return args

    def object_bound(n,dest):
        arg,mode=builtin(n,"__builtin_object_size",2)
        require(destination(arg)==dest and number(mode)==0,"inconsistent checked object bound")

    dest,val,size,bound=builtin(stmts[cut+2],"__builtin___memset_chk",4)
    require(destination(dest)==("root",) and number(val)==0,"fresh parent requires whole zero-fill")
    root_size(size)
    object_bound(bound,("root",))
    protected_window=set()
    if window is not None:
        require(window["concrete"]==spec["concrete"] and window["base"] in c.slots and
                c.slots[window["base"]]==(window["capacity"],0) and
                window["cursor"] in spec["nonowning_fields"],"incompatible window ownership inventory")
        field_types={f["name"]:typ(f) for f in kids(concrete)}
        for key in ("base","cursor","length","count","capacity","offset"):
            field=window[key]
            require(field_types.get(field)==("char *" if key in ("base","cursor") else "size_t"),
                    "invalid constructed window type")
            protected_window.add(field)
        require(len(protected_window)==6,"window roles overlap")
    def execute(ops,installed,domain_set,config_present):
        for s in ops:
            if s["kind"]=="CompoundStmt":
                execute(kids(s),installed,domain_set,config_present)
                continue
            if s["kind"]=="IfStmt":
                cond,arm=kids(s)
                if cond.get("opcode")=="==":
                    a,b=kids(cond)
                    p=path(peel(a))
                    require(len(p)==2 and p[0]==roles["options_field"] and number(b)==0,"unsupported options guard")
                    require(arm.get("opcode")=="=" and path(kids(arm)[0])==p,"unexpected conditional store")
                    number(kids(arm)[1])
                else:
                    require(ref(cond)==options["id"],"unknown configuration guard")
                    execute(kids(arm) if arm["kind"]=="CompoundStmt" else [arm],installed,domain_set,True)
                continue
            if s["kind"]=="CallExpr":
                dst,src,n,bound=builtin(s,"__builtin___memcpy_chk",4)
                d=destination(dst)
                require(len(d)==3 and d[1]+limit<=d[2],"out-of-bounds inline copy")
                require(src.get("castKind")=="BitCast" and typ(src)=="const void *" and
                        ref(one(src))==span["id"] and ref(n)==count["id"],"foreign source span")
                object_bound(bound,d)
                continue
            require(s.get("opcode")=="=","unaccounted construction operation")
            lhs,rhs=kids(s)
            if lhs["kind"]=="ArraySubscriptExpr":
                arr,i=kids(lhs)
                require(arr.get("castKind")=="ArrayToPointerDecay","foreign array store")
                field=one(arr)
                shape=re.fullmatch(r"char\[(\d+)\]",typ(field))
                require(shape and len(path(field))==1 and number(i)<int(shape[1]) and number(rhs)<128,
                        "out-of-bounds or invalid inline byte store")
                continue
            p=path(lhs)
            require(p[0] not in protected_window,"write would violate constructed empty window")
            if len(p)==2 and p[0]==spec["projection"]:
                f=functions[ref(rhs)]
                require(p[1] in public_names and f.get("storageClass")=="static" and body(f) and
                        p[1] not in installed and not config_present,"unstable callback installation")
                if p[1]==roles["destructor_slot"]:
                    require(f["id"]==c.destructor["id"],"wrong consumer callback")
                installed.add(p[1])
            elif p==(spec["allocator_field"],):
                require(ref(rhs)==domain["id"] and not config_present,"invalid allocator initialization")
                domain_set.add(p)
            elif p==(roles["options_field"],):
                deref=peel(rhs)
                require(config_present and deref.get("opcode")=="*","options access outside nonnull branch")
                cast=one(deref)
                require(cast["kind"]=="CStyleCastExpr" and cast.get("castKind")=="BitCast" and
                        typ(cast)=="const "+options_type+" *" and ref(one(cast))==options["id"],
                        "unexpected options origin")
            elif rhs.get("castKind")=="IntegralCast" and one(rhs).get("referencedDecl",{}).get("kind")=="EnumConstantDecl":
                require(len(p)==1 and typ(lhs) not in ("size_t","char *") and
                        typ(lhs)==typ(rhs),"unsupported enum initialization")
            else:
                require(len(p)==1 and p[0] not in set(c.slots)|{v[0] for v in c.slots.values()} and
                        typ(lhs)=="size_t" and rhs.get("opcode")=="+" and typ(rhs)=="size_t",
                        "write into owned field or unknown scalar")
                bias,n=kids(rhs)
                require(ref(n)==count["id"] and number(bias)+limit<1<<width,"unsigned metadata overflow")

    installed,domain_set=set(),set()
    execute(stmts[cut+3:-1],installed,domain_set,False)
    require(installed==public_names and roles["destructor_slot"] in installed and domain_set,
            "incomplete publication")
    ret=stmts[-1]
    require(ret["kind"]=="ReturnStmt" and one(ret).get("opcode")=="&" and path(one(one(ret)))==(spec["projection"],),
            "expected first-member transfer")
    destructor=verify_destructor(ast,spec)
    case,=[x for x in destructor["cases"] if not x["present"]]
    return {"status":"verified_with_trust","scope":"factory suffix from final span guard to return",
            "function":fn["name"],"entry_offset":guard["range"]["begin"]["offset"],
            **({"window_at_publication":{"base":None,"cursor":None,"capacity":0,"length":0,
                                         "offset":0,"count":0,"loans":0}} if window is not None else {}),
            "guarded_boundary_bytes":limit,"initialized_empty_slots":sorted(c.slots),
            "exits":["invalid length: no allocation","failure: no allocation","success: empty nullable inventory, live parent"],
            "composed_destructor":case,"assumptions":[
            "At the cut the allocator is valid and stable and the current path has no outstanding construction obligations.",
            "The parser locals supply an initialized borrowed span readable for its length, disjoint from the fresh parent.",
            "If supplied, the options pointer denotes a live aligned readable options aggregate.",
            "On this ABI zero-filled pointer fields represent null; the allocation is fresh, writable and sufficiently aligned.",
            "The selected builtins and allocator implement their declared effects without reentry; the judgment covers normal returns."],
            "open":["prefix before the final length guard including header lookup, pointer subtraction and boundary search",
                    "parser typestate, delimiter contents, subsequent mutation and caller loans"]}


def main():
    parser=argparse.ArgumentParser(description=__doc__)
    for name in ("source","inventory","roles","clang","audit"):
        parser.add_argument("--"+name,required=True)
    parser.add_argument("--window",help="also establish the initial window and check its consume helper")
    parser.add_argument("-I",action="append",default=[])
    for name in ("system","headers"):
        parser.add_argument("--"+name,action="append",default=[])
    args=parser.parse_args()
    inventory,roles=[Path(f).read_bytes() for f in (args.inventory,args.roles)]
    spec,rolemap=map(json.loads,(inventory,roles))
    tx=Translation(args.clang,[args.source],args.I,args.headers,args.system)
    try:
        selected=[rolemap["factory"],rolemap["allocate"],spec["destructor"],spec["release"],*spec["clear_helpers"]]
        supplied=Path(args.window).read_bytes() if args.window else None
        window=json.loads(supplied) if supplied is not None else None
        if window is not None:
            selected.append(window["helper"])
        ast,deps=tx.parse(args.source,args.audit,selected)
        report=verify(ast,spec,rolemap,tx.size_width(),window)
        if window is not None:
            from window import check_window
            report["composed_window_helper"]=check_window(ast,window,tx.size_width(),
                tx.window_ops[str(Path(args.source).resolve())][window["helper"]])
            report["window_overlay_sha256"]=sha(supplied)
        report.update(configuration=tx.profile,dependencies=deps,audit=tx.audit_events,validated_ast_operands=tx.operand_coverage,
                      inventory_sha256=sha(inventory),roles_sha256=sha(roles))
        print(json.dumps(report,sort_keys=True,indent=2))
        return 0
    except (ValueError,KeyError,TypeError,IndexError) as exc:
        print(json.dumps({"status":"unsupported","reason":str(exc)}))
        return 1
    finally:
        tx.close()


if __name__=="__main__":
    raise SystemExit(main())
