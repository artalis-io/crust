"""Check a compaction block in a production TU, conditional on its entry invariant."""
from method import ZERO, ONE, Linear, possible
from window import CAPACITY, COUNT, LENGTH, OFFSET, Pointer
from multipart import record
from verify import body, kids, one, parameters, require, typ, unwrap, walk


def builtin(n):
    if n["kind"] != "CallExpr":
        return None
    callee=kids(n)[0]
    if callee.get("castKind") == "BuiltinFnToFnPtr":
        return one(callee).get("referencedDecl",{}).get("name")
    return None


def verify_block(ast, spec, width):
    required={"helper","concrete","base","cursor","offset","length","capacity","counter"}
    require(set(spec)==required and len(set(spec.values()))==len(required),"ambiguous compaction roles")
    top=kids(ast)
    functions=[f for f in top if f.get("name")==spec["helper"] and f["kind"]=="FunctionDecl"]
    require(len(functions)==1 and functions[0].get("storageClass")=="static" and
            typ(functions[0])==f"int ({spec['concrete']} *, size_t)","unsupported reserve helper signature")
    fn=functions[0]
    obj,additional=parameters(fn)
    require(width in (32,64) and not kids(obj) and not kids(additional),"unknown size domain")
    sizes=[t for t in top if t.get("name")=="size_t" and t["kind"]=="TypedefDecl"]
    require(len(sizes)==1 and one(sizes[0])["kind"]=="BuiltinType" and typ(sizes[0]).startswith("unsigned "),
            "expected unsigned size_t")
    fields=kids(record(top,spec["concrete"]))
    names={f["name"]:f for f in fields if f["kind"]=="FieldDecl"}
    by_id={}
    for role in ("base","cursor","offset","length","capacity","counter"):
        f=names.get(spec[role],{})
        require(typ(f)==("char *" if role in ("base","cursor") else "size_t") and not kids(f) and
                not f.get("isBitfield"),"invalid compaction field")
        by_id[f["id"]]=role
    # Locate a unique block with a direct conditional byte-move statement.
    blocks=[n for n in walk(body(fn)) if n["kind"]=="CompoundStmt" and
            any(s["kind"]=="IfStmt" and len(kids(s))==2 and builtin(kids(s)[1])=="__builtin___memmove_chk"
                for s in kids(n))]
    require(len(blocks)==1,"no unique guarded move block")
    region=blocks[0]

    def slot(n):
        require(n["kind"]=="MemberExpr" and n.get("isArrow") and n["referencedMemberDecl"] in by_id,
                "compaction must access a declared field")
        root=unwrap(one(n),("LValueToRValue",))
        require(root["kind"]=="DeclRefExpr" and root["referencedDecl"]["id"]==obj["id"],"foreign field base")
        return by_id[n["referencedMemberDecl"]]

    def prove(f,t):
        require(not possible(f+[ZERO-t-ONE]),"unestablished byte-range or metadata relation")

    def equal(f,x,y):
        prove(f,x-y)
        prove(f,y-x)

    def val(n,e,f):
        n=unwrap(n,("LValueToRValue",))
        k=n["kind"]
        if k=="ImplicitCastExpr":
            arg=one(n)
            if n["castKind"]=="IntegralCast":
                require(arg["kind"]=="IntegerLiteral" and typ(n)=="size_t","unsupported integral conversion")
            else:
                require(n["castKind"]=="BitCast" and typ(arg)=="char *" and typ(n) in {"void *","const void *"},
                        "unsupported byte pointer conversion")
            return val(arg,e,f)
        if k=="IntegerLiteral" and n["value"]=="0": return ZERO
        if k=="MemberExpr":
            key=slot(n)
            require(key!="counter","profiling counter cannot control storage")
            return e[key]
        if k=="DeclRefExpr" and n["referencedDecl"]["id"]==additional["id"]: return COUNT
        require(k=="BinaryOperator" and n["opcode"]=="-","unsupported compaction operand")
        lhs,rhs=(val(a,e,f) for a in kids(n))
        require(isinstance(lhs,Linear) and isinstance(rhs,Linear),"only unsigned scalar subtraction")
        prove(f,lhs-rhs)
        return lhs-rhs

    def run(n,e,f):
        k=n["kind"]
        if k=="CompoundStmt":
            paths=[(e,f,False)]
            for s in kids(n):
                paths=[p for state,facts,done in paths for p in
                       ([(state,facts,True)] if done else run(s,state,facts))]
                require(len(paths)<=32,"compaction path budget")
            return paths
        if k=="IfStmt":
            cond,then,*other=kids(n)
            require(len(other)<=1 and cond["kind"]=="BinaryOperator" and cond["opcode"] in {">","<="},
                    "unsupported compaction guard")
            a,b=(val(v,e,f) for v in kids(cond))
            d=a-b-ONE if cond["opcode"]==">" else b-a
            paths=[]
            for guard,arm in [(d,then),(ZERO-d-ONE,other[0] if other else None)]:
                facts=f+[guard]
                if possible(facts):
                    paths.extend(run(arm,e.copy(),facts) if arm else [(e.copy(),facts,False)])
            return paths
        if k=="ReturnStmt":
            require(val(one(n),e,f)==ZERO,"unexpected compaction return result")
            prove(f,CAPACITY-LENGTH-COUNT)  # a successful reserve promises room
            return [(e,f,True)]
        if k=="CallExpr":
            require(builtin(n)=="__builtin___memmove_chk" and len(kids(n))==5,"unknown mutation")
            _,dst,src,count,bound=kids(n)
            dest,source,length=(val(v,e,f) for v in (dst,src,count))
            require(isinstance(dest,Pointer) and isinstance(source,Pointer),"copy requires storage pointers")
            require(builtin(bound)=="__builtin_object_size" and len(kids(bound))==3 and
                    val(kids(bound)[1],e,f)==dest and val(kids(bound)[2],e,f)==ZERO,"invalid checked move extent")
            equal(f,length,LENGTH)
            equal(f,source.offset,e["contents"])
            equal(f,dest.offset,ZERO)
            prove(f,LENGTH-ONE)
            prove(f,CAPACITY-source.offset-length)
            prove(f,CAPACITY-dest.offset-length)
            e["contents"]=dest.offset
        else:
            require(k in {"BinaryOperator","CompoundAssignOperator"},"unsupported compaction effect")
            dst,src=kids(n)
            place=slot(dst)
            v=val(src,e,f)
            if place=="counter":
                require(n["opcode"]=="+=" and isinstance(v,Linear),"invalid profiling effect")
                # size_t addition wraps; this field is framed out of all decisions.
            else:
                require(n["opcode"]=="=" and place in {"cursor","offset"} and type(v)==type(e[place]),
                        "compaction changes ownership or length")
                e[place]=v
        return [(e,f,False)]

    allowed={"CompoundStmt","IfStmt","ReturnStmt","IntegerLiteral","MemberExpr","DeclRefExpr","ParenExpr",
             "CompoundAssignOperator","BinaryOperator","ImplicitCastExpr","CallExpr"}
    require(all(n["kind"] in allowed and (n["kind"]!="CallExpr" or builtin(n) in
                {"__builtin___memmove_chk","__builtin_object_size"}) for n in walk(region)),
            "unmodeled effect in selected compaction block")
    facts=[OFFSET-ONE,LENGTH,CAPACITY-OFFSET-LENGTH,COUNT,ONE.times((1<<width)-1)-CAPACITY,
           ONE.times((1<<width)-1)-COUNT]
    states=run(region,dict(base=Pointer(ZERO),cursor=Pointer(OFFSET),offset=OFFSET,
               length=LENGTH,capacity=CAPACITY,contents=OFFSET),facts)
    for e,f,_ in states:
        equal(f,e["offset"],ZERO)
        equal(f,e["cursor"].offset,ZERO)
        if possible(f+[LENGTH-ONE]):
            equal(f+[LENGTH-ONE],e["contents"],ZERO)
    require(states,"no reachable compaction exits")
    return {"status":"verified_with_trust","function":spec["helper"],"scope":"guarded compaction block only",
            "entry_offset":region["range"]["begin"]["offset"],"paths":len(states),
            "requires":["The exclusive, live parent and its backing are distinct allocations, with no outstanding views. The base field identifies the backing allocation base and the capacity field equals its writable byte extent.",
                        "The profiling counter and scalar window fields are initialized size_t values. Offset is positive, offset+length <= capacity, cursor=base+offset, and the live bytes are initialized."],
            "ensures":["old live bytes occupy prefix; cursor=base; offset=0; extent and length preserved",
                       "early reserve success establishes room for additional bytes"],
            "trusted":["target fortified memmove implements overlapping snapshot copy on normal return",
                       "input predicate established at block entry"],
            "unverified":["enclosing predicate and its arithmetic","subsequent growth and its caller"]}
