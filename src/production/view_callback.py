"""Nonretaining C callback bodies for a read-only input span and native size."""
from method import Linear, ZERO, ONE, literal, possible
from verify import body, kids, one, parameters, require, typ, unwrap, walk

COUNT = Linear((1,0,0,0,0))


def check_callback(ast, name, width):
    funcs = [n for n in kids(ast) if n["kind"]=="FunctionDecl" and n.get("name")==name]
    require(len(funcs)==1 and typ(funcs[0])=="int (const char *, size_t)", "callback requires an exact span signature")
    fn=funcs[0]
    require(all(n["kind"] in {"ParmVarDecl","CompoundStmt"} for n in kids(fn)), "unsupported callback declaration")
    p,n=parameters(fn)
    require(not kids(p) and not kids(n) and width in (32,64),"unsupported callback parameters")
    size_types = [d for d in kids(ast) if d["kind"]=="TypedefDecl" and d.get("name")=="size_t"]
    require(len(size_types)==1 and typ(size_types[0]) in {"unsigned long","unsigned int","unsigned long long"}
            and one(size_types[0])["kind"]=="BuiltinType","expected unsigned native size")
    allowed={"CompoundStmt","IfStmt","ReturnStmt","ArraySubscriptExpr","ImplicitCastExpr","DeclRefExpr",
             "ParenExpr","IntegerLiteral","BinaryOperator"}
    tree=body(fn)
    require(tree and len(list(walk(tree)))<256,"missing or oversized callback")
    for term in walk(tree):
        require(term["kind"] in allowed,"unsupported callback effect: "+term["kind"])
        if term["kind"]=="DeclRefExpr":
            require(term["referencedDecl"]["id"] in {n["id"],p["id"]},"callback accesses external storage")
        if term["kind"]=="BinaryOperator":
            require(term["opcode"] in {">",">=","<","<=","-"},"callback modifies or exports borrowed storage")
    def prove(facts,v):
        require(not possible(facts+[ZERO-v-ONE]),"callback span or arithmetic obligation unestablished")
    def scalar(node,facts):
        node=unwrap(node,("LValueToRValue",))
        kind=node["kind"]
        if kind=="ImplicitCastExpr" and node["castKind"]=="IntegralCast":
            require(typ(node)=="size_t" and one(node)["kind"]=="IntegerLiteral","unsupported numeric conversion")
            node=one(node)
            kind=node["kind"]
        if kind=="IntegerLiteral":
            require(typ(node)=="int","unsupported numeric constant type")
            return literal(int(node["value"]))
        if kind=="DeclRefExpr":
            require(node["referencedDecl"]["id"]==n["id"],"span pointer cannot be exported")
            return COUNT
        require(kind=="BinaryOperator" and node["opcode"]=="-" and
                node["type"].get("desugaredQualType",typ(node))==typ(size_types[0]),"unsupported index expression")
        a,b=kids(node)
        value=scalar(a,facts)-scalar(b,facts)
        prove(facts,value)
        return value

    reads=0
    exits=0
    def step(node, paths):
        nonlocal reads,exits
        kind=node["kind"]
        if kind=="CompoundStmt":
            for child in kids(node):
                paths=step(child,paths)
            return paths
        if kind=="IfStmt":
            cond,yes,*no=kids(node)
            require(len(no)<=1,"unsupported callback control flow")
            out=[]
            for facts in paths:
                if cond["kind"]=="BinaryOperator" and cond["opcode"] in {">",">=","<","<="}:
                    lhs,rhs=(scalar(x,facts) for x in kids(cond))
                    op=cond["opcode"]
                    d=lhs-rhs if op.startswith(">") else rhs-lhs
                    if len(op)==1: d=d-ONE
                else:
                    d=scalar(cond,facts)-ONE
                for guard,arm in [(d,yes),(ZERO-d-ONE,no[0] if no else None)]:
                    f=facts+[guard]
                    if possible(f): out+=step(arm,[f]) if arm else [f]
            require(len(out)<=64,"callback path budget")
            return out
        require(kind=="ReturnStmt","unsupported callback statement")
        v=unwrap(one(node),("LValueToRValue",))
        if v["kind"]=="ImplicitCastExpr":
            require(v["castKind"]=="IntegralCast" and typ(v)=="int","unsupported callback result")
            v=unwrap(one(v),("LValueToRValue",))
        if v["kind"]=="ArraySubscriptExpr":
            base,idx=kids(v)
            base=unwrap(base,("LValueToRValue",))
            require(base["kind"]=="DeclRefExpr" and base["referencedDecl"]["id"]==p["id"],"foreign span base")
            for f in paths:
                i=scalar(idx,f)
                prove(f,i)
                prove(f,COUNT-i-ONE)
                reads+=1
        else:
            require(v["kind"]=="IntegerLiteral" and typ(v)=="int","only scalar callback results are admitted")
        exits+=len(paths)
        return []
    require(not step(tree,[[COUNT,literal((1<<width)-1)-COUNT]]) and exits,"callback fallthrough")
    return {"function":name,"status":"verified_with_trust","read_paths":reads,"returns":exits,
            "effect":"shared span within invocation; no retention, writes, calls or reentry",
            "requires":["caller supplies a live readable span for count bytes throughout synchronous invocation"]}


def main():
    import argparse
    import json
    import subprocess
    from translation import Translation
    parser=argparse.ArgumentParser(description=__doc__)
    for key in ("clang","audit","source","entry"):
        parser.add_argument("--"+key,required=True)
    parser.add_argument("-I",action="append",default=[])
    parser.add_argument("--headers",action="append",default=[])
    parser.add_argument("--system",action="append",default=[])
    args=parser.parse_args()
    try:
        tx=Translation(args.clang,[args.source],args.I,args.headers,args.system)
        try:
            ast,deps=tx.parse(args.source,args.audit,[args.entry])
            result=check_callback(ast,args.entry,tx.size_width())
            result.update(configuration=tx.profile,dependencies=deps,validated_ast_operands=tx.operand_coverage)
        finally:
            tx.close()
    except (ValueError,KeyError,TypeError,IndexError,OSError,subprocess.SubprocessError) as exc:
        print(json.dumps({"status":"unsupported","reason":str(exc)}))
        return 1
    print(json.dumps(result,sort_keys=True,indent=2))
    return 0


if __name__=="__main__":
    raise SystemExit(main())
