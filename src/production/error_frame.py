"""Preservation of an owner inventory by direct scalar-only state transitions."""
from multipart import Contract, verify_destructor, record
from verify import body, direct, kids, one, parameters, require, typ, unwrap, walk


def check_failures(ast, inventory, roles):
    require(set(roles)=={"functions","state_fields","scalar_types","event_type"},"invalid error-frame roles")
    c=Contract(ast,inventory)
    concrete=record(c.top,c.concrete)
    protected={inventory["projection"],inventory["allocator_field"],*c.slots,
               *[s for s,_ in c.slots.values()],*inventory["nonowning_fields"]}
    frame=set(roles["state_fields"])
    require(not frame.intersection(protected),"protocol field overlaps resource invariant")
    fields={f["id"]:f for f in kids(concrete) if f.get("name") in frame}
    scalar=set(roles["scalar_types"])
    for name in scalar:
        if name in ("int","unsigned int"): continue
        declarations=[t for t in c.top if t["kind"]=="TypedefDecl" and t.get("name")==name]
        require(len(declarations)==1 and one(declarations[0])["kind"]=="EnumType","expected direct enum typedef")
    require(roles["event_type"] in scalar and {f["name"] for f in fields.values()}==frame and
            all(typ(f) in scalar and not kids(f) for f in fields.values()),"frame requires plain scalar fields")
    proved={}
    summaries={}
    for name in roles["functions"]:
        fns=[f for f in c.top if f["kind"]=="FunctionDecl" and f.get("name")==name]
        require(len(fns)==1,"ambiguous state helper")
        fn=fns[0]
        params=parameters(fn)
        require(fn.get("storageClass")=="static" and not fn.get("variadic") and
                typ(fn).startswith(roles["event_type"]+" (") and params and
                typ(params[0])==c.concrete+" *" and all(typ(p) in scalar for p in params[1:]) and
                all(not kids(p) for p in params),"wrong state helper signature")
        root=params[0]["id"]
        inputs={p["id"] for p in params[1:]}
        writes=set()
        calls=set()
        def is_root(n):
            n=unwrap(n,("LValueToRValue",))
            return n["kind"]=="DeclRefExpr" and n["referencedDecl"]["id"]==root
        def member(n):
            require(n["kind"]=="MemberExpr" and n.get("isArrow") and is_root(one(n)) and
                    n["referencedMemberDecl"] in fields,"write or access outside protocol frame")
            return fields[n["referencedMemberDecl"]]["name"]
        def expr(n):
            kind=n["kind"]
            if kind=="ParenExpr": return expr(one(n))
            if kind=="ImplicitCastExpr":
                require(n["castKind"] in {"LValueToRValue","IntegralCast"} and typ(n) in scalar,
                        "effectful or pointer cast in scalar expression")
                return expr(one(n))
            if kind=="DeclRefExpr":
                d=n["referencedDecl"]
                require(d["id"] in inputs or d["kind"]=="EnumConstantDecl","untracked scalar input")
            elif kind=="MemberExpr": member(n)
            elif kind=="BinaryOperator":
                require(n["opcode"] in {"==","!="},"effectful or arithmetic condition")
                for x in kids(n): expr(x)
            elif kind=="IntegerLiteral":
                require(typ(n)=="int","non-native literal")
            else: raise ValueError("unsupported state expression "+kind)
        def stm(n):
            k=n["kind"]
            if k=="CompoundStmt":
                returned=False
                for child in kids(n):
                    require(not returned,"unsupported unreachable suffix")
                    returned=stm(child)
                return returned
            if k=="IfStmt":
                cond,yes,*no=kids(n)
                require(len(no)<=1,"unsupported state conditional")
                expr(cond)
                yes_ret=stm(yes)
                no_ret=stm(no[0]) if no else False
                return yes_ret and no_ret
            if k=="ReturnStmt":
                val=one(n)
                if val["kind"]=="CallExpr":
                    callee,*args=kids(val)
                    target=direct(callee)["id"]
                    require(target in proved and len(args)==proved[target] and is_root(args[0]),
                            "unverified parser helper or foreign receiver")
                    calls.add(direct(callee)["name"])
                    for x in args[1:]: expr(x)
                else: expr(val)
                return True
            require(k=="BinaryOperator" and n["opcode"]=="=","unmodeled parser failure effect")
            lhs,rhs=kids(n)
            writes.add(member(lhs))
            expr(rhs)
            return False
        tree=body(fn)
        require(tree and len(list(walk(tree)))<=200 and stm(tree),"state helper not covered through return")
        proved[fn["id"]]=len(params)
        summaries[name]={"writes":sorted(writes),"checked_callees":sorted(calls)}
    discharge=verify_destructor(ast,inventory)
    return {"status":"verified_with_trust","functions":summaries,
            "scope":"preservation of a closed destruction predicate across normal parser failure returns",
            "preserved_presence_masks":len(discharge["cases"]),"assumptions":discharge["assumptions"]+
            ["The parser enters the helper with a valid destruction inventory and initialized protocol scalars."],
            "open":["Whether every predecessor, including partial string construction, reaches the helper with this predicate.",
                    "Protocol correctness of transitions and event selection."]}


def main():
    import argparse
    import json
    import subprocess
    from pathlib import Path
    from translation import Translation, sha
    parser=argparse.ArgumentParser(description=__doc__)
    for arg in ("clang","audit","source","inventory","roles"): parser.add_argument("--"+arg,required=True)
    parser.add_argument("-I",action="append",default=[])
    for arg in ("headers","system"): parser.add_argument("--"+arg,action="append",default=[])
    a=parser.parse_args()
    try:
        raw=Path(a.roles).read_bytes()
        inv=Path(a.inventory).read_bytes()
        roles,spec=json.loads(raw),json.loads(inv)
        tx=Translation(a.clang,[a.source],a.I,a.headers,a.system)
        try:
            ast,deps=tx.parse(a.source,a.audit,[*roles["functions"],spec["destructor"],spec["release"],*spec["clear_helpers"]])
            report=check_failures(ast,spec,roles)
            report.update(configuration=tx.profile,dependencies=deps,roles_sha256=sha(raw),inventory_sha256=sha(inv),
                          validated_ast_operands=tx.operand_coverage)
        finally: tx.close()
    except (ValueError,KeyError,TypeError,IndexError,OSError,subprocess.SubprocessError) as exc:
        print(json.dumps({"status":"unsupported","reason":str(exc)}))
        return 1
    print(json.dumps(report,sort_keys=True,indent=2))
    return 0


if __name__=="__main__":
    raise SystemExit(main())
