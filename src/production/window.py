"""Check a private window-advance helper for all states satisfying its entry predicate."""
from dataclasses import dataclass
from verify import body, kids, one, parameters, require, typ, unwrap, walk
from method import Linear, ZERO, ONE, literal, possible

# Initial symbolic coordinates are physical offset, live length, deferred count and capacity.
OFFSET, LENGTH, COUNT, CAPACITY = [Linear(tuple(int(i == j) for i in range(5))) for j in range(4)]


@dataclass(frozen=True)
class Pointer:
    """Same backing allocation; on the empty path its base may be null."""
    offset: Linear


def validate_window_ir(operations, receipt, fields):
    """Normalize native declaration names into roles and compare executable IR."""
    roles = {name:role for role,name in fields.items()}
    roles["0"]="0"
    independent = {key:(op,roles.get(left),roles.get(right)) for key,(op,left,right) in receipt.items()}
    require(independent == operations, "native field, length, or offset disagrees with lowered window IR")


def check_window(ast, contract, width, receipt):
    required = {"helper","concrete","base","cursor","offset","length","count","capacity"}
    require(set(contract) == required and len(set(contract.values())) == len(required), "invalid window roles")
    require(width in (32,64), "unsupported size_t width")
    from multipart import record
    top = kids(ast)
    fields = {f.get("name"):f for f in kids(record(top,contract["concrete"])) if f["kind"] == "FieldDecl"}
    types = {"base":"char *","cursor":"char *","offset":"size_t","length":"size_t","count":"size_t","capacity":"size_t"}
    for role,expected in types.items():
        f = fields.get(contract[role],{})
        require(typ(f) == expected and not kids(f) and not f.get("isBitfield"),"invalid window field")
    by_id = {fields[contract[r]]["id"]:r for r in types}
    functions = [f for f in top if f.get("name") == contract["helper"] and f["kind"] == "FunctionDecl"]
    require(len(functions) == 1, "expected private helper definition")
    fn = functions[0]
    require(fn.get("storageClass") == "static" and typ(fn) == "void ("+contract["concrete"]+" *)" and
            all(c["kind"] in {"ParmVarDecl","CompoundStmt"} for c in kids(fn)), "unsupported helper ABI")
    param, = parameters(fn)
    require(not kids(param), "effectful parameter")
    sizes = [f for f in top if f.get("name")=="size_t" and f["kind"]=="TypedefDecl"]
    require(len(sizes)==1 and typ(sizes[0]) in {"unsigned long","unsigned long long","unsigned int"} and
            one(sizes[0])["kind"]=="BuiltinType","expected native unsigned size")
    maximum = literal((1<<width)-1)
    def prove(facts, term):
        require(not possible(facts + [ZERO-term-ONE]), "window arithmetic or exit relation unestablished")

    def slot(n):
        require(n["kind"]=="MemberExpr" and n.get("isArrow") and n.get("referencedMemberDecl") in by_id,
                "expected admitted window field")
        root = unwrap(one(n),("LValueToRValue",))
        require(root["kind"]=="DeclRefExpr" and root["referencedDecl"]["id"]==param["id"],"foreign window root")
        return by_id[n["referencedMemberDecl"]]

    def operand(n):
        n = unwrap(n,("LValueToRValue",))
        if n["kind"]=="MemberExpr":
            return slot(n)
        if n["kind"]=="ImplicitCastExpr" and n["castKind"]=="IntegralCast":
            require(typ(n)=="size_t","unsupported integral conversion")
            n = one(n)
        require(n["kind"]=="IntegerLiteral" and n["value"]=="0","unsupported window operand")
        return "0"

    def branch(n,env):
        require(n["kind"]=="BinaryOperator","unsupported condition")
        op,a,b = operations[n["id"]]
        left,right = env[a],env[b]
        require(isinstance(left,Linear) and isinstance(right,Linear),"pointer comparison")
        diff = left-right
        if op=="==":
            return [[diff,ZERO-diff]],[[diff-ONE],[ZERO-diff-ONE]]
        require(op==">=","unsupported window comparison")
        return [[diff]],[[ZERO-diff-ONE]]

    def step(n,env,facts):
        k=n["kind"]
        if k=="ReturnStmt":
            require(not kids(n),"unexpected return value")
            return [(env,facts,True)]
        if k=="CompoundStmt":
            paths=[(env,facts,False)]
            for st in kids(n):
                paths=[case for e,f,done in paths for case in ([(e,f,True)] if done else step(st,e,f))]
                require(len(paths)<=32,"window path budget")
            return paths
        if k=="IfStmt":
            cond,yes,*no=kids(n)
            require(len(no)<=1,"unsupported branch")
            paths=[]
            for clauses,arm in zip(branch(cond,env),[yes,no[0] if no else None]):
                for clause in clauses:
                    f=facts+clause
                    if possible(f):
                        paths.extend(step(arm,env.copy(),f) if arm else [(env.copy(),f,False)])
            return paths
        require(k in {"BinaryOperator","CompoundAssignOperator"},"unsupported window operation")
        op,place,source = operations[n["id"]]
        require(place in {"cursor","offset","length","count"},"write outside window frame")
        v=env[source]
        if op in {"+=","-="}:
            old=env[place]
            require(isinstance(v,Linear),"invalid increment")
            if isinstance(old,Pointer):
                require(op=="+=","unsupported pointer decrement")
                prove(facts,LENGTH-ONE)  # entry window contains live backing bytes
                off=old.offset+v
                prove(facts,off)
                prove(facts,CAPACITY-off)
                v=Pointer(off)
            else:
                v=old+v if op=="+=" else old-v
                prove(facts,v)
                prove(facts,maximum-v)
        else:
            require(op=="=","unsupported assignment")
        require(type(env[place]) is type(v),"window value type mismatch")
        env[place]=v
        return [(env,facts,False)]

    contents=body(fn)
    require(contents and len(list(walk(contents)))<256,"missing or oversized helper")
    allowed={"CompoundStmt","ReturnStmt","IfStmt","MemberExpr","BinaryOperator","CompoundAssignOperator",
             "ImplicitCastExpr","IntegerLiteral","DeclRefExpr","ParenExpr"}
    for node in walk(contents):
        k=node["kind"]
        require(k in allowed,"unmodeled effect in window helper")
        if k=="MemberExpr":
            slot(node)
        elif k=="DeclRefExpr":
            require(node["referencedDecl"]["id"]==param["id"],"external binding in window helper")
        elif k in {"BinaryOperator","CompoundAssignOperator"}:
            require(node["opcode"] in {"==",">=","=","+=","-="},"unmodeled window operator")
        elif k=="ImplicitCastExpr":
            require(node.get("castKind") in {"LValueToRValue","IntegralCast"},"unmodeled window conversion")
    operations={n["id"]:(n["opcode"],*(operand(arg) for arg in kids(n))) for n in walk(contents)
                if n["kind"] in {"BinaryOperator","CompoundAssignOperator"}}
    validate_window_ir(operations,receipt,{r:contract[r] for r in types})
    env=dict(base=Pointer(ZERO),cursor=Pointer(OFFSET),offset=OFFSET,length=LENGTH,count=COUNT,capacity=CAPACITY)
    env["0"]=ZERO
    facts=[OFFSET,LENGTH,COUNT,LENGTH-COUNT,CAPACITY-OFFSET-LENGTH,maximum-CAPACITY]
    paths=step(contents,env,facts)
    for e,f,_ in paths:
        def equal(a,b):
            prove(f,a-b)
            prove(f,b-a)
        equal(e["length"],LENGTH-COUNT)
        equal(e["count"],ZERO)
        equal(e["cursor"].offset,e["offset"])
        prove(f,e["offset"])
        prove(f,CAPACITY-e["offset"]-e["length"])
        # Nonempty remaining bytes must still start at exactly the old suffix.
        if possible(f+[e["length"]-ONE]):
            prove(f+[e["length"]-ONE],e["offset"]-OFFSET-COUNT)
            prove(f+[e["length"]-ONE],OFFSET+COUNT-e["offset"])
    require(paths,"vacuous helper")
    return {"status":"verified_with_trust","function":contract["helper"],"independently_checked_window_operations":len(operations),"normal_paths":len(paths),
            "requires":["exclusive live reader; no outstanding public view","count <= length; offset + length <= capacity",
                        "cursor denotes base plus offset; backing storage live for capacity when nonempty"],
            "ensures":["count = 0","remaining length = entry length - entry count","nonempty window is the original suffix",
                       "cursor and offset agree within the same storage; allocation identity and capacity preserved"]}


def main():
    import argparse
    import json
    from pathlib import Path
    from translation import Translation, sha
    parser=argparse.ArgumentParser(description=__doc__)
    for arg in ("source","overlay","clang","audit"):
        parser.add_argument("--"+arg,required=True)
    parser.add_argument("-I",action="append",default=[])
    for arg in ("headers","system"):
        parser.add_argument("--"+arg,action="append",default=[])
    parser.add_argument("--compaction",action="store_true",help="check the guarded byte-compaction block")
    args=parser.parse_args()
    tx=Translation(args.clang,[args.source],args.I,args.headers,args.system)
    try:
        raw=Path(args.overlay).read_bytes()
        spec=json.loads(raw)
        ast,deps=tx.parse(args.source,args.audit,[spec["helper"]])
        if args.compaction:
            from compact import verify_block
            report=verify_block(ast,spec,tx.size_width())
        else:
            report=check_window(ast,spec,tx.size_width(),tx.window_ops[str(Path(args.source).resolve())][spec["helper"]])
        report.update(configuration=tx.profile,dependencies=deps,overlay_sha256=sha(raw),audit=tx.audit_events,validated_ast_operands=tx.operand_coverage)
        print(json.dumps(report,sort_keys=True,indent=2))
        return 0
    except (ValueError,KeyError,TypeError,IndexError) as exc:
        print(json.dumps({"status":"unsupported","reason":str(exc)}))
        return 1
    finally:
        tx.close()


if __name__=="__main__":
    raise SystemExit(main())
