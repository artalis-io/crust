"""Conditional composition of reserve, compaction, growth and append for a byte window.

The admission rules match typed, bound AST operations. Each admitted rule has an
explicit contract edge below. Changes to the control skeleton require a new rule.
"""
import argparse
import json
from pathlib import Path

from compact import verify_block
from construction10 import verify as construct, ref
from growth import Reserve, target_size_type
from method import Linear, possible
from multipart import Contract, verify_destructor
from translation import Translation
from verify import body, kids, one, parameters, require, typ, walk
from window import check_window

HERE = Path(__file__).resolve().parent


def spec(name):
    return json.loads((HERE / name).read_bytes())


class Bindings:
    def __init__(self, ast, inventory, width):
        self.decls = {n["id"]: n for n in walk(ast) if "id" in n}
        self.fields = inventory.fields
        self.max = (1 << width) - 1
        self.locals = {}
        self.functions = {}
        self.native = next(
            typ(t) for t in kids(ast) if t["kind"] == "TypedefDecl" and t["name"] == "size_t")
        self.member_types = {
            "alloc":"KlAllocator *", "input":"char *", "input_buf":"char *",
            "config":"KlHttpMultipartConfig", "state":"KlHttpMultipartParserState",
            "last_error":"KlHttpMultipartErrorCode",
            **dict.fromkeys(["input_len","input_off","input_cap","max_input_buffer",
                             "max_total_size","total_received"], "size_t")}
        self.enums = {"KL_HTTP_MP_S_ERROR", "KL_HTTP_MP_S_DONE", "KL_HTTP_MP_ERR_TOTAL_TOO_LARGE",
                      "KL_HTTP_MP_ERR_INPUT_OVERFLOW"}

        self.enum_ids = {}
        for alias in ("KlHttpMultipartParserState", "KlHttpMultipartErrorCode"):
            decl, = [d for d in kids(ast) if d.get("name")==alias and d["kind"]=="TypedefDecl"]
            enum_type = one(decl)
            require(enum_type["kind"]=="EnumType","expected enumerated discriminant")
            enum = self.decls[enum_type["decl"]["id"]]
            require(enum["kind"]=="EnumDecl","missing enum definition")
            for i,tag in enumerate(kids(enum)):
                require(tag["kind"]=="EnumConstantDecl" and typ(tag)=="int","unknown enum representation")
                if kids(tag):
                    initial = one(tag)
                    require(i==0 and initial["kind"]=="ConstantExpr" and initial["value"]=="0" and
                            one(initial)["kind"]=="IntegerLiteral" and one(initial)["value"]=="0",
                            "unknown or aliased discriminant")
                if tag["name"] in self.enums:
                    self.enum_ids[tag["id"]]=tag["name"]
        require(set(self.enum_ids.values())==self.enums,"missing discriminant bindings")

    def function(self, ast, name, signature):
        f, = [f for f in kids(ast) if f.get("name") == name and f["kind"] == "FunctionDecl"]
        require(typ(f) == signature and f.get("storageClass") == "static" and
                all(n["kind"] in ("ParmVarDecl","CompoundStmt") for n in kids(f)) and
                all(not kids(p) for p in parameters(f)), "unsupported declaration of " + name)
        self.functions[f["id"]] = name
        return f

    def bind(self, fn, roles):
        ps = parameters(fn)
        require(len(ps) == len(roles), "parameter binding")
        self.locals = dict(zip([p["id"] for p in ps], roles))

    def expression(self, node):
        k, t = node["kind"], typ(node)
        require(not any(q in t for q in ("volatile", "_Atomic")), "qualified effect")
        if k == "DeclRefExpr":
            d = node["referencedDecl"]
            if d["id"] in self.locals:
                return self.locals[d["id"]]
            if d["id"] in self.functions:
                return self.functions[d["id"]]
            if d["kind"] == "EnumConstantDecl" and d["id"] in self.enum_ids:
                return self.enum_ids[d["id"]]
            require(d["kind"] == "FunctionDecl" and d["name"] in
                    ("__builtin_object_size", "__builtin___memcpy_chk"), "unknown binding")
            return d["name"]
        if k == "IntegerLiteral":
            require((t == "int" and node["value"] in ("0","1")) or
                    (t == self.native and int(node["value"]) == self.max), "unexpected integer")
            return "MAX" if int(node["value"]) == self.max else node["value"]
        if k == "MemberExpr":
            d = self.decls[node["referencedMemberDecl"]]
            receiver = self.expression(one(node))
            field = d["name"]
            require(d["kind"] == "FieldDecl" and self.member_types.get(field) == typ(d) == t and
                    not kids(d) and not d.get("isBitfield"), "unexpected field representation")
            if receiver == "obj":
                require(node.get("isArrow") and d["id"] in self.fields, "foreign parent field")
            else:
                require(receiver == "config" and not node.get("isArrow") and field in
                        ("max_total_size","max_input_buffer"), "unknown nested field")
            return field
        if k == "ParenExpr":
            return self.expression(one(node))
        if k in ("ImplicitCastExpr","CStyleCastExpr"):
            arg = one(node)
            a, c = self.expression(arg), node["castKind"]
            if c == "LValueToRValue":
                require(t == typ(arg), "qualified lvalue conversion")
            elif c == "IntegralCast":
                require((a == "0" and t == "size_t") or
                        (a in self.enums | {"state"} and t in
                         ("unsigned int","KlHttpMultipartParserState","KlHttpMultipartErrorCode")),
                        "lossy scalar conversion")
            elif c == "BitCast":
                if k == "CStyleCastExpr":
                    require(a == "interface" and typ(arg) == "KlHttpBodyReader *" and
                            t == "KlHttpMultipartReader *", "invalid interface origin")
                    return "open-interface"
                require(typ(arg) in ("char *","const char *") and t in ("void *","const void *"),
                        "unknown byte conversion")
            else:
                require(c in ("FunctionToPointerDecay","BuiltinFnToFnPtr") and arg["kind"]=="DeclRefExpr" and
                        arg["referencedDecl"]["kind"]=="FunctionDecl", "unknown implicit effect")
            return a
        args = [self.expression(v) for v in kids(node)]
        if k == "CallExpr":
            return f"{args[0]}({','.join(args[1:])})"
        if k in ("BinaryOperator","CompoundAssignOperator"):
            require(len(args)==2, "binary arity")
            return f"({args[0]}{node['opcode']}{args[1]})"
        if k == "UnaryOperator":
            require(len(args)==1, "unary arity")
            return f"{node['opcode']}{args[0]}"
        raise ValueError("unexpected expression " + k)

    def statement(self, n, block):
        if n is block:
            return "compact"
        k = n["kind"]
        if k == "CompoundStmt":
            return [self.statement(s,block) for s in kids(n)]
        if k == "IfStmt":
            cond, then = kids(n)
            return ("if",self.expression(cond),self.statement(then,block))
        if k == "DeclStmt":
            v = one(n)
            require(v["kind"]=="VarDecl" and not v.get("storageClass") and not v.get("tls") and
                    typ(v) in ("size_t","KlHttpMultipartReader *"), "unsupported local")
            init=self.expression(one(v))
            role="limit" if typ(v)=="size_t" else "obj"
            self.locals[v["id"]]=role
            return ("bind",role,init)
        if k == "ReturnStmt":
            return ("return",self.expression(one(n)))
        return self.expression(n)


def check_control(ast, inventory, width, block_offset):
    b = Bindings(ast,inventory,width)
    reserve = b.function(ast,"mp_input_reserve","int (KlHttpMultipartReader *, size_t)")
    b.function(ast,"mp_grow_buf","int (KlAllocator *, char **, size_t *, size_t, size_t, size_t)")
    append = b.function(ast,"mp_on_data","int (KlHttpBodyReader *, const char *, size_t)")
    # Match the *same* node whose entry/normal and early-return summaries were proved.
    block, = [n for n in walk(body(reserve)) if n["kind"]=="CompoundStmt" and
              n["range"]["begin"].get("offset")==block_offset]
    b.bind(reserve,["obj","n"])
    actual = b.statement(body(reserve),block)
    ok, fail = ("return","0"), ("return","-1")
    want = [
        ("bind","limit","max_input_buffer"),
        ("if","(n>(MAX-input_len))",fail),
        ("if","((limit>0)&&((input_len+n)>limit))",fail),
        ("if","((input_off<=input_cap)&&(n<=((input_cap-input_off)-input_len)))",ok),
        ("if","((input_off>0)&&((input_off>=input_len)||((limit>0)&&(((input_off+input_len)+n)>limit))))","compact"),
        ("if","(mp_grow_buf(alloc,&input_buf,&input_cap,(input_off+input_len),n,limit)<0)",fail),
        "(input=(input_buf+input_off))",ok]
    require(actual==want,"reserve control, call operands, cursor or return differs from composition rule")
    b.bind(append,["interface","source","n"])
    actual = b.statement(body(append),None)
    def error(code):
        return ["(state=KL_HTTP_MP_S_ERROR)",f"(last_error=KL_HTTP_MP_ERR_{code})",fail]
    want = [
        ("bind","obj","open-interface"),
        ("if","(state==KL_HTTP_MP_S_ERROR)",fail),("if","(state==KL_HTTP_MP_S_DONE)",ok),
        ("if","(n==0)",ok),
        ("if","(n>(MAX-total_received))",error("TOTAL_TOO_LARGE")),
        ("if","((max_total_size>0)&&((total_received+n)>max_total_size))",error("TOTAL_TOO_LARGE")),
        ("if","(mp_input_reserve(obj,n)<0)",error("INPUT_OVERFLOW")),
        "__builtin___memcpy_chk((input+input_len),source,n,__builtin_object_size((input+input_len),0))",
        "(input_len+=n)","(total_received+=n)",ok]
    require(actual==want,"append guard, copy range, error or field update differs from composition rule")


def prove_edges(width):
    """Check universal scalar implications on reachable successor cuts.

    Compaction policy may return either decision after offset>0. Its wrapping
    heuristic cannot be used as evidence that room exists.
    """
    dim=8
    def lit(n):
        return Linear((0,)*dim+(n,))
    off,used,cap,n,total,newcap,defer,limit = [
        Linear(tuple(int(i==j) for j in range(dim))+(0,)) for i in range(dim)]
    zero,one,maximum=lit(0),lit(1),lit((1<<width)-1)
    facts=[off,used,cap-off-used,n,total,newcap,defer,used-defer,limit,
           *[maximum-x for x in (cap,n,total,newcap,limit)]]
    checked=[]
    def edge(label, premises, goals):
        known=facts+premises
        require(possible(known),"unreachable composition edge: "+label)
        for goal in goals:
            require(not possible(known+[zero-goal-one]), "unestablished composition edge: "+label)
        checked.append(label)

    end=off+used
    edge("window -> fast room",[cap-end-n],[cap-off,end,cap-end,cap-(off+used+n)])
    edge("window -> compact",[off-one],[off-one,cap-end,used-defer])
    edge("compacted room -> append",[off-one,cap-used-n],[cap-(used+n),used-defer])
    for label,physical in (("original",off),("compacted",zero)):
        before_growth=[n+off+used-cap-one] if label=="original" else [n+off+used-cap-one,off-one]
        edge(label+" -> growth",before_growth,[physical,cap-physical-used,maximum-physical-used])
        edge(label+" growth failure -> window",before_growth,[cap-physical-used,used-defer])
        room=[*before_growth,newcap-physical-used-n]
        edge(label+" growth success -> rebind",room,[newcap-one,newcap-physical,maximum-physical-used-n])
        for case,extent,room_facts in (("growth",newcap,room),("room",cap,[cap-physical-used-n])):
            edge(label+" "+case+" -> memcpy",[*room_facts,n-one,maximum-total-n],
                 [extent-one,extent-physical-used-n,maximum-total-n,maximum-used-n,used+n-defer])
    edge("append -> deferred consume",[n,cap-end-n],[cap-end-n,used+n-defer])
    return checked


def verify(tx, source, audit):
    inventory_spec=spec("multipart.json")
    factory_roles=spec("construction10.json")
    selected=["mp_input_reserve","mp_on_data","mp_grow_buf","kl_realloc","mp_apply_consume",
              factory_roles["factory"],factory_roles["allocate"],inventory_spec["destructor"],
              inventory_spec["release"],*inventory_spec["clear_helpers"]]
    ast,deps=tx.parse(source,audit,selected)
    width=tx.size_width()
    inventory=Contract(ast,inventory_spec)
    require(inventory_spec["allocator_field"]=="alloc" and inventory_spec["projection"]=="base" and
            inventory.concrete=="KlHttpMultipartReader" and inventory.slots.get("input_buf")==("input_cap",0)
            and "input" in inventory_spec["nonowning_fields"],"incompatible destruction inventory")
    require(spec("growth.json")=={"helper":"mp_grow_buf","allocator":"KlAllocator","resize":"kl_realloc"},
            "growth proof bound to a different effect")
    compact_roles={"helper":"mp_input_reserve","concrete":inventory.concrete,"base":"input_buf","cursor":"input",
                   "length":"input_len","capacity":"input_cap","offset":"input_off","counter":"work"}
    require(spec("keel-compact.json")==compact_roles,"incompatible compaction substitution")
    growth=Reserve(ast,spec("growth.json"),width,target_size_type(tx)).check()
    compact=verify_block(ast,spec("keel-compact.json"),width)
    check_control(ast,inventory,width,compact["entry_offset"])
    window=spec("keel-window.json")
    require(window=={**{k:v for k,v in compact_roles.items() if k not in ("counter","helper")},
                     "helper":"mp_apply_consume","count":"input_consumed"},"incompatible consume substitution")
    factory=construct(ast,inventory_spec,factory_roles,width,window)
    destructor=verify_destructor(ast,inventory_spec)
    factory_def, = [f for f in kids(ast) if f.get("name")==factory["function"] and body(f)]
    dispatch_def, = [f for f in kids(ast) if f.get("name")=="mp_on_data" and body(f)]
    setters=[n for n in walk(body(factory_def)) if n.get("opcode")=="=" and kids(n)[0].get("name")=="on_data"]
    require(len(setters)==1 and ref(kids(setters[0])[1])==dispatch_def["id"] and
            setters[0]["range"]["begin"]["offset"]>factory["entry_offset"],"incorrect installed data method")
    consume=check_window(ast,window,width,tx.window_ops[str(source.resolve())][window["helper"]])
    edges=prove_edges(width)
    return {"status":"verified_with_trust","scope":"conditional complete reserve and append definitions",
            "functions":selected[:2],"dependencies":deps,"configuration":tx.profile,
            "arithmetic_edges":edges,"local_replays":{"growth_exits":growth["abstract_exits"],
            "compaction_paths":compact["paths"],"deferred_paths":consume["normal_paths"],
            "factory_cut":factory["entry_offset"],"initial_window":factory["window_at_publication"],
            "destructor_masks":len(destructor["cases"])},
            "requires":["exclusive live original first-member reader, destruction inventory, stable allocator",
                        "nullable zero-capacity empty window or live current byte base of stored extent",
                        "initialized contiguous live suffix, matching cursor and offset, pending <= length",
                        "initialized total, limits, state and work counter; no outstanding parser or storage loans",
                        "positive input remains live and initialized throughout the call, disjoint from the reader, allocator state and all private allocations"],
            "factory_cut_assumptions":factory["assumptions"],
            "trusted":[*growth["requires_resize_hook"],"fortified memmove and memcpy implement specified ranges on normal return",
                       "pinned Clang lowering, rule interpretation and symbolic solver"],
            "ensures":["all exits preserve nullable owned-slot inventory, current extent and valid window",
                       "append success on active nonempty input initializes exactly the appended range and updates both counters",
                       "error may leave the original bytes compacted; deferred count remains within live length"],
            "unverified":["other predecessors of parser advance","constructor before boundary-length guard",
                          "parser protocol correctness, event order and external suspension"],
            "audit":tx.audit_events,"validated_ast_operands":tx.operand_coverage}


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
