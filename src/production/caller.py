"""Validate a synchronous nullable-reader forwarding callback under a proved provider contract."""
import re
from verify import body, kids, one, parameters, require, oblige, typ, walk


def check_forwarder(ast, entry, providers, spec):
    keys = {"context_type", "context_field", "payload_type", "request_field", "request_type", "receiver_field"}
    require(isinstance(spec, dict) and set(spec) == keys and
            all(isinstance(v, str) and re.fullmatch(r"[A-Za-z_]\w*", v) for v in spec.values()),
            "invalid forwarding declaration roles")
    require(len(providers) == 1, "forwarding requires one checked dynamic implementation")
    provider, = providers
    contract = providers[provider]
    method = contract.get("mutable_method", {})
    require(method.get("permission") == "exclusive" and method.get("precondition") == "positive-limit",
            "forwarding arbitrary input length requires a checked positive-limit method")
    fn, = [n for n in kids(ast) if n["kind"] == "FunctionDecl" and n.get("name") == entry]
    ctx = spec["context_type"] + " *"
    payload = spec["payload_type"] + " *"
    request = spec["request_type"] + " *"
    receiver = contract["interface"] + " *"
    require(fn.get("storageClass") == "static" and typ(fn) == f"int ({ctx}, const char *, size_t)" and
            all(n["kind"] in ("ParmVarDecl", "CompoundStmt") for n in kids(fn)) and
            all(not kids(p) for p in parameters(fn)), "invalid scoped forwarding callback ABI")
    param, span, count = parameters(fn)
    env = {param["id"]: "context", span["id"]: "span", count["id"]: "count"}
    fields = {n["id"]:n for t in kids(ast) if t["kind"] == "RecordDecl"
              for n in kids(t) if n["kind"] == "FieldDecl"}
    # Each projection is typed by the receiver's verified role, resolved C field
    # declaration, and expected result. A membership name alone cannot dispatch.
    callback_type = f"int (*)({receiver}, const char *, size_t)"
    edges = {("context", spec["context_field"]): ("erased", "void *"),
             ("payload", spec["request_field"]): ("request", request),
             ("request", spec["receiver_field"]): ("reader", receiver),
             ("reader", method["member"]): ("method", callback_type)}
    receipt = []
    def expr(n):
        k = n["kind"]
        if k == "ParenExpr":
            return expr(one(n))
        if k == "ImplicitCastExpr":
            src = one(n)
            role = expr(src)
            if n["castKind"] == "LValueToRValue" and typ(n) == typ(src):
                return role
            require(n["castKind"] == "BitCast" and role == "erased" and
                    typ(src) == "void *" and typ(n) == payload,
                    "unknown pointer recovery or scalar conversion")
            return "payload"
        if k == "DeclRefExpr":
            ident = n["referencedDecl"]["id"]
            require(ident in env, "untracked binding in scoped callback")
            return env[ident]
        if k == "MemberExpr":
            require(n.get("isArrow") and n["referencedMemberDecl"] in fields, "invalid callback projection")
            decl = fields[n["referencedMemberDecl"]]
            edge = (expr(one(n)), decl["name"])
            require(not kids(decl) and not decl.get("isBitfield") and edge in edges and
                    typ(n) == typ(decl) == edges[edge][1], "unmodeled callback field or type")
            return edges[edge][0]
        if k == "CallExpr":
            fnexpr, *args = kids(n)
            require(expr(fnexpr) == "method" and [expr(a) for a in args] == ["reader", "span", "count"] and
                    typ(n) == "int", "expected exact receiver and input span passed to checked method")
            receipt.append({"operation":"exclusive_call","member":method["member"],
                            "receiver":"request.reader","input":"parameter[1]","count":"parameter[2]"})
            return "dispatch"
        if k == "IntegerLiteral" and typ(n) == "int" and n["value"] in ("0", "1"):
            return int(n["value"])
        if k == "UnaryOperator" and n["opcode"] == "-" and expr(one(n)) == 1:
            return -1
        if k == "BinaryOperator" and n["opcode"] == "<":
            a,b = kids(n)
            require(expr(a) == "dispatch" and expr(b) == 0, "expected negative callback status test")
            return "negative"
        raise ValueError("unsupported scoped-callback expression: " + k)

    def lower(n):
        k = n["kind"]
        if k == "CompoundStmt":
            return ("seq", [lower(x) for x in kids(n)])
        if k == "DeclStmt":
            d = one(n)
            require(d["kind"] == "VarDecl" and not d.get("storageClass") and not d.get("tls"),
                    "only automatic local reference aliases are admitted")
            operand = expr(one(d))
            require((operand,typ(d)) in (("request",request), ("payload",payload), ("reader",receiver)),
                    "unsupported scoped local initializer")
            env[d["id"]] = operand
            return ("alias",)
        if k == "IfStmt":
            cond, yes, *no = kids(n)
            tag = expr(cond)
            require(len(no) <= 1 and tag in ("reader","negative"), "unsupported forwarding branch")
            return ("if",tag,lower(yes),lower(no[0]) if no else ("seq",[]))
        if k == "ReturnStmt":
            result = expr(one(n))
            require(type(result) is int and result in (0,-1), "nonconstant or escaping callback result")
            return ("return",result)
        raise ValueError("unsupported scoped-callback statement: " + k)

    contents = body(fn)
    require(contents and len(list(walk(contents))) <= 256, "missing or oversized scoped callback")
    ir = lower(contents)
    paths = []
    for outcome in ("no_reader", "method_error", "method_success"):
        calls = 0
        def execute(node):
            nonlocal calls
            op = node[0]
            if op == "return":
                return node[1]
            if op == "alias":
                return None
            if op == "if":
                if node[1] == "negative":
                    oblige(outcome != "no_reader", "dispatch through absent reader")
                    calls += 1
                    cond = outcome == "method_error"
                else:
                    cond = outcome != "no_reader"
                return execute(node[2] if cond else node[3])
            for child in node[1]:
                ret = execute(child)
                if ret is not None:
                    return ret
            return None
        result = execute(ir)
        oblige(result == (-1 if outcome == "method_error" else 0) and calls == int(outcome != "no_reader"),
               "expected one guarded call and exact failure propagation")
        paths.append({"case":outcome,"calls":calls,"return":result,"escaped_loans":0})
    return {"status":"verified_with_trust", "function":entry, "judgment":"conditional synchronous forwarding",
            "producer_contracts":[provider], "method_precondition":"positive-limit", "paths":paths,
            "lowered_calls":receipt, "context_projections":spec,
            "assumptions":[
                "The context input and its data field denote live initialized objects of the declared context and payload types; the payload's request pointer is live.",
                "The nullable reader field, if nonnull, denotes a closed package from the checked factory, configured with a positive limit and available for exclusive use with no outstanding loans.",
                "The input is a valid readable span of the supplied count, disjoint from reader and allocator storage throughout the synchronous invocation.",
                "The linked objects use the checked declarations. Concurrent and signal mutation and nonlocal exits are outside this judgment."],
            "ensures":["The receiver remains owned by the enclosing request on every normal exit.",
                       "A present reader receives its original pointer, span base and native count once; the proved method closes its invariant on either result.",
                       "No input pointer is stored or returned. Negative method status returns -1; an absent reader or successful call returns zero."]}
