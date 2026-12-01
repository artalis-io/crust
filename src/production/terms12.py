"""Small closed C AST vocabulary for source-bound transition rules."""
from verify import body, kids, one, parameters, require, typ, walk


class Terms:
    def __init__(self, ast, fn, targets):
        self.bindings = {}
        self.targets = targets
        self.fields = {d["id"]:d for d in walk(ast) if d.get("kind") == "FieldDecl"}
        self.used_names = set()
        for p in parameters(fn):
            require(not kids(p), "unsupported parameter evaluation")
            self.bind(p)
        require(all(n["kind"] in {"ParmVarDecl","CompoundStmt"} for n in kids(fn)),
                "unsupported function declaration")

    def bind(self, d):
        name = d["name"]
        require(d["id"] not in self.bindings and name not in self.used_names and
                not d.get("storageClass") and not d.get("tls"), "ambiguous local role")
        self.bindings[d["id"]] = name
        self.used_names.add(name)

    def convert(self, n):
        a = one(n)
        k, before, after = n["castKind"], typ(a), typ(n)
        arg = self.expr(a)
        if k == "LValueToRValue":
            require(after == before or before == "const " + after or before.removesuffix("const").rstrip() == after or before.replace("(*const)", "(*)") == after, "unexpected lvalue conversion")
            return arg
        if k == "NoOp" and (after == before or after == "const "+before):
            return arg
        if k == "FunctionToPointerDecay" and a.get("kind") == "DeclRefExpr":
            require(a["referencedDecl"]["id"] in self.targets, "unbound function")
            return arg
        if k == "ArrayToPointerDecay":
            require(a["kind"] in ("MemberExpr","StringLiteral") and "[" in before, "unknown array origin")
            return arg
        if k == "NullToPointer" and arg in {"0","null"}:
            return "null"
        # Retain typed conversions until the admitting rule checks the exact pair.
        return f"[{k}:{before}->{after}]({arg})"

    def expr(self, n):
        k = n.get("kind")
        if not k:
            return "_"
        if k == "ParenExpr":
            return self.expr(one(n))
        if k in {"ImplicitCastExpr","CStyleCastExpr"}:
            return self.convert(n)
        if k == "DeclRefExpr":
            d = n["referencedDecl"]
            if d["id"] in self.bindings: return self.bindings[d["id"]]
            require(d["id"] in self.targets,"unknown reference "+d.get("name","?"))
            return self.targets[d["id"]]
        if k == "VarDecl":
            self.bind(n)
            require(len(kids(n)) <= 1, "unsupported local declaration")
            return f"var[{typ(n)}]({n['name']},{self.expr(one(n)) if kids(n) else '_'})"
        if k == "DeclStmt":
            return self.expr(one(n))
        if k == "MemberExpr":
            d = self.fields[n["referencedMemberDecl"]]
            require(d.get("name") == n["name"] and not d.get("isBitfield") and not kids(d),
                    "attributed or overlapping member")
            return ("arrow" if n["isArrow"] else "dot")+f"({self.expr(one(n))},{d['name']})"
        if k in ("IntegerLiteral","CharacterLiteral"):
            require(typ(n) == "int","nonstandard constant")
            return ("ch" if k=="CharacterLiteral" else "") + str(n["value"])
        if k == "StringLiteral":
            return n["value"]
        if k == "UnaryExprOrTypeTraitExpr":
            require(n["name"]=="sizeof" and len(kids(n))==1, "unknown size operand")
            return f"sizeof({self.expr(one(n))})"
        if k in ("BinaryOperator","UnaryOperator","CompoundAssignOperator"):
            op = n["opcode"]
        else:
            ops = {"CallExpr":"call","ArraySubscriptExpr":"at","CompoundStmt":"seq",
                   "IfStmt":"if","ReturnStmt":"ret","ForStmt":"for","WhileStmt":"while"}
            require(k in ops,"unsupported C effect "+k)
            op=ops[k]
        return op+"("+",".join(self.expr(c) for c in kids(n))+")"


def function(ast,name,signature,*,internal=True):
    matches=[d for d in kids(ast) if d.get("kind")=="FunctionDecl" and d.get("name")==name]
    require(matches and (matches[0].get("storageClass")=="static")==internal,
            "incompatible initial linkage "+name)
    ids=set()
    for d in matches:
        require(typ(d)==signature and d.get("mangledName",name) in {name,"_"+name} and
                (not ids or d.get("previousDecl") in ids) and
                (internal or d.get("storageClass")!="static"),"incompatible declaration chain "+name)
        ids.add(d["id"])
    definitions=[d for d in matches if body(d)]
    require(len(definitions)==1,"missing unique body "+name)
    return definitions[0],{d["id"]:name for d in matches}
