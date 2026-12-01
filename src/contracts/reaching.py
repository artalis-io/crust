"""Conservative source reaching definitions for constructor scalar operands."""
from collections import defaultdict

from schema import need


def constructor_origins(functions, entry, effects, byte_fields):
    """Record the defining C expression at scalar reads in an inlined acyclic invocation."""
    nodes = {}
    origins = defaultdict(set)
    unknown = None
    visits = 0

    def place(node, aliases):
        while node.get("kind") in ("ParenExpr", "ImplicitCastExpr", "CStyleCastExpr"):
            if len(node.get("inner", [])) != 1:
                return None
            node = node["inner"][0]
        if node["kind"] == "DeclRefExpr":
            key = node["referencedDecl"]["id"]
            return ("binding", aliases.get(key,key))
        if node["kind"] == "MemberExpr" and node.get("isArrow") and len(node.get("inner",[])) == 1:
            base = place(node["inner"][0],aliases)
            if base and base[0] == "binding":
                return ("field",base[1],node["referencedMemberDecl"])
        return None

    def join(left, right):
        if left is None:
            return right
        if right is None:
            return left
        return {key:value for key,value in left.items() if right.get(key)==value}

    def visit(fn, node, state, aliases, stack):
        nonlocal visits
        visits += 1
        need(visits <= 20000, "constructor reaching-definition budget exceeded")
        kind, children = node["kind"], node.get("inner",[])
        ident = (fn,node.get("id"))
        nodes[ident]=node
        if kind in ("DeclRefExpr","MemberExpr"):
            key = place(node,aliases)
            origins[ident].add(state.get(key,unknown))
        if kind == "UnaryExprOrTypeTraitExpr":
            return state
        if kind == "IfStmt":
            condition = visit(fn,children[0],state,aliases,stack)
            yes=visit(fn,children[1],condition.copy(),aliases,stack)
            no=(visit(fn,children[2],condition.copy(),aliases,stack) if len(children)==3 else condition)
            return join(yes,no)
        if kind == "BinaryOperator" and node.get("opcode") in ("&&","||"):
            left=visit(fn,children[0],state,aliases,stack)
            return join(left,visit(fn,children[1],left.copy(),aliases,stack))
        if kind == "BinaryOperator" and node.get("opcode") == "=":
            left,right=children
            state=visit(fn,right,state,aliases,stack)
            if left["kind"] == "ArraySubscriptExpr":
                base = place(left["inner"][0],aliases)
                if base and base[0] == "field" and base[-1] in byte_fields:
                    # An admitted byte write can update the owned child only.
                    # Its index still reads source bindings in the current state.
                    return visit(fn,left,state,aliases,stack)
            key=place(left,aliases)
            if key:
                if key[0]=="binding":
                    state={k:v for k,v in state.items() if k[:2] != ("field",key[1])}
                else:
                    # An alias may refer to this same field through another binding.
                    state={k:v for k,v in state.items() if k[0]!="field" or k[-1]!=key[-1]}
                state[key]=(fn,right["id"])
            else:
                state={}
            return state
        if kind=="CallExpr":
            target=children[0]
            while target.get("kind") in ("ParenExpr","ImplicitCastExpr"):
                target=target["inner"][0]
            name=target.get("referencedDecl",{}).get("name")
            for arg in children[1:]:
                state=visit(fn,arg,state,aliases,stack)
            if name in functions and name not in effects:
                need(name not in stack and len(stack)<9,"unsupported recursion in scalar binding check")
                params,body=functions[name]
                need(len(params)==len(children)-1,"constructor helper arity")
                inner=state.copy()
                helper_aliases={}
                for param,arg in zip(params,children[1:]):
                    pid=param["id"]
                    actual=place(arg,aliases)
                    if actual and "*" in param["type"]["qualType"]:
                        helper_aliases[pid]=actual[1]
                    else:
                        inner["binding",pid]=(fn,arg["id"])
                result=visit(name,body,inner,helper_aliases,stack+(name,))
                if result is None:
                    return {}
                return {k:v for k,v in result.items() if k[0]=="field" or k in state}
            if name in effects and effects[name][0]=="try_alloc_with":
                return state
            return {k:v for k,v in state.items() if k[0]!="field"}
        if kind in ("WhileStmt","DoStmt","ForStmt","GotoStmt","SwitchStmt"):
            return {}
        for child in children:
            if state is None:
                break
            state=visit(fn,child,state,aliases,stack)
        if kind=="ReturnStmt":
            return None
        if kind=="VarDecl" and children:
            state["binding",node["id"]]=(fn,children[-1]["id"])
        return state

    params,body=functions[entry]
    visit(entry,body,{}, {},(entry,))
    result = {}
    for read, definitions in origins.items():
        if len(definitions) == 1 and unknown not in definitions:
            fn, ident = next(iter(definitions))
            result[read] = (fn,nodes[fn,ident])
    return result
