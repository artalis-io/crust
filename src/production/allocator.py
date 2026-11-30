"""Validate C sized-allocation dispatch wrappers against their linked declarations."""
from verify import body, kids, one, parameters, require, typ


def operand(node):
    # Passing an unmodified C value can introduce only lvalue reads or parentheses.
    while node["kind"] == "ParenExpr" or (node["kind"] == "ImplicitCastExpr" and
                                         node.get("castKind") == "LValueToRValue"):
        node = one(node)
    return node


def argument(node, parameter):
    n = operand(node)
    return (n["kind"] == "DeclRefExpr" and
            n["referencedDecl"]["id"] == parameter["id"] and
            typ(n) == typ(parameter) and not kids(n))


def field(node, owner, member):
    n = operand(node)
    return (n["kind"] == "MemberExpr" and n.get("isArrow") and
            n.get("referencedMemberDecl") == member["id"] and
            typ(n) == typ(member) and argument(one(n), owner))


def allocator_fields(top, overlay):
    name = overlay["allocator_type"]
    aliases = [n for n in top if n["kind"] == "TypedefDecl" and n.get("name") == name]
    require(len(aliases) == 1, "missing allocator ABI type")
    target = one(aliases[0])
    require(target["kind"] == "RecordType" and target.get("decl",{}).get("kind") == "RecordDecl"
            and typ(aliases[0]) == "struct "+name, "unsupported allocator type")
    ids = {target["decl"]["id"]}
    for item in top:
        if item.get("previousDecl") in ids:
            ids.add(item["id"])
    matches = [n for n in top if n.get("id") in ids and n.get("completeDefinition")]
    require(len(matches) == 1 and matches[0]["tagUsed"] == "struct", "invalid allocator layout")
    fields = kids(matches[0])
    require(len(fields) == 4 and all(n["kind"] == "FieldDecl" and not kids(n) and
            n.get("name") and not n.get("isBitfield") for n in fields), "allocator layout effects")
    ops = overlay["required_allocator_ops"]
    require(len(ops) == 3 and len(set(ops)) == 3, "expected three distinct allocator hooks")
    by_name = {n["name"]:n for n in fields}
    hook_types = ["void *(*)(void *, size_t)", "void *(*)(void *, void *, size_t, size_t)",
                  "void (*)(void *, void *, size_t)"]
    for name,expected in zip(ops,hook_types):
        require(name in by_name and typ(by_name[name]) == expected, "hook signature mismatch")
    contexts = [n for n in fields if n["name"] not in ops and typ(n) == "void *"]
    require(len(contexts) == 1, "allocator needs a unique context pointer")
    return [by_name[op] for op in ops],contexts[0]


def definition(top, name, signature):
    decls = [n for n in top if n["kind"] == "FunctionDecl" and n.get("name") == name]
    for f in decls:
        require(typ(f) == signature and f.get("mangledName",name) in (name,"_"+name) and
                f.get("storageClass", "extern") == "extern" and not f.get("inline") and
                all(n["kind"] in ("ParmVarDecl","CompoundStmt") for n in kids(f)) and
                all(not kids(p) for p in parameters(f)), "unqualified wrapper signature required")
    defs = [f for f in decls if body(f) is not None]
    require(len(defs) == 1, "missing unique wrapper definition: "+name)
    return defs[0]


def forward(call, params, hook, context):
    require(call["kind"] == "CallExpr" and len(kids(call)) == 1+len(params),
            "expected one indirect call")
    fn,actual_context,*args = kids(call)
    require(field(fn,params[0],hook) and field(actual_context,params[0],context),
            "wrong allocator instance, callback or context")
    require(all(argument(a,p) for a,p in zip(args,params[1:])), "changed or reordered primitive arguments")


def verify_allocator(ast, overlay, resize=None):
    """Requires the same translation audit of original param types as the provider."""
    top = kids(ast)
    require(not any(n["kind"] == "FileScopeAsmDecl" for n in top), "file-scope assembly")
    hooks,context = allocator_fields(top,overlay)
    alloc_hook,resize_hook,free_hook = hooks
    domain = overlay["allocator_type"] + " *"
    allocate = definition(top,overlay["allocate"],f"void *({domain}, size_t)")
    release = definition(top,overlay["release"],f"void ({domain}, void *, size_t)")
    returned = one(body(allocate))
    require(returned["kind"] == "ReturnStmt", "allocation wrapper must return its hook result")
    forward(one(returned),parameters(allocate),alloc_hook,context)
    stmts = kids(body(release))
    require(len(stmts) == 2 and stmts[0]["kind"] == "IfStmt", "release requires null guard")
    guard = kids(stmts[0])
    require(len(guard) == 2, "unexpected release branch")
    cond = operand(guard[0])
    stop = guard[1]
    if stop["kind"] == "CompoundStmt":
        stop = one(stop)
    require(cond["kind"] == "UnaryOperator" and cond.get("opcode") == "!" and
            argument(one(cond),parameters(release)[1]) and stop["kind"] == "ReturnStmt" and not kids(stop),
            "release guard must return exactly on null base")
    forward(stmts[1],parameters(release),free_hook,context)
    additional = {}
    if resize is not None:
        wrapper = definition(top,resize,f"void *({domain}, void *, size_t, size_t)")
        ret = one(body(wrapper))
        require(ret["kind"] == "ReturnStmt", "resize wrapper must return the hook result")
        forward(one(ret),parameters(wrapper),resize_hook,context)
        additional["resize"] = {"symbol":resize,"hook":resize_hook["name"],"context":context["name"],
                                "arguments":["context","base","old_size","new_size"]}
    return {**additional,"status":"verified_dispatch_with_trusted_hooks", "allocator_type":overlay["allocator_type"],
            "allocate":{"symbol":allocate["name"],"hook":alloc_hook["name"], "context":context["name"],
                        "arguments":["context","size"],"returns":"hook_result"},
            "release":{"symbol":release["name"],"hook":free_hook["name"],"context":context["name"],
                       "arguments":["context","base","size"],"null":"returns_without_call"}}
