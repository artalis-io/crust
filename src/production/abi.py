"""Compare the public types used by a factory across analyzed translation units."""
import re


def public_abi(ast, factory, *, result_only=False):
    top = ast["inner"]
    declarations = [x for x in top if x.get("kind") == "FunctionDecl" and x.get("name") == factory]
    if not declarations:
        raise ValueError("missing public factory declaration " + factory)
    functions = set()
    for decl in declarations:
        if decl.get("storageClass") == "static" or decl.get("mangledName",factory) not in {factory, "_" + factory}:
            raise ValueError("factory requires ordinary external linkage")
        if any(x["kind"].endswith("Attr") for x in decl.get("inner",[])):
            raise ValueError("attributed factory declaration")
        functions.add(decl["type"]["qualType"])
    if len(functions) != 1:
        raise ValueError("inconsistent public factory declarations")
    signature, = functions
    typedefs = {}
    records = {}
    for node in top:
        if node.get("kind") == "TypedefDecl":
            typedefs.setdefault(node.get("name"),[]).append(node)
        elif node.get("kind") == "RecordDecl":
            records[node["id"]] = node
    # A forwarding callback receives the result interface, never calls the
    # producer, and can see a complete request type where the producer sees
    # only a forward declaration. Compare the complete transitive result ABI.
    remaining = [signature.partition("(")[0] if result_only else signature]
    aliases = {}
    shapes = {}

    def record(key, roots):
        if key in shapes:
            return
        ids = {r["id"] for r in roots}
        for r in records.values():
            if r.get("previousDecl") in ids:
                ids.add(r["id"])
        definitions = [r for i,r in records.items() if i in ids and r.get("completeDefinition")]
        if len(definitions) > 1:
            raise ValueError("ambiguous public record " + key)
        if not definitions:
            shapes[key] = "opaque"
            return
        r, = definitions
        members = []
        for field in r.get("inner",[]):
            if field["kind"] == "FullComment":
                continue
            if (r["tagUsed"] != "struct" or field["kind"] != "FieldDecl" or not field.get("name")
                    or field.get("isBitfield") or any(x["kind"] != "FullComment" for x in field.get("inner",[]))):
                raise ValueError("unsupported public ABI layout " + key)
            spelling = field["type"]["qualType"]
            members.append((field["name"],spelling))
            remaining.append(spelling)
        shapes[key] = members

    while remaining:
        for name in re.findall(r"[A-Za-z_]\w*",remaining.pop()):
            for alias in typedefs.get(name,[]):
                spelling = alias["type"]["qualType"]
                if name in aliases:
                    if aliases[name] != spelling:
                        raise ValueError("inconsistent public typedef")
                    continue
                if any(x["kind"].endswith("Attr") for x in alias.get("inner",[])):
                    raise ValueError("attributed public typedef")
                aliases[name] = spelling
                remaining.append(spelling)
                stack = list(alias.get("inner",[]))
                while stack:
                    node = stack.pop()
                    if node["kind"] == "RecordType":
                        ref = node["decl"]["id"]
                        if ref not in records:
                            raise ValueError("missing public record declaration")
                        record("typedef " + name,[records[ref]])
                    stack.extend(node.get("inner",[]))
            named = [r for r in records.values() if r.get("name") == name]
            if named:
                record("tag " + name,named)
    return {"signature":signature,"typedefs":aliases,"records":shapes}
