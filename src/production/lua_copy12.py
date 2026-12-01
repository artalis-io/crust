"""Check the frozen Lua C path from a parser span to a rooted TString."""
import argparse
import json
from pathlib import Path
import re
import subprocess

from terms12 import function
from translation import Translation, sha
from verify import body, kids, one, parameters, require, typ, walk

HERE = Path(__file__).resolve().parent
API = ("lua_pushlstring",)
STRINGS = ("luaS_newlstr","internshrstr","luaS_hash","luaS_createlngstrobj","createstrobj")
SIGNATURES = {
    "lua_pushlstring": "const char *(lua_State *, const char *, size_t)",
    "luaS_newlstr": "TString *(lua_State *, const char *, size_t)",
    "internshrstr": "TString *(lua_State *, const char *, size_t)",
    "luaS_hash": "unsigned int (const char *, size_t, unsigned int)",
    "luaS_createlngstrobj": "TString *(lua_State *, size_t)",
    "createstrobj": "TString *(lua_State *, size_t, int, unsigned int)",
    "luaS_new": "TString *(lua_State *, const char *)",
    "luaC_step": "void (lua_State *)",
    "luaC_newobj": "GCObject *(lua_State *, int, size_t)",
    "luaM_toobig": "void (lua_State *) __attribute__((noreturn))",
    "growstrtab": "void (lua_State *, stringtable *)",
    "memcmp": "int (const void *, const void *, __size_t)",
    "__builtin___memcpy_chk": "void *(void *, const void *, __size_t, __size_t)",
    "__builtin_object_size": "__size_t (const void *, int)",
    "__builtin_expect": "long (long, long)",
}

def canonical_type(n):
    spelling = typ(n)
    # Clang prints absolute paths for anonymous member types. Bind those through
    # their declaring field instead; no unnamed local/parameter type is admitted.
    return re.sub(r"\((?:unnamed|anonymous) (?:struct |union )?at [^)]*\)", "(anonymous)", spelling)

def lower(ast, selected, native_layout):
    top = kids(ast)
    required_scalars = {"lu_byte":"unsigned char","lua_Integer":"long long",
                        "size_t":"unsigned long","l_mem":"long"}
    for alias,expected in required_scalars.items():
        declarations = [d for d in top if d.get("kind") == "TypedefDecl" and d.get("name") == alias]
        require(declarations and all(d["type"].get("desugaredQualType",typ(d)) == expected
                                      for d in declarations), "unexpected Lua arithmetic ABI: " + alias)
    ts, = [r for r in top if r.get("kind") == "RecordDecl" and r.get("name") == "TString"
           and r.get("completeDefinition")]
    tail = kids(ts)[-1]
    require(tail["kind"] == "FieldDecl" and tail["name"] == "contents" and typ(tail) == "char[1]"
            and not kids(tail) and not tail.get("isBitfield"), "unsupported string tail layout")
    decls = {n["id"]:n for n in top if n["kind"] == "FunctionDecl"}
    fields = {n["id"]:n for n in walk(ast) if n.get("kind") == "FieldDecl"}
    ids = {}
    definitions = {}
    for name in selected:
        f, chain = function(ast,name,SIGNATURES[name],internal=name in {"internshrstr","createstrobj"})
        definitions[name] = f
        ids.update(chain)

    sections = []
    geometry = None
    for name,f in definitions.items():
        local = {p["id"]:p["name"] for p in parameters(f)}
        require(all(not kids(p) for p in parameters(f)) and
                all(x["kind"] in {"ParmVarDecl","CompoundStmt"} for x in kids(f)),
                "unknown string declaration effect")
        seen = set(local.values())
        def expr(n):
            nonlocal geometry
            k = n.get("kind")
            if not k: return "_"
            if k == "ParenExpr": return expr(one(n))
            if k == "DeclRefExpr":
                ref = n["referencedDecl"]
                if ref["id"] in local:
                    return local[ref["id"]]
                d = decls.get(ref["id"],{})
                target = d.get("name")
                require(target in SIGNATURES and typ(d) == SIGNATURES[target] and
                        d.get("mangledName",target) in {target,"_"+target},
                        "uncontracted call in Lua string path")
                if target in definitions:
                    require(ref["id"] in ids, "unlinked local Lua function")
                elif target == "growstrtab":
                    require(d.get("storageClass") == "static" and body(d), "unlinked VM table grow")
                else:
                    require(d.get("storageClass","extern") == "extern" and not body(d),
                            "unexpected imported primitive definition")
                return target
            if k == "MemberExpr":
                field = fields[n["referencedMemberDecl"]]
                require(field["name"] == n["name"] and not field.get("isBitfield") and not kids(field),
                        "unsupported GC field")
                if field["name"] == "contents":
                    require(field["id"] == tail["id"], "unknown string data provenance")
                return expr(one(n)) + ("->" if n["isArrow"] else ".") + field["name"]
            if k == "OffsetOfExpr":
                row = native_layout[name][n["id"]]
                require(not kids(n) and row["record"] == ts["id"] and row["field"] == tail["id"]
                        and 0 < row["offset"] < row["extent"] and geometry is None,
                        "GC allocation offset differs from TString.contents")
                geometry = (row["offset"],row["extent"])
                return "offsetof(TString.contents)"
            if k == "UnaryExprOrTypeTraitExpr":
                require(n["name"]=="sizeof" and not kids(n) and n.get("argType"),
                        "unmodeled size expression")
                return "sizeof("+n["argType"]["qualType"]+")"
            if k == "VarDecl":
                role = n["name"]
                require(not n.get("tls") and not n.get("storageClass") and role not in seen and
                        len(kids(n)) <= 1, "unsupported local in copy path")
                seen.add(role)
                local[n["id"]] = role
                return "var "+canonical_type(n)+" "+role+(" = "+expr(one(n)) if kids(n) else "")
            if k == "DeclStmt": return expr(one(n))
            if k in {"ImplicitCastExpr","CStyleCastExpr"}:
                v = one(n)
                value = expr(v)
                if k == "ImplicitCastExpr" and n["castKind"] == "LValueToRValue":
                    require(typ(n) == typ(v) or (typ(v),typ(n)) == ("const char","char"), "qualified lvalue access")
                    return value
                if k == "ImplicitCastExpr" and n["castKind"] in {"FunctionToPointerDecay","BuiltinFnToFnPtr"}:
                    require(v["kind"]=="DeclRefExpr" and v["referencedDecl"]["kind"]=="FunctionDecl",
                            "unresolved copy callee")
                    return value
                return n["castKind"]+"["+canonical_type(n)+"]("+value+")"
            if k in {"IntegerLiteral","CharacterLiteral","StringLiteral"}:
                return k+"["+typ(n)+"]("+str(n["value"])+")"
            if k in {"BinaryOperator","CompoundAssignOperator","UnaryOperator"}:
                op=n["opcode"] + ("_post" if n.get("isPostfix") else "")
            else:
                require(k in {"CallExpr","ForStmt","ReturnStmt","CompoundStmt","NullStmt","IfStmt",
                              "ArraySubscriptExpr","ConditionalOperator"}, "unsupported Lua operation "+k)
                op=k
            operands = [expr(c) for c in kids(n)]
            if k in {"CompoundStmt","IfStmt","ForStmt"}:
                return op+"\n"+"\n".join("  "+line for arg in operands for line in arg.splitlines())
            return op+"("+", ".join(operands)+")"
        sections.append(name+"\n"+expr(body(f)))
    return "\n\n".join(sections), geometry

def verify(tx, api_path, strings_path, audit):
    parts = []
    dependencies = {}
    for path, names in ((api_path,API),(strings_path,STRINGS)):
        path = Path(path).resolve()
        ast,deps = tx.parse(path,audit,names,layout_operands=True)
        text,geom = lower(ast,names,tx.layouts[str(path)])
        dependencies.update(deps)
        parts.append(text)
    require(geom is not None and tx.size_width() == 64 and geom[1]+41 <= 2**63-1, "unestablished small-string extent")
    rules = (HERE/"lua_copy12.rules").read_text()
    require("\n\n".join(parts)+"\n" == rules, "Lua copy operations, projection, target or control mismatch")
    return {"status":"verified_with_trust","scope":"normal-return non-retention and positive-length copy by the installed Lua string API",
            "functions":[*API,*STRINGS], "outcomes":["table-owned equal short string",
            "fresh short object with length-byte copy, stored in the intern table",
            "fresh long object with length-byte copy"],
            "root":"checked stack TValue stores the TString object, increments stack top, then performs GC check",
            "layout":{"data_offset":geom[0],"sizeof_TString":geom[1],"declared_tail":"char[1]"},
            "assumptions":["On entry the nonempty parser span is readable, disjoint from the VM heap and stable through its last read, including allocation, collection and table growth.",
                "Lua GC provides fresh aligned storage of the requested size or exits nonlocally. A valid VM has initialized, independent interned strings, a writable stack slot, correct GC roots and stable object layout across translation units.",
                "The target permits Lua's trailing char[1] storage idiom across the full allocated extent and tagged GC-union pointer representation. This is a target-specific layout precondition.",
                "Fortified memcpy and memcmp implement their bounded synchronous C byte operations. Lua's oversized-string error does not return. VM primitives receive no parser pointer and cannot access it through ambient aliases."],
            "outside":["strict ISO C array bounds for TString.contents","allocator/collector reentry before last read","error unwinding","iterator retirement"],
            "configuration":tx.profile,"dependencies":dependencies,"rule_sha256":sha(rules.encode())}

def main():
    parser = argparse.ArgumentParser(description=__doc__)
    for name in ("hull","clang","audit","system"):
        parser.add_argument("--"+name,required=True,type=Path)
    a = parser.parse_args()
    lua = a.hull.resolve()/"vendor/lua"
    api,strings = lua/"lapi.c",lua/"lstring.c"
    tx = Translation(a.clang,[api,strings],[lua],[lua],[a.system])
    try:
        report = verify(tx,api,strings,a.audit)
    finally:
        tx.close()
    print(json.dumps(report,sort_keys=True,indent=2))
if __name__=="__main__":
    try: main()
    except (ValueError,KeyError,TypeError,IndexError,OSError,subprocess.SubprocessError) as err:
        print(json.dumps({"status":"unsupported","reason":str(err)}))
        raise SystemExit(1)
