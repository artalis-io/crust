"""Exercise event branches, output identity and suspension edges of Hull's actual Lua consumer."""
import argparse
from copy import deepcopy
from pathlib import Path
import sys

sys.path.insert(0, str(Path(__file__).resolve().parents[2] / "src/production"))
from consumer11 import admission, check_consumer
from verify import Rejected, body, kids, one, walk


def exercise(ast, provider_tags):
    drive, = [f for f in kids(ast) if f.get("name") == "mp_chunks_drive" and body(f)]
    api = [d for d in kids(ast) if d.get("name") in {"KlHttpMultipartEvent","lua_pushlstring","kl_http_multipart_next","mp_park_and_yield","mp_chunks_continue","hl_lua_async_k_ok","luaL_error"}]
    event = next(d for d in api if d["kind"] == "TypedefDecl" and d["name"] == "KlHttpMultipartEvent")
    enum_id = one(event)["decl"]["id"]
    enum = next(d for d in kids(ast) if d.get("id") == enum_id)
    actual = {"inner":[drive, *api] + ([] if enum in api else [enum])}
    def corrupt(kind):
        tree = deepcopy(actual)
        fn = tree["inner"][0]
        loop = kids(body(fn))[-1]
        statements = kids(kids(loop)[-1])
        _, _, p, l, e, switch = statements
        parser = one(one(e))
        tag, block = kids(switch)
        first, again, *later = kids(block)
        branch = kids(first)[1]
        condition, success = kids(branch)
        copy, ret = kids(success)
        need = next(c for c in later if c["kind"] == "CaseStmt" and
                    any(n.get("referencedDecl",{}).get("name") == "KL_HTTP_MP_EVT_NEED_DATA" for n in walk(c)))
        park = one(kids(need)[1])
        if kind == "wrong output slot": parser["inner"][2] = parser["inner"][3]
        elif kind == "count refers to different binding":
            next(n for n in walk(copy["inner"][-1]) if n["kind"] == "DeclRefExpr")["referencedDecl"]["id"] = one(p)["id"]
        elif kind == "storage retained across iterations": one(p)["storageClass"] = "static"
        elif kind == "copy after yield": success["inner"].insert(0, deepcopy(park))
        elif kind == "yield with pointer context": park["inner"][-1] = copy["inner"][2]
        elif kind == "wrong copied length": copy["inner"][-1] = one(ret)
        elif kind == "resume target is a different driver":
            next(n for n in walk(park["inner"][-2]) if n["kind"] == "DeclRefExpr")["referencedDecl"]["name"] += "_other"
        elif kind == "read on wrong event":
            next(n for n in walk(kids(first)[0]) if n["kind"] == "DeclRefExpr")["referencedDecl"]["name"] = "KL_HTTP_MP_EVT_NEED_DATA"
        elif kind == "fallthrough into incompatible arm": again["kind"] = "NullStmt"
        elif kind == "ignored failure dereference": block["inner"].append(deepcopy(copy))
        elif kind == "wrong event in switch":
            next(n for n in walk(tag) if n["kind"]=="DeclRefExpr")["referencedDecl"]["id"] = one(l)["id"]
        elif kind == "foreign suspension receiver": park["inner"][2] = park["inner"][1]
        elif kind == "shadowed local event tag":
            next(n for n in walk(kids(first)[0]) if n["kind"] == "DeclRefExpr")["referencedDecl"]["id"] = "shadow"
        elif kind == "redirected copy symbol":
            next(n for n in walk(kids(copy)[0]) if n["kind"] == "DeclRefExpr")["referencedDecl"]["id"] = "foreign"
        elif kind == "foreign continuation binding":
            next(n for n in walk(park["inner"][-2]) if n["kind"] == "DeclRefExpr")["referencedDecl"]["id"] = "foreign"
        elif kind == "changed imported enum value":
            decl = next(d for d in kids(tree) if d.get("id") == enum["id"])
            one(kids(decl)[0])["value"] = "11"
        elif kind in {"resume bypasses cancellation", "resume enters wrong driver"}:
            resume = next(d for d in kids(tree) if d.get("name") == "mp_chunks_continue" and body(d))
            guard, restart = kids(body(resume))[-2:]
            if kind == "resume bypasses cancellation":
                kids(guard)[0]["opcode"] = "~"
            else:
                next(n for n in walk(kids(one(restart))[0]) if n["kind"] == "DeclRefExpr")["referencedDecl"]["id"] = "foreign"
        else: raise AssertionError(kind)
        return tree
    cases = ["wrong output slot", "count refers to different binding", "storage retained across iterations",
             "copy after yield", "yield with pointer context", "wrong copied length",
             "resume target is a different driver", "read on wrong event", "fallthrough into incompatible arm",
             "ignored failure dereference", "wrong event in switch", "foreign suspension receiver", "shadowed local event tag", "redirected copy symbol",
             "foreign continuation binding","changed imported enum value","resume bypasses cancellation","resume enters wrong driver"]
    for case in cases:
        try: check_consumer(corrupt(case),provider_tags)
        except Rejected: continue
        raise AssertionError(f"false acceptance of {case}")
    print(f"actual local judgment passed; {len(cases)} semantic corruptions rejected")


if __name__ == "__main__":
    cli = argparse.ArgumentParser()
    for name in ("hull","clang","audit","system"):
        cli.add_argument("--"+name, required=True)
    ast, report = admission(**vars(cli.parse_args()))
    exercise(ast, report["provider_discriminators"])
