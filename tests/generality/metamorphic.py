"""Audit semantic-preservation under source transformations, using normal verifier entries."""
import argparse
import ast
import json
from pathlib import Path
import re
import subprocess
import sys
import tempfile
import time

ROOT = Path(__file__).resolve().parents[2]
sys.path.insert(0, str(ROOT / "src/production"))
from translation import Translation
from retirement12 import verify as retirement
from loop12 import verify as loop


def substitute(source, old, new):
    assert source.count(old) == 1, old
    return source.replace(old, new)


def rename(source, names):
    return re.sub(r"\b\w+\b", lambda m: names.get(m[0], m[0]), source)


def emit(label, status, reason, start, expected):
    print(json.dumps(dict(case=label, status=status, detail=reason,
                          elapsed_s=round(time.perf_counter()-start, 3))), flush=True)
    # Previously unsupported equivalences may improve without breaking the audit.
    admissible_improvement = expected == "unsupported" and "negative" not in label and status in {"accepted","verified_with_trust"}
    if status != expected and not admissible_improvement:
        raise AssertionError((label, status, expected))


def generic(args, root):
    lifecycle = (ROOT / "tests/frontend/lifecycle.c").read_text()
    deep = (ROOT / "tests/frontend/deep.c").read_text()
    decl1, decl2 = lifecycle.splitlines(keepends=True)[3:5]
    then = "        return;\n    }\n    inspect(q);\n    destroy(CR_MOVE(q));"
    body = lifecycle[lifecycle.index("{", lifecycle.index("void consume")):]
    extracted = lifecycle[:lifecycle.index("CR_VERIFIED")] + \
        "CR_VERIFIED static void phase(int done) " + body + \
        "CR_VERIFIED void consume(int done) { phase(done); }\n"
    owned_helper = lifecycle[:lifecycle.index("CR_VERIFIED")] + \
        "CR_VERIFIED static void finish(CR_OWN struct Item *q) { destroy(CR_MOVE(q)); }\n" + \
        lifecycle[lifecycle.index("CR_VERIFIED"):].replace("destroy(CR_MOVE(q));", "finish(CR_MOVE(q));")
    cases = [
        ("generic-baseline", lifecycle, "verified_with_trust"),
        ("generic-alpha", rename(lifecycle, {"Item":"Packet","consume":"service","create":"obtain",
            "inspect":"observe","destroy":"release","done":"ending","p":"fresh","q":"owned"}), "verified_with_trust"),
        ("generic-field-baseline", deep, "verified_with_trust"),
        ("generic-field-rename", rename(deep, {"data":"payload","Reader":"Record","release":"dispose"}), "verified_with_trust"),
        ("generic-reorder-prototypes", substitute(lifecycle,decl1+decl2,decl2+decl1), "verified_with_trust"),
        ("generic-extract-integer-helper", extracted, "verified_with_trust"),
        ("generic-inline-integer-helper", lifecycle, "verified_with_trust"),
        ("generic-extract-owning-helper", owned_helper, "unsupported"),
        ("generic-equivalent-else", substitute(lifecycle,then,
             "    } else {\n        inspect(q);\n        destroy(CR_MOVE(q));\n    }"), "verified_with_trust"),
        ("generic-extra-owner-binding", substitute(lifecycle,"CR_OWN struct Item *q = CR_MOVE(p);",
             "CR_OWN struct Item *tmp = CR_MOVE(p);\n    CR_OWN struct Item *q = CR_MOVE(tmp);"), "verified_with_trust"),
        ("generic-negative-control", substitute(lifecycle,"inspect(q);\n    destroy(CR_MOVE(q));",
                                                     "inspect(q);"), "rejected"),
    ]
    for label, src, expected in cases:
        path = root / (label + ".c")
        path.write_text(src)
        start = time.perf_counter()
        run = subprocess.run([args.crust, "check", path], capture_output=True, text=True, timeout=30)
        rows = json.loads(run.stdout)
        assert rows, run.stderr
        status = next((r["status"] for r in rows if r["status"] != "verified_with_trust"), "verified_with_trust")
        assert run.returncode == (status != "verified_with_trust"), run
        if status == "verified_with_trust" and "field" not in label:
            for row in rows:
                effects = {entry.split("=", 1)[1].split()[0] for entry in row["trust"]}
                assert effects == {"crust.trust.create","crust.trust.inspect","crust.trust.destroy"}, row
        emit(label, status, [r.get("message", r["status"]) for r in rows], start, expected)


def production(args, root):
    hull = args.hull.resolve()
    hsrc = hull / "src/hull/cap/body.c"
    driver = hull / "src/hull/runtime/lua/mod_request.c"
    src = hsrc.read_text()
    fn = src[src.index("static void mp_fire_park("):src.index("static int mp_wrap_on_data(")]
    decls = "    HlMultipartResumeFn fn = w->on_resume;\n    void *ctx = w->resume_ctx;"
    helper = "static void clear_park(HlMultipartWrapper *w) { w->on_resume = NULL; w->resume_ctx = NULL; }\n"
    hull_cases = [
        ("hull-baseline", fn, "accepted"),
        ("hull-parentheses", substitute(fn,"if (!fn)", "if (!(fn))"), "accepted"),
        ("hull-local-rename", rename(fn, {"ctx":"saved_context"}), "unsupported"),
        ("hull-reorder-independent-reads", substitute(fn,decls,"\n".join(reversed(decls.splitlines()))), "unsupported"),
        ("hull-extract-clears", helper+substitute(fn,"w->on_resume = NULL;\n    w->resume_ctx = NULL;","clear_park(w);"), "unsupported"),
        ("hull-equivalent-null-test", substitute(fn,"if (!fn)","if (fn == NULL)"), "unsupported"),
        ("hull-negative-retain", substitute(fn,"w->on_resume = NULL;","w->on_resume = fn;"), "unsupported")
    ]
    files = []
    for label, replacement, expected in hull_cases:
        path = root / (label + ".c")
        path.write_text(substitute(src,fn,replacement))
        files.append(path)
    tx = Translation(args.clang, [*files,driver], [hull / d for d in
        ("include", "vendor/lua", "vendor/keel/include", "vendor/sh_arena")] + [driver.parent],
        [driver.parent], args.system)
    try:
        for path, (label, _, expected) in zip(files, hull_cases):
            start = time.perf_counter()
            try:
                assert retirement(tx, path, driver, args.audit)["physical_retirement"] == "unverified"
                status, reason = "accepted", "local dispatch judgment"
            except ValueError as err:
                status, reason = "unsupported", str(err)
            emit(label, status, reason, start, expected)
    finally:
        tx.close()

    keel = args.keel.resolve()
    unit = keel / "src/protocols/http/http_body_reader_multipart.c"
    src = unit.read_text()
    fn = src[src.index("static void mp_on_complete("):src.index("static void mp_on_error(")]
    cases = [
        ("keel-baseline", fn, "accepted"),
        ("keel-local-rename", rename(fn, {"mr":"reader"}), "unsupported"),
        ("keel-temporary", substitute(fn, "mr->stream_ended = 1;", "int one = 1;\n    mr->stream_ended = one;"), "unsupported"),
        ("keel-negative-opposite-effect", substitute(fn, "mr->stream_ended = 1;", "mr->stream_ended = 0;"), "unsupported"),
    ]
    files = []
    for label, replacement, expected in cases:
        path = root / (label + ".c")
        path.write_text(substitute(src,fn,replacement))
        files.append(path)
    error_fn = src[src.index("static void mp_on_error("):src.index("static void mp_destroy(")]
    reordered = root / "keel-reorder-functions.c"
    reordered.write_text(substitute(src, fn + error_fn, error_fn + fn))
    files.append(reordered)
    cases.append(("keel-reorder-functions", None, "accepted"))
    tx = Translation(args.clang,files,[keel/"include",keel/"src",unit.parent],[keel/"src"],args.system)
    try:
        for path, (label, _, expected) in zip(files,cases):
            start = time.perf_counter()
            try:
                assert loop(tx,path,args.audit)["status"] == "verified_with_trust"
                status, reason = "accepted", "conditional parser judgment"
            except ValueError as err:
                status, reason = "unsupported", str(err)
            emit(label, status, reason, start, expected)
    finally:
        tx.close()


def substitute_provider(args, root):
    # Reuse the published synthetic providers without importing a script that runs tests at import.
    module = ast.parse((ROOT / "tests/production/implementations.py").read_text())
    fixtures = {node.targets[0].id: ast.literal_eval(node.value) for node in module.body
                if isinstance(node, ast.Assign) and isinstance(node.value, ast.Constant)}
    path = root / "provider.c"
    header = root / "api.h"
    client = root / "client.c"
    header.write_text(fixtures["HEADER"])
    client.write_text(substitute(fixtures["CLIENT"], "wide(a)", "small(a)"))
    contract = root / "provider.json"
    baseline = None
    for label, record, fields, size, init in [
            ("substitute-provider-a", "Small", "Alloc *allocator; char *bytes; size_t extent;", "8", ""),
            ("substitute-provider-b", "Wide", "size_t tag; size_t extent; char *bytes; Alloc *allocator;",
             "128", "r->tag = 7;")]:
        local = {"bytes":"payload","extent":"capacity","allocator":"pool"} if record == "Wide" else {}
        body = fixtures["PROVIDER"]
        for key, value in [("RECORD",record),("FACTORY","small"),("DESTROY","drop_"+record),
                           ("FIELDS",fields),("EXTENT",size),("INIT",init)]:
            body = body.replace(key,value)
        path.write_text(rename(body,local))
        contract.write_text(json.dumps(dict(factory="small",destructor="drop_"+record,interface="View",
            concrete=record,projection="face",destructor_member="destroy",allocator_type="Alloc",
            allocator_parameter="a",allocator_field=local.get("allocator","allocator"),
            child=local.get("bytes","bytes"),child_size=local.get("extent","extent"),
            allocator_validation="valid",required_allocator_ops=["get","resize","put"],
            allocate="allocate",release="release")))
        start = time.perf_counter()
        run = subprocess.run([args.production,"-I", root,"--client",client,"check","--provider",path,contract],
                             capture_output=True,text=True,timeout=60)
        assert run.returncode == 0, (run.stdout,run.stderr)
        report = json.loads(run.stdout)
        observed = report["public_contracts"],report["client"]["normal_paths"]
        if baseline is None:
            baseline = observed
        assert baseline == observed and observed[1] == 3, observed
        emit(label,"accepted","same public contract and three client exit paths",start,"accepted")


def main():
    parser = argparse.ArgumentParser(description=__doc__)
    for name in ("crust","production","clang","audit","keel","hull"):
        parser.add_argument("--"+name, type=Path, required=True)
    parser.add_argument("--system", action="append", default=[])
    args = parser.parse_args()
    with tempfile.TemporaryDirectory() as work:
        generic(args, Path(work))
        substitute_provider(args, Path(work))
        production(args, Path(work))


if __name__ == "__main__":
    main()
