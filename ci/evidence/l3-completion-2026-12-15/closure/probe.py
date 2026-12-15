import sys, json, glob
from pathlib import Path
p = "/Users/mark/artalis.io/src/crust/tests/contracts/dispatch_source/qualification.py"
text = open(p).read()
cut = text.index("corruptions = 0\nfor label, g, ok in MUTATIONS:")
text = text[:cut] + '''
def python_trace_nolower(g, function, source, rows):
    # the Python checker alone: the admission plugin audits the unit but does not lower the function
    tx = Translation(opts.clang, [source], [str(i) for i in INCLUDES], [], [opts.system], scoped_admission=True)
    trace = {}
    try:
        ast, _ = tx.parse(source, opts.audit, [function], function_contracts=None,
                          literal_array_bounds=True, layout_operands=True, resource_operands=True)
        try:
            check(ast, source, source.read_bytes(), function, g, rows, tx.files[str(source)],
                  sizes=lambda t: tx.type_sizes(source, [t])[t],
                  records=cache(lambda tag, d=(): record_layout(tx, source, ast, tag, d)),
                  containers=lambda r, n, d, o, a=None: container_layout(tx, source, r, n, d, o, a),
                  offsets=lambda t, paths: tx.member_offsets(source, t, paths), trace=trace)
        except (ValueError, KeyError, IndexError, TypeError):
            pass
    finally:
        tx.close()
    return json.loads(json.dumps(trace))
e2_path = contracts("E2 closure probe", [pins[A]], **W)
e2 = native("conn_feed", FIX / "member_write.c", e2_path, ["0=%s" % A])
g = e2["lowering"]["ir"]
e2_rows = in_unit_of([normalize(r) for r in json.loads(e2_path.read_text())], "conn_feed")
out = {}
for src in [FIX / "member_write.c"] + sorted(Path("/Users/mark/.claude/jobs/f96eef8d/tmp/closure/src").glob("*.c")):
    try:
        py = python_trace_nolower(g, "conn_feed", src, e2_rows)
    except ValueError as x:
        py = {"refused": "LOWERING/ADMISSION: " + str(x).split("error: ")[-1].splitlines()[0]}
    na = native_trace(g, "conn_feed", src, e2_path)
    out[src.stem] = dict(python=py.get("refused"), native=na.get("refused"), identical=py == na,
                         py_needs=len(py.get("needs", [])), na_needs=len(na.get("needs", [])))
    print("%-24s python: %-60s native: %-60s identical=%s" % (src.stem, str(py.get("refused"))[:60], str(na.get("refused"))[:60], py == na))
json.dump(out, open("/Users/mark/.claude/jobs/f96eef8d/tmp/closure/probe.json", "w"), indent=1)
'''
sys.argv = [p] + sys.argv[1:]
exec(compile(text, p, "exec"), {"__file__": p, "__name__": "__main__"})
