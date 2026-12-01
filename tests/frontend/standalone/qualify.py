"""Check binding and semantic equivalence, optionally replay both original graphs."""
import argparse
import hashlib
import json
from pathlib import Path
import re
import subprocess
import sys
import tempfile

HERE = Path(__file__).resolve().parent
ROOT = HERE.parents[2]


def main():
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("frontend", type=Path)
    parser.add_argument("--lean", type=Path)
    parser.add_argument("--kernel", type=Path)
    args = parser.parse_args()
    contracts = HERE / "contracts.json"
    graphs = {}
    judgments = []
    for mode, source, options in (("inline", "inline.c", []),
                                  ("external", "release.c", ["--contracts", contracts])):
        rows = json.loads(subprocess.check_output([args.frontend, "dump-ir", *options, HERE / source]))
        row, = [r for r in rows if r["function"] == "release_one"]
        assert row["status"] == "verified_with_trust" and len(row["trust"]) == 1
        assert row["entry_contract"]["consumes"] == [0]
        graph = row["ir"]
        judgments.append((row["entry_contract"], row["trust"], re.sub(r"@\d+", "@line", graph)))
        graphs[mode] = {"ir": graph, "ir_sha256": hashlib.sha256(graph.encode()).hexdigest()}
    assert judgments[0] == judgments[1]
    # Check the same annotated source in production preprocessing mode.
    erased = json.loads(subprocess.check_output([args.frontend, "dump-ir", "--contracts", contracts,
                                                  HERE / "inline.c"]))
    release, = [r for r in erased if r["function"] == "release_one"]
    assert release["ir"] == graphs["inline"]["ir"]
    assert (release["entry_contract"], release["trust"]) == judgments[0][:2]
    with tempfile.TemporaryDirectory() as work:
        source = Path(work) / "provider.c"
        for body in ("", "dispose(value); dispose(value);", "if (value) return; dispose(value);",
                     "extern void other(struct resource *); other(value);"):
            source.write_text((HERE / "release.c").read_text().replace("dispose(value);", body))
            run = subprocess.run([args.frontend, "check", "--contracts", contracts, source], capture_output=True)
            assert run.returncode != 0, body
        flow = (HERE / "inline.c").read_text().replace("struct resource *value)",
            "struct resource *value, CR_OWN struct resource *other, int branch)").replace(
            "dispose(value);", "if (branch) { dispose(value); dispose(other); return; } "
            "dispose(other); dispose(value);")
        source.write_text(flow)
        result = json.loads(subprocess.check_output([args.frontend, "dump-ir", source]))
        row, = [r for r in result if r["function"] == "release_one"]
        assert row["entry_contract"]["consumes"] == [0, 1]
        assert "block 1" in row["ir"]
        graphs["two_owners"] = {"ir": row["ir"], "ir_sha256": hashlib.sha256(row["ir"].encode()).hexdigest()}
        source.write_text(flow.replace("dispose(other)", "dispose(value)", 1))
        assert subprocess.run([args.frontend, "check", source], capture_output=True).returncode != 0
        source.write_text('#include "crust.h"\nstruct resource; struct domain;\n'
            'CR_TRUST_ALLOC_DESTROY void drop(struct domain *, struct resource *);\n'
            'CR_VERIFIED void wrong(CR_ALLOCATOR struct domain *a, CR_OWN struct resource *v) '
            '{ drop(a, CR_MOVE(v)); }\n')
        wrong = subprocess.run([args.frontend, "check", source], capture_output=True)
        assert wrong.returncode != 0 and b'CR006' in wrong.stdout, wrong.stdout
        for key, value in (("parameter", 1), ("linkage", "internal"), ("evidence", "assumed"),
                           ("function", "missing")):
            overlay = json.loads(contracts.read_bytes())
            overlay[0][key] = value
            path = Path(work) / "overlay.json"
            path.write_text(json.dumps(overlay))
            assert subprocess.run([args.frontend, "check", "--contracts", path, HERE / "release.c"],
                                  capture_output=True).returncode != 0
    if args.lean:
        sys.path[:0] = [str(ROOT / "src/contracts"), str(ROOT / "src/admission")]
        from witness import replay
        proof = replay(args.lean.resolve(), args.kernel.resolve(), graphs)
        print(json.dumps({k: v["verdict"] for k, v in proof["functions"].items()}))


if __name__ == "__main__":
    main()
