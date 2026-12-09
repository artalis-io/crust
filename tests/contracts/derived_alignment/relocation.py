"""Location-independent semantic configuration identity (version 2): relocation controls.

A derived alignment binding records `configuration_identity` (version 2, hashed) and
`configuration_provenance` (absolute paths, diagnostic, not hashed), next to the historical
`configuration_sha256` (version 1, a digest over absolute include directories). Each case
copies a complete configured tree (the source, the library and configuration headers and the
typed-instance headers) to a location, varies it, and runs both routes. Both routes must agree
on the identity in every case. Expected, fixed by hand:

  * the same tree at three locations (different depth and name; one reached through a
    symbolic link): identical identity; the version-1 digest differs between locations;
  * a changed dependency, reordered include roots, a substituted header in an earlier root,
    the same header (same contents) in an earlier root, a root moved from user to system
    search, an absent root, the same root present and empty, an extra definition: each a
    different identity;
  * path-sensitive preprocessing (a dependency expanding __FILE__ into the unit): the same
    tree at two locations gives *different* identities, as the unit itself differs.
Synthetic; not evidence.
"""
import argparse
import hashlib
import json
import shutil
import subprocess
import tempfile
from pathlib import Path

cli = argparse.ArgumentParser(description=__doc__)
for flag in ("crust", "driver", "lean", "clang"):
    cli.add_argument("--" + flag, required=True, type=Path)
opts = cli.parse_args()
ROOT = Path(__file__).resolve().parents[3]
HERE = Path(__file__).resolve().parent
TYPED = ROOT / "tests/contracts/typed_instances"
TARGET = subprocess.check_output([str(opts.clang), "--no-default-config", "-print-effective-triple"], text=True).strip()
PROVENANCE = {"library": "synthetic", "revision": "fixture", "qualification": "tests/contracts/derived_alignment"}
CONFIG = "#ifndef LIB_ALLOC_CONFIG_H\n#define LIB_ALLOC_CONFIG_H\n#define LIB_ALLOC_ALIGNMENT_CONFIGURED 8\n#endif\n"
failures = []


def record(label, ok, detail=None):
    print(f"{'ok  ' if ok else 'FAIL'} {label}{': ' + json.dumps(detail)[:260] if detail is not None else ''}")
    if not ok:
        failures.append(label)


def contract():
    base = json.loads(json.dumps(json.loads((TYPED / "interfaces.json").read_text())["pool"]))
    acquire, = [r for r in base if r["effect"] == "allocator_acquire"]
    acquire["parameter"]["alignment"] = {"derived": {
        "constant": "LIB_ALLOC_ALIGNMENT", "include": "lib/allocator.h", "configuration_header": "lib/alloc_config.h",
        "configuration_sha256": hashlib.sha256(CONFIG.encode()).hexdigest(), "target": TARGET,
        "provenance": PROVENANCE}}
    return base + [{"function": "bound", "linkage": "external", "effect": "scalar_function", "evidence": "definition",
                    "parameter": [{"allocator": 0}]}]


with tempfile.TemporaryDirectory() as work:
    work = Path(work).resolve()
    contracts = work / "contracts.json"
    contracts.write_text(json.dumps(contract()))

    def tree(location, change=None):
        """The configured tree at `location`: src/bound.c, lib/ (the library), config/ (the
        configuration root), typed/ (the typed-instance headers)."""
        location.mkdir(parents=True)
        (location / "src").mkdir()
        shutil.copy(HERE / "fixtures/bound.c", location / "src/bound.c")
        shutil.copytree(HERE / "include", location / "lib")
        (location / "config/lib").mkdir(parents=True)
        (location / "config/lib/alloc_config.h").write_text(CONFIG)
        shutil.copytree(TYPED / "include", location / "typed")
        if change:
            change(location)
        return location

    def run(label, location, roots=None, systems=(), defines=()):
        roots = roots if roots is not None else [location / "config", location / "lib", location / "typed"]
        args = sum((["-I", str(r)] for r in roots), []) + sum((["--system", str(s)] for s in systems), []) + \
            sum((["-D", d] for d in defines), [])
        source = location / "src/bound.c"
        py = subprocess.run([str(opts.driver), "--source", str(source), "--admit-function", "bound", "--contracts",
                             str(contracts), "--lean", str(opts.lean), *args], capture_output=True, text=True,
                            timeout=1800)
        na = subprocess.run([str(opts.crust), "verify", "--function", "bound", "--contracts", str(contracts), *args,
                             str(source)], capture_output=True, text=True, timeout=1800)
        try:
            p = json.loads(py.stdout.strip().splitlines()[-1])
        except (ValueError, IndexError):
            p = {"status": "error", "reason": py.stderr[-300:]}
        try:
            n = json.loads(na.stdout)
        except ValueError:
            n = {"status": "error", "reason": na.stderr[-300:]}
        pb, nb = (p.get("alignment_binding") or [{}])[0], (n.get("alignment_binding") or [{}])[0]
        agree = p.get("status") == "verified_with_trust" and n.get("status") == "native_verified" and \
            pb.get("configuration_identity") == nb.get("configuration_identity") and \
            pb.get("configuration_provenance") == nb.get("configuration_provenance") and \
            pb.get("configuration_sha256") == nb.get("configuration_sha256")
        identity = (nb.get("configuration_identity") or {}).get("sha256")
        record(f"{label}: both routes verify and agree on the identity", agree and bool(identity),
               {"python": p.get("status"), "native": n.get("status"), "identity": identity,
                "reason": (p.get("reason") or n.get("reason") or "")[:120]})
        return {"identity": identity, "v1": nb.get("configuration_sha256"),
                "components": (nb.get("configuration_identity") or {}).get("components")}

    a = run("location A", tree(work / "a"))
    b = run("location B (deeper, another name)", tree(work / "deep/er/checkout-b"))
    (work / "link").symlink_to(work / "deep/er/checkout-b")
    c = run("location C (B through a symbolic link)", work / "link")
    record("relocation: the same tree at three locations has one identity",
           a["identity"] == b["identity"] == c["identity"], [a["identity"], b["identity"], c["identity"]])
    record("relocation: the version-1 digest differs between locations (it is location-bound)", a["v1"] != b["v1"],
           [a["v1"], b["v1"]])

    def differs(label, result, reference=a):
        record(f"{label}: a different identity", result["identity"] not in (None, reference["identity"]),
               [reference["identity"], result["identity"]])

    def edit(path, text):
        return lambda location: (location / path).write_text((location / path).read_text() + text)

    differs("a changed dependency (lib/allocator.h)", run("changed dependency",
                                                          tree(work / "changed", edit("lib/lib/allocator.h", "\n/* edited */\n"))))
    reordered = tree(work / "reordered")
    differs("include roots reordered (resolution unchanged)",
            run("reordered roots", reordered, [reordered / "lib", reordered / "config", reordered / "typed"]))

    def substitute(contents):
        def change(location):
            (location / "earlier/lib").mkdir(parents=True)
            text = (HERE / "include/lib/allocator.h").read_text()
            (location / "earlier/lib/allocator.h").write_text(text + contents)
        return change
    sub = tree(work / "substituted", substitute("\n/* substitute */\n"))
    differs("a substituted lib/allocator.h in an earlier root",
            run("header substitution", sub, [sub / "earlier", sub / "config", sub / "lib", sub / "typed"]))
    same = tree(work / "same-name", substitute(""))
    differs("the same lib/allocator.h (same contents) in an earlier root",
            run("same name and contents in another root", same, [same / "earlier", same / "config", same / "lib",
                                                                 same / "typed"]))
    system = tree(work / "system")
    differs("the library root searched as a system root",
            run("user to system role", system, [system / "config", system / "typed"], systems=[system / "lib"]))
    absent = tree(work / "absent")
    with_absent = run("an absent root", absent, [absent / "config", absent / "missing", absent / "lib", absent / "typed"])
    differs("an absent root", with_absent)
    empty = tree(work / "empty", lambda location: (location / "missing").mkdir())
    present = run("the same root present and empty", empty, [empty / "config", empty / "missing", empty / "lib",
                                                             empty / "typed"])
    differs("an absent root made present (empty)", present, with_absent)
    differs("an extra definition", run("an extra definition", tree(work / "defined"), defines=["LIB_EXTRA=1"]))

    sensitive = edit("lib/lib/allocator.h", '\n_Static_assert(sizeof(__FILE__) > 1, "located");\n')
    s1 = run("path-sensitive preprocessing at location D", tree(work / "d", sensitive))
    s2 = run("path-sensitive preprocessing at location E", tree(work / "else/where/e", sensitive))
    record("path-sensitive preprocessing: relocation changes the unit, so the identity differs",
           s1["identity"] not in (None, s2["identity"]), [s1["identity"], s2["identity"]])

if failures:
    raise SystemExit(f"{len(failures)} relocation controls failed: " + ", ".join(failures))
print("Configuration identity: relocation-invariant for identical trees; every semantic difference distinguished; "
      "both routes agree")
