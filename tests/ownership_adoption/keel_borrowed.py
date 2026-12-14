"""Keel borrowed-receiver providers: `buf_on_complete`, `buf_on_error` and `buf_on_data`.

Runs on the unmodified Keel source at the pinned `keel-alignment` revision
`ee63966` (`src/protocols/http/http_body_reader_buffer.c`; previously `cab77b02` and `e987b54d`), configured by
Keel's own `make alloc-alignment`. Both functions are `(void)self;`.

1. **Verification, both routes.** Each function is verified under its
   borrowed-receiver contract (`keel/buf_on_complete.json`,
   `keel/buf_on_error.json`): the entry premises of `buf_destroy`'s frozen
   contract, with E3 a shared loan (the caller keeps ownership). Both the
   Python/Lean route (`verified_with_trust`, Lean replay accepted) and the
   native route (`native_verified`) are required, with identical graphs,
   trusted premises, guarantees and correspondence records.
2. **Exit states.** The native kernel's and Lean's return states
   (`borrow-exits`) are identical, and the borrowed-return check holds of each.
3. **Controls on the production source:**
   - the same functions under an exclusive receiver also verify;
   - the same functions under the consumed-record contract (`owned`,
     `consume`) are rejected: the record is not discharged (borrowing is not
     consuming);
   - `buf_destroy` under a borrowed contract is rejected: it releases the lent
     record.
4. **`buf_on_data` (M5):** the complete unmodified function, verified by both
   routes under its published contract (`keel/buf_on_data.json`): an exclusive
   loan of the record; the entry scalars `len`, `cap`, `max_size` with their
   relations (E8, E9); the non-null child (E5: the factory installs a live child
   of at least one byte or returns NULL, and `buf_on_data` keeps the old child
   when the reallocation fails); the initialized prefix `len` (E10); both exit
   relations and the initialized prefix as exit obligations; `kl_realloc`
   under its published contract record (`keel/kl_realloc.contract.ee63966.json`,
   R1-R5, each premise's published sentence found in the pinned header), with
   content preservation (R5); and the byte source `data` with its trusted caller
   premises (a readable, initialized region of `len` bytes, valid throughout the
   call; non-overlap; no interfering writer), declared in the contract and not
   established. Controls: the same function without R5, with a nullable child,
   and without each byte-source premise is refused by both routes identically;
   the earlier contracts' refusals are kept.

Receipts are produced only for functions that verify. With `--write`, they are
written as the committed ones; otherwise they are compared with them. This is
not a call sequence, dispatch or lifecycle, and makes no composition claim.
"""
import argparse
import hashlib
import json
import re
import subprocess
import sys
import tempfile
from pathlib import Path

PIN = "ee63966dcffc2f9392d22fb4d2d8f1f1cf8a3278"
CONFIGURED_SHA256 = "1dfa4738e8b92fb99d56981794e1c7c0e945a9796226732a7d296308828c8a04"
SOURCE = "src/protocols/http/http_body_reader_buffer.c"
PROVIDERS = ("buf_on_complete", "buf_on_error")
FULL = "buf_on_data"  # M5: the complete function, under keel/buf_on_data.json
ALLOCATOR_HEADER = "include/keel/allocator.h"
HERE = Path(__file__).resolve().parent
ROOT = HERE.parents[1]
HISTORICAL_REVISION = "e987b54dd1d05cc5d1a0ef4205b417a663a341c8"
# Receipts per pinned revision: keel/borrowed/*.receipt.json are the historical ones (e987b54d), kept
# unchanged; a later pin has its own directory.
COMMITTED = HERE / "keel/borrowed" if PIN == HISTORICAL_REVISION else HERE / "keel/borrowed" / PIN[:12]

cli = argparse.ArgumentParser(description=__doc__)
for flag in ("root", "driver", "crust", "kernel", "lean", "system", "results"):
    cli.add_argument("--" + flag, required=True, type=Path)
cli.add_argument("--write", action="store_true", help="write the receipts as the committed ones")
opts = cli.parse_args()
sys.path[:0] = [str(ROOT / "src/contracts")]
from lean_model import model_directory  # noqa: E402

failures, checks = [], []


def check(label, ok, detail=None):
    print(f"{'ok  ' if ok else 'FAIL'} {label}{': ' + json.dumps(detail)[:300] if detail is not None else ''}")
    checks.append({"check": label, "ok": bool(ok), "detail": detail})
    if not ok:
        failures.append(label)


root = opts.root.resolve()
revision = subprocess.run(["git", "-C", str(root), "rev-parse", "HEAD"], capture_output=True, text=True).stdout.strip()
dirty = subprocess.run(["git", "-C", str(root), "status", "--porcelain", "--untracked-files=no"], capture_output=True,
                       text=True).stdout.strip()
check("Keel is the pinned revision, with unmodified tracked sources", revision == PIN and not dirty,
      {"revision": revision, "modified": dirty[:200]})
make = subprocess.run(["make", "-C", str(root), "alloc-alignment"], capture_output=True, text=True, timeout=600)
directory = re.search(r"configured include directory[^:]*: (\S+)", make.stdout)
configured = root / directory.group(1) if directory else None
header = configured / "keel/alloc_config.h" if configured else None
config_sha = hashlib.sha256(header.read_bytes()).hexdigest() if header and header.exists() else None
check("Keel configures its allocation alignment, with the pinned configured header", config_sha == CONFIGURED_SHA256,
      config_sha)
inc = sum((["-I", str(i)] for i in (configured, root / "include", root / "src")), [])
source = root / SOURCE
destroy_rows = json.loads((HERE / "keel/buf_destroy.json").read_text())
ENTRY = next(r["entry"] for r in destroy_rows if r["function"] == "buf_destroy")
INTERFACE = [r for r in destroy_rows if r["function"] != "buf_destroy"]


def python_route(function, contract):
    run = subprocess.run([str(opts.driver), "--source", str(source), "--admit-function", function, "--contracts",
                          str(contract), "--lean", str(opts.lean), *inc, "--system", str(opts.system)],
                         capture_output=True, text=True, timeout=3600)
    try:
        return json.loads(run.stdout.strip().splitlines()[-1])
    except (ValueError, IndexError):
        return {"status": "<none>", "reason": run.stderr[-300:]}


def native_route(function, contract):
    run = subprocess.run([str(opts.crust), "verify", "--function", function, "--contracts", str(contract), *inc,
                          "--system", str(opts.system), str(source)], capture_output=True, text=True, timeout=1800)
    try:
        return json.loads(run.stdout)
    except ValueError:
        return {"status": "<none>", "reason": run.stderr[-300:]}


def contract(work, function, permissions, effects, result=None, inputs=None, entry=None):
    path = Path(work) / (f"{function}.{permissions[0]['permission']}{'.inputs' if inputs else ''}"
                         f"{'.scalars' if entry else ''}.json")
    row = dict(function=function, linkage="internal", evidence="definition", permissions=permissions,
               effects=effects, result=result or {"void": True}, entry=entry or ENTRY)
    if inputs:
        row["inputs"] = inputs
    path.write_text(json.dumps(INTERFACE + [row]))
    return path


def first_diagnostic(text):
    return next((line.split("error: ", 1)[1] for line in (text or "").splitlines() if "error: " in line),
                (text or "").strip())


receipts = {}
with tempfile.TemporaryDirectory() as work:
    work = Path(work)
    model = model_directory(opts.lean, ("ResourceCFG",), scratch=str(work), formal=ROOT / "formal/lean").path
    (work / "Run.lean").write_text("import ResourceCFG\n")
    env = {"PATH": "/usr/bin:/bin", "LC_ALL": "C", "LEAN_PATH": str(model)}

    # The published kl_realloc contract record: its interface is the one buf_on_data's contract uses,
    # and every premise it binds is published, verbatim, in the pinned header.
    record = json.loads((HERE / "keel/kl_realloc.contract.ee63966.json").read_text())
    blob = subprocess.run(["git", "-C", str(root), "rev-parse", f"HEAD:{ALLOCATOR_HEADER}"], capture_output=True,
                          text=True).stdout.strip()
    header_lines = (root / ALLOCATOR_HEADER).read_text().splitlines()

    def flat(lines):
        return " ".join(" ".join(x.strip().lstrip("/*").split()) for x in lines)
    unbound = [x["id"] for x in record["premises"]
               if not all(" ".join(part.split()) in " ".join(flat(header_lines[a - 1:b]) for a, b in x["lines"])
                          for part in x["published"].split(" ... "))]
    full_rows = json.loads((HERE / f"keel/{FULL}.json").read_text())
    check("kl_realloc: the contract record is the pinned header's (blob), its interface is the one "
          f"{FULL}'s contract uses, with content preservation (R5), and each premise's published sentence is in "
          "its recorded lines",
          blob == record["published_text"]["git_blob"] and record["interface"] in full_rows and
          record["interface"]["parameter"].get("preserves") == "prefix" and
          "R5" in [x["id"] for x in record["premises"]] and not unbound,
          {"blob": blob, "unbound": unbound})

    # 1-2. The borrowed-receiver providers, both routes, and their exit states.
    for function in PROVIDERS + (FULL,):
        published = HERE / f"keel/{function}.json"
        p, n = python_route(function, published), native_route(function, published)
        lean = p.get("witness", {}).get("verdict") if isinstance(p.get("witness"), dict) else None
        check(f"{function}: Python/Lean verified_with_trust with Lean replay accepted",
              p.get("status") == "verified_with_trust" and lean == "accepted",
              {"status": p.get("status"), "lean": lean, "reason": p.get("reason")})
        check(f"{function}: native native_verified", n.get("status") == "native_verified",
              {"status": n.get("status"), "reason": n.get("reason")})
        check(f"{function}: identical graph, trusted premises, guarantees and correspondence record",
              (p.get("lowering") or {}).get("ir") == (n.get("lowering") or {}).get("ir") and
              p.get("requires") == n.get("trusted_premises") and p.get("ensures") == n.get("ensures") and
              p.get("source_correspondence") == n.get("source_correspondence"))
        graph = (p.get("lowering") or {}).get("ir", "")
        path = work / f"{function}.ir"
        path.write_text(graph)
        lean_exits = subprocess.run([str(opts.lean), "--run", str(work / "Run.lean"), "borrow-exits", str(path)],
                                    cwd=work, env=env, capture_output=True, text=True, timeout=600).stdout.splitlines()
        native_exits = subprocess.run([str(opts.kernel), "--borrow-exits"], input=graph, capture_output=True, text=True,
                                      timeout=60).stdout.splitlines()

        def canon(lines):
            out = set()
            for line in lines:
                row = json.loads(line)
                if isinstance(row.get("state"), dict):
                    for live in row["state"]["live"]:
                        live.pop("native", None)
                out.add(json.dumps(row, sort_keys=True))
            return out
        same = canon(native_exits) == canon(lean_exits)
        holds = all('"holds":true' in x for x in lean_exits[:-1]) and lean_exits[-1:] == ['{"verdict":"accepted"}']
        check(f"{function}: native and Lean return states identical, and the borrowed-return check holds of each "
              f"({len(lean_exits) - 1} states)", same and holds, {"native": native_exits[-1:], "lean": lean_exits[-1:]})
        receipts[function] = {"python": p, "native": n}
        if function == FULL:
            continue

        # 3. Controls on the production source.
        exclusive = contract(work, function, [{"parameter": 0, "permission": "exclusive"}], [])
        p2, n2 = python_route(function, exclusive), native_route(function, exclusive)
        check(f"control: {function} under an exclusive receiver also verifies, both routes",
              p2.get("status") == "verified_with_trust" and n2.get("status") == "native_verified",
              {"python": p2.get("status"), "native": n2.get("status")})
        consumed = contract(work, function, [{"parameter": 0, "permission": "owned"}], [{"consume": 0}])
        p3, n3 = python_route(function, consumed), native_route(function, consumed)
        refusal = first_diagnostic(p3.get("reason"))
        check(f"control: {function} under the consumed-record contract is refused, both routes identically "
              f"(a consumed receiver's discard is not an admitted statement)",
              p3.get("status") == n3.get("status") == "unsupported" and refusal == first_diagnostic(n3.get("reason")) and
              "unsupported executable statement in closed invocation" in refusal, refusal)
        # The same graph read as consuming the record: neither engine accepts it. A consumed provider
        # that releases nothing is outside the instance profile, so both refuse it (unsupported).
        consuming = "\n".join(line for line in graph.splitlines() if not line.startswith("receiver ")) + "\n"
        consuming = consuming.replace("aggregate_borrow ", "aggregate_drop ")
        path = work / f"{function}.consumed.ir"
        path.write_text(consuming)
        kernel = subprocess.run([str(opts.kernel)], input=consuming, capture_output=True, text=True, timeout=60)
        replay = subprocess.run([str(opts.lean), "--run", str(work / "Run.lean"), "invocation", str(path)], cwd=work,
                                env=env, capture_output=True, text=True, timeout=600).stdout.strip()
        check(f"control: {function}'s graph read as consuming the record is refused by both engines",
              kernel.returncode == 2 and kernel.stderr.startswith("CR900") and replay == "unsupported",
              {"kernel": kernel.stderr.strip()[:120], "lean": replay})

    lent = contract(work, "buf_destroy", [{"parameter": 0, "permission": "exclusive"}], [])
    p4, n4 = python_route("buf_destroy", lent), native_route("buf_destroy", lent)
    check("control: buf_destroy under a borrowed contract is refused, both routes (releasing the lent record is "
          "outside an exclusive receiver's authority)",
          p4.get("status") == n4.get("status") == "unsupported" and
          "operation outside an exclusive receiver's authority" in (p4.get("reason") or "") and
          "operation outside an exclusive receiver's authority" in (n4.get("reason") or ""),
          {"python": (p4.get("reason") or "")[:120], "native": (n4.get("reason") or "")[:120]})

    # 4. buf_on_data (M5): controls on the complete function. Each changes one element of the published
    # contract; both routes must refuse it, identically.
    def variant(label, edit):
        rows = json.loads(json.dumps(full_rows))
        edit(rows)
        path = work / f"{FULL}.{hashlib.sha256(label.encode()).hexdigest()[:12]}.json"
        path.write_text(json.dumps(rows))
        return path

    def source_without(key):
        def edit(rows):
            del rows[-1]["inputs"][0][key]
        return edit

    def no_r5(rows):
        del next(r for r in rows if r["function"] == "kl_realloc")["parameter"]["preserves"]

    def nullable(rows):
        rows[-1]["entry"]["nullable"] = True

    assessment = {}
    for label, edit, status, fragment in (
            ("without R5 (kl_realloc's replacement keeps no prefix evidence)", no_r5, "rejected",
             "copy into a child without initialized-prefix evidence (a gap)"),
            ("a nullable child (no initialized bytes when the child is null)", nullable, "rejected",
             "declared initialized prefix not established"),
            ("no source region premise (the byte source is only a pointer value)", source_without("region"),
             "unsupported", "provider formal data outside its admitted use (line 39)"),
            ("no non-overlap premise", source_without("disjoint"), "unsupported", ""),
            ("no interference premise", source_without("unshared"), "unsupported", "")):
        path = variant(label, edit)
        p5, n5 = python_route(FULL, path), native_route(FULL, path)
        assessment[label] = {"python": p5.get("status"), "native": n5.get("status"),
                             "reason": first_diagnostic(p5.get("reason")),
                             "native_reason": first_diagnostic(n5.get("reason"))}
        check(f"control: {FULL} {label} is refused by both routes, identically",
              p5.get("status") == n5.get("status") == status and fragment in assessment[label]["reason"] and
              assessment[label]["reason"] == assessment[label]["native_reason"], assessment[label])

    # The earlier contracts (no byte-source premises): the precise refusals, kept.
    # The M2a provider signature admits buf_on_data's declaration (receiver, byte source, size, int);
    # its body is then refused at the first use of a declared formal. Signature admission is not
    # production verification and discharges no obligation.
    SIGNATURE = [{"parameter": 1, "kind": "byte_source"}, {"parameter": 2, "kind": "size"}]
    # M2b adds entry values for len, cap and max_size with their relations; with M2c's comparisons and
    # checked arithmetic, the body is refused first at the byte source's use in memcpy (line 39 at cab77b02 and ee63966, after
    # the length guard of PR #590; line 32 at e987b54d; M5).
    SCALARS = dict(ENTRY, scalars=["len", "cap", "max_size"],
                   relations=[{"le": ["len", "cap"]}, {"le": ["len", "max_size"], "if_positive": "max_size"}])
    for label, result, inputs, entry in (("one-formal contract, void result", {"void": True}, None, None),
                                         ("one-formal contract, int result", {"scalar": True}, None, None),
                                         ("provider signature (M2a): byte source, size, int result",
                                          {"scalar": True}, SIGNATURE, None),
                                         ("entry scalars (M2b): len, cap, max_size and their relations",
                                          {"scalar": True}, SIGNATURE, SCALARS)):
        path = contract(work, "buf_on_data", [{"parameter": 0, "permission": "exclusive"}], [], result, inputs,
                        entry)
        p5, n5 = python_route("buf_on_data", path), native_route("buf_on_data", path)
        assessment[label] = {"python": p5.get("status"), "native": n5.get("status"),
                             "reason": first_diagnostic(p5.get("reason")), "native_reason": first_diagnostic(n5.get("reason"))}
        check(f"assessment: buf_on_data ({label}) is refused by both routes, identically",
              p5.get("status") == n5.get("status") == "unsupported" and
              assessment[label]["reason"] == assessment[label]["native_reason"] and
              # Since M2c the size formal's arithmetic is admitted: the first refusal is the byte source's
              # use in memcpy (M5).
              (not inputs or "provider formal data outside its admitted use (line 39)" in assessment[label]["reason"]),
              assessment[label])

STABLE = ("status", "requires", "trusted_premises", "lowering", "contracts_sha256", "ownership", "ensures",
          "source_correspondence", "verdict", "lean_replay", "source_sha256", "effect", "evidence_class")


USED_SIZE_V2 = ("size: any size_t value; no bound is assumed; used only as lowered: a scalar operand (checked "
                "arithmetic, comparisons, copy lengths) or an argument passed to a verified provider; no property of its "
                "value is assumed beyond its type")
USED_SIZE_V1 = "size: any size_t value; no bound is assumed; not used, except discarded"


def stable(receipt):
    out = {k: receipt.get(k) for k in STABLE if k in receipt}
    if isinstance(receipt.get("witness"), dict):
        out["witness"] = {k: receipt["witness"].get(k) for k in ("verdict", "graph_sha256", "engine")}
    return out


summary = {"keel_revision": PIN, "receipts": {k: {route: stable(r) for route, r in v.items()}
                                              for k, v in receipts.items()},
           "buf_on_data": assessment}
opts.results.mkdir(parents=True, exist_ok=True)
(opts.results / "keel_borrowed.json").write_text(json.dumps({**summary, "checks": checks}, indent=1))
verified = {k for k, v in receipts.items() if v["python"].get("status") == "verified_with_trust" and
            v["native"].get("status") == "native_verified"}
COMMITTED.mkdir(parents=True, exist_ok=True)
for name, content in summary["receipts"].items():
    if name not in verified:
        continue  # receipts only for functions that verify
    path = COMMITTED / f"{name}.receipt.json"
    text = json.dumps(content, indent=1, sort_keys=True).replace(str(root), "<keel>") + "\n"
    # Receipt wording v1 (the committed receipts, kept byte for byte) predates the correction of a used size
    # formal's description (L3 closure review): exactly that line is mapped to its v1 form before the
    # comparison, and nothing else.
    raw = text
    text = text.replace(USED_SIZE_V2, USED_SIZE_V1)
    if opts.write:
        path.write_text(text)
    else:
        committed = path.read_text() if path.exists() else ""
        if raw == committed:
            check(f"receipt {name} equals the committed receipt (raw bytes)", True)
        else:
            # The authorized v1 wording normalization only: every v2 occurrence is a size formal's line (the
            # formal's premise key precedes it), there are exactly as many as the committed receipt has v1
            # lines, and nothing else differs. Premises, guarantees, graphs and statuses are compared as they
            # are, so no other change can pass through the normalization.
            bounded = (raw.count(USED_SIZE_V2) == committed.count(USED_SIZE_V1) > 0 and
                       all(raw[max(0, i - 40):i].endswith("=crust.provider.")
                           for i in [m.start() for m in re.finditer(re.escape(USED_SIZE_V2), raw)]))
            check(f"receipt {name}: differs from the committed receipt in raw bytes only by the authorized v1 "
                  f"size wording", bounded)
            check(f"receipt {name} equals the committed receipt after the authorized v1 size wording normalization "
                  f"(not raw byte equality)", text == committed)
if failures:
    raise SystemExit(f"{len(failures)} Keel borrowed-receiver checks failed")
print("Keel buf_on_complete, buf_on_error and buf_on_data: verified as borrowed-receiver providers by both routes")
