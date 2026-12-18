#!/usr/bin/env python3
"""M1.1: the caller decoder and the canonical input language, native and Lean.

1. Flat-decoder preservation, evaluated. For every flat caller graph in the repository (graph files, the kernel
   graphs recorded in receipts, the graph suites' cases), Lean evaluates `flatForm`, `inputContract`, and whether
   `decodeCallerNested` (the CLI's only decoder) equals the legacy `decodeCaller`. `decodeCallerNested_flat` proves
   the equality for flat inputs within the limits; the evaluation checks that the corpus is in that domain, and that
   no legacy-accepted input is outside it.
2. Malformed, mixed and ambiguous embedded-graph sequences, derived from the nested chain's kernel graph and a flat
   L3 caller. Each is judged by the native kernel and by the Lean CLI (`invocation`), with the same verdict. The Lean
   CLI has one decoder and no fallback.
3. The canonical input language at its boundaries: the byte limit, the line limit, blank lines, spacing, the
   alphabet and the final line feed. Native contract refusals and Lean `inputContract` must agree in every case.

Synthetic; not production evidence.
"""
import argparse
import json
import re
import subprocess
import sys
from pathlib import Path

parser = argparse.ArgumentParser()
parser.add_argument("--kernel", required=True)
parser.add_argument("--lean", required=True)
parser.add_argument("--modules", required=True)
parser.add_argument("--work", required=True, type=Path)
parser.add_argument("--results", required=True, type=Path)
opts = parser.parse_args()
root = Path(__file__).resolve().parents[3]
opts.work.mkdir(parents=True, exist_ok=True)
opts.results.mkdir(parents=True, exist_ok=True)
env = {"PATH": "/usr/bin:/bin", "LC_ALL": "C", "LEAN_PATH": opts.modules}
failures = []
report = {}


def check(label, ok, detail=""):
    print(("ok   " if ok else "FAIL ") + label + (": " + detail if detail and not ok else ""))
    if not ok:
        failures.append(label)


def lean_str(s):
    out = []
    for ch in s:
        if ch == "\\":
            out.append("\\\\")
        elif ch == '"':
            out.append('\\"')
        elif ch == "\n":
            out.append("\\n")
        elif 0x20 <= ord(ch) < 0x7f:
            out.append(ch)
        else:
            out.append("\\u{%x}" % ord(ch))
    return '"' + "".join(out) + '"'


def lean_eval(name, texts, expr):
    """Evaluate `expr` (a Lean function String → String) on each text; one output line per text."""
    path = opts.work / (name + ".lean")
    path.write_text("import ResourceCFG\nopen CRust.ResourceCFG\n" + "".join(
        f"#eval IO.println ({expr} {lean_str(t)})\n" for t in texts))
    run = subprocess.run([opts.lean, str(path)], cwd=opts.work, env=env, capture_output=True, text=True,
                         timeout=36000)
    lines = run.stdout.splitlines()
    if run.returncode != 0 or len(lines) != len(texts):
        sys.exit(f"Lean evaluation {name} failed: rc {run.returncode}, {len(lines)}/{len(texts)} lines\n"
                 f"{run.stderr[-2000:]}")
    return lines


# ---- 1. the flat corpus
corpus = {}
for p in sorted(root.rglob("*.ir")):
    if any(x.startswith("build") for x in p.relative_to(root).parts) or "ci/evidence" in str(p):
        continue
    t = p.read_text(errors="replace")
    if t.startswith("crust-ir 1\n"):
        corpus[str(p.relative_to(root))] = t
for p in sorted(root.glob("tests/ownership_adoption/**/*.json")):
    try:
        d = json.loads(p.read_text())
    except ValueError:
        continue

    def walk(x, k=""):
        if isinstance(x, dict):
            for a, b in x.items():
                walk(b, a)
        elif isinstance(x, list):
            for b in x:
                walk(b, k)
        elif isinstance(x, str) and x.startswith("crust-ir 1\n"):
            corpus[f"{p.relative_to(root)}:{k}:{len(corpus)}"] = x
    walk(d)
for g in sorted(root.glob("tests/contracts/*/graphs.py")):
    src = g.read_text()
    if "# name, caller graph" not in src:
        continue
    ns = {"__file__": str(g)}
    try:
        exec(src.replace("opts = cli.parse_args()", "opts = None")[:src.index("# name, caller graph")], ns)
    except Exception as e:  # noqa: BLE001 - a suite whose prefix needs its own arguments is skipped, and reported
        print(f"note: {g.relative_to(root)} not evaluated ({type(e).__name__})")
        continue
    for i, c in enumerate(ns.get("CASES", [])):
        if isinstance(c, tuple) and len(c) > 1 and isinstance(c[1], str) and c[1].startswith("crust-ir 1\n"):
            corpus[f"{g.relative_to(root)}:{i}"] = c[1]
names = sorted(corpus)
texts = [corpus[n] for n in names]
expr = ('(fun (s : String) => toString (flatForm s) ++ "|" ++ toString (inputContract s) ++ "|" ++ '
        'toString (embeddedCount s) ++ "|" ++ toString ((decodeCaller s).isSome) ++ "|" ++ '
        'toString (decide (decodeCallerNested s = decodeCaller s)) ++ "|" ++ toString ((decodeCallerNested s).isSome))')
rows = lean_eval("flat", texts, expr)
records = []
for n, line in zip(names, rows):
    flat, contract, count, legacy, equal, nested_ok = line.split("|")
    records.append(dict(text=n, flat=flat == "true", contract=contract == "true", count=int(count),
                        legacy_accepts=legacy == "true", nested_equals_legacy=equal == "true",
                        nested_accepts=nested_ok == "true"))
accepted = [r for r in records if r["legacy_accepts"]]
in_domain = [r for r in accepted if r["flat"] and r["contract"] and r["count"] <= 16]
check("flat corpus: %d caller graphs, %d accepted by the legacy decoder" % (len(records), len(accepted)),
      len(accepted) > 0)
check("every legacy-accepted graph is in the theorem's domain (flatForm, inputContract, at most 16 embedded)",
      len(in_domain) == len(accepted), str([r["text"] for r in accepted if r not in in_domain][:5]))
check("on every one, decodeCallerNested (the CLI) equals decodeCaller",
      all(r["nested_equals_legacy"] for r in accepted))
m1_forms = [r["text"] for r in records if not r["legacy_accepts"] and r["nested_accepts"]]
check("a graph the legacy decoder refuses is accepted by the CLI only if it uses M1's forms (not flatForm): %d such, "
      "%s" % (len(m1_forms), m1_forms), all(not r["flat"] for r in records
                                             if not r["legacy_accepts"] and r["nested_accepts"]))
report["flat"] = records

# ---- 2. malformed, mixed and ambiguous embedded-graph sequences
nested = (root / "tests/contracts/dispatch/nonvacuity/nested_f.kernel.ir").read_text()
flat_l3 = (root / "tests/contracts/dispatch/nonvacuity/on_body.kernel.ir").read_text()


def blocks_of(text):
    """The top-level embedded blocks and where they are."""
    out, depth, start = [], 0, None
    lines = text.split("\n")
    for i, l in enumerate(lines):
        w = l.split(" ")
        if (len(w) == 2 and w[0] == "provider") or (len(w) == 3 and w[0] == "provider" and w[2] == "direct"):
            if depth == 0:
                start = i
            depth += 1
        elif l == "end_provider":
            depth -= 1
            if depth == 0:
                out.append((start, i))
    return lines, out


nl, nb = blocks_of(nested)
fl, fb = blocks_of(flat_l3)
h0, h1 = nb[0]
inner = [i for i in range(h0 + 1, h1) if re.fullmatch(r"provider \d+( direct)?", nl[i])]
first_block = next(i for i, l in enumerate(nl) if l == "block 0" and i > h1)


def edit(lines, i, new):
    x = list(lines)
    if new is None:
        del x[i]
    elif isinstance(new, list):
        x[i:i + 1] = new
    else:
        x[i] = new
    return "\n".join(x)


MALFORMED = [
    ("the nested chain, unmodified", nested, "accepted"),
    ("the flat L3 caller, unmodified", flat_l3, "accepted"),
    ("a header indented", edit(nl, h0, "  " + nl[h0]), "refused"),
    ("an inner header indented (it becomes a graph line of h)", edit(nl, inner[0], "  " + nl[inner[0]]), "refused"),
    ("a header with an extra word", edit(nl, h0, nl[h0] + " extra"), "refused"),
    ("a header with a non-numeric id", edit(nl, h0, "provider x direct"), "refused"),
    ("a header's id out of range (2^32)", edit(nl, h0, "provider 4294967296 direct"), "refused"),
    ("`direct` misspelled", edit(nl, h0, nl[h0].replace("direct", "Direct")), "refused"),
    ("a stray end_provider at the top level", edit(nl, first_block, ["end_provider", "block 0"]), "refused"),
    ("an embedded block never closed", "\n".join(nl[:h1] + nl[h1 + 1:]), "refused"),
    ("an extra end_provider inside a block", edit(nl, h1, ["end_provider", "end_provider"]), "refused"),
    ("an inner block's end removed (its parent closes late)",
     edit(nl, next(i for i in range(inner[0], h1) if nl[i] == "end_provider"), None), "refused"),
    ("`provider 1 2 3` inside a block (no header; a graph line of h)",
     edit(nl, inner[0] + 1, ["provider 1 2 3", nl[inner[0] + 1]]), "refused"),
    ("an embedded block after the first block", "\n".join(
        [l for i, l in enumerate(nl) if not h0 <= i <= h1][:first_block - (h1 - h0 + 1) + 1] +
        nl[h0:h1 + 1] + [l for i, l in enumerate(nl) if not h0 <= i <= h1][first_block - (h1 - h0 + 1) + 1:]),
     "refused"),
    ("the same id embedded twice, direct and indirect", edit(nl, h1, ["end_provider"] + nl[h0:h1 + 1]).replace(
        nl[h0], nl[h0].replace(" direct", ""), 1), "refused"),
    ("the flat caller's provider also marked direct (the same summary; its dispatch still needs the interface "
     "binding)", edit(fl, fb[0][0], fl[fb[0][0]] + " direct"), "accepted"),
    ("the flat caller's provider block nested inside itself", edit(fl, fb[0][0], [fl[fb[0][0]], fl[fb[0][0]]]),
     "refused"),
]
(opts.work / "Run.lean").write_text("import ResourceCFG\n")
lean_verdicts = []
for i, (_, t, _) in enumerate(MALFORMED):
    path = opts.work / f"malformed-{i}.ir"
    path.write_text(t)
    run = subprocess.run([opts.lean, "--run", str(opts.work / "Run.lean"), "invocation", str(path)],
                         cwd=opts.work, env=env, capture_output=True, text=True, timeout=3600)
    lean_verdicts.append((run.stdout.strip().splitlines() or ["none"])[-1])
records = []
for (label, t, expected), lv in zip(MALFORMED, lean_verdicts):
    nk = subprocess.run([opts.kernel], input=t, capture_output=True, text=True, timeout=1800)
    nv = "accepted" if nk.returncode == 0 else "unsupported" if "CR9" in nk.stdout + nk.stderr else "rejected"
    lvc = "accepted" if lv == "accepted" else lv
    want = (nv == lvc == "accepted") if expected == "accepted" else (nv != "accepted" and lvc != "accepted")
    check("sequence, %s: native %s, Lean %s" % (label, nv, lvc), want and nv == lvc,
          (nk.stdout + nk.stderr).strip()[:160])
    records.append(dict(case=label, native=nv, lean=lvc, expected=expected))
report["malformed"] = records

# ---- 3. the canonical input language at its boundaries
G = "crust-ir 1\nscalar_function int 32\n"


def exactly(n):
    """A canonical text of exactly n bytes (lines `x`, the last possibly `xx`)."""
    k = n - len(G)
    lines = ["x"] * (k // 2)
    if k % 2:
        lines[-1] = "xx"
    return G + "\n".join(lines) + "\n"


BOUNDARY = [
    ("exactly 1 MiB", exactly(1048576), True),
    ("1 MiB + 1 byte", exactly(1048577), False),
    ("a 4096-byte line", G + "x" * 4096 + "\n", True),
    ("a 4097-byte line", G + "x" * 4097 + "\n", False),
    ("no final line feed", G.rstrip("\n"), True),
    ("two final line feeds (a blank last line)", G + "\n", False),
    ("a blank line inside", "crust-ir 1\n\nscalar_function int 32\n", False),
    ("a line of spaces", "crust-ir 1\n   \nscalar_function int 32\n", False),
    ("indentation", "crust-ir 1\n    scalar_function int 32\n", True),
    ("a trailing space", "crust-ir 1 \nscalar_function int 32\n", False),
    ("a double space between tokens", "crust-ir  1\nscalar_function int 32\n", False),
    ("a tab", "crust-ir\t1\nscalar_function int 32\n", False),
    ("a carriage return", "crust-ir 1\r\nscalar_function int 32\n", False),
    ("a non-ASCII digit", "crust-ir ١\nscalar_function int 32\n", False),
    ("a control character", "crust-ir 1\x01\nscalar_function int 32\n", False),
    ("the empty text", "", False),
]
for i, (_, t, _) in enumerate(BOUNDARY):
    (opts.work / f"boundary-{i}.ir").write_bytes(t.encode())
(opts.work / "Boundary.lean").write_text(
    "import ResourceCFG\nopen CRust.ResourceCFG\n" + "".join(
        f'#eval do let s ← IO.FS.readFile "{opts.work / f"boundary-{i}.ir"}"; IO.println (toString (inputContract s))\n'
        for i in range(len(BOUNDARY))))
run = subprocess.run([opts.lean, str(opts.work / "Boundary.lean")], cwd=opts.work, env=env, capture_output=True,
                     text=True, timeout=3600)
lean_contract = run.stdout.splitlines()
if len(lean_contract) != len(BOUNDARY):
    sys.exit("Lean boundary evaluation failed: " + run.stderr[-1000:])
records = []
for (label, t, expected), lc in zip(BOUNDARY, lean_contract):
    nk = subprocess.run([opts.kernel], input=t.encode(), capture_output=True, timeout=600)
    native_contract = b"canonical input language" not in nk.stdout + nk.stderr
    check("input language, %s: native %s, Lean %s" % (label, "in" if native_contract else "out",
                                                       "in" if lc == "true" else "out"),
          native_contract == (lc == "true") == expected)
    records.append(dict(case=label, bytes=len(t.encode()), native=native_contract, lean=lc == "true",
                        expected=expected))
report["boundary"] = records

(opts.results / "decoder.json").write_text(json.dumps(report, indent=1, sort_keys=True))
print("%d failures; flat corpus %d, sequences %d, boundaries %d" % (
    len(failures), len(report["flat"]), len(MALFORMED), len(BOUNDARY)))
sys.exit(1 if failures else 0)
