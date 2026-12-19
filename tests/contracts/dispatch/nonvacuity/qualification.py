"""L3 non-vacuity: the principal modular soundness theorems apply to admitted dispatch states.

Two kinds of evidence, kept distinct:

1. kernel-checked witnesses (`formal/lean/L3Witness.lean`): `dispatch_replace_extent` and `dispatch_ranges_sound`
   (retained, replaced, null) applied to hand-built admitted return states whose every hypothesis is established by
   kernel evaluation (`decide`, no `native_decide`); the axioms are reported and must be `propext`/`Quot.sound` only;
2. evaluated evidence (`NonVacuity.lean`, run by Lean's interpreter on the compiled model): for the production
   `on_body` dispatch (Keel ee63966, kernel graph b5182f44, provider `buf_on_data`) and the suite caller that
   dispatches `buf_on_data` then `buf_on_complete`, every reachable admitted dispatch, every provider return
   (following `Returns`' constructors), every internal hypothesis of the principal theorems evaluated; and per
   outcome class, valuations satisfying the semantic premises. Interpreter-evaluated: it trusts the compiled
   model, unlike (1).

The kernel cannot evaluate the full pipeline: graph decoding uses Lean's `String` functions and the
Fourier-Motzkin search uses `Std.Range` loops, both well-founded and irreducible for the kernel.
"""
import argparse
import hashlib
import json
import os
import re
import subprocess
import sys
import tempfile
from pathlib import Path

cli = argparse.ArgumentParser(description=__doc__)
cli.add_argument("--lean", required=True)
cli.add_argument("--modules", type=Path, required=True, help="compiled model directory (LEAN_PATH)")
opts = cli.parse_args()
root = Path(__file__).resolve().parents[4]
here = Path(__file__).resolve().parent
ON_BODY_SHA = "b5182f444a9cae178acb0a0bb73765d4f620d5d78247caf37738e27a006eecf7"


def lean_str(s):
    return '"' + s.replace("\\", "\\\\").replace('"', '\\"').replace("\n", "\\n") + '"'


def suite():
    src = (root / "tests/contracts/dispatch/graphs.py").read_text().replace("opts = cli.parse_args()", "opts = None")
    ns = {"__file__": str(root / "tests/contracts/dispatch/graphs.py")}
    exec(src[:src.index("# name, caller graph, expected verdict")], ns)
    return ns


def main():
    failures = []
    on_body = (here / "on_body.kernel.ir").read_text()
    receipt = json.loads((root / "tests/ownership_adoption/keel/dispatch/ee63966dcffc/on_body.receipt.json").read_text())
    if hashlib.sha256(on_body.encode()).hexdigest() != ON_BODY_SHA or \
            receipt["native"]["kernel_graph_sha256"] != ON_BODY_SHA:
        failures.append("on_body fixture is not the receipt's kernel graph")
    provs, cur, buf = {}, None, []
    for line in on_body.split("\n"):
        w = line.split()
        if len(w) == 2 and w[0] == "provider" and w[1].isdigit():
            cur, buf = int(w[1]), []
        elif line == "end_provider":
            provs[cur] = "\n".join(buf)
            cur = None
        elif cur is not None:
            buf.append(line)
    ns = suite()
    defs = {"onBodySrc": on_body, "onBodyProvider0": provs[0], "appendCompleteSrc": ns["borrowed"](ns["APPEND_COMPLETE"]),
            "onDataSrc": ns["P"]["on_data"], "completeSrc": ns["P"]["complete"],
            "e1Src": ns["borrowed"](ns["COMPLETE_ONLY"], child="nullable").replace("entry_initialized 2\n", "", 1),
            # M1: the nested synthetic chain's kernel graphs (tests/contracts/direct_calls/nested.py checks that
            # both routes produce exactly these for f and f')
            "nestedFSrc": (here / "nested_f.kernel.ir").read_text(),
            "nestedVariantSrc": (here / "nested_variant_f.kernel.ir").read_text()}
    env = dict(os.environ, LEAN_PATH=f"{opts.modules}")
    with tempfile.TemporaryDirectory() as work:
        w = Path(work)
        (w / "Src.lean").write_text("import ResourceCFG\nnamespace CRust.ResourceCFG\n" +
                                    "".join(f"def {k} : String := {lean_str(v)}\n" for k, v in defs.items()) +
                                    "end CRust.ResourceCFG\n")
        env["LEAN_PATH"] = f"{opts.modules}:{w}"
        for mod in ("Src",):
            subprocess.run([opts.lean, f"{mod}.lean", "-o", f"{mod}.olean"], env=env, check=True, cwd=w)
        # (1) kernel-checked witnesses
        (w / "L3Witness.lean").write_text((root / "formal/lean/L3Witness.lean").read_text())
        subprocess.run([opts.lean, "L3Witness.lean", "-o", "L3Witness.olean"], env=env, check=True, cwd=w)
        names = ["w_replace_extent", "w_value", "w_ranges_retained", "w_ranges_replaced", "w_ranges_null",
                 "w_child_bindings", "w_entry_live", "w_entry_null", "w_entry_keeps", "w_e2_s4", "w_e2_overlap"]
        (w / "Ax.lean").write_text("import L3Witness\n" + "".join(
            f"#print axioms CRust.ResourceCFG.L3Witness.{n}\n" for n in names))
        ax = subprocess.run([opts.lean, "Ax.lean"], env=env, capture_output=True, text=True, cwd=w).stdout
        for n in names:
            line = next((l for l in ax.splitlines() if f".{n}'" in l), "")
            ok = line and not any(a in line for a in ("sorryAx", "Classical.choice", "ofReduceBool"))
            print(("ok   " if ok else "FAIL ") + f"kernel witness {n}: {line.split(':', 1)[-1].strip()}")
            if not ok:
                failures.append(n)
        # (1b) M1 kernel-checked witnesses: a direct call admitted and applied (formal/lean/M1Witness.lean)
        (w / "M1Witness.lean").write_text((root / "formal/lean/M1Witness.lean").read_text())
        subprocess.run([opts.lean, "M1Witness.lean", "-o", "M1Witness.olean"], env=env, check=True, cwd=w)
        m1names = ["w_call_resolves", "w_call_admitted", "w_call_successors", "w_call_needs_direct",
                   # nested: a direct call of a callee that itself dispatches; call_summary_sound fully discharged
                   "Nested.n_resolves", "Nested.n_admitted", "Nested.n_summary", "Nested.n_inner_admitted",
                   "Nested.w_returns", "Nested.w_callee_dispatches", "Nested.w_nested_call_sound"]
        (w / "AxM1.lean").write_text("import M1Witness\n" + "".join(
            f"#print axioms CRust.ResourceCFG.M1Witness.{n}\n" for n in m1names))
        ax = subprocess.run([opts.lean, "AxM1.lean"], env=env, capture_output=True, text=True, cwd=w).stdout
        for n in m1names:
            line = next((l for l in ax.splitlines() if f".{n}'" in l), "")
            ok = line and not any(a in line for a in ("sorryAx", "Classical.choice", "ofReduceBool"))
            print(("ok   " if ok else "FAIL ") + f"kernel witness {n}: {line.split(':', 1)[-1].strip()}")
            if not ok:
                failures.append(n)
        # (1c) M1.2 kernel-checked witnesses: a nullable direct provider applied from a null receiver (the caller's
        # abstract state unchanged) and from a live one (the common application), nested, with adversarial terms
        # (formal/lean/M12Witness.lean)
        (w / "M12Witness.lean").write_text((root / "formal/lean/M12Witness.lean").read_text())
        subprocess.run([opts.lean, "M12Witness.lean", "-o", "M12Witness.olean"], env=env, check=True, cwd=w)
        m12names = ["wsum", "w_nullValues", "w_live_is_m1", "w_nonNullable_refused", "w_null_receiver", "w_null_step",
                    "w_null_needs_direct", "w_null_plain_call_refused", "w_wrong_receiver_null",
                    "w_null_dispatch_refused", "w_null_routed", "w_tampered_coverage", "w_composes",
                    "w_composes_wrong_receiver", "w_null_returns", "w_null_sound", "w_live_receiver",
                    "w_live_successors", "w_wrong_receiver_live", "w_live_returns", "w_live_sound",
                    "w_nested_nullValues", "w_nested_null", "w_nested_live"]
        (w / "AxM12.lean").write_text("import M12Witness\n" + "".join(
            f"#print axioms CRust.ResourceCFG.M12Witness.{n}\n" for n in m12names))
        ax = subprocess.run([opts.lean, "AxM12.lean"], env=env, capture_output=True, text=True, cwd=w).stdout
        for n in m12names:
            line = next((l for l in ax.splitlines() if f".{n}'" in l), "")
            ok = line and not any(a in line for a in ("sorryAx", "Classical.choice", "ofReduceBool"))
            print(("ok   " if ok else "FAIL ") + f"kernel witness {n}: {line.split(':', 1)[-1].strip()}")
            if not ok:
                failures.append(n)
        # (2) evaluated evidence
        (w / "NonVacuity.lean").write_text((here / "NonVacuity.lean").read_text())
        run = subprocess.run([opts.lean, "NonVacuity.lean"], env=env, capture_output=True, text=True,
                             timeout=7200, cwd=w)
        out = run.stdout + run.stderr
        print(out.rstrip())
        returns = [l for l in out.splitlines() if l.strip().startswith("return, class")]
        if run.returncode != 0 or not returns or any("all internal hypotheses hold" not in l for l in returns):
            failures.append("evaluated internal hypotheses")
        for l in out.splitlines():
            if ": classes " in l:
                classes = l.split(": classes ")[1].split("; witnessed ")
                item = re.compile(r"(retained|replaced|null) (none|\(some -?\d+\))")
                if sorted(item.findall(classes[0])) != sorted(item.findall(classes[1])):
                    failures.append("semantic premises: " + l.strip())
        covered = {o for l in returns for o in ("retained", "replaced", "null") if f"class {o}" in l}
        # M1: the nested chain evaluated at every level (f's call of h, h's call of g, g's dispatch to feed_impl),
        # every return's class applicable and covered, and h's returns through g's summary
        m1 = [l.strip() for l in out.splitlines() if l.startswith("M1 ") or "M1 applicable classes" in l]
        heads = [l for l in m1 if l.startswith("M1 f (") and "(depth 3)" in l]
        if len(heads) != 1 or not any(l.startswith("M1 f (M1 nested synthetic chain f > h > g > feed_impl) > provider 6 > "
                                                     "provider 5 (depth 1)") for l in m1):
            failures.append("M1 nested chain not evaluated at every level")
        for l in m1:
            if "M1 applicable classes" in l:
                app, cov = l.split("M1 applicable classes ")[1].split("; covered ")
                strip_via = lambda x: x.replace(" via", "")
                if sorted(set(re.findall(r"[a-z]+ \(value [^)]*\)", app))) != sorted(set(
                        re.findall(r"[a-z]+ \(value [^)]*\)", strip_via(cov)))):
                    failures.append("M1 classes not covered: " + l)
        nested_returns = [l for l in returns if "through a nested application" in l]
        f_section = out.split("M1 f (")[1].split("M1 f (M1 nested synthetic chain f > h > g > feed_impl) > provider 6")[0] \
            if "M1 f (" in out else ""
        if not nested_returns or "through a nested application: true" not in f_section:
            failures.append("M1: no return of h through g's summary at f's call site")
        print(f"M1 nested: {len(nested_returns)} provider returns evaluated across the chain")
        # M1.1: dispatchAdmitted_eq (and callAdmitted's counterpart), evaluated at every application point
        eqs = [l.strip() for l in out.splitlines() if l.startswith("M1.1 equations ")]
        counts = [tuple(int(x) for x in re.search(r"(\d+) evaluated .*admitted (\d+), refused (\d+)", l).groups())
                  for l in eqs]
        if len(eqs) != 6 or any("all equal: true" not in l for l in eqs) or \
                any(n == 0 or a == 0 or r == 0 for n, a, r in counts):
            failures.append("M1.1 admission equations: " + "; ".join(eqs))
        print(f"M1.1 admission equations: {len(eqs)} callers and providers, all equal")
        if covered != {"retained", "replaced", "null"}:
            failures.append(f"outcomes covered: {sorted(covered)}")
    print(f"{len(returns)} provider returns evaluated; outcomes covered: {sorted(covered)}")
    if failures:
        sys.exit("non-vacuity failed: " + "; ".join(failures))
    print("non-vacuity: kernel witnesses and evaluated evidence hold")


main()
