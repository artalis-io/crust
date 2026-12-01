"""Replay the kernel's reachable entry states against the very same serialized CFG."""
from pathlib import Path
import subprocess
import tempfile

from correspondence import check_pruned_edges
from schema import need
from translation import sha


def model_environment(lean):
    formal = Path(__file__).resolve().parents[2] / "formal/lean"
    ownership, model = formal / "Ownership.lean", formal / "ResourceCFG.lean"
    env = {"PATH": "/usr/bin:/bin", "LC_ALL": "C"}
    version = subprocess.check_output([lean, "--version"], env=env, text=True, timeout=10).strip()
    need("version 4.19.0," in version, "unqualified Lean version")
    return formal, ownership, model, env, version


def compile_model(lean, folder, formal, ownership, model, env):
    env.update(LEAN_PATH=str(folder), TMPDIR=str(folder))
    subprocess.run([lean, "-o", folder/"Ownership.olean", ownership], cwd=formal, env=env,
                   check=True, capture_output=True, timeout=60)
    # Elaborate the checker once. All roles and numerical replays use this
    # exact module, including the independent checks on the supplied graph.
    subprocess.run([lean, "-o", folder/"ResourceCFG.olean", model], cwd=formal, env=env,
                   check=True, capture_output=True, timeout=120)


def replay(lean, kernel, entries):
    formal, ownership, model, env, version = model_environment(lean)
    result = {"engine": "Lean ResourceCFG", "version": version,
              "model_sha256": sha(model.read_bytes()), "ownership_sha256": sha(ownership.read_bytes()),
              "scope": "reachable typed ownership states and all return obligations on the supplied CFG",
              "outside": ["C lowering completeness", "native scalar obligation derivation", "external effects"],
              "functions": {}}
    with tempfile.TemporaryDirectory() as work:
        folder = Path(work)
        compile_model(lean, folder, formal, ownership, model, env)
        runner = folder / "Run.lean"
        runner.write_text("import ResourceCFG\n")
        for role, entry in entries.items():
            graph = entry["ir"].encode()
            need(sha(graph) == entry["ir_sha256"], "program changed before witness replay")
            facts = subprocess.check_output([kernel, "--witness"], input=graph, timeout=30)
            source, proof = folder/"program.ir", folder/"entry.facts"
            source.write_bytes(graph)
            proof.write_bytes(facts)
            check = subprocess.run([lean, "--run", runner, "admit-report", source, proof], cwd=work,
                                   env=env, text=True, capture_output=True, timeout=60)
            verdict = check.stdout.splitlines()
            typed = any(line.startswith("scalar_target ") for line in entry["ir"].splitlines())
            counts = verdict[2].split() if len(verdict) == 3 else []
            valid_counts = (len(counts) in (4, 5) and counts[0] == "scalar-checked"
                            and all(n.isascii() and n.isdecimal() for n in counts[1:]))
            need(check.returncode == 0 and len(verdict) == (3 if typed else 2)
                 and verdict[0] == "accepted"
                 and verdict[1] in ("extent-bound", "extent-unestablished", "no-sized-operation", "request-bound")
                 and (not typed or valid_counts),
                 "independent CFG witness was not accepted")
            complete = subprocess.run([lean, "--run", runner, "admit-complete", source, proof],
                                      cwd=work, env=env, text=True, capture_output=True, timeout=60)
            need((complete.returncode, complete.stdout.splitlines()) in
                 ((0, ["accepted"]), (2, ["unsupported"])),
                 "independent arithmetic completeness check failed")
            if "integer_profile" in entry:
                check_pruned_edges(entry["ir"], entry["checked_side_conditions"], entry["affine_evidence"])
            arithmetic = {"checked":0, "scope":"closed source-literal computations only"}
            for mode,key,header,token,scope in (
                ("arithmetic","arithmetic_evidence",entry.get("integer_profile"),"postfix",arithmetic["scope"]),
                ("affine","affine_evidence","affine_rows 1","combination",
                 "infeasibility relative to supplied path inequalities"),
                ("interval","interval_evidence",entry.get("integer_profile"),"postfix",
                 "bounds relative to supplied path boxes and separately checked machine operations")):
                rows = entry.get(key,[])
                if not rows:
                    continue
                need(header, "missing arithmetic profile for replay")
                wire = "\n".join([header, *(r[token] for r in rows)]) + "\n"
                path = folder / (mode + ".facts")
                path.write_text(wire)
                checked = subprocess.run([lean,"--run",runner,mode,path],cwd=work,env=env,
                                         text=True,capture_output=True,timeout=60)
                need(checked.returncode == 0 and checked.stdout.splitlines() == ["accepted"] * len(rows),
                     "independent " + mode + " replay failed")
                numbers = {"checked":len(rows),"facts_sha256":sha(wire.encode()),"scope":scope}
                if mode == "arithmetic":
                    arithmetic.update(numbers)
                else:
                    arithmetic[mode] = numbers
            graph_arithmetic = {
                "status": "independently_checked" if typed else "legacy_cfg",
                "scope": ("typed evaluations, branch masks and creation or replacement byte requests "
                          "under graph entry contracts") if typed else "literal allocation, conditional resize and byte-window judgments only",
                "all_cfg_arithmetic_obligations": "checked" if complete.returncode == 0 else "unsupported",
                "complete_c_arithmetic_binding": False,
            }
            if complete.returncode == 0:
                if typed:
                    graph_arithmetic["checker_soundness_scope"] = (
                        "verified_finite_prefixes on the supplied arithmetic projection: defined target-typed "
                        "evaluations, original scalar branches and reached site obligations"
                    )
                    if any(line.startswith("aggregate_result ") for line in entry["ir"].splitlines()):
                        graph_arithmetic["constructor_numeric_export"] = "constructor_return_sealed"
                    elif any(line.startswith("aggregate_mut ") for line in entry["ir"].splitlines()):
                        graph_arithmetic["mutable_numeric_export"] = "original_mutable_export"
                else:
                    graph_arithmetic["checker_soundness_scope"] = (
                        "literal_reachable_obligations on ResourceCFG.Reach from its initial store"
                    )
            if typed:
                graph_arithmetic["checked"] = dict(zip(("branches", "evaluations", "replacements", "creations"),
                                                       map(int, counts[1:])))
            result["functions"][role] = {"graph_arithmetic": graph_arithmetic, "allocation_request_judgment": verdict[1],
                                         "sized_creation_and_replacement_positive_in_target_width":
                                             "not-claimed" if verdict[1] == "request-bound" else verdict[1],
                                         "arithmetic": arithmetic, "graph_sha256": sha(graph), "facts_sha256": sha(facts),
                                         "facts": facts.decode(), "verdict": "accepted"}
    return result


def replay_function(lean, bound):
    from function_proof import check_candidate, check_module, suggest

    graph = bound["ir"]
    certificate = suggest(graph, bound)
    formal, ownership, model, env, version = model_environment(lean)
    with tempfile.TemporaryDirectory() as work:
        folder = Path(work)
        compile_model(lean, folder, formal, ownership, model, env)
        (folder / "program.ir").write_bytes(graph.encode())
        accepted, diagnostic = check_candidate(lean, folder, env, certificate, bound)
        need(accepted, "parametric CFG proof failed: " + diagnostic)
    return {"verdict": "accepted", "engine": "Lean ResourceCFG.GraphProof", "version": version,
            "judgment": "SatisfiesSharedReturn", "graph_sha256": sha(graph.encode()),
            "model_sha256": sha(model.read_bytes()), "ownership_sha256": sha(ownership.read_bytes()),
            "witness_sha256": sha(certificate.encode()), "certificate": certificate,
            "checker_sha256": sha(check_module(bound).encode()), "axiom_inventory": diagnostic}

def replay_invocation(lean, graph):
    formal, ownership, model, env, version = model_environment(lean)
    with tempfile.TemporaryDirectory() as work:
        folder = Path(work)
        compile_model(lean,folder,formal,ownership,model,env)
        runner = folder / "Run.lean"
        runner.write_text("import ResourceCFG\n")
        source = folder / "invocation.ir"
        source.write_text(graph)
        replayed = subprocess.run([lean,"--run",runner,"invocation",source],cwd=folder,
                                  env=env,capture_output=True,text=True,timeout=60)
        need(replayed.returncode == 0 and replayed.stdout == "accepted\n",
             "independent invocation replay refused")
    engine = "Lean ResourceCFG.checkLocalBlocks" if "\nlocal_entry " in graph else "Lean ResourceCFG.safeInvocation"
    return {"engine":engine, "version":version, "verdict":"accepted",
            "model_sha256":sha(model.read_bytes()), "ownership_sha256":sha(ownership.read_bytes()),
            "graph_sha256":sha(graph.encode()), "scope":"closed single-program invocation under bound allocator premises"}
