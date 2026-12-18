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
    # Import the checker compiled once for this exact model version. All roles
    # and numerical replays use this module, including the independent checks
    # on the supplied graph. The private folder follows it on the search path
    # only for per-check modules such as a proposed Candidate.
    from lean_model import model_directory
    compiled = model_directory(lean, ("ResourceCFG",), scratch=folder, formal=formal)
    need(compiled.source_sha256("Ownership") == sha(ownership.read_bytes()) and
         compiled.source_sha256("ResourceCFG") == sha(model.read_bytes()),
         "compiled model does not match the model sources")
    env.update(LEAN_PATH=f"{compiled.path}:{folder}", TMPDIR=str(folder))
    return compiled


def _cli(lean, compiled, folder, env, args, timeout=60):
    """One command of the reference model's CLI, in the configured execution mode (lean_reference): the compiled
    reference by default, `lean --run` when CRUST_LEAN_REFERENCE_MODE=interpreted. Returns (result, execution)."""
    from lean_reference import run
    return run(lean, compiled, folder, args, env, timeout)


def _model_fields(compiled):
    # Name the model by the exact sources that were compiled, and record the
    # compiled artifacts additively. Historical receipts lack `lean_model`.
    return {"model_sha256": compiled.source_sha256("ResourceCFG"),
            "ownership_sha256": compiled.source_sha256("Ownership"), "lean_model": compiled.receipt()}


def replay(lean, kernel, entries):
    formal, ownership, model, env, version = model_environment(lean)
    result = {"engine": "Lean ResourceCFG", "version": version,
              "scope": "reachable typed ownership states and all return obligations on the supplied CFG",
              "outside": ["C lowering completeness", "native scalar obligation derivation", "external effects"],
              "functions": {}}
    with tempfile.TemporaryDirectory() as work:
        folder = Path(work)
        compiled = compile_model(lean, folder, formal, ownership, model, env)
        result.update(_model_fields(compiled))
        runner = folder / "Run.lean"
        runner.write_text("import ResourceCFG\n")
        for role, entry in entries.items():
            graph = entry["ir"].encode()
            need(sha(graph) == entry["ir_sha256"], "program changed before witness replay")
            facts = subprocess.check_output([kernel, "--witness"], input=graph, timeout=30)
            source, proof = folder/"program.ir", folder/"entry.facts"
            source.write_bytes(graph)
            proof.write_bytes(facts)
            check, execution = _cli(lean, compiled, folder, env, ["admit-report", source, proof])
            result["lean_execution"] = execution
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
            complete, _ = _cli(lean, compiled, folder, env, ["admit-complete", source, proof])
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
                checked, _ = _cli(lean, compiled, folder, env, [mode, path])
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
        compiled = compile_model(lean, folder, formal, ownership, model, env)
        (folder / "program.ir").write_bytes(graph.encode())
        accepted, diagnostic = check_candidate(lean, folder, env, certificate, bound)
        need(accepted, "parametric CFG proof failed: " + diagnostic)
    return {"verdict": "accepted", "engine": "Lean ResourceCFG.GraphProof", "version": version,
            "judgment": "SatisfiesSharedReturn", "graph_sha256": sha(graph.encode()),
            **_model_fields(compiled),
            "witness_sha256": sha(certificate.encode()), "certificate": certificate,
            "checker_sha256": sha(check_module(bound).encode()), "axiom_inventory": diagnostic}

def replay_invocation(lean, graph):
    formal, ownership, model, env, version = model_environment(lean)
    with tempfile.TemporaryDirectory() as work:
        folder = Path(work)
        compiled = compile_model(lean,folder,formal,ownership,model,env)
        runner = folder / "Run.lean"
        runner.write_text("import ResourceCFG\n")
        source = folder / "invocation.ir"
        source.write_text(graph)
        replayed, execution = _cli(lean, compiled, folder, env, ["invocation", source])
        need(replayed.returncode == 0 and replayed.stdout == "accepted\n",
             "independent invocation replay refused")
    provider = "\nscalar_function void " in graph
    factory = "\nscalar_function pointer " in graph
    engine = ("Lean ResourceCFG.safeProviderInvocation" if provider else
              "Lean ResourceCFG.checkFactory" if factory else
              "Lean ResourceCFG.checkLocalBlocks" if "\nlocal_entry " in graph else "Lean ResourceCFG.safeInvocation")
    scope = ("consumed-record provider replayed from every premised entry state (E1-E7)" if provider else
             "exported-record construction: every path returns NULL with nothing live or exports the record "
             "satisfying every exit premise" if factory else
             "closed single-program invocation under bound allocator premises")
    return {"engine":engine, "version":version, "verdict":"accepted",
            **_model_fields(compiled), "lean_execution": execution,
            "graph_sha256":sha(graph.encode()), "scope":scope}


def replay_write_provider(lean, graph, *, caller_graph=None, entry=None, expected_return=None):
    """Propose a proof for an argument store followed by a return of that argument.

    Source correspondence runs first. The Lean module checks the independently
    decoded graph, the universally quantified transition and an inhabited entry.
    """
    import json
    from string import Template
    from function_proof import numeral

    rows = [line.split() for line in graph.splitlines()]
    header, formal, record = rows[1:4]
    need(header[:2] == ["scalar_function","int"] and len(header) == 3 and
         formal[:2] == ["formal_entry","0"] and record[:2] == ["integer_record","0"],
         "unsupported provider signature")
    void = formal[2:4] == ["void","params"]
    need(void or formal[2:3] == ["params"], "unsupported provider result")
    modes = formal[4:] if void else formal[3:]
    need(modes in (["exclusive","0","int"],["int","exclusive","0"]), "unsupported provider parameters")
    stores = [row for row in rows if row[:1] == ["store_member"]]
    need(len(stores) == 1 and len(stores[0]) == 10, "proof discovery requires one checked assignment")
    extent, align, intalign, *offsets = map(numeral,record[2:])
    args = dict(wire=json.dumps(graph),void_entries="[0]" if void else "[]",
                exit=".plain" if void else "(.scalar (.input place.ty 0))",width=numeral(header[2]),extent=extent,align=align,
                intalign=intalign,offsets=",".join(map(str,offsets)),member=numeral(stores[0][3]),
                ordinal=int(modes[0] == "exclusive"),
                formals="some (.exclusive,0),none" if modes[0]=="exclusive" else "none,some (.exclusive,0)")
    certificate = Template(Path(__file__).with_name("write_return.lean.in").read_text()).substitute(args)
    if caller_graph is not None:
        need(type(entry) is int and entry > 0, "missing source-bound mutable provider")
        need(expected_return is None or type(expected_return) is int, "invalid caller result predicate")
        expected = "none" if expected_return is None else f"(some ({expected_return}))"
        certificate += f"""
private def callerWire := {json.dumps(caller_graph)}
private def entryStateFor (caller : Program) : ExecutionPoint :=
  let s := initialStore caller
  ⟨0,0,s,AllocationHistory.entry s (fun _ => none),[],0⟩
private def modularRun (caller : Program) :=
  checkBlocksWith (writeInvoke caller graph {args['ordinal']} place cert).invoke caller {expected}
    (caller.blocks.length+1) (entryStateFor caller)
theorem modularSafe (caller : Program) (accepted : modularRun caller = true) :
    SafeCallerBlocks caller graph {expected} (caller.blocks.length+1) (entryStateFor caller) :=
  checkedBlocks_cover (writeInvoke caller graph {args['ordinal']} place cert)
    (AllocationHistory.entry_valid ..) accepted
private def verifiedCaller : Bool := Id.run do
  let some caller := decodeFunctionGraph callerWire | return false
  let some provider := decodeProviderGraph wire | return false
  if provider != graph || !writeBodyAt caller graph {entry} {args['ordinal']} place then return false
  return modularRun caller
#guard verifiedCaller
#print axioms modularSafe
"""
    return _replay_provider_certificate(lean, graph, certificate, "SatisfiesWriteReturn",
                                        caller_graph, expected_return)


def replay_child_provider(lean, graph, correspondence, *, caller_graph=None, entry=None, expected_return=None):
    import json
    from string import Template
    from function_proof import numeral
    header = graph.splitlines()[1].split()
    need(header[:2] == ["scalar_function","int"] and len(header) == 3, "missing scalar target")
    certificate = Template(Path(__file__).with_name("child_return.lean.in").read_text()).substitute(
        wire=json.dumps(graph),width=numeral(header[2]),member=numeral(str(correspondence["member_ordinal"])),
        extent=numeral(str(correspondence["receiver_bytes"])),alignment=numeral(str(correspondence["receiver_alignment"])))
    if caller_graph is not None:
        need(type(entry) is int and entry > 0 and (expected_return is None or type(expected_return) is int),
             "invalid source-bound call or result predicate")
        certificate += Template(Path(__file__).with_name("child_application.lean.in").read_text()).substitute(
            caller=json.dumps(caller_graph),entry=entry,
            expected="none" if expected_return is None else f"(some ({expected_return}))")
    return _replay_provider_certificate(lean, graph, certificate, "OutcomePath.void", caller_graph, expected_return)


def _replay_provider_certificate(lean, graph, certificate, judgment, caller_graph, expected_return):
    formal_dir,ownership,model,env,version = model_environment(lean)
    with tempfile.TemporaryDirectory() as work:
        folder = Path(work)
        compiled = compile_model(lean,folder,formal_dir,ownership,model,env)
        (folder/"Provider.lean").write_text(certificate)
        replayed = subprocess.run([lean,"-DwarningAsError=true","Provider.lean"],cwd=folder,
                                  env=env,capture_output=True,text=True,timeout=60)
        need(replayed.returncode == 0 and "sorryAx" not in replayed.stdout,
             ("universal mutable-provider replay refused: " if judgment == "SatisfiesWriteReturn" else
              "universal projected-provider replay refused: ")+(replayed.stdout+replayed.stderr)[:500])
    return {"verdict":"accepted","engine":"Lean ResourceCFG.CheckedPath",
            **({"caller_graph_sha256":sha(caller_graph.encode()), "all_returns":expected_return,
                "application":"verified universal postcondition through common continuation"} if caller_graph is not None else {}),
            "judgment":judgment,"entry_satisfiable":True,"version":version,
            "graph_sha256":sha(graph.encode()),**_model_fields(compiled),"certificate":certificate,
            "certificate_sha256":sha(certificate.encode()),"axiom_inventory":replayed.stdout.strip()}
