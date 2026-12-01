"""Audit the fixed cohort using primary-path receipts and fresh native object compilation."""
import argparse
import json
from pathlib import Path
import tempfile

import run as cohort

HERE = Path(__file__).resolve().parent
STAGES = [
    "native_compilation", "header_preprocessing", "declaration_abi", "contract_admission",
    "typed_cfg", "source_correspondence", "ownership_analysis", "arithmetic_analysis",
    "independent_witness", "final_whole_function",
]

# Each cutoff comes from the control flow of the measured driver and its named refusal.
# A closure includes the measured constructor/client chain in which the named helper occurs.
# The definition column requires a judgment about the preselected function itself.
REVIEW = {
    "array_list_new2": (10, 10, None, None, "Two nullable allocations, distinct owners, checked element scaling, and parent release on child failure. The success postcondition exports an empty list."),
    "array_list_shrink": (10, 10, None, None, "The declared invariant fixes length at zero. The growth helper and the shrink call preserve old ownership on allocation failure and install the new base and size on success."),
    "array_list_free": (10, 10, None, None, "Under the entry invariant length is zero. Release of child and parent is checked. Calls to the stored element destructor for populated lists remain outside this judgment."),
    "ks_str": (9, 4, "contract expressiveness", "C", "The actual body returns s->s. Its provenance and fixed initialized window come from an acquired inventory at a particular client call. A standalone symbolic borrowing contract needs to bind the returned field to the current allocation and its caller-relative lifetime."),
    "kputc": (4, 2, "missing source-to-CFG lowering", "B", "The closed acquisition calls ks_initialize first. Its nested s->l = s->m = 0 stops lowering before the call to kputc executes. The real append also calls ks_resize with l+2, writes at the old l, increments it, writes the terminator and converts int to plain char. The actual closed helper chain has no sealed normal or failure exit."),
    "Curl_get_line": (2, 2, "missing source-to-CFG lowering", "B", "The acquired-view driver encounters __builtin_object_size during reference closure before ByteABI. This compiler intrinsic is treated as an unresolved function. Its target semantics and relevant argument evaluation must be modeled or refused. fgets input-span effects, strlen's terminated-prefix premise, repeated loop accumulation and error exits have separate obligations."),
    "kl_http_body_reader_buffer": (2, 2, "declaration or ABI restrictions", "B", "The overlay names an anonymous struct through its typedef. ABI lookup requires the spelling of a complete struct tag. Independently the attempted array contract omits allocator instance/context, sized releases, callback installation and the embedded handle. The void-pointer-to-size_t conversion of user_data depends on the target."),
    "kl_realloc": (1, 1, "preprocessor admission", "D", "The body delegates to a->realloc(a->ctx,ptr,old_size,new_size). It requires a declaration-bound indirect target or an inventoried primitive contract on the allocator instance, sizes and conditional failure policy."),
    "buf_on_data": (1, 1, "preprocessor admission", "D", "Recover the enclosing owner, compare max_size/len/cap, conditionally grow through an allocator instance, copy an external span and update len. Without a positive configured limit, the len+input calculation needs a separate bound. No numerical violation was demonstrated by the trial."),
    "buf_destroy": (1, 1, "preprocessor admission", "D", "Free nullable data with cap then the enclosing allocation with its own size and allocator. Count, release, projection and conditional operations exist separately. The production record also contains dispatch pointers and an allocator instance."),
    "hl_arena_rewind": (1, 1, "header admission", "D", "A null guard and mark <= used guard a metadata assignment. Full region semantics also need selective invalidation of suffix views. A raw numeric mark carries no arena identity."),
    "lua_get_buffer": (1, 1, "preprocessor admission", "D", "Success writes out->data and out->len from a selected live Lua value. Mapped buffers need an open-state obligation; image buffers use pixel storage. Failure leaves no new pair. Output-place disjointness and external backing lifetimes need contracts."),
    "mp_park_and_yield": (1, 1, "preprocessor admission", "D", "Prechecks may raise Lua errors. A continuation is allocated, destroyed on registration error, or retained by a callback which may resume synchronously. Await and lua_yieldk cross a suspension boundary. Header handling cannot establish retirement."),
    "stbi_load_from_memory": (1, 1, "preprocessor admission", "D", "The stack decoder context borrows buffer/len. The helper returns separately owned decoded pixels and writes scalar dimensions/channel counts. Conditional writes, span lifetime and effects across decoder helpers need contracts."),
    "stbi_image_free": (1, 1, "preprocessor admission", "D", "Expands STBI_FREE(base) to free on this frozen configuration. Releasing a scalar allocation is already a kernel operation. The general package contract forces a record provider and the declaration frontend rejects the TU. Alternative macro configurations need separate verification."),
    "mz_zip_reader_extract_to_heap": (1, 1, "preprocessor admission", "D", "Optional output size is zeroed, an input-dependent count is converted to size_t, and matching allocator callbacks acquire/release a raw base. Extraction failure cleans up. Body-level obligations include factored allocator provenance, conditional span initialization and output effects."),
    "mz_zip_reader_end": (1, 1, "preprocessor admission", "D", "The public body forwards to mz_zip_reader_end_internal. That helper guards state/callbacks/mode, clears three child arrays, conditionally closes a file, frees internal state and sets invalid mode. Reader shutdown includes a possible close error and externally held caller storage."),
}

# Independent follow-on obligations seen in the bodies. A code on this list is
# a reviewed design assessment, not an observed later rejection.
SECONDARY = {
    "array_list_new2": [], "array_list_shrink": [], "array_list_free": [],
    "ks_str": ["caller/provider range substitution (C)", "access to current allocation lifetime (B)"],
    "kputc": ["helper-call effects (B)", "machine character conversion (B)", "post-replacement initialized-prefix restoration (A)"],
    "Curl_get_line": ["guarded input and string-library effects (C)", "loop invariant for accumulated initialized storage (A)"],
    "kl_http_body_reader_buffer": ["multiargument allocator and interface contracts (C)", "dispatch compatibility across callback fields (A)"],
    "kl_realloc": ["allocator-instance callback effect (C)", "target/instance lifetime and compatibility (A)"],
    "buf_on_data": ["size arithmetic on unbounded input (C)", "copying initialized input to a grown allocation (A)"],
    "buf_destroy": ["declaration-bound embedded base recovery (B)", "sized release with allocator-instance identity (C)"],
    "hl_arena_rewind": ["load and update scalar metadata (B)", "invalidate only views of rewound suffix (A)"],
    "lua_get_buffer": ["result-dependent output parameters (C)", "lifetime selected from distinct foreign backing objects (A)"],
    "mp_park_and_yield": ["nonlocal and asynchronous effects (A)", "callback retention, reentrancy and retirement (A)"],
    "stbi_load_from_memory": ["inline or import helper effects (B/C)", "separate input span, owned result and scalar outputs (C)"],
    "stbi_image_free": ["standalone scalar-owner function contract (C)", "bind configured macro expansion to release (B)"],
    "mz_zip_reader_extract_to_heap": ["large-TU extraction budget (E)", "conditional output and allocator-callback effects (A/C)"],
    "mz_zip_reader_end": ["large-TU extraction budget (E)", "mode-dependent cleanup and external file lifetime (A/C)"],
}

def compile_objects(args, rows, snapshots, temp):
    revisions = json.loads(cohort.COHORT.read_bytes())["revisions"]
    original = {"keel": args.keel, "hull": args.hull}
    args.keel, args.hull = snapshots/"keel", snapshots/"hull"
    cohort.archive(original["keel"], revisions["Keel"], ["src","include"], args.keel)
    cohort.archive(original["hull"], revisions["Hull"], ["src","include","vendor/sh_arena","vendor/miniz","vendor/lua","vendor/stb"], args.hull)
    sub = cohort.checked(["git","-C",original["hull"],"rev-parse",revisions["Hull"]+":vendor/keel"]).strip()
    cohort.archive(original["hull"]/"vendor/keel", sub, ["include"], args.hull/"vendor/keel")
    roots = dict(repo=cohort.REPO, curl=args.curl, hull=args.hull, keel=args.keel)
    results, seen = {}, {}
    for item in rows:
        src = roots[item["root"]] / item["source"]
        if cohort.digest(src) != item["sha256"]:
            raise ValueError(f"source digest mismatch: {src}")
        project = item["project"]
        inc, prefix = [], ""
        if project in ("Keel", "Hull", "stb_image", "miniz"):
            inc, prefix = cohort.native_profile(item,args)
        elif project == "curl":
            inc = [args.curl/"include",args.curl/"lib",cohort.REPO/"tests/ownership_adoption/curl"]
            prefix = '#include "profile.h"\n'
        inc = list(dict.fromkeys([src.parent,*inc]))
        if src not in seen:
            unit = temp / (str(len(seen)) + ".c")
            # Preserve relative includes of the original primary via the first -I.
            unit.write_bytes(prefix.encode() + src.read_bytes())
            obj = unit.with_suffix(".o")
            cohort.checked([args.clang,"--no-default-config","-std=c11","-x","c","-O0","-c",
                            "-isystem",args.system,*(w for d in inc for w in ("-I",d)),unit,"-o",obj])
            if not obj.stat().st_size:
                raise RuntimeError(f"empty object: {unit}")
            seen[src] = unit
        unit = seen[src]
        offset = cohort.target_offset(args, unit, item["function"], inc)
        line = 1 + unit.read_bytes()[:offset].count(b"\n") - prefix.count("\n")
        results[item["function"]] = {"object_compilation":"passed", "original_definition_line":line,
                                     "target_definition_present":True}
    return results

def main():
    parser = argparse.ArgumentParser(description=__doc__)
    for name in ("clang","system","hull","keel","curl","output"):
        parser.add_argument("--"+name,required=True,type=Path)
    parser.add_argument("--receipt",type=Path, default=HERE/"local.json")
    args = parser.parse_args()
    for name in vars(args):
        setattr(args,name,getattr(args,name).resolve())
    fixed = json.loads(cohort.COHORT.read_bytes())
    report = json.loads(args.receipt.read_bytes())
    if report["cohort_sha256"] != cohort.digest(cohort.COHORT):
        raise ValueError("fixed cohort changed")
    if report["tool_sha256"]["clang"] != cohort.digest(args.clang):
        raise ValueError("compiler differs from measured baseline")
    results = report["trials"]
    original = json.loads((HERE/"local.json").read_bytes())["trials"]
    for measured, baseline in zip(results, original, strict=True):
        comparisons = ("function", "result", "proof_status", "reason", "engine", "arithmetic",
                       "proof_role", "proposed_contracts", "assumed_contracts", "source_designations",
                       "upstream_edits")
        if any(measured.get(k) != baseline.get(k) for k in comparisons):
            raise ValueError(f"{measured['function']}: changed result, scope, trust or first refusal requires fresh stage review")

    if len(REVIEW) != len(results) or [r["function"] for r in results] != [r["function"] for r in fixed["cases"]]:
        raise ValueError("incomplete or reordered cohort")
    with tempfile.TemporaryDirectory() as work:
        native = compile_objects(args, fixed["cases"], Path(work)/"snapshots", Path(work))
    observations = []
    for trial, original in zip(results,fixed["cases"]):
        if any(trial[k] != v for k,v in original.items()):
            raise ValueError("trial does not match the preselected function")
        name = trial["function"]
        closure, definition, reason, action, details = REVIEW[name]
        if trial["result"] == "verified_with_trust":
            assert closure == definition == 10 and trial["proof_role"] != "composed_client" and trial["arithmetic"] == "checked"
        elif trial["result"] == "conditional_call_site":
            assert closure == 9 and definition == 4 and trial["proof_role"] == "composed_client" and trial["arithmetic"] == "unsupported"
        elif trial["result"] == "unsupported":
            assert closure < 5
        else:
            raise ValueError("review must be revisited for a changed verdict")
        observations.append({"project":trial["project"], "function":name, "source":trial["source"], **native[name],
                             "result":trial["result"], "primary_diagnostic":trial["reason"],
                             "primary_class":reason, "first_action":action, "source_observations":details,
                             "secondary_requirements":SECONDARY[name],
                             "phase":("reached_kernel" if closure >= 7 else "before_kernel"),
                             "source_designations":trial["source_designations"], "upstream_edits":trial["upstream_edits"],
                             "verification_ms":trial["verification_ms"], "timing_scope":trial.get("timing_scope","one invocation or named probe"),
                             "trust_inventory":trial["assumed_contracts"], "proposed_contracts":trial["proposed_contracts"],
                             "secondary_ast_probe":trial.get("ast_admission"),
                             "attempt_completed_stages":STAGES[:closure], "definition_completed_stages":STAGES[:definition]})
    def rates(scope):
        return [{"stage":stage,"count":n,"out_of":len(observations),"percent":round(100*n/len(observations),1)}
                for stage in STAGES for n in [sum(stage in o[scope] for o in observations)]]
    args.output.write_text(json.dumps({"baseline_receipt_sha256":cohort.digest(args.receipt),"frozen_engine":report["frozen"]["sha256"],
           "cohort_sha256":report["cohort_sha256"],"native_compiler":report["compiler"],"target":report["target"],
           "whole_definition":rates("definition_completed_stages"),"linked_attempt":rates("attempt_completed_stages"),
           "observations":observations},indent=2)+"\n")

if __name__ == "__main__":
    main()
