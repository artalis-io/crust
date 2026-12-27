"""Canonical CRust qualification inventory and runner.

Hosted CI and frozen qualification both run their checks from this one list,
so the set of mandatory checks cannot drift between them. Every check
declares:

  tier      self-contained  needs only this repository and pinned toolchains
            external        needs a pinned external production repository
            platform        a platform-specific security property
  group     the CI job that runs it (static, kernel, frontend, formal, contracts, production)
  evidence  for production checks: production-function (an unmodified production
            function), production-interface-caller (a caller of a real production
            interface), production-lifecycle (a complete production component) or
            production-refusal-assessment (an unmodified production function that must
            stay refused; any conditional result is never counted as evidence)
  needs     tools or sources (llvm, lean, keel, bitnet, otto, build)
  platforms operating systems on which the property is qualified

`--tier release` selects every check. Run it inside
`src/contracts/lean_model.py release`, which supplies the fresh pinned model
cache (the runner refuses `release` otherwise).

A selected check whose needs are unavailable, or whose platform is not
supported, is BLOCKED, never passed. The exit status is 0 only if every
selected check passed: 1 if any failed, 2 if none failed but some were
blocked. Results go to `--report` as JSON.
"""
import argparse
import json
import os
from pathlib import Path
import platform
import shlex
import subprocess
import sys
import time

ROOT = Path(__file__).resolve().parents[1]
TIERS = ("self-contained", "external", "platform")
PINS = {
    "keel": {"repository": "https://github.com/artalis-io/keel", "revision": "10fad338355998829987d9dd51244799fd4ef087"},
    # The Keel revision for the production integrations (the published allocator alignment
    # contract of PR #583, buf_on_data's length guard of PR #590, and the published realloc
    # contract of PR #595), qualified by Keel CI run 48557507528. Previously cab77b02 (Keel CI run
    # 48337929716) and e987b54d (Keel CI run 47679504782), whose receipts are kept.
    # Used only by the production alignment and borrowed-provider integrations; the general
    # Keel pin above is unchanged.
    "keel-alignment": {"repository": "https://github.com/artalis-io/keel",
                       "revision": "ee63966dcffc2f9392d22fb4d2d8f1f1cf8a3278"},
    "bitnet": {"repository": "https://github.com/artalis-io/bitnet.c", "revision": "ab9e8e8661371ee33fb086980b675aae88246de5"},
    "otto": {"repository": "https://github.com/artalis-io/otto", "revision": "ad177d22752cb8f30dc4666496984e4056c52397"},
    "llvm": {"version": "22.1.8"},
    "lean": {"version": "4.19.0"},
}
FORMAL_MODULES = ("Ownership", "Construction", "Interface", "Package", "Mutation", "View", "Range",
                  "InputComposition", "SearchPrefix", "MultipartLedger")
DIFFERENTIAL = (
    "compare.py {lean} {kernel}", "resource_cfg.py {lean} {kernel}", "reborrows.py --lean {lean} --kernel {kernel}",
    "initialization.py --lean {lean} --kernel {kernel}", "conditional_resize_review.py --lean {lean} --kernel {kernel}",
    "scalar_graph_review.py --graph tests/g2/cfg/mutate.ir --kernel {kernel} --lean {lean}",
    "consumer_completeness.py --provider-graph tests/g2/cfg/construct.ir --lean {lean} --kernel {kernel}",
    "symbolic_room.py --lean {lean} --kernel {kernel}", "bound_extents.py --lean {lean} --kernel {kernel}",
    "c_integer_arithmetic.py --lean {lean}", "arithmetic_entry_environments.py --lean {lean}",
    "resource_views.py --lean {lean} --kernel {kernel}", "resource_mutation.py --lean {lean} --kernel {kernel}",
    "construction.py {lean} {kernel}", "package.py {lean} {build}/src/package/package_trace --depth 5",
    "package_seal.py {lean} {build}/src/package/package_seal_trace", "mutation.py {lean} {build}/src/package/mutation_trace",
    "range.py {lean} {build}/src/package/range_trace", "temporal.py {lean}",
    "package_witness.py {lean} {build}/src/package/package_trace", "parser_cfg_witness.py {lean}")
CONTRACT = "--driver {driver} --lean {lean}"


def inventory():
    """The mandatory checks, in execution order."""
    checks = [
        dict(id="static/general-boundary", tier="self-contained", group="static", needs=[],
             run="python3 ci/general_boundary.py"),
        dict(id="static/arithmetic-inventory", tier="self-contained", group="static", needs=[],
             run="python3 ci/arithmetic_inventory.py"),
        dict(id="kernel/ctest", tier="self-contained", group="kernel", needs=["cxx"],
             run="cmake -S . -B {work}/kernel -DCRUST_FRONTEND=OFF -DCRUST_SANITIZE=ON -DCMAKE_C_COMPILER={cc} -DCMAKE_CXX_COMPILER={cxx}"
                 " && cmake --build {work}/kernel --parallel && ctest --test-dir {work}/kernel --output-on-failure"),
        dict(id="frontend/separation", tier="self-contained", group="frontend", needs=["llvm"],
             run="python3 tests/generality/separation.py --llvm {llvm}"),
        dict(id="frontend/ctest-classification", tier="self-contained", group="frontend", needs=["build"],
             run="python3 ci/qualification.py --classify-ctest {build}",
             note="every configured CTest case is self-contained or in exactly one class of ci/ctest-classes.json"),
        dict(id="frontend/ctest", tier="self-contained", group="frontend", needs=["build"], ctest="self-contained",
             run="ctest --test-dir {build} --output-on-failure --timeout 3600 -E {ctest_exclude}"),
        dict(id="external/ctest-keel", tier="external", group="frontend", needs=["build", "keel", "keel-build"],
             ctest="keel", run="ctest --test-dir {build} --output-on-failure --timeout 3600 -R {ctest_keel}",
             note="CTest cases defined only when the build is configured with CRUST_KEEL_SOURCE"),
        dict(id="platform/ctest-darwin", tier="platform", group="frontend", needs=["build"], platforms=["Darwin"],
             run="ctest --test-dir {build} --output-on-failure --timeout 3600 -R {ctest_darwin}",
             note="CTest cases defined only on Apple platforms"),
        dict(id="platform/ctest-keel-darwin", tier="platform", group="frontend", needs=["build", "keel", "keel-build"],
             platforms=["Darwin"], run="ctest --test-dir {build} --output-on-failure --timeout 3600 -R {ctest_keel_darwin}",
             note="Keel-dependent CTest cases defined only on Apple platforms"),
    ]
    checks += [dict(id=f"formal/lean-{m}", tier="self-contained", group="formal", needs=["lean"],
                    run=f"{{lean}} formal/lean/{m}.lean") for m in FORMAL_MODULES]
    checks.append(dict(id="formal/local-calls", tier="self-contained", group="formal", needs=["lean", "kernel"],
                       run="env LEAN_PATH={modules} python3 tests/contracts/local_calls/qualification.py "
                           "--lean {lean} --kernel {kernel}"))
    checks += [dict(id="formal/differential-" + cmd.split(".py")[0], tier="self-contained", group="formal",
                    needs=["lean", "kernel", "build"], run="python3 tests/differential/" + cmd) for cmd in DIFFERENTIAL]
    checks.append(dict(id="formal/kernel-conditional", tier="self-contained", group="formal", needs=["lean", "kernel"],
                       run="python3 tests/kernel/conditional.py --lean {lean} --kernel {kernel}"))
    checks.append(dict(id="formal/direct-record", tier="self-contained", group="formal", needs=["lean"],
                       run="python3 tests/formal/direct_record.py --lean {lean} --modules {modules}",
                       note="DC1/DC2 formal gate: formal/lean/DirectRecord.lean against the unchanged model; every "
                            "theorem audited (propext and Quot.sound only); the covered operation subset pinned; "
                            "kernel-checked shared and exclusive non-vacuity witnesses"))
    checks += [
        dict(id="contracts/typed-memory", tier="self-contained", group="contracts", needs=["lean", "build", "llvm"],
             run="python3 tests/contracts/typed_memory/qualification.py --clang {clang} --audit {audit} --kernel {kernel} "
                 + CONTRACT + " --modules {modules} --results {results}/typed_memory"),
        dict(id="contracts/function-effects", tier="self-contained", group="contracts", needs=["lean", "build", "llvm"],
             run="python3 tests/contracts/function_effects/qualification.py " + CONTRACT +
                 " --clang {clang} --plugin {audit} --modules {modules}"),
        dict(id="contracts/mutable-receiver", tier="self-contained", group="contracts", needs=["lean", "build", "llvm"],
             run="python3 tests/contracts/mutable_receiver/qualification.py " + CONTRACT +
                 " --clang {clang} --kernel {kernel} --plugin {audit} --modules {modules} --results {results}/mutable_receiver"),
        dict(id="contracts/owned-children-f3", tier="self-contained", group="contracts", needs=["lean", "build"],
             run="python3 tests/contracts/owned_children/qualification.py " + CONTRACT + " --results {results}/owned_children"),
        dict(id="contracts/sizeof-extents", tier="self-contained", group="contracts", needs=["lean", "build", "llvm"],
             run="python3 tests/contracts/sizeof_extents/qualification.py " + CONTRACT +
                 " --clang {clang} --audit {audit} --kernel {kernel} --results {results}/sizeof_extents",
             note="synthetic allocator interface; qualification fixtures, not production evidence"),
        dict(id="contracts/typed-records-graphs", tier="self-contained", group="contracts", needs=["lean", "build"],
             run="python3 tests/contracts/typed_records/graphs.py --kernel {kernel} --lean {lean} --modules {modules}",
             note="D1 mixed integer and data-pointer members; hand-written graphs, kernel and Lean must agree"),
        dict(id="contracts/typed-records", tier="self-contained", group="contracts", needs=["lean", "build", "llvm"],
             run="python3 tests/contracts/typed_records/qualification.py " + CONTRACT +
                 " --clang {clang} --audit {audit} --kernel {kernel} --modules {modules} --results {results}/typed_records",
             note="D1 synthetic fixtures; qualification fixtures, not production evidence"),
        dict(id="contracts/typed-instances-graphs", tier="self-contained", group="contracts", needs=["lean", "build"],
             run="python3 tests/contracts/typed_instances/graphs.py --kernel {kernel} --lean {lean} --modules {modules}",
             note="D3a typed records in allocator-instance allocations; hand-written graphs, kernel and Lean must agree"),
        dict(id="contracts/typed-instances", tier="self-contained", group="contracts", needs=["lean", "build", "llvm"],
             run="python3 tests/contracts/typed_instances/qualification.py " + CONTRACT +
                 " --clang {clang} --audit {audit} --kernel {kernel} --modules {modules} --results {results}/typed_instances",
             note="D3a synthetic fixtures over two synthetic allocator interfaces; not production evidence"),
        dict(id="contracts/descriptor-fields-graphs", tier="self-contained", group="contracts", needs=["lean", "build"],
             run="python3 tests/contracts/descriptor_fields/graphs.py --kernel {kernel} --lean {lean} --modules {modules}",
             note="D3b allocator-descriptor members; hand-written graphs, kernel and Lean must agree"),
        dict(id="contracts/descriptor-fields", tier="self-contained", group="contracts", needs=["lean", "build", "llvm"],
             run="python3 tests/contracts/descriptor_fields/qualification.py " + CONTRACT +
                 " --clang {clang} --audit {audit} --kernel {kernel} --modules {modules} --results {results}/descriptor_fields",
             note="D3b synthetic fixtures over the D3a synthetic interfaces; not production evidence"),
        dict(id="contracts/owned-fields-graphs", tier="self-contained", group="contracts", needs=["lean", "build"],
             run="python3 tests/contracts/owned_fields/graphs.py --kernel {kernel} --lean {lean} --modules {modules}",
             note="D3c ownership-bearing members; hand-written graphs, kernel and Lean must agree"),
        dict(id="contracts/owned-fields", tier="self-contained", group="contracts", needs=["lean", "build", "llvm"],
             run="python3 tests/contracts/owned_fields/qualification.py " + CONTRACT +
                 " --clang {clang} --audit {audit} --kernel {kernel} --modules {modules} --results {results}/owned_fields",
             note="D3c synthetic fixtures over the D3a synthetic interfaces; not production evidence"),
        dict(id="contracts/consumed-records-graphs", tier="self-contained", group="contracts", needs=["lean", "build"],
             run="python3 tests/contracts/consumed_records/graphs.py --kernel {kernel} --lean {lean} --modules {modules}",
             note="consumed-record providers (entry premises E1-E7); hand-written graphs, kernel and Lean must agree"),
        dict(id="contracts/borrowed-receivers-graphs", tier="self-contained", group="contracts", needs=["lean", "build"],
             run="python3 tests/contracts/borrowed_receivers/graphs.py --kernel {kernel} --lean {lean} --modules {modules}",
             note="borrowed-receiver providers: hand-written graphs; kernel and Lean verdicts agree, and their return "
                  "states agree (one pinned representational difference after a move)"),
        dict(id="contracts/provider-signatures-graphs", tier="self-contained", group="contracts", needs=["lean", "build"],
             run="python3 tests/contracts/provider_signatures/graphs.py --kernel {kernel} --lean {lean} --modules {modules}",
             note="record-provider signatures (M2a): further formals and int literal results; kernel and Lean verdicts "
                  "and borrowed return states agree"),
        dict(id="contracts/entry-scalars-graphs", tier="self-contained", group="contracts", needs=["lean", "build"],
             run="python3 tests/contracts/entry_scalars/graphs.py --kernel {kernel} --lean {lean} --modules {modules}",
             note="symbolic scalar entry values and relations (M2b); kernel and Lean verdicts and borrowed return "
                  "states agree"),
        dict(id="contracts/path-arithmetic-graphs", tier="self-contained", group="contracts", needs=["lean", "build"],
             run="python3 tests/contracts/path_arithmetic/graphs.py --kernel {kernel} --lean {lean} --modules {modules}",
             note="checked size_t arithmetic and comparisons in record providers (M2c): full-width boundary "
                  "graphs and seeded small-domain cases checked against brute force; kernel and Lean verdicts and "
                  "return states agree"),
        dict(id="contracts/scalar-scaling-graphs", tier="self-contained", group="contracts", needs=["lean", "build"],
             run="python3 tests/contracts/path_arithmetic/scaling.py --kernel {kernel} --lean {lean} --modules {modules}",
             note="reassigned scalar locals and multiplication or division by constants (M2d): exact boundaries, "
                  "truncation, zero divisors, definite initialization, stale facts, branch-specific assignments and "
                  "seeded small-domain cases against brute force; kernel and Lean verdicts and return states agree"),
        dict(id="contracts/receiver-resize-graphs", tier="self-contained", group="contracts", needs=["lean", "build"],
             run="python3 tests/contracts/receiver_resize/graphs.py --kernel {kernel} --lean {lean} --modules {modules}",
             note="receiver child reallocation (M3): success, failure, growth and repeated resizes; refusals for "
                  "replacement authorization, unrelated owners, incomplete sequences, extent-symbol consistency, "
                  "the replacement window, positivity, designation and legacy profiles; kernel and Lean verdicts "
                  "and return states agree"),
        dict(id="contracts/buffer-invariants-graphs", tier="self-contained", group="contracts", needs=["lean", "build"],
             run="python3 tests/contracts/buffer_invariants/graphs.py --kernel {kernel} --lean {lean} --modules {modules}",
             note="buffer-state invariants (M4): opt-in exit relations over current member values, restoration, "
                  "stale facts, the conditional maximum, multiple returns, the initialized prefix across resizes "
                  "with and without R5; kernel and Lean verdicts and return states agree"),
        dict(id="contracts/byte-copy-graphs", tier="self-contained", group="contracts", needs=["lean", "build"],
             run="python3 tests/contracts/byte_copy/graphs.py --kernel {kernel} --lean {lean} --modules {modules}",
             note="symbolic byte copy (M5): destination and source bounds, wrap, the initialized prefix's "
                  "contiguity and extension, the replacement window and authority; kernel and Lean verdicts and "
                  "return states agree"),
        dict(id="contracts/path-arithmetic-elimination", tier="self-contained", group="contracts",
             needs=["lean", "build"],
             run="python3 tests/contracts/path_arithmetic/elimination.py --kernel {kernel} --lean {lean} "
                 "--modules {modules}",
             note="the elimination's limits (M2c): __int128 boundaries, the conservative native/Lean difference, "
                  "premise and pair limits, malformed rows, and a seeded differential against brute force"),
        dict(id="contracts/size-type-identity", tier="self-contained", group="contracts", needs=["llvm"],
             run="python3 tests/contracts/path_arithmetic/size_types.py --clang {clang}",
             note="size_t's canonical type on four target ABIs (LP64, LLP64, ILP32): the evidence that the "
                  "correspondence rule's canonical-type identity accepts and refuses as required"),
        dict(id="contracts/entailment-fallback", tier="self-contained", group="contracts", needs=["lean", "build"],
             run="python3 tests/contracts/path_arithmetic/fallback.py --kernel {kernel} --lean {lean} --modules {modules}",
             note="the entailment's plain-elimination fallback: the production-derived 1450/840-pair case, primary-only "
                  "and fallback-only successes, dual refusals, reasoning-limit controls and a seeded small-domain "
                  "comparison against brute force; kernel and Lean agree"),
        dict(id="contracts/graph-constants", tier="self-contained", group="contracts", needs=["lean", "build"],
             run="python3 tests/contracts/path_arithmetic/constants.py --kernel {kernel} --lean {lean} "
                 "--modules {modules}",
             note="full-width constant operands (the Lean parser correction): factory and provider comparisons, "
                  "checked arithmetic, the 32-bit rule and malformed constants decoded or refused identically"),
        dict(id="contracts/exported-records-graphs", tier="self-contained", group="contracts", needs=["lean", "build"],
             run="python3 tests/contracts/exported_records/graphs.py --kernel {kernel} --lean {lean} --modules {modules}",
             note="exported-record construction (factory route); hand-written graphs, kernel and Lean must agree"),
        dict(id="contracts/exported-records", tier="self-contained", group="contracts", needs=["lean", "build", "llvm"],
             run="python3 tests/contracts/exported_records/qualification.py " + CONTRACT +
                 " --clang {clang} --audit {audit} --kernel {kernel} --modules {modules} --results {results}/exported_records",
             note="exported-record construction synthetic fixtures over the D3a synthetic interfaces; not production evidence"),
        dict(id="contracts/native-sized-release", tier="self-contained", group="contracts", needs=["lean", "build"],
             run="python3 tests/contracts/native_soundness/sized_release.py --kernel {kernel} --lean {lean} --modules {modules}",
             note="native soundness correction: symbolic allocation extent is never zero-sized release evidence"),
        dict(id="contracts/infrastructure-failures", tier="self-contained", group="contracts",
             needs=["lean", "build", "llvm"],
             run="python3 tests/contracts/infrastructure_failures.py --clang {clang} --audit {audit} --kernel {kernel} "
                 "--driver {driver} --lean {lean}",
             note="model or toolchain identity failures and internal errors are unsupported, never rejected"),
        dict(id="contracts/contract-closure-graphs", tier="self-contained", group="contracts", needs=["lean", "build"],
             run="python3 tests/contracts/contract_closure/graphs.py --kernel {kernel} --lean {lean} --modules {modules}",
             note="L1 contract closure: a producer's returns against a consumer's entry values premises (E5, E8-E10), "
                  "native crust-ir --closure against Lean closure-exits at every return, on the committed Keel ee63966 "
                  "graphs and mutations; qualification evidence, not production evidence"),
        dict(id="contracts/interface-identity-graphs", tier="self-contained", group="contracts", needs=["lean", "build"],
             run="python3 tests/contracts/interface_identity/graphs.py --kernel {kernel} --lean {lean} --modules {modules}",
             note="L3a interface identity: established (factory export) and premised (entry) interfaces, record-write "
                  "footprints against the configured table, interface closure; native against Lean on the committed "
                  "Keel ee63966 graphs and mutations; qualification evidence, not production evidence"),
        dict(id="contracts/dispatch-graphs", tier="self-contained", group="contracts", needs=["lean", "build"],
             run="python3 tests/contracts/dispatch/graphs.py --kernel {kernel} --lean {lean} --modules {modules}",
             note="L3b modular dispatch: provider summaries from verified return states, dispatch admission "
                  "(target, receiver, permission, premises, claims, freshness, arguments), outcome classes, "
                  "destruction; native against Lean on Keel ee63966 provider graphs and synthetic callers; "
                  "qualification evidence, not production evidence"),
        dict(id="contracts/dispatch-nonvacuity", tier="self-contained", group="contracts", needs=["lean"],
             run="python3 tests/contracts/dispatch/nonvacuity/qualification.py --lean {lean} --modules {modules}",
             note="L3 non-vacuity: kernel-checked witnesses (formal/lean/L3Witness.lean; axioms propext and "
                  "Quot.sound only) that dispatch_replace_extent and dispatch_ranges_sound apply to admitted "
                  "retained, replaced and null return states; and interpreter-evaluated evidence that every "
                  "internal hypothesis of dispatch_closed_sound holds at every return of the production on_body "
                  "dispatch (Keel ee63966, kernel graph b5182f44) and a suite caller, with valuations satisfying the "
                  "semantic premises for every outcome class"),
        dict(id="contracts/composition-graphs", tier="self-contained", group="contracts", needs=["lean"],
             run="python3 tests/contracts/exported_records/composition_graphs.py --lean {lean} --modules {modules}",
             note="checked provider composition; hand-written producer/consumer pairs judged by Lean compose-run"),
        dict(id="contracts/native-route", tier="self-contained", group="contracts", needs=["lean", "build", "llvm"],
             run="python3 tests/contracts/native_route/differential.py --crust {crust} --driver {driver} --kernel {kernel} "
                 "--lean {lean} --clang {clang} --audit {audit} --results {results}/native_route",
             note="N2 native configured route against the qualified route at every shared level; adversarial controls; "
                  "no control yields native_verified"),
        dict(id="contracts/native-correspondence", tier="self-contained", group="contracts", needs=["build", "llvm"],
             run="python3 tests/contracts/native_correspondence/differential.py --crust {crust} --clang {clang} "
                 "--audit {audit} --results {results}/native_correspondence",
             note="N3 independent native correspondence against the Python checker, obligation by obligation"),
        dict(id="contracts/native-correspondence-boundary", tier="self-contained", group="contracts", needs=["build"],
             run="python3 tests/contracts/native_correspondence/boundary.py "
                 "--library {build}/src/correspondence/libcrust_correspondence.a",
             note="N3 architectural boundary: no lowering, audit or kernel dependency, direct or transitive"),
        dict(id="contracts/native-correspondence-frozen-reference", tier="self-contained", group="contracts",
             needs=["build", "llvm"],
             run="python3 tests/contracts/native_correspondence/frozen_reference.py --clang {clang} --audit {audit} "
                 "--kernel {kernel}",
             note="the Python checker's reporting-only trace decides exactly as the frozen reference revision"),
        dict(id="contracts/malformed-graph-pipeline", tier="self-contained", group="contracts",
             needs=["lean", "build", "llvm"],
             run="python3 tests/contracts/native_correspondence/malformed_pipeline.py --kernel {kernel} --crust {crust} "
                 "--lean {lean} --modules {modules} --clang {clang} --audit {audit}",
             note="the 23 reader-malformed graphs the standalone Python checker accepts: rejected by the native reader "
                  "every evidence route requires; Lean judges blank-line-only variants as the normalized graph; the "
                  "correspondence instrument issues no status"),
        dict(id="contracts/configuration-identity", tier="self-contained", group="contracts",
             needs=["lean", "build", "llvm"],
             run="python3 tests/contracts/derived_alignment/relocation.py --crust {crust} --driver {driver} "
                 "--lean {lean} --clang {clang}",
             note="location-independent configuration identity (version 2): one identity for a tree at three "
                  "locations; reordered roots, substituted or relocated headers, roles, absent roots, definitions "
                  "and path-sensitive preprocessing distinguished; both routes agree"),
        dict(id="contracts/derived-alignment", tier="self-contained", group="contracts", needs=["lean", "build", "llvm"],
             run="python3 tests/contracts/derived_alignment/qualification.py --crust {crust} "
                 "--crust-fault {build}/src/frontend/crust-fault --driver {driver} --lean {lean} --clang {clang} "
                 "--audit {audit}",
             note="alignment derived from a public configuration constant: binding, provenance and adversarial "
                  "controls, native and reference routes in agreement; synthetic, not evidence"),
        dict(id="contracts/native-verified-activation", tier="self-contained", group="contracts", needs=["build"],
             run="python3 tests/contracts/native_route/activation.py --crust {crust} "
                 "--crust-fault {build}/src/frontend/crust-fault",
             note="native_verified only when every required phase completed: identity failure, unsupported "
                  "constructs, failed correspondence, rejection, failed binding, infrastructure and omitted-phase controls"),
        dict(id="contracts/native-route-isolation", tier="self-contained", group="contracts", needs=["build"],
             run="python3 tests/contracts/native_route/isolation.py --crust {crust}",
             note="N2 preliminary dependency isolation: no Python or Lean linked, no process creation"),
        dict(id="contracts/native-composition", tier="self-contained", group="contracts", needs=["lean", "build"],
             run="python3 tests/contracts/exported_records/native_composition.py --kernel {kernel} --lean {lean} "
                 "--modules {modules} --results {results}/native_composition",
             note="native checked provider composition, compared with Lean at every producer exit; generated transport mutations"),
        dict(id="contracts/composition", tier="self-contained", group="contracts", needs=["lean", "build", "llvm"],
             run="python3 tests/contracts/exported_records/composition.py --clang {clang} --audit {audit} "
                 "--driver {driver} --kernel {kernel} --lean {lean} --modules {modules} --results {results}/composition",
             note="checked provider composition over the D3a synthetic interfaces with source binding; not production evidence"),
        dict(id="contracts/entry-trust-inventory", tier="self-contained", group="contracts", needs=[],
             run="python3 tests/contracts/entry_trust/inventory.py",
             note="consumed-record entry premises E1-E7: receipt text derived from the contract; omissions refused"),
        dict(id="contracts/consumed-records", tier="self-contained", group="contracts", needs=["lean", "build", "llvm"],
             run="python3 tests/contracts/consumed_records/qualification.py " + CONTRACT +
                 " --clang {clang} --audit {audit} --kernel {kernel} --modules {modules} --results {results}/consumed_records",
             note="consumed-record provider synthetic fixtures over the D3a synthetic interfaces; not production evidence"),
        dict(id="contracts/borrowed-receivers", tier="self-contained", group="contracts", needs=["lean", "build", "llvm"],
             run="python3 tests/contracts/borrowed_receivers/qualification.py --driver {driver} --lean {lean} "
                 "--crust {crust} --clang {clang} --audit {audit} --kernel {kernel} --modules {modules} "
                 "--results {results}/borrowed_receivers",
             note="borrowed-receiver provider synthetic fixtures, both routes, native execution, contract and graph "
                  "corruptions refused by both correspondence checkers with identical traces; not production evidence"),
        dict(id="contracts/provider-signatures", tier="self-contained", group="contracts", needs=["lean", "build", "llvm"],
             run="python3 tests/contracts/provider_signatures/qualification.py --driver {driver} --lean {lean} "
                 "--crust {crust} --clang {clang} --audit {audit} --kernel {kernel} --modules {modules} "
                 "--results {results}/provider_signatures",
             note="record-provider signature fixtures (M2a), both routes, native execution, contract-form refusals, "
                  "corruptions refused by both correspondence checkers with identical traces; not production evidence"),
        dict(id="contracts/path-arithmetic", tier="self-contained", group="contracts", needs=["lean", "build", "llvm"],
             run="python3 tests/contracts/path_arithmetic/qualification.py --driver {driver} --lean {lean} "
                 "--crust {crust} --clang {clang} --audit {audit} --kernel {kernel} --modules {modules} "
                 "--results {results}/path_arithmetic",
             note="checked arithmetic fixtures (M2c), both routes, concrete runs under the unsigned-overflow "
                  "sanitizer, corruptions refused by both correspondence checkers with identical traces; not "
                  "production evidence"),
        dict(id="contracts/receiver-resize", tier="self-contained", group="contracts", needs=["lean", "build", "llvm"],
             run="python3 tests/contracts/receiver_resize/qualification.py --driver {driver} --lean {lean} "
                 "--crust {crust} --clang {clang} --audit {audit} --kernel {kernel} --modules {modules} "
                 "--results {results}/receiver_resize",
             note="receiver child reallocation fixtures (M3), both routes; concrete runs with the reallocation "
                  "succeeding and failing (injected) under ASan and the unsigned-overflow sanitizer; corruptions "
                  "refused by both correspondence checkers with identical traces; not production evidence"),
        dict(id="contracts/buffer-invariants", tier="self-contained", group="contracts", needs=["lean", "build", "llvm"],
             run="python3 tests/contracts/buffer_invariants/qualification.py --driver {driver} --lean {lean} "
                 "--crust {crust} --clang {clang} --audit {audit} --kernel {kernel} --modules {modules} "
                 "--results {results}/buffer_invariants",
             note="buffer-state invariant fixtures (M4), both routes: exit relations, the initialized prefix with "
                  "and without R5, the checked compound addition; concrete runs with the reallocation succeeding "
                  "and failing (injected); corruptions refused by both correspondence checkers with identical "
                  "traces; not production evidence"),
        dict(id="platform/direct-records", tier="platform", group="contracts", needs=["lean", "build", "llvm"],
             platforms=["Darwin"],
             run="python3 tests/contracts/direct_records/qualification.py --driver {driver} --lean {lean} "
                 "--crust {crust} --clang {clang} --audit {audit} --kernel {kernel} "
                 "--kernel-fault {build}/src/kernel/crust-ir-fault --modules {modules} --system {system} "
                 "--results {results}/direct_records",
             note="DC1/DC2 direct-container records, both routes: exclusive, shared and const-shared direct receivers "
                  "verified with identical receipts claiming no allocation of the root; concrete runs in stack, "
                  "static, embedded and heap storage under ASan/UBSan; the native normal-versus-rebased entry "
                  "comparison; designation, scope, const, release, child-identity and bypass controls refused by "
                  "both routes; out-of-subset graph and contract corruptions refused by both checkers with identical "
                  "traces; synthetic, not production evidence"),
        dict(id="platform/childless-loans", tier="platform", group="production",
             evidence="production-function", needs=["lean", "build", "llvm", "keel-alignment"],
             platforms=["Darwin"],
             run="python3 tests/contracts/components/qualification.py --driver {driver} --lean {lean} "
                 "--crust {crust} --keel {keel_alignment} --system {system} --results {results}/components",
             note="Shared and exclusive loans, initialized field selections, proof audit and paired refusals."),
        dict(id="platform/resource-growth", tier="platform", group="production",
             evidence="production-function", needs=["lean", "build", "llvm", "keel-alignment"],
             platforms=["Darwin"],
             run="python3 tests/contracts/growth/qualification.py --driver {driver} --lean {lean} "
                 "--crust {crust} --keel {keel_alignment} --system {system} --results {results}/growth",
             note="Conditional resource growth, projected read, installation, proof audit and paired refusals."),
        dict(id="platform/l1-append", tier="platform", group="production",
             evidence="production-resource-loop", needs=["lean", "build", "llvm", "keel-alignment"],
             platforms=["Darwin"],
             run="python3 tests/contracts/l1/qualification.py --lean {lean} --clang {clang} "
                 "--audit {audit} --crust {crust} --keel {keel_alignment} --system {system} --results {results}/l1",
             note="Conditional corrected hdr_append only. Checked resource cut, source binding and proof audit."),
        dict(id="platform/l0-doubling", tier="platform", group="production",
             evidence="production-scalar-loop", needs=["lean", "build", "llvm", "keel-alignment"],
             platforms=["Darwin"],
             run="python3 tests/contracts/l0/qualification.py --lean {lean} --clang {clang} "
                 "--audit {audit} --crust {crust} --keel {keel_alignment} --system {system} --results {results}/l0",
             note="L0 unsigned doubling, both configured routes, full proof audit, source and cut refusals. "
                  "Requires the explicit need bound. No termination or resource-loop claim."),
        dict(id="platform/scalar-fields", tier="platform", group="contracts", needs=["lean", "build", "llvm"],
             platforms=["Darwin"],
             run="python3 tests/contracts/scalar_fields/qualification.py --driver {driver} --lean {lean} "
                 "--crust {crust} --clang {clang} --audit {audit} --system {system} --results {results}/scalar_fields",
             note="Conditional signed field and enum predicates, synthetic cases and independent corruptions."),
        dict(id="platform/partial-records", tier="platform", group="contracts", needs=["lean", "build", "llvm"],
             platforms=["Darwin"],
             run="python3 tests/contracts/partial_records/qualification.py --driver {driver} --lean {lean} "
                 "--crust {crust} --clang {clang} --audit {audit} --kernel {kernel} "
                 "--kernel-fault {build}/src/kernel/crust-ir-fault --modules {modules} --system {system} "
                 "--results {results}/partial_records",
             note="C9 unmodeled enum and function-pointer members (P5's abstraction extended), both routes: direct "
                  "and embedded records with unused enum and function-pointer members beside tracked fields "
                  "verified with identical receipts naming no unmodeled member; concrete runs in four storage "
                  "kinds; reads, writes, indirect calls, address escapes and whole-record operations refused; "
                  "unmodeled members refused as scalar, extent or owned child; overlapping-footprint, layout and "
                  "coordinated corruptions refused by both checkers with identical traces; synthetic"),
        dict(id="platform/byte-copy", tier="platform", group="contracts", needs=["lean", "build", "llvm"],
             platforms=["Darwin"],
             run="python3 tests/contracts/byte_copy/qualification.py --driver {driver} --lean {lean} "
                 "--crust {crust} --clang {clang} --audit {audit} --kernel {kernel} --modules {modules} "
                 "--system {system} --results {results}/byte_copy",
             note="symbolic byte copy fixtures (M5), both routes: memcpy into the receiver's owned child from a "
                  "byte source with declared caller premises; concrete runs with a source of exactly the declared "
                  "length, the reallocation succeeding and failing (injected), under ASan and the unsigned-overflow "
                  "sanitizer; corruptions refused by both correspondence checkers with identical traces; macOS SDK "
                  "headers (fortified memcpy) only; not production evidence"),
        dict(id="platform/dispatch-source", tier="platform", group="contracts", needs=["lean", "build", "llvm"],
             platforms=["Darwin"],
             run="python3 tests/contracts/dispatch_source/qualification.py --crust {crust} --driver {driver} "
                 "--lean {lean} --system {system} --clang {clang} --audit {audit} --work {results}/dispatch_source/work "
                 "--results {results}/dispatch_source",
             note="L3c bounded cross-TU dispatch from source, both routes: a caller unit dispatching through its "
                  "receiver's interface slot to an internal-linkage provider in another unit, pinned by contract "
                  "(function, linkage, unit and graph digests) and verified in its own unit under the caller's "
                  "configuration; binding of compiler and configuration, definition and linkage, the shared "
                  "header's identity, the slot's canonical type, the configured layout; controls for same-named "
                  "statics in different units, receipt and contract substitution, layout and configuration "
                  "mismatch, an unverified provider and unstable receivers; synthetic units, not production evidence"),
        dict(id="platform/direct-calls", tier="platform", group="contracts", needs=["lean", "build", "llvm"],
             platforms=["Darwin"],
             run="python3 tests/contracts/direct_calls/qualification.py --crust {crust} --driver {driver} "
                 "--lean {lean} --system {system} --clang {clang} --audit {audit} --work {results}/direct_calls/work "
                 "--results {results}/direct_calls",
             note="M1 direct calls of qualified leaf callees from source, both routes: the callee verified in its own "
                  "unit and pinned; the L3c binding with the call's callee type; composition (record, path from the "
                  "call's level, declared writes); every callee premise discharged with its reason or propagated (W, "
                  "C) with provenance; identity, write, level, permission, null-alternative and function-pointer "
                  "controls; call-term correspondence corruptions with identical traces; synthetic"),
        dict(id="platform/entry-conditions", tier="platform", group="contracts", needs=["lean", "build", "llvm"],
             platforms=["Darwin"],
             run="python3 tests/contracts/direct_calls/conditions.py --crust {crust} --driver {driver} "
                 "--lean {lean} --system {system} --clang {clang} --audit {audit} "
                 "--work {results}/entry_conditions/work --results {results}/entry_conditions",
             note="S1-C conditional source correspondence and branch specialization under explicit entry premises, "
                  "both routes: the S1 shape's two alternatives each verified as its own conditional entry record "
                  "(A: a null condition, its own premise Q1; B: non-null, P1's, no new premise), non-vacuous; the "
                  "lowering and both checkers each derive the selected branch; controls for reversed polarity (source "
                  "and contract), wrong member, accessor or designation, reassignment or a call before the test, "
                  "uses of a null condition value, excluded-branch and missing selected-branch graph effects, and a "
                  "coordinated source and graph corruption, each refused for its intended reason with identical "
                  "checker traces; synthetic"),
        dict(id="platform/nullable-calls", tier="platform", group="contracts", needs=["lean", "build", "llvm"],
             platforms=["Darwin"],
             run="python3 tests/contracts/direct_calls/nullable.py --crust {crust} --driver {driver} --lean {lean} "
                 "--system {system} --clang {clang} --audit {audit} --kernel {kernel} "
                 "--kernel-fault {build}/src/kernel/crust-ir-fault --work {results}/nullable_calls/work "
                 "--results {results}/nullable_calls",
             note="M1.2 nullable direct provider application, both routes, the native kernel and the Lean reference: "
                  "call_nullable from null receivers (the caller's abstract state unchanged) and live ones (the common "
                  "application, E1 within it), a routed null result, a nested nullable chain; nullable-summary native "
                  "= Lean; refusals (a non-nullable callee from a nullable caller, mismatched nullable pins, an "
                  "undeclared callee write); kernel-graph mutants (dispatch target, keyword, receiver slot); injected "
                  "kernel faults each observable against Lean (dropped null outcomes, live application at a null "
                  "receiver, a manufactured record, no E1 filter, a fact kept after a relevant effect); "
                  "correspondence corruptions with identical checker traces; synthetic"),
        dict(id="platform/direct-calls-nested", tier="platform", group="contracts", needs=["lean", "build", "llvm"],
             platforms=["Darwin"],
             run="python3 tests/contracts/direct_calls/nested.py --crust {crust} --driver {driver} --kernel {kernel} "
                 "--lean {lean} --modules {modules} --system {system} --clang {clang} --audit {audit} "
                 "--work {results}/direct_calls_nested/work --results {results}/direct_calls_nested --jobs 4",
             note="M1 nested direct calls f -> h -> g -> feed_impl, both routes: genuine nested application (h and g "
                  "verified and pinned; f's graph holds only the call, its kernel graph embeds h's, h's g's, g's "
                  "feed_impl's, byte for byte; the g' variant changes the summary classes at g and h and f's return "
                  "states, native = Lean; substitution refused; the receipt's dependency tree; W, C and input "
                  "premises propagated with provenance); identity, dependency (cycles, cycle evasion, depth, "
                  "occurrence limits), path, permission and premise controls; independent correspondence of f, h, g "
                  "and six line-preserving f variants with identical traces; kernel-text controls (blocks removed or "
                  "duplicated, direct dropped, depth 4, 17 occurrences, outside the canonical input language); M1.1: "
                  "verification identity (one unit's bytes under include-directory and -D variants: interchange "
                  "refused by the graph pin, re-pinned accepted), and premise propagation audited independently from "
                  "the receipts with mutation controls (dropped, falsely discharged, provenance hop removed, unsourced "
                  "inherited row, unknown class injected, another unit's summary) and both routes' classifications "
                  "refusing an unknown class identically; synthetic"),
        dict(id="platform/lean-reference-differential", tier="platform", group="contracts", needs=["lean", "build"],
             run="python3 tests/contracts/lean_reference/differential.py --lean {lean} --kernel {kernel} "
                 "--work {results}/lean_reference/work --results {results}/lean_reference",
             note="the Lean reference model's two execution modes compared, interpreted (lean --run) and compiled "
                  "(lean_reference): byte-identical output and exit status on the production on_body caller, the "
                  "nested M1 chain at every level, accepted, rejected and unsupported dispatch-suite cases, "
                  "malformed inputs and the typed-CFG witness commands; and the compiled reference's identity "
                  "controls (an altered executable, another model, another format, another pin and an unknown "
                  "mode refused; the interpreted mode still available). Agreement is evidence about these "
                  "executions, not a proof of the compiler"),
        dict(id="platform/direct-calls-decoder", tier="platform", group="contracts", needs=["lean", "build"],
             platforms=["Darwin"],
             run="python3 tests/contracts/direct_calls/decoder.py --kernel {kernel} --lean {lean} --modules {modules} "
                 "--work {results}/direct_calls_decoder/work --results {results}/direct_calls_decoder",
             note="M1.1 the caller decoder and the canonical input language: on every flat caller graph of the "
                  "repository, flatForm and the contract hold and decodeCallerNested (the CLI's one decoder) equals "
                  "the legacy decodeCaller; malformed, mixed and ambiguous embedded-graph sequences judged alike by "
                  "the native kernel and Lean; the input language's boundaries (1 MiB, 4096-byte lines, blank lines, "
                  "spacing, alphabet, final line feed) identical natively and in Lean; synthetic"),
        dict(id="platform/e2-correspondence", tier="platform", group="contracts", needs=["build", "llvm"],
             platforms=["Darwin"],
             run="python3 tests/contracts/dispatch_source/e2_correspondence.py --crust {crust} --system {system} "
                 "--clang {clang} --audit {audit} --work {results}/e2_correspondence/work "
                 "--results {results}/e2_correspondence",
             note="E2 independent correspondence: both correspondence checkers, each run without the lowering, given "
                  "the accepted graph of the E2 caller (member_write.c) and 13 line-preserving source variants; 2 "
                  "accepted, 12 refused with the recorded reasons, identical traces in all 14; the E2 closure "
                  "review's probe (ci/evidence/l3-completion-2026-12-15/closure); synthetic, not production evidence"),
        dict(id="contracts/entry-scalars", tier="self-contained", group="contracts", needs=["lean", "build", "llvm"],
             run="python3 tests/contracts/entry_scalars/qualification.py --driver {driver} --lean {lean} "
                 "--crust {crust} --clang {clang} --audit {audit} --kernel {kernel} --modules {modules} "
                 "--results {results}/entry_scalars",
             note="symbolic scalar entry value fixtures (M2b), both routes, native execution, contract-form "
                  "refusals, corruptions refused by both correspondence checkers with identical traces; not "
                  "production evidence"),
        dict(id="external/allocator-stage-a-keel", tier="external", group="contracts", needs=["lean", "build", "llvm", "keel"],
             evidence="production-interface-caller",
             run="python3 tests/contracts/allocator_instances/qualification.py --suite keel_suite.json " + CONTRACT +
                 " --clang {clang} --audit {audit} --kernel {kernel} --results {results}/stage_a --interface {keel}"),
        dict(id="external/allocator-stage-b-bitnet", tier="external", group="contracts",
             evidence="production-interface-caller",
             needs=["lean", "build", "llvm", "bitnet"],
             run="python3 tests/contracts/allocator_instances/qualification.py --suite bitnet_suite.json " + CONTRACT +
                 " --clang {clang} --audit {audit} --kernel {kernel} --results {results}/stage_b --interface {bitnet}"),
    ]
    checks += [
        dict(id=f"external/production-function-{case}", tier="external", group="production",
             evidence="production-function", needs=["lean", "build", project], platforms=["Darwin"],
             run=f"python3 tests/ownership_adoption/production_functions.py --case {case} --root {{{project}}} "
                 "--driver {driver} --lean {lean} --system {system}",
             note="an unmodified production release body under its recorded macOS SDK configuration; "
                  "other configurations are not qualified")
        for case, project in (("keel-stdlib-free", "keel"), ("otto-trace-destructor", "otto"),
                              ("bitnet-aligned-free", "bitnet"), ("keel-buf-destroy", "keel"))
    ]
    checks += [
        # N4: the native route where neither Python nor Lean is installed (Linux: a
        # container image without them, no network; macOS: a sandbox in which they
        # are unreadable), against the same executable and the Python/Lean route
        # outside. Platform tier: the environment is platform-specific.
        dict(id="platform/standalone-native-route", tier="platform", group="standalone", needs=["lean", "build"],
             platforms=["Darwin", "Linux"],
             run="python3 tests/standalone/standalone.py --crust {crust} --driver {driver} --lean {lean} "
                 "--work {work}/standalone-bundle --results {results}/standalone",
             note="N4 standalone qualification of the native configured route: no Python, Lean, external compiler, "
                  "repository, network or process creation; no control yields native_verified"),
        # Platform tier: the Keel cases are recorded against the macOS SDK's system
        # headers, so the check is qualified on Darwin only (blocked elsewhere).
        dict(id="platform/native-correspondence-interfaces", tier="platform", group="contracts",
             needs=["build", "llvm", "keel", "bitnet"], platforms=["Darwin"],
             run="python3 tests/contracts/native_correspondence/differential.py --crust {crust} --clang {clang} "
                 "--audit {audit} --keel {keel} --bitnet {bitnet} --system {system} "
                 "--results {results}/native_correspondence_interfaces",
             note="N3 native/Python correspondence differential including the Keel and BitNet allocator-instance "
                  "suites, Keel buf_destroy and the factory under its labelled hypothetical premise; "
                  "qualification evidence, not production evidence"),
        dict(id="platform/production-keel-borrowed", tier="platform", group="production",
             evidence="production-function", needs=["lean", "build", "llvm", "keel-alignment"], platforms=["Darwin"],
             run="python3 tests/ownership_adoption/keel_borrowed.py --root {keel_alignment} --driver {driver} "
                 "--crust {crust} --kernel {kernel} --lean {lean} --system {system} --results {results}/keel_borrowed",
             note="Keel buf_on_complete and buf_on_error as borrowed-receiver providers (keel-alignment pin), both "
                  "routes, return states, production controls, buf_on_data refusal; macOS configuration"),
        dict(id="platform/production-keel-closure", tier="platform", group="production",
             evidence="production-composition", needs=["lean", "build", "llvm", "keel-alignment"], platforms=["Darwin"],
             run="python3 tests/ownership_adoption/keel_closure.py --root {keel_alignment} --driver {driver} "
                 "--crust {crust} --kernel {kernel} --lean {lean} --clang {clang} --audit {audit} --system {system} "
                 "--results {results}/keel_closure",
             note="L1: source-bound abstract contract closure of Keel's buffered reader (keel-alignment pin): factory, "
                  "buf_on_data (append closure), buf_on_complete, buf_on_error, buf_destroy; both routes, production "
                  "controls; no call sequence, dispatch or lifecycle; macOS configuration"),
        dict(id="platform/production-keel-dispatch", tier="platform", group="production",
             evidence="production-dispatch-site", needs=["lean", "build", "llvm", "keel-alignment"], platforms=["Darwin"],
             run="python3 tests/ownership_adoption/keel_dispatch.py --root {keel_alignment} --driver {driver} "
                 "--crust {crust} --lean {lean} --system {system} --results {results}/keel_dispatch",
             note="L3d: the unmodified on_body dispatch (Keel ee63966 http1_parser_llhttp.c:157-167), both routes, "
                  "under explicit premises: the stable read-only access path, the nullable root, the imported "
                  "buffered-reader interface (permission, non-interference and temporal authority separate), "
                  "buf_on_data bound across units; production controls; this site only, not arbitrary readers"),
        dict(id="platform/production-keel-body-error", tier="platform", group="production",
             evidence="production-dispatch-site", needs=["lean", "build", "llvm", "keel-alignment"], platforms=["Darwin"],
             run="python3 tests/ownership_adoption/keel_body_error.py --root {keel_alignment} --driver {driver} "
                 "--crust {crust} --lean {lean} --system {system} --results {results}/keel_body_error",
             note="S4: the unmodified on_error dispatch in conn_body_error (Keel ee63966 http_connection.c:553-557), "
                  "both routes: E1 entry-conditioned summary of buf_on_error, E2 declared member writes (body_cut, "
                  "body_error_status) checked disjoint from req.body_reader in the configured layout, their "
                  "writability and separation premised (W0); production controls; this site only"),
        dict(id="platform/production-keel-s1", tier="platform", group="production",
             evidence="production-function-alternatives", needs=["lean", "build", "llvm", "keel-alignment"],
             platforms=["Darwin"],
             run="python3 tests/ownership_adoption/keel_s1.py --root {keel_alignment} --driver {driver} "
                 "--crust {crust} --lean {lean} --system {system} --kernel {kernel} --results {results}/keel_s1",
             note="S1: the unmodified kl_http_request_body_complete (Keel ee63966 http_connection.c:613-620) as two "
                  "independently admitted entry alternatives, both routes: A (no connection, premise Q1) dispatches "
                  "the request's reader; B (a connection, P1) applies S2's existing qualified contract by "
                  "call_nullable (M1.2), S2 pinned to its committed receipt's identity, its nullable summary native = "
                  "Lean; controls; the alternatives' combination (increment D) is not claimed"),
        dict(id="platform/production-keel-s1-alternatives", tier="platform", group="production",
             evidence="production-function-alternatives", needs=["lean", "build", "llvm", "keel-alignment"],
             platforms=["Darwin"],
             run="python3 tests/ownership_adoption/keel_s1_combined.py --root {keel_alignment} --driver {driver} "
                 "--crust {crust} --lean {lean} --system {system} --results {results}/keel_s1_alternatives",
             note="Increment D: S1's combined conditional contract. The two qualified alternatives composed by two "
                  "independent validators (native `crust combine`, reference src/contracts/combine.py), each "
                  "re-verifying through its own route, byte-identical canonical receipts; premises and guarantees "
                  "under their conditions, S2's provenance kept, premises_discharged false; Alternatives.lean compiled "
                  "and audited with non-vacuity for both alternatives; component and combined-receipt controls; "
                  "S1 not promoted"),
        dict(id="platform/production-keel-body-complete", tier="platform", group="production",
             evidence="production-dispatch-site", needs=["lean", "build", "llvm", "keel-alignment"], platforms=["Darwin"],
             run="python3 tests/ownership_adoption/keel_body_complete.py --root {keel_alignment} --driver {driver} "
                 "--crust {crust} --lean {lean} --system {system} --results {results}/keel_body_complete",
             note="S2: the unmodified on_complete dispatch in conn_body_complete (Keel ee63966 http_connection.c:"
                  "597-611), both routes: declared reads and the imported read-only call "
                  "kl_http_conn_resumed_this_iteration (C0, a trusted contract, not verified) as one nondeterministic "
                  "condition, the E2 write body_complete_owed, the E1 summary of buf_on_complete; production controls; "
                  "this site only"),
        dict(id="platform/production-keel-alignment", tier="platform", group="production",
             evidence="production-function", needs=["lean", "build", "llvm", "keel-alignment"], platforms=["Darwin"],
             run="python3 tests/ownership_adoption/keel_alignment.py --root {keel_alignment} --driver {driver} "
                 "--crust {crust} --kernel {kernel} --lean {lean} --clang {clang} --audit {audit} --system {system} "
                 "--results {results}/keel_alignment",
             note="Keel factory, buf_destroy, exit compatibility and source-bound composition under the published "
                  "allocator alignment contract (keel-alignment pin), both routes; macOS configuration"),
        dict(id="external/production-factory-keel-assessment", tier="external", group="production",
             evidence="production-refusal-assessment", needs=["lean", "build", "keel"], platforms=["Darwin"],
             run="python3 tests/ownership_adoption/factory_assessment.py --root {keel} --driver {driver} --lean {lean} "
                 "--system {system} --modules {modules} --clang {clang} --audit {audit} --kernel {kernel} --results {results}/factory_assessment",
             note="the unmodified Keel factory must be refused without an established allocator alignment "
                  "contract; the conditional assessment is never counted as production evidence"),
    ]
    checks += [
        dict(id="platform/lean-model-cache-security", tier="platform", group="formal", needs=["lean"],
             platforms=["Darwin", "Linux"],
             run="python3 tests/contracts/lean_model/cache.py --lean {lean}",
             note="the cache's filesystem security properties, qualified on macOS/APFS and on Linux (ext4) "
                  "as an unprivileged user; requires setfacl on Linux"),
    ]
    return checks


CLASSES = json.loads((ROOT / "ci/ctest-classes.json").read_text())


def regex(names):
    return "^(" + "|".join(n.replace(".", "\\.").replace("+", "\\+") for n in names) + ")$"


def classify_ctest(build):
    """Fail if a configured CTest case is unclassified for this platform and configuration."""
    listing = subprocess.run(["ctest", "--test-dir", str(build), "-N"], capture_output=True, text=True, check=True).stdout
    configured = {line.split()[2] for line in listing.splitlines() if line.strip().startswith("Test") and "#" in line}
    classes = {name: set(CLASSES[name]["tests"]) for name in ("keel", "keel-darwin", "darwin")}
    problems = []
    names = sorted(classes)
    for i, x in enumerate(names):
        for y in names[i + 1:]:
            if classes[x] & classes[y]:
                problems.append(f"tests in both {x} and {y}: {sorted(classes[x] & classes[y])}")
    keel = "CRUST_KEEL_SOURCE:PATH=/" in (Path(build) / "CMakeCache.txt").read_text()
    darwin = platform.system() == "Darwin"
    present = {"keel": keel, "keel-darwin": keel and darwin, "darwin": darwin}
    for name, tests in classes.items():
        expected = tests if present[name] else set()
        if configured & tests != expected:
            problems.append(f"class {name} does not match this configuration: missing {sorted(expected - configured)}, "
                            f"unexpected {sorted((configured & tests) - expected)}")
    self_contained = configured - set().union(*classes.values())
    print(f"CTest: {len(configured)} configured = {len(self_contained)} self-contained + "
          + " + ".join(f"{len(configured & t)} {n}" for n, t in classes.items()))
    for p in problems:
        print("unclassified CTest configuration:", p)
    return 1 if problems else 0


def system_includes():
    """The host C library headers the production receipts were recorded against (macOS SDK)."""
    if platform.system() != "Darwin":
        return None
    try:
        sdk = subprocess.check_output(["xcrun", "--show-sdk-path"], text=True).strip()
    except (OSError, subprocess.CalledProcessError):
        return None
    return Path(sdk) / "usr/include"


def git_revision(path):
    try:
        return subprocess.check_output(["git", "-C", path, "rev-parse", "HEAD"], text=True,
                                       stderr=subprocess.DEVNULL).strip()
    except (OSError, subprocess.CalledProcessError):
        return None


def available(args):
    """Which needs can be met, with the reason for each that cannot."""
    have, why = {}, {}
    build = args.build
    have["cxx"] = bool(args.cxx)
    have["llvm"] = bool(args.llvm and (args.llvm / "bin/clang").exists())
    have["lean"] = bool(args.lean and args.lean.exists())
    have["build"] = bool(build and (build / "CMakeCache.txt").exists())
    have["kernel"] = bool(build and (build / "src/kernel/crust-ir").exists())
    for name, path in (("keel", args.keel), ("bitnet", args.bitnet), ("otto", args.otto),
                       ("keel-alignment", args.keel_alignment)):
        revision = git_revision(path) if path else None
        have[name] = revision == PINS[name]["revision"]
        if not path:
            why[name] = f"no {name} checkout given (--{name})"
        elif revision != PINS[name]["revision"]:
            why[name] = f"{name} checkout is at {revision}, pinned revision is {PINS[name]['revision']}"
    have["keel-build"] = bool(have["build"] and "CRUST_KEEL_SOURCE:PATH=/" in (build / "CMakeCache.txt").read_text())
    if not have["keel-build"]:
        why["keel-build"] = "the build was not configured with CRUST_KEEL_SOURCE"
    for name in ("cxx", "llvm", "lean", "build", "kernel"):
        if not have[name]:
            why[name] = f"{name} not provided or not built"
    return have, why


def main():
    cli = argparse.ArgumentParser(description=__doc__, formatter_class=argparse.RawDescriptionHelpFormatter)
    cli.add_argument("--tier", action="append", choices=[*TIERS, "release"], default=None)
    cli.add_argument("--group", action="append", help="only checks of these CI groups")
    cli.add_argument("--only", action="append", help="only checks whose id starts with this prefix")
    cli.add_argument("--list", action="store_true", help="print the inventory and exit")
    for name in ("lean", "llvm", "build", "keel", "bitnet", "otto", "work", "results", "keel-alignment"):
        cli.add_argument("--" + name, type=Path)
    cli.add_argument("--cc", default="clang")
    cli.add_argument("--cxx", default="clang++")
    cli.add_argument("--report", type=Path)
    cli.add_argument("--classify-ctest", type=Path, help=argparse.SUPPRESS)
    args = cli.parse_args()
    if args.classify_ctest:
        return classify_ctest(args.classify_ctest)
    tiers = set(TIERS) if args.tier is None or "release" in args.tier else set(args.tier)
    release = args.tier is not None and "release" in args.tier
    checks = [c for c in inventory() if c["tier"] in tiers and (not args.group or c["group"] in args.group)
              and (not args.only or any(c["id"].startswith(p) for p in args.only))]
    if args.list:
        for c in checks:
            print(f"{c['id']:52} {c['tier']:15} {c['group']:10} needs={','.join(c['needs']) or '-'}"
                  f"{' platforms=' + ','.join(c['platforms']) if c.get('platforms') else ''}")
        return 0
    if release and not os.environ.get("CRUST_LEAN_MODEL_PIN"):
        sys.exit("release qualification must run inside `lean_model.py release` (no model pin is set)")
    have, why = available(args)
    work = (args.work or Path.cwd() / "qualification-work").resolve()
    results = (args.results or work / "results").resolve()
    work.mkdir(parents=True, exist_ok=True)
    results.mkdir(parents=True, exist_ok=True)
    lean = args.lean.resolve() if args.lean else None
    modules = os.environ.get("CRUST_LEAN_MODEL_PATH_RESOURCECFG")
    if not modules and have["lean"]:
        sys.path.insert(0, str(ROOT / "src/contracts"))
        import lean_model
        try:
            modules = str(lean_model.shared(lean, ("ResourceCFG",)).path)
        except lean_model.ModelIdentityError as error:
            have["lean"], why["lean"] = False, f"compiled model unavailable: {error}"
    build = args.build.resolve() if args.build else None
    values = dict(lean=lean, llvm=args.llvm.resolve() if args.llvm else None, build=build,
                  kernel=build / "src/kernel/crust-ir" if build else None,
                  driver=build / "src/contracts/crust-contracts" if build else None,
                  crust=build / "src/frontend/crust" if build else None,
                  audit=build / "src/admission/libcrust-admission-audit.so" if build else None,
                  clang=(args.llvm.resolve() / "bin/clang") if args.llvm else None,
                  keel=args.keel.resolve() if args.keel else None, bitnet=args.bitnet.resolve() if args.bitnet else None,
                  otto=args.otto.resolve() if args.otto else None, system=system_includes(),
                  keel_alignment=args.keel_alignment.resolve() if args.keel_alignment else None,
                  modules=modules, work=work, results=results, cc=args.cc, cxx=args.cxx,
                  ctest_exclude=regex(CLASSES["keel"]["tests"] + CLASSES["keel-darwin"]["tests"] + CLASSES["darwin"]["tests"]),
                  ctest_keel=regex(CLASSES["keel"]["tests"]), ctest_darwin=regex(CLASSES["darwin"]["tests"]),
                  ctest_keel_darwin=regex(CLASSES["keel-darwin"]["tests"]))
    report = {"platform": platform.system(), "machine": platform.machine(), "release": release,
              "tiers": sorted(tiers), "pins": PINS, "repository_revision": git_revision(ROOT),
              "external_revisions": {k: git_revision(v) if v else None
                                     for k, v in (("keel", args.keel), ("bitnet", args.bitnet), ("otto", args.otto),
                                                  ("keel-alignment", args.keel_alignment))},
              "checks": []}
    for check in checks:
        record = {k: check[k] for k in ("id", "tier", "group", "needs")}
        if "evidence" in check:
            record["evidence"] = check["evidence"]
        missing = [n for n in check["needs"] if not have.get(n)]
        unsupported = check.get("platforms") and platform.system() not in check["platforms"]
        if missing or unsupported:
            record.update(status="blocked", reason="; ".join(
                [why.get(n, n + " unavailable") for n in missing] +
                ([f"not qualified on {platform.system()} ({check.get('note', '')})"] if unsupported else [])))
        else:
            command = check["run"].format(**{k: shlex.quote(str(v)) for k, v in values.items() if v is not None})
            start = time.monotonic()
            print(f"== {check['id']}", flush=True)
            run = subprocess.run(command, shell=True, cwd=ROOT)
            record.update(status="passed" if run.returncode == 0 else "failed", returncode=run.returncode,
                          seconds=round(time.monotonic() - start, 1), command=command)
        print(f"{record['status']:8} {check['id']}" + (f"  ({record['reason']})" if "reason" in record else ""),
              flush=True)
        report["checks"].append(record)
    counts = {s: sum(c["status"] == s for c in report["checks"]) for s in ("passed", "failed", "blocked")}
    report["summary"] = counts
    classes = {}
    for c in report["checks"]:
        if "evidence" in c:
            classes.setdefault(c["evidence"], {}).setdefault(c["status"], 0)
            classes[c["evidence"]][c["status"]] += 1
    classes.setdefault("production-lifecycle", {})
    report["production_evidence"] = classes
    for name in ("production-function", "production-interface-caller", "production-lifecycle"):
        print(f"{name}: " + (", ".join(f"{n} {k}" for k, n in sorted(classes.get(name, {}).items())) or "none"))
    print(f"qualification: {counts['passed']} passed, {counts['failed']} failed, {counts['blocked']} blocked")
    if args.report:
        args.report.write_text(json.dumps(report, indent=2, sort_keys=True) + "\n")
    return 1 if counts["failed"] else 2 if counts["blocked"] else 0


if __name__ == "__main__":
    sys.exit(main())
