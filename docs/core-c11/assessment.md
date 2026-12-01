# Core C11 design assessment

Adopt a restricted C11 source language. Use the same configured frontend, declaration-bound contracts and checked CFG for every application. Make the first release claim about verified functions and explicitly named external assumptions. In particular, keep the freedom to compile vector and device implementations with their native toolchains. Proving that their callers supply the right spans is valuable even while their internal memory accesses remain a trust boundary.

The strongest argument for changing course is the disparity between parsing and proof. This inventory observed 14,187 distinct production definitions; the available general-engine receipts establish one restricted whole-function judgment in this stack. The existing frozen experiment admitted configured bodies for 26 of 29 selected definitions. A new arithmetic solver would do little for a function whose parameter effects cannot even be bound to the configured declaration. Neither denominator is a random sample of proof success.

## Evidence base

| Repository | HEAD examined | Host C translation units parsed / attempted | Material configuration boundary |
|---|---|---:|---|
| Keel | 10fad338355998829987d9dd51244799fd4ef087 | 96/129 | Darwin survey plus a separate MinGW pass; Linux ring retirement needs separate review. |
| Hull | e36f904b7a6390c5ac65919f1591778eae6613e0 | 356/359 | Local runtime sources include changes; WASM probe covers one TU. External VM implementations are distinct dependencies. |
| bitnet.c | ab9e8e8661371ee33fb086980b675aae88246de5 | 153/212 | Separate x86 Darwin AVX2 and forced-scalar probes. Device and shader languages contribute physical source, outside the host C AST sample. |
| Inkleberry | 59bd72348a16984dec18f0b80bd74fe1ac3a5027 | 35/35 | Local working sources; retained upstream CUDA tree excluded from first-party coverage. |
| OTTO | ad177d22752cb8f30dc4666496984e4056c52397 | 236/238 | Includes multiple optimization and routing components, shared worker and platform services. Separate threaded and MinGW probes. |
| CRust | 1d217241949c970cc40c3084a5370cccdac21046 | implementation inspection | Existing implementation-file digests and local CMake cache selections recorded separately. |

Repository identities came from local Git remotes. A HEAD alone does not identify a dirty implementation. The manifests include path, category and digest of the surveyed working files. The snapshot includes changes, submodule identities, exact survey compiler and SDK. The per-project command inventories record flags, primary TU, success and diagnostics. These are survey configurations derived from the projects' layouts and build configurations. No production compilation database or full backend build was reproduced. An inactive preprocessor branch can conceal a whole implementation. Of 876 successful host parses, 78 contained no definition in their primary file. No performance or device-retirement guarantee follows from this survey. [Snapshot](data/snapshot.json) · [CRust identity](data/crust-baseline.json) · [Independent count controls](independent-review.md)

## Design decisions

1. **Verify storage users before trying to verify every storage provider.** A typed span needs a live resource, correct domain, element-to-byte scaling, permission and initialized bounds. The device allocator, file mapping or region provider can supply a narrow reviewed contract. It cannot grant an arbitrary continuation permission to retain the span.
2. **Make control flow ordinary.** Early returns, cleanup labels and short-circuit conditions can expose the exact ownership inventory on failure. Forcing a single syntactic constructor or cleanup pattern would unnecessarily constrain all five consumers.
3. **Keep resource identity independent of numbers.** A repeated address after replacement, a reused descriptor, an equal arena mark or the same stream slot can denote a different lifetime. Arithmetic cannot establish provenance.
4. **Distinguish synchronous clients from whole subsystems.** Hull can release a VM activation while its worker remains live. Keel has a cancellation request and a separate backend retirement condition. An accelerator transfer can retain host storage after return. OTTO requires actual worker quiescence. One general retained-access obligation can describe all four patterns, provided each backend supplies its own evidence for releasing it.
5. **Treat adaptation as an engineering choice.** Split local side effects when equivalence is demonstrable. Keep optimized kernels and stable public ABIs. Review failure behavior, streaming latency and allocation behavior before accepting changes to performance-sensitive code.

## Evidence navigation and reproduction

[Language usage](language-inventory.md) and [cross-project decisions](cross-project-matrix.md) describe what appears in source. [Resource lifecycles](resource-inventory.md), [accelerator storage](accelerator-resources.md) and [external capabilities](external-capabilities.md) explain the obligations. [Proposed language](specification.md), [trust contracts](trust-boundaries.md), [adaptations](migration.md), [coverage](coverage.md) and [roadmap](roadmap.md) describe the proposed verifier. The [independent review](independent-review.md) includes counterexamples and the [pinned holdout](holdout.json).

From the CRust root on the surveyed macOS host, with sibling checkouts and matching Homebrew LLVM, the following commands reproduce the census into temporary storage and exercise the holdout. The report generator reads the inventories in its adjacent data directory. To regenerate reports without changing these deliverables, copy the report generator and the newly generated data into the same temporary directory layout.

~~~sh
python3 docs/core-c11/inventory.py --workspace .. --out /tmp/crust-core-survey/data
cp docs/core-c11/{summarize,inventory}.py /tmp/crust-core-survey/
python3 /tmp/crust-core-survey/summarize.py
python3 docs/core-c11/replay-holdout.py
~~~

Compare uncompressed records and source digests when replaying. Build-path, toolchain and local-source differences can change observations. The research run produced no new verifier verdict, theorem or release qualification.
