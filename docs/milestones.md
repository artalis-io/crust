# Milestone record

| Milestone | Delivered and evaluated | Remaining obligations |
|---|---|---|
| M0 semantics and feasibility | Research decisions, threat model, C11 annotation experiment, LibTooling frontend with embedded header, independent IR, executable Lean model and initial Keel inspection. | Compare more toolchain configurations before broadening the profile. |
| M1 ownership kernel | Worklist over complete block-entry alternatives. Fresh resource creation, move, discharge and use checks. Typed schema validation and deterministic textual IR. | Prove the finite-state renaming simulation for loops. |
| M2 frontend | Pinned Clang 22.1.8, default-deny source rules, source line diagnostics, branches, while, break, continue, forward cleanup jumps. One-entry arguments-only compilation database. | General preprocessing, richer scalar conditions and cross-TU consistency. |
| M3 borrowing | Explicit shared and exclusive loans, end, read/write exclusions, trusted same-object borrowed returns. | Verified definitions with pointer-bearing signatures and reborrowing. |
| M4 regions and contracts | Arena creation, independently borrowed children, reset invalidation, transfer preserving children, typed trust inventory, verified scalar-only internal calls and nullable owner creation with correlated tests. | Nullable arena children, projections, generational refinement proof and general modular effects. |
| M5 production pilot | Examined Keel HTTP body reader, evaluated input admission and identified the allocator and aggregate effects required. | Actual Keel verification and production-build comparison. |
| M6 qualification | Independent review, seeded mutation and differential tests, ASan/UBSan, bounded protocol model, proof ledger and CI inventory check. | Frontend refinement, wider implementation and configuration coverage, source-level histories, externally executed hosted CI, production qualification. |

The C++ and Clang implementation have no formal correspondence proof. The Lean results concern the specified sequential transitions. The retirement model assumes backend capability relinquishment is reported accurately. The C prototype assumes fresh nonnull creation, stable child addresses, no hidden aliases, synchronous calls, single-threaded execution and the audited effects of each linked external definition. Unsupported effects yield an unsupported verdict.

## Verification evidence

* Eight CTest suites cover the kernel, concrete execution, correlated cyclic joins, region lifetimes, source lowering, independent regressions, compilation database rejection and the reviewed trust baseline.
* The Lean interpreter and C++ kernel agreed on 86 straight-line fixtures. A separate fresh-identity concrete interpreter compared 128 small acyclic CFGs. The independent cyclic ownership review checked 48 cases.
* Lean 4.19.0 checked six theorems and two executable examples. TLC 1.7.4 exhausted eight states in the correct one-operation protocol and found the expected counterexamples in both control configurations.
* Production C11 syntax checks passed for the transfer example and both lifecycle fixtures. The transfer example also compiled to an object file with the system compiler. The analyzer never invokes the production compiler on source input.

Nullable owner creation now distinguishes a valid null result from a moved or uninitialized binding. The next pilot prerequisites are field ownership, allocator-argument contracts and base projections. Each requires a lowering rule for actual Keel types and a precise aliasing argument before attempting the reader factory.

The region-enabled IR reader and verifier completed 5,000 seeded libFuzzer iterations under ASan and UBSan. A separate 128-case frontend source mutation campaign completed under the same sanitizers. These runs check for crashes, sanitizer findings and malformed output, with the IR harness also checking serialization consistency. Clang Static Analyzer emitted no findings for kernel.cpp and reader.cpp in a standalone C++17 analysis.

## M7 compositional ownership results

| Milestone | Checked scope | Production obligation still open |
|---|---|---|
| M7A | Bounded transitive sibling-header snapshot, explicit guard profile, imported inline-body checking and per-header digests. Nullable typed wrappers carry an immutable allocator-instance capability through moves and branches. | Keel's include hierarchy, system headers and sized allocator ABI. |
| M7B | Staged construction with one ownership-bearing field. Failure at allocation one, two or three, forward cleanup, field loans, shallow parent release, and typed deep destruction. | Multiple fields in a real record, raw buffer types and direct nullable field assignment. |
| M7C | Borrowed and owning first-member projections for integer-only payloads. JSON export summary retains layout, allocator, nullability and final release obligation. | Import, valid enclosing recovery and release in a verified consumer. |
| M7D | Singleton immutable callback dispatch checks the deep-consuming contract and the two allocator origins. | Per-object mutable callback installation, target preservation and composition with exported handles. |
| M7E | Native execution of the actual Keel factory and destructor, independent source and IR review, coverage/return-contract baselines and formal differential tests. | Full static verification of Keel and hosted CI. |

The initial test invocation used the previous sanitizer binary while the interrupted turn had already changed the annotation header. Seven of eight suites passed. The compilation database test detected the differing embedded header and rejected the TU as designed. After rebuilding, all 19 local ASan/UBSan suites passed, including the optional native Keel test. The repository had no configured remote or commits from which to retrieve a hosted run.

Lean 4.19.0 checked nine new theorems in Construction.lean and Interface.lean and rechecked the six foundation theorems. The 86 sequential differential fixtures agreed. Across 40 new construction programs, all 120 Lean/concrete path outcomes agreed, and the verifier matched the all-path decision in each case. Independent review found and fixed a configuration mismatch involving hard-linked TUs in different include directories, phantom includes in comments, and an insufficiently explicit exclusion of thread-local callback tables. No outstanding false acceptance was identified in the final reviewed cases. The tests give finite evidence. In particular, the model's dispatch step assumes an accurate callback effect, and the checker cannot establish that a linked external destructor implements its advertised contract.

The next dependency for Keel is a record layout that can carry both an owning buffer and an interface. Whole-parent transfer will then need to export the child's separate allocator and size obligations. The current projection profile intentionally rejects that layout. See [the lifecycle evidence and review prompt](compositional-pilot.md).

## M8

See [M8 production qualification](m8.md), [the implementation and correspondence limits](production-interpreter.md), [the formal evidence ledger](../formal/lean/PACKAGE.md) and [the updated guarantee matrix](guarantees.md).

See [M9](m9.md) for the mutable buffer-reader judgment, multipart evaluation and outstanding correspondence work.

## M10

[Production qualification](m10.md) and [v0.1 readiness](v0.1-readiness.md) identify the checked program cuts, complete helper judgments and outstanding caller obligations.

M11 extends the sequential production profile with multipart input composition, scoped temporal loans, cross-TU consumer checks and a Lean witness-checking experiment. [Qualification and open predecessors](m11.md)
