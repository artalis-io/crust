# CRust 2 • R2 review

**Local checkpoint complete for the bounded development unit. No registered property or allocator obligation has been discharged.** The deliverable is source-bound generation and local semantic linkage. The decompression unit has no R2 packet. No R3 contract work, R4 adoption or executable freeze for transfer has begun.

[Formal interface and open obligations](SEMANTICS.md) · [Exact statements and axiom dependencies](evidence/statements.txt) · [Qualification](evidence/qualification.json) · [R1 population](../README.md)

## Publication and preservation

The experimental branch [experimental/crust2](https://github.com/artalis-io/crust/tree/experimental/crust2) starts from 1c734e1. All three signatures verified with the configured GPG key. No attribution trailers were included.

| Signed revision | Increment |
|---|---|
| [4af3cf7](https://github.com/artalis-io/crust/commit/4af3cf7825c9300673fa6f0f438c265568ac5c6a) | R0 semantics and contract boundary |
| [3eb1998](https://github.com/artalis-io/crust/commit/3eb19988c8435213e6a0f5c484f55593a1b165a0) | Uniform observation and independent checks |
| [f48b5d7](https://github.com/artalis-io/crust/commit/f48b5d779596b69a82298ed8554a620c9b104508) | R1 qualification and evidence |

The published tip matches the local commit. Its Git archive passed all 27 component hashes in the original manifest. R1 retains 8/8 definitions and signatures, 1,332 nodes, 201 blocks, 240 edges, 26/26 direct allocator mappings, 24 unknown call occurrences and two loops. The original 107 controls and 12-file same-build replay are preserved. [Hosted qualification](https://github.com/artalis-io/crust/actions/runs/52112220297) passed [all five Linux jobs](evidence/hosted.json) on the published tip. That workflow does not replay the isolated Darwin R1 prototype or include R2.

The CRust 1 reference stays at 062251d with its immutable 131/131 release. No changes were made to historical verification code, compiler settings, fuel, qualification limits, compiled-reference infrastructure, production files, registrations or receipts. Automatic byte-identical reproduction remains open. This test requires the particular archived release model digests. It does not substitute other build artifacts.

## R2a result

Lean 4.19.0 checked 57 statements. Twenty-five have no axiom dependencies, eight use only propext and 24 use propext with Quot.sound. See the [complete audit](evidence/statements.txt) and the [formal fixtures](Witness.lean) and [bridge tests](BridgeTests.lean). No new axiom, proof placeholder, native decision substitution or trusted internal acceptance switch was added.

* A typed call occurrence can request both positive-size acquisition outcomes and a sized release without a concrete record layout. The proofs reuse CRust 1's actual successor, resource transition, allocator, permission and history functions. The tests cover success, failure, no predecessor, distinct generations even at a reused address, stale and wrong views, invalid release size, offset, allocator, conflicting loan and ownership transfer.
* A borrowed address or non-null expression confers no ownership. Tests distinguish a valid initialized shared read from uninitialized access, an exclusive write requirement from a shared loan, and a frame proof from a retirement that invalidates the frame.
* The exact two signed comparisons and assignments from ID 3 were connected to the typed scalar operations. The selection lemma is universal over representable signed int input. The tests reject overflow, invalid narrowing and wrong signedness. No production function was evaluated to prove a return property.
* A possible unresolved operation blocks a local proof. No provider summary can be inferred from its name or a satisfied list of identifier checks. Tests cover altered successors, altered effects, missing failure evidence and missing provider obligations.

## R2b result

[Source replay](source.py) rebuilds the unmodified R1 plugin, checks the compiler and pinned development file, dependencies and preprocessor bytes, and compares a fresh plugin graph with the committed R1 graph. The separate JSON AST traversal, ABI index, record-layout check and inferred effect inventory run again. The selected rows are an experiment input. Neither [emitter](generate.py) nor the [Lean implementation](Emit.lean) branches on a production name, layout, function category or subsystem. This is a Python executable route paired with Lean. No C++ resource kernel was changed or requalified for R2.

| Original registration | Occurrences | Goal entries | Awaiting local rule | Unknown effect | Bad packets refused by both |
|---|---:|---:|---:|---:|---:|
| [1 miniz_compress](evidence/01.vc.json) | 306 | 1,673 | 21 | 11 | 22 |
| [2 miniz_destroy](evidence/02.vc.json) | 27 | 155 | 1 | 0 | 20 |
| [3 kl_compress_miniz_ctx_create](evidence/03.vc.json) | 67 | 384 | 1 | 0 | 23 |
| [4 kl_compress_miniz_ctx_destroy](evidence/04.vc.json) | 28 | 164 | 1 | 0 | 21 |
| [5 kl_compress_miniz_create](evidence/05.vc.json) | 124 | 726 | 2 | 2 | 22 |
| **Development unit** | **552** | **3,102** | **26** | **13** | **108** |

Goal entries are recurring requirements grouped by occurrence. They are not independent theorems. Of 552 occurrences, 513 select a local predicate, 26 have no applicable local rule and 13 are blocked calls. All 552 remain undischarged. The pending group comprises five function entry and domain bindings plus 21 operations in IDs 1 and 5, including pointer arithmetic, address formation, unary negation and unsupported comparison or division cases. In IDs 2–4 the only pending occurrence per definition is its function-level domain and contract. The local predicates on the remaining nodes are still unproved for production visits.

All ten development allocator occurrences are retained, four acquisition and six release. Four have a statically derived sizeof operand. The reference ran local engine probes on 319,440 bytes for IDs 2 and 5 and 16 bytes for IDs 3 and 4, using controlled local states, including wrong-size rejection for releases. These probes are neither production ownership proofs nor evidence about the other six dynamic requests. All 16 allocator sites in the other unit remain R1 observations only.

The two executable routes matched all five full packets and rejected 108 variants each, including 20 coordinated changes to the input representation and generated candidate. The authoritative representation was separately anchored to the registered C, so changing both candidate inputs could not replace it. Additional mutations cover type, signedness, conversion, source, claim, configuration, edge, omission, parent context, resource identity, missing obligations, unknown call, ownership substitution and false proof status. Individual outcomes and all source commands appear in [qualification.json](evidence/qualification.json). The clean run also checks that the six Lean site fixtures agree with the actual R1 occurrence data. Earlier development runs caught a formatting option unsupported by Lean, a comment triggering a proof-substitution guard, and a shell launch error. The final clean run used a new directory.

## Effort and reproducibility

Line counts include comments and whitespace. The local increment contains 587 lines of formal definitions and proofs in Link, Meaning, Memory, Values and Conditions, 157 Lean witness lines, 149 Lean executable reference lines, 129 Python emitter lines and 256 lines of replay, driver and controls. Total 1,278 lines, excluding generated evidence and documentation. No resource engine code was copied. The emitters intentionally duplicate traversal, classification and record construction. A shared frozen input boundary and independent R1 correspondence remain required.

The development and qualification window ran approximately 13:00–13:23 UTC on 27 December 2026. This is an upper bound on agent engineering time in that interval including tool waits, excluding final documentation and hosted queue time. There is no independent human engineering or marginal production adoption measurement. The last clean run took 56.90 seconds internally and 57.23 seconds shell wall time. Pin checks and Lean compilation took 25.85 seconds, source replay 22.84, Python generation and mutations 4.03 and Lean replay 3.52. Python generation alone totaled about 0.0054 seconds. No production verification runtime was measured.

From the repository root, use a fresh destination with the exact R1 paths, pinned toolchains and archived artifacts still available.

```sh
export CRUST2_RELEASE_MODEL=/private/tmp/growth.2PZi2k/release3/results/results/lean_reference/work/lean-model.fifivwsn
sh experiments/crust2/r2/test.sh /private/tmp/crust2-r2-new-evidence
(cd experiments/crust2/r2 && shasum -c manifest.sha256)
```

The digest guard runs before the first formal build and after replay. Missing or changed artifacts prevent a successful run. No claim is made that rebuilding in another directory will regenerate the same .olean files.

## Remaining decision

**R3, estimated 8–13 working days.** Prioritize actual source-to-visit coverage, domain consistency and path composition before additional syntax. Bind actual initialized descriptor and level fields, ownership and allocator provenance to locations. Prove a matching relation for every entry, guarded scalar assignment, result value and reaching resource state, preserving permissions, alignment, frame and typed field values. Establish null no-op and failure behavior, allocation-to-export continuity, root recovery and exact live destruction. Validate the original registered postconditions of IDs 2, 3 and 4 and constructor-to-destructor compatibility. Do not equate packet agreement with that proof. The main uncertainty is how to join signed field facts with the existing size-oriented factory and consumed-root summaries without changing the historical model. Stop for review on a material model change.

**R4, estimated 4–7 working days.** After a successful R3 review, freeze executable code, proof rules, configuration policy and contract vocabulary. Attempt ID 7 with contracts and bindings only, within the original revision and time limits. Four complete original-property results remain the threshold. No holdout contract, VC generation, resource check or production attempt was made here. Keep new subsystem work separate.

These estimates are forecasts, not authorization or measured production costs. Leave R2 uncommitted for review.
