# Frozen CRust 2 transfer review

**Independent non-codec transfer yielded 0/35 definitions, 0/33 distinct bodies and 0/102 allocator sites.** All 35 were attempted. No independent function reached resource checking. The two remaining miniz properties were refused. There are four earlier conditional Track A successes across the complete 43-definition population. None of the 37 new attempts passed, even partially.

[Per-function results](outcomes.md) · [Full ledger and times](functions.csv) · [Allocator sites](sites.csv) · [Effects by line and node](effects.csv) · [Premises](premises.csv) · [Computed totals](totals.json) · [Signed registration](../registration/README.md)

## Closure and preservation

The signed freeze [79e1918](https://github.com/artalis-io/crust/commit/79e1918f40f0a44d25f536360d70ed49ceb1fdb8) and signed results [434af37](https://github.com/artalis-io/crust/commit/434af3753bf3925d9466ef57ff9d2ceb0fb2b562) were published by fast-forward to experimental/crust2. The R3 parent is 709ae1d. [Hosted regression 52253902693](https://github.com/artalis-io/crust/actions/runs/52253902693) passed 5/5 Linux jobs with Apple-only groups blocked. [R4 push workflow](https://github.com/artalis-io/crust/actions/runs/52288871231) is a separate automatic regression. The experimental certificates, the 77.66-second original R4 suite, 77/77 evidence identities and historical audits are local Darwin evidence. No historical qualification was overwritten.

Signed local registration 9b559e1e60457eb11e7aa4f8205b0d08c3982476 precedes all attempts. All 348 frozen identities checked before and after each cohort. The [open cohort manifest](preceding.sha256) was fixed at 11:54:08 UTC, before the first sealed attempt at 11:54:16 UTC on 28 December 2026. SHA-256 7a6e9e3e6e8514c4f0a415841698aba4146560989e05f5537671e2709d06e25f. Its bytes and covered evidence matched after the sealed trial. No evaluator, rule, frontend, proof, projection, compiler configuration, production file or admission condition changed.

The [local archive inventory](../registration/archive.json) accounts for 435,218,142 bytes across 348 signed entries. The exact Lean modules, plugin, tool identities, source and configuration records are outside temporary storage. The [recheck](archive-recheck.log) also covers the Keel Git bundle. Restore to the recorded original paths and verify hashes before use. The original paths were used throughout. No relocation equivalence or byte-identical rebuild claim is made. This is a local copy on the same host, with operating system and installed toolchain dependencies. CRust 1 remains at 062251d and its 131/131 qualification. Automatic byte-identical reproduction remains open. Byte-mismatch refusal is unchanged.

## Comparison

| Population | Complete A | Distinct texts | Sites covered | Source correspondence | Admitted VC rows |
|---|---:|---:|---:|---:|---:|
| Historical CRust 1 resource experiment | 0/43 | 0/41 | 0/128 | Historical routes | Inapplicable |
| CRust 2 miniz through R4 | 4/8 | 4/8 | 4/26 | 8/8 | 6/8 |
| Two miniz completion attempts alone | 0/2 | 0/2 | 0/15 | 2/2 | 2/2 |
| CRust 2 miniz completed | 4/8 | 4/8 | 4/26 | 8/8 | 8/8 |
| Independent nghttp2 | 0/16 | 0/15 | 0/59 | 4/16 | 4/16 |
| Independent mbedTLS | 0/9 | 0/9 | 0/20 | 0/9 | 0/9 |
| Independent OpenSSL | 0/10 | 0/10 | 0/23 | 0/10 | 0/10 |
| Independent combined | 0/35 | 0/33 | 0/102 | 4/35 | 4/35 |
| Complete CRust 2 inventory including targeted development | 4/43 | 4/41 | 4/128 | 12/43 | 12/43 |

Rows overlap and must not be added. IDs 9 and 16 share one body. IDs 25 and 34 share another. A distinct body is covered only if every instance succeeds. The original CRust 1 checker reached zero functions. The new trial also reached zero checks of actual resource paths. No invalid resource transition was established. No theorem, scalar, trivial, additional Track B or weaker property credit was added. Neither trial estimates arbitrary C11 coverage.

The four existing successes remain miniz_destroy, kl_compress_miniz_ctx_create, kl_compress_miniz_ctx_destroy and miniz_decomp_destroy. They cover one allocation and three releases across two miniz files within the original interface assumptions. At R4 the coverage was 4/6 attempted, with two refused and two unattempted. After completion all eight have been attempted. miniz_decompress_fn encountered nine unresolved calls and two loop effects. kl_decompress_miniz_create encountered checked memset and object size. Their 4,224 new VC entries have zero discharges. Earlier two miniz refusals stand.

## Why transfer stopped

The open cohort admitted 1/26 and sealed admitted 3/9. Across both, the plugin produced 35 raw definitions and 8,207 syntax nodes. Python and Lean agreed on 35 raw packets with 46,714 entries. **Only four packets with 7,032 entries, 1,228 nodes and 21 allocator occurrences passed the source checks.** The 39,682 entries from the other 31 packets are quarantined diagnostics. No proof can consume those packets. The remaining four stopped at effect refusal.

Overlapping failures include the following.

* All 19 TLS definitions failed the unit-wide ABI check. The frozen libclang lookup lacks the exact spelling `int (* _Nullable)(void *)` for the SDK's `__sFILE._close`. It raises KeyError. The harness preserves the exception as failed correspondence. All ten OpenSSL definitions additionally encountered an anonymous ASN.1 layout mismatch. Clang parsed the units. These are frozen lookup and correspondence limitations. Neither check was bypassed.
* Twenty definitions failed the independent tree or flow comparison, including character and string literal mismatches, unsupported for headers, while loops and goto. Four registered realloc sites failed the expected allocator-site check. The original provider table recognizes only malloc and free. Realloc remains an unknown call.
* Every independent raw packet contained a blocking effect. The 488 blocked occurrences comprise 256 calls in 34 definitions, 218 other unsupported operations in 24, and 14 explicit loop nodes in seven. While statements are in the other-unsupported group. These are diagnostic counts with overlapping definition sets. Sixteen definitions use unresolved compiler builtins. ID 18 is the exception to the unknown-call pattern. Its loop and indexed array operations still block verification.
* IDs 15, 17, 19 and 24 passed all source checks. All four have unresolved memory builtins. ID 17 needs zero initialization and list installation. ID 19 requires four coordinated array acquisitions, copying, preservation and cleanup. IDs 15 and 24 require external callback/session effects and cleanup. Missing operations are not evidence that these functions violate their claims.

The unchanged R1 component interfaces were invoked per registered row instead of changing the miniz-only schedule inside the driver. [Harness](run.py) records original command outputs as gzip, executable decisions, wall times, child CPU and peak resource usage, plus digests. The process resource measure is the running child high-water mark. [Lean invocation](Observe.lean) regenerates the packet and invokes the frozen refusal path. No execution of the ownership interpreter, generated proof certificates or postcondition checking followed a blocker. [Validation](validation.log) checked 37 paired receipts, output hashes, original identities, freeze logs and all 128 sites.

## Premises, effort and timing

Every claim used its original registration and applicable caller domain. D, I, L and O cannot confer unsupported effects, change compiler types or establish a callee's postcondition. There was no eligible B remedy, so no B revision was submitted. No new trusted premise, provider summary or caller discharge was recorded. No allocation assumption was applied to obtain credit. The four historical results retain matching valid input objects, applicable exclusive ownership, designated initialized fields, frame separation and the qualified external allocator obligations documented in [R3](../../r3/ASSURANCE.md) and [R4](../../r4/results/README.md). Their scope remains finite normal returns in the admitted semantics with source correspondence checked experimentally. No termination, general C refinement or native proof is claimed.

All new rows stopped before an entry/outcome contract could establish a property. New contract data and provider contract text total zero bytes, with zero revisions. Original claims and the common allocator bindings were reused. The evidence records the two known provider declarations at unit scope. No additional binding or assertion was inserted. No marginal price for a successful new contract can be inferred.

| Activity | Measured or bounded effort |
|---|---|
| Shared preparation | 11:49:44–11:51:59 UTC including archive, publication, registration and waits |
| Invocation harness and common provider binding | 11:51:59–11:53:06, at most 67 seconds combined |
| Per-definition contract writing and revision | Zero, effect or source gates already blocked every row |
| Active diagnosis | Overlapped attempts and ledger review from 11:53:06 to 11:56:40, at most 214 seconds across all rows. No independent per-row human timing. |
| Machine verification | 13.407 s shared ingestion and 26.773 s row work, 40.180 s combined across 37. Median row 0.625 s. Lean processes occupied 25.440 s within this total. |
| Independent subset | 12.235 s shared and 24.138 s per-row total. Python emission 41.064 ms, blocker scan 0.491 ms, Lean emission 3.147 s, refusal path 4.302 ms. These are different scopes, no resource-solver runtime. |
| Evidence qualification | Six boundary checks of 348 identities, historical R4 manifest, archive recheck, and 0.807 s final ledger validation. Original experimental qualification stays separately measured at 77.66 s. |

These session windows bound agent elapsed time including overlapping waits. They do not measure human labor. Machine execution times are in [functions.csv](functions.csv) and [totals.json](totals.json). All attempts completed within the registered ceilings. Native resource verification was unavailable and no claim of native execution is made.

## Architectural decision

[Baseline comparison](structural.json) retains normalized instruction sequences and ordered CFGs. R4 transferred the same 24-instruction release sequence across different nominal types, layouts and source units. Only allocator offset (56 to 48) and concrete extent (319440 to 41304 bytes) changed. That is frozen cross-file structural transfer demonstrating layout reuse. No new verified program exists to classify as a new sequence, branch combination, ownership transition or cleanup pattern. Neither independent subsystem transfer nor compositional generality was demonstrated.

1. Keep the executable frozen for review. Investigate dependency-scoped layout evidence and precise diagnostics for unindexed types, anonymous records, literal values and control flow. Every dependency of the claim must remain checked. Removing the ABI barrier alone predicts zero complete recoveries under the observed effects.
2. Study a source-bound effect interface for checked object size, zeroing and copying. Require extent, initialization, content, non-overlap, frame and failure obligations. All four admitted cases expose this dependency. Their remaining ownership and provider obligations prevent a four-function recovery forecast.
3. Before investing in a large provider system, assess whether the frozen operation model can express cleanup of an external handle before a sized release. IDs 26 and 35 have only one unresolved call each, in addition to the ABI gate. A trusted unconditional disposal assumption would invalidate this experiment. Keep coordinated multi-owner replacement and broader loops separate.

No new verifier capability or additional adoption exercise was implemented.

## Closeout

The [final local integrity pass](final.log) took 5.324 seconds including signature checks, receipt validation and both live and archived input verification. The registered attempts, diagnosis and evidence work took less than ten elapsed minutes from first workspace inspection, including waits. At experiment close the [automatic push workflow](hosted-at-close.json) still had three jobs running. It supplies no experimental certificate. Registration is signed locally. The new results remain uncommitted for review.
