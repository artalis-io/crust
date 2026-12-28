# CRust 2 — R3 compositional verification review

**Three of five development properties pass under the original Track A obligations in the admitted semantics.** All three establish allocation, ownership or lifetime guarantees. Two are refused. No additional Track B result, weaker partial property, scalar-only or trivial result is counted.

[Formal and source assurance boundary](ASSURANCE.md) · [Exact statements and dependencies](evidence/final/statements.txt) · [Replay and earlier attempts](evidence/method.md) · [Experimental qualification](evidence/final/summary.json)

## R2 publication

The isolated [experimental/crust2](https://github.com/artalis-io/crust/tree/experimental/crust2) branch advanced by fast-forward from f48b5d7. The three GPG signatures were verified locally. No attribution trailers were included.

| Signed revision | Deliverable |
|---|---|
| [18b55a6](https://github.com/artalis-io/crust/commit/18b55a6c31cae333d4419d925b31a9ab4ce4cb7b) | Formal operation and visit conditions |
| [920de6e](https://github.com/artalis-io/crust/commit/920de6ec309b46c2b43afa207b86ee800ea240ec) | Independent Python and Lean emitters |
| [2d7cee4](https://github.com/artalis-io/crust/commit/2d7cee4176edef5540f29923a16582fa3be2623d) | Results, original manifest and open production obligations |

The remote tip matched the local commit. Its Git archive passed all 23 R2 checks. R0/R1 remains at 27/27 manifest entries with [5/5 previous Linux jobs](https://github.com/artalis-io/crust/actions/runs/52112220297). At R2 publication all 3,102 obligation entries on 552 occurrences remained open. There were zero verified production properties. The R3 results below are a separate measurement.

[Linux workflow on the R2 tip](https://github.com/artalis-io/crust/actions/runs/52187114957) passed [5/5 jobs](evidence/hosted.json). The frontend suite passed 4/4. The separate platform step reported two Apple-only CTest groups blocked on Linux, with the expected permitted exit code 2. Local Darwin replay supplies experimental evidence. No hosted R3 execution is implied.

## Original claims and outcomes

Each linked receipt contains the original row, definition digest, claim digest, source file, executable decisions, evidence about corruptions and a per-node ledger. The [contracts](contracts.py) encode entry and outcome data, independently of operation selection. Track A requirements apply only on relevant paths. Caller and allocator obligations remain undischarged.

| ID and receipt | Outcome | Registered effect |
|---|---|---|
| [1 miniz_compress](evidence/final/01.json) | Refused | Eleven unresolved calls include the bound, codec, initialization, copying, CRC and trailer helpers. No exact-output, cleanup or partial allocation credit. |
| [2 miniz_destroy](evidence/final/02.json) | Track A | Recover the session via its first member, read the stored allocator, release the full 319440-byte extent once and leave the context outside the consumed footprint. |
| [3 kl_compress_miniz_ctx_create](evidence/final/03.json) | Track A | Null descriptor returns null without acquisition. Failure returns null with no leaked resource. Success transfers one 16-byte context with the original descriptor and exact input clamped to 1 through 9. |
| [4 kl_compress_miniz_ctx_destroy](evidence/final/04.json) | Track A | Null is a no-op. The live arm releases the matching context exactly once through its stored descriptor. |
| [5 kl_compress_miniz_create](evidence/final/05.json) | Refused | Configured checked memset and object-size builtin remain unresolved. No proof of the required zero fill, function bindings, borrowed context or transfer. |

The allowed B premises cannot supply the missing callee semantics. No B assumption was added or separately run to bypass these refusals. The allocator interface is the sole applied external resource contract. Three of the ten development allocator occurrences have complete surrounding property evidence. The 16 allocator occurrences in the other unit remain R1 observations. The frozen original 0/43 experiment, earlier populations and all historical tracks remain unchanged.

## Obligation accounting

An obligation key is the registered definition and unit, occurrence and goal label. An instance adds the input class and path. A given label in two contexts carries different operands or state. No semantic deduplication is assumed. The count of distinct keys is exact under this definition. There is no claim of pairwise logical inequivalence.

| ID | R2 entries | Evaluated and covered | Unevaluated and accounted for | Refused with dependent claim | Directly unsupported | Paths | Path instances |
|---|---:|---:|---:|---:|---:|---:|---:|
| 1 | 1673 | 0 | 0 | 1625 | 48 | 0 | 0 |
| 2 | 155 | 133 | 22 | 0 | 0 | 1 | 133 |
| 3 | 384 | 362 | 22 | 0 | 0 | 7 | 1555 |
| 4 | 164 | 142 | 22 | 0 | 0 | 2 | 180 |
| 5 | 726 | 0 | 0 | 717 | 9 | 0 | 0 |
| **Total** | **3102** | **637** | **66** | **2342** | **57** | **10** | **1868** |

There are 3,102 distinct source-scoped keys across 53 label categories. The 703 covered entries include 66 under fixed sizeof operands whose evaluation is excluded. No runtime reads are credited for these. All 1,868 path instances are covered by the successful claims. Common prefixes count once per complete path. The synthetic implicit void exit carries no additional R2 label. The 57 entries on unsupported calls contain 13 explicit unresolved-effect labels. Dependent refusal does not establish a failing resource transition.

External allocator sites carry 102 entries across the five definitions. For the three successful definitions 31 such entries expand to 76 path instances. This is a conservative grouping by operation. Origin and typing at a call site need no allocator trust. The distinct applicable external clauses are instance validity, fresh aligned exclusive storage on success, null and preservation on failure, exact-sized retirement and allocator frame isolation. These premises are shared by all dependent conclusions. See [the assurance inventory](ASSURANCE.md) for precise input and transfer obligations.

## Qualification and runtime

The final clean run took **118.64 seconds**. It rebuilt against the archived CRust 1 model and preserved all 57 R2 statements and dependency reports. Lean checked 65 new statements. Six have no axiom dependencies and 59 depend only on propext and Quot.sound. All five R2 packets reproduced and all 108 paired R2 mutations were refused. Both routes rejected 56 further corruptions, including ten coordinated changes. The 21 additional Python execution controls all refused. The named Lean adversarial statements are in the audit. No test count is used as a property count.

| ID | Python ms | Lean ms | Paired corruptions refused |
|---|---:|---:|---:|
| 1 | 0.026 | 273.673 | 10 |
| 2 | 0.379 | 10.252 | 12 |
| 3 | 2.098 | 74.186 | 12 |
| 4 | 0.363 | 41.384 | 12 |
| 5 | 0.006 | 13.606 | 10 |

These single-run instrument readings exclude compilation and process startup. Python starts with the R2 packet, including the unresolved-call scan, and loads layout data when needed. Lean regenerates the R2 packet from the R1 graph and compares it before deciding. The times measure different work. Both exclude separate candidate corruption checks. See [machine-readable economics](evidence/economics.json), [complete log](evidence/final.log) and [input hashes](evidence/final/summary.json).

## Implementation and adoption

The implementation has 1,386 lines including blank lines, fixtures, declarations, tests and tooling. Lean accounts for 889 lines, including 176 generated lines of instruction, contract and VC data. Python and the shell account for 497. The formal engine is reused unchanged. The two emitters independently reconstruct the code. Python has a second evaluator, with its own lifetime, field and signed-interval logic. This deliberate duplication is still a maintenance cost.

The result required three small sets of entry and outcome bindings, two concrete layouts, two existing allocator operations and no function-name switches. The registered postcondition theorems use each definition's data. This is separate from the shared instruction interpreter. Three closely related successes show reuse within one file. They provide no measured estimate of transfer to an unfamiliar source unit.

Approximate agent elapsed windows on 27 December 2026 UTC are recorded below. They include interactive command waits and overlapping tasks. They are upper bounds for the indicated activities, cannot be summed, and are not independently timed labor measurements.

| Activity | Observed window | Work |
|---|---|---|
| Source and contract preparation | 23:19–23:23 | Review five rows and encode seven entry cases for three admissible functions |
| Provider binding | 23:19–23:23 and 23:27–23:28 | Reuse the two external operations, declaration and layout identities. No new provider qualification. |
| Proof diagnosis and revisions | 23:21–23:36 | Branch and range proofs, kernel string reduction, coverage, corruption fixtures and dependency audit |
| Refusal diagnosis | 23:27–23:29 | Inspect 13 unresolved calls. No contract revision to weaken a property. |

The overall development window through the last code change was about 17 minutes, excluding the subsequent clean machine replay, documentation and hosted wait. The measured trial does not support a precise marginal human cost per function.

## Decision for review

Three complete original development properties meet the threshold to consider R4. Reserve **4–7 working days** after authorization. First freeze the executable, reference, projection, rule vocabulary, provenance checks, tests and configuration. Then attempt the reserved cross-file destructor with contracts and bindings alone. A required executable change should count as a failed transfer under that freeze. Retain the four-of-eight threshold.

No R4 contract, VC generation, verification or executable freeze for adoption was performed. No CRust 1 change, merge, tag or R3 commit was made. CRust 1 remains at 062251d with its immutable 131/131 release. Byte-mismatch refusal is retained and automatic byte-identical reproduction remains open.
