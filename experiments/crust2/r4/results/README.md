# R4 frozen transfer review

**Track A passed for miniz_decomp_destroy with zero verifier changes and zero contract revisions.** The prototype threshold is met. Four original properties are established across two source files, under their original caller and external allocator obligations. The experiment demonstrates reuse of an existing destruction operation sequence across two layouts. A different control-flow or ownership pattern remains untested.

[Original claim and source](../../../../docs/production/resource-generality-proposal/properties.md) · [Frozen components](../freeze/README.md) · [Python receipt](evidence/python.json) · [Lean receipt](evidence/lean.json) · [Theorem statements](evidence/statements.txt) · [Complete population and sites](evidence/inventory.json)

## Publication and chronology

The experimental branch advanced by fast-forward from 2d7cee4 to [709ae1d](https://github.com/artalis-io/crust/commit/709ae1d5d90c9e61573796bb2c791644ccffdf45). Signed commits 8704972, bc6b076 and 709ae1d separate shared semantics, contract data and proofs, and qualification evidence. The first GPG attempt on the last commit failed. Retrying succeeded. All three signatures verified without attribution trailers. The remote SHA matched. The archive passed 67/67 manifest entries and all 16 implementation/test hashes matched the accepted 118.64-second qualification. Historical attempts, the R2 publication, [R2 hosted result](https://github.com/artalis-io/crust/actions/runs/52187114957) and the original statement audits remain intact.

[Hosted Linux qualification 52253902693](https://github.com/artalis-io/crust/actions/runs/52253902693) passed [all five jobs](evidence/hosted.json) at 709ae1d. The [Linux frontend log](evidence/linux-frontend.log) records four passing checks and two blocked Apple-only groups. This workflow exercises the existing regression suite at the published commit. The experimental R3 certificates and the R4 trial were qualified locally on Darwin.

The signed local freeze is 79e1918f40f0a44d25f536360d70ed49ceb1fdb8, signed at 08:10:10 UTC on 28 December 2026. Its only changes are the four files under freeze. The signed tree and SHA-256 inventories cover 223 repository entries, 102 configured inputs and 23 runtime files. The [before](evidence/before.log) and [after](evidence/after.log) checks both matched 348/348. The first new source replay followed signature verification and the initial identity check. The contract, invocation files and receipts are separate local review material.

## Result and assurance

[Registration 7](https://github.com/artalis-io/keel/blob/ee63966dcffc2f9392d22fb4d2d8f1f1cf8a3278/integrations/codec/miniz/decompress_miniz.c#L535-L539) consumes a live decompressor session through its base and releases its full concrete allocation with the stored allocator. Source SHA-256 c7eaf058c3578bfe0fa4ef7259e280eeec7cf0aa95262056de786373cbc06c72. Claim SHA-256 6c53544437abef1d99dc84ee0c8406e9a78255e14741b226188c3333e9a26510.

* [Entry and outcome](contract.json) bind the concrete record at declaration offset 761. The first member is at offset zero. The requested extent is 41,304 bytes with eight-byte alignment. The initialized allocator pointer occupies bytes 48 through 55. The scalar interval [0,0] is the unused scalar coordinate in the frozen entry vocabulary. There is no scalar argument.
* [Provider](provider.json) binds the existing external kl_free declaration at allocator.h offset 9591. Node 14 uses the descriptor, base and byte count from nodes 17, 19 and 22. Its sole successful trace records the release event 2. The checked transition requires live exclusive authority, the original instance, a base designation and the exact requested size. It retires the lifetime and leaves no owned extent. The field list becomes empty because the root is consumed. Nothing claims a physical wipe.
* The domain assumes a matching live constructor instance, valid first-member recovery, initialized descriptor, access and effective types, no incompatible loan or uncontrolled interference and separation of the unrelated frame. The reached descriptor, operations and context must be valid under the original external allocator contract, including sized retirement and client-frame isolation. No caller or provider implementation is discharged. The domain excludes a null session as registered. No additional D premise was used.
* [Generated bindings](Cases.lean) and [attached inventory](Packets.lean) use the existing certificate generator. [Evidence](Evidence.lean) specializes the frozen non-vacuity, all-return and frame theorems and evaluates adverse inputs. Every admitted normal return is balanced, void, has exactly one release event, zero owned extent and no live fields. The separate frame is equal before and after the call. The formal scope is the checked normalized machine plus the original source-correspondence and external trust boundary in [R3](../../r3/ASSURANCE.md). It excludes general C-to-IR refinement, termination and native verification.
* Both independent routes produced the same 24-instruction trace. Comparison with ID 2 found exactly two different instruction operands, field offset 56 to 48 and byte size 319440 to 41304. This is a close structural transfer. It required no name or subsystem rule. The layouts and source identities differ.
* All 155 goal entries were accounted for, with 133 path instances and 22 entries under unevaluated sizeof operands. No runtime read is credited for those operands. The 11 entries at the release site include structural checks. They do not represent eleven new external assumptions.

## Prototype inventory

| ID | Registered definition | Outcome | Verified allocator sites / represented |
|---|---|---|---:|
| 1 | miniz_compress | Refused, unresolved codec and helper effects | 0/6 |
| 2 | miniz_destroy | Track A, full session release | 1/1 |
| 3 | kl_compress_miniz_ctx_create | Track A, nullable acquisition, transfer and signed clamp | 1/1 |
| 4 | kl_compress_miniz_ctx_destroy | Track A, nullable release | 1/1 |
| 5 | kl_compress_miniz_create | Refused, unresolved checked initialization and object size | 0/1 |
| 6 | miniz_decompress_fn | Unattempted | 0/14 |
| 7 | miniz_decomp_destroy | Track A, full session release | 1/1 |
| 8 | kl_decompress_miniz_create | Unattempted | 0/1 |

Four of eight registered properties and four of six attempted passed. All four are meaningful resource results. One acquisition and three release sites are covered under the applicable premises. Two properties were refused and two remain unattempted. No Track B, partial, scalar-only or trivial result was added. Both translation units are represented and both have at least one success. The original 0/43 trial is unchanged.

R2 development accounting stays separate at 3,102 source-scoped keys, 637 evaluated and covered, 66 unevaluated, 2,342 refused with dependent claims and 57 directly unsupported. All 1,868 covered path instances remain recorded. These keys do not imply logical inequivalence. Dependent refusal does not establish a resource violation.

## Local qualification and economics

[Clean suite](evidence/qualification/summary.json) · [R2 packet](evidence/07.vc.json) · [Adversarial ledger](evidence/controls.json) · [First measurements](evidence/crosscheck.json) · [Repeat measurements](evidence/qualification/R4/crosscheck.json)

The local suite took 77.66 seconds. It included 14.30 seconds for R1, 48.35 for R3 including R2, 2.24 for both source units through the exact frozen plugin, 0.51 for the transfer harness, 4.38 for reference and certificate checks, 0.09 for receipt comparison and the remaining time for pinned inputs and orchestration. R1 replay matched all 12 representation files and passed 107 controls. The 57 R2 and 65 R3 statement and dependency audits matched exactly. The 108 paired R2, 56 paired R3 and 21 semantic Python controls were preserved. All five earlier verdicts and ledgers matched after excluding timing.

The frozen transfer rejected 20 paired VC mutations and 12 paired result mutations, including coordinated edits. Seven invalid semantic fixtures were also rejected by Python and eight by the kernel, including stale identity in Lean. Among 14 checked instances one has no axiom dependencies and 13 use propext and Quot.sound. These are instantiations and controls using existing rules. The two clean trials agreed byte for byte on generated cases, inventory, VC packet, R2 reference output and theorem audit. Their results and mutations matched after excluding timing. The transfer had no unsuccessful production submission. No genuine verifier defect was found.

| Activity | Observation |
|---|---|
| Contract preparation | One 154-byte JSON contract, one live entry, one outcome. Reviewed property and data in the 08:10:32–08:10:41 UTC window. |
| Layout binding | One record offset, first member relation, extent and field. Prepared in the same nine-second window. Independent labor timing unavailable. Initial machine projection took 0.346 ms. |
| Provider binding | One existing declaration and argument tuple, 242 bytes of metadata. Reviewed and recorded from 08:10:41 to 08:10:48. No provider implementation or summary proof written. |
| Invocation and evidence | Initial harness and checks from 08:10:48 to 08:12:01. Separate qualification driver prepared before 08:12:47. The combined interval includes machine waits. |
| Diagnosis and revisions | Zero failed submissions, zero refusal diagnosis and zero contract revisions. Intentionally adverse fixtures are qualification controls. |
| Execution | Initial VC generation 0.205 ms, Python evaluator 0.037 ms and Lean reference 20.832 ms. Repeated Python evaluation 0.033 ms. The reference additionally regenerates the packet, projects the program and enumerates traces. Timings are single observations of different scopes. |
| Total | About 100 seconds elapsed from post-freeze initial ingestion at 08:10:21 through receipt comparison at 08:12:01. Full experimental replay completed by 08:13:59. No human labor measurement or human productivity forecast. |

The initial timing windows are upper bounds from session observations. Shared windows must not be summed. The 45-minute per-function and single-revision ceilings were respected. The contract, binder, audit and invocation harnesses are the only adoption additions. No changes were made to verifier code or proof rules.

## Reproduction on the original machine

The Python driver uses the ordinary R3 contracts module interface to supply new data outside the signed tree of executable files. It does not patch the development population or replace the frozen projection. The original source replays check the exact command, compiler, headers, preprocessed code, configured graph and independent AST, ABI, layout, provider and effect inventory. The original Darwin artifacts and runtime paths in the freeze must still exist. The following invocation requires a new output directory.

```sh
export W=/private/tmp/crust2-r4
export CRUST2_RELEASE_MODEL=/private/tmp/growth.2PZi2k/release3/results/results/lean_reference/work/lean-model.fifivwsn
export PYTHONDONTWRITEBYTECODE=1
export PYTHONPATH=/opt/homebrew/Cellar/llvm/22.1.8/lib/python3.14/site-packages
export PATH="$HOME/.local/share/crust/toolchains/lean-4.19.0-darwin_aarch64/bin:$PATH"
/opt/homebrew/bin/python3.14 experiments/crust2/r4/results/qualify_transfer.py "$W/new-qualification"
```

The immutable 062251d CRust 1 baseline, 131/131 release, qualification limits, compiler settings and Keel pin remain unchanged. Artifact byte mismatches still refuse. Automatic byte-identical reproduction remains open.

## Recommendation for independent transfer

Keep the same frozen implementation. Before attempting another function, register a non-codec cohort of complete allocator-bearing source units selected by a deterministic source rule, with no filtering for supported signatures or successful ingestion. Include all direct allocation and release callers in selected units and report transitive cleanup dependencies separately. Preserve two-track scoring, a separate tally of previously unseen operation sequences and a sealed source unit. Measure distinct bodies, allocator sites, explicit premises and preparation time. Require at least one successful operation sequence that differs structurally from these four. This transfer supports further testing of generality, with no basis yet for a general C coverage estimate. No new exercise has started.
