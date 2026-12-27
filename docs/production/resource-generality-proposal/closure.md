# Resource growth closure and reuse assessment

[Release history](../../../ci/evidence/growth-2026-12-27/README.md) · [Guarantees and proof boundary](../resource-growth.md) · [Candidate next population](README.md)

The signed range c467a29..062251d contains six commits. The formal application and the two executable integrations are separated at buildable boundaries. Provider and growth checks in each language share a commit to avoid exposing a partially validated contract.

| Commit | Scope |
|---|---|
| ef77d7d | Lean installation and acceptance, statement audit |
| af2ba3f | Native allocation and replacement window |
| f0b0193 | Reference normalization, projected application, typed source check and replay |
| 36c684e | Native component binding, ordered lowering and independent expanded-tree check |
| 7c86dde | Production contract, corruption controls and qualification inventory |
| 062251d | Immutable evidence, benchmark reruns, report and failed attempts |

## Production inventory

| Track | Verified | Interpretation |
|---|---:|---|
| Original HTTP | 0/52 | Frozen |
| Original WebSocket | 0/33 | Frozen |
| Updated WebSocket A | 3/33 | Three typed scalar selections under original obligations |
| Additional WebSocket B | 1/33 | ws_msg_grow under B2 |
| Updated WebSocket union | 4/33 | Four distinct definitions, one meaningful resource transition |
| HTTP reader trial | 3/3 | Conditional read-only with outstanding E13 |
| Corrected hdr_append | 1/1 | Conditional resource loop on the separate specification |

The W18 obligation covers a first acquisition with no predecessor and live zero- or positive-capacity replacement. Success on growth installs one fresh same-instance lifetime with exact requested capacity. Old live ownership ends even at the same address. R5 preserves original logical bytes. No initialized tail follows. Failure preserves owner or absence, capacity, length and contents. Checked addition precedes the query. A wrapped unsigned doubling cannot reach allocation because the raised and clamped request is still above half the maximum. All guarantees concern finite normal returns. B2 keeps allocator operations, descriptor and context valid and stable throughout the loan. The six provider premises apply on reached reads, together with the initialized projection. No caller or provider premise has been discharged at production call sites. No termination or lifecycle claim.

## What is reusable

| Boundary | Existing machinery | New work | Evidence and limits |
|---|---|---|---|
| Entry | Typed component and borrow schema, existing entryState and entryStarts | Optional child, separate live-zero policy, positive export guard | No dummy owner or relaxation of legacy E5 |
| Acquisition | Symbolic createValue, move, store, direct-destination metadata and loan exit | Check both forks and ownership through the exact move and capacity-store window. Seed the zero prefix only after establishing zero length | A raw move has no first-install metadata. The checked fusion cannot admit arbitrary intermediate operations |
| Resize | Existing resizeChild, pending replacement ticket, history, extent and prefix relations | Bind the symbolic request, project the reached length bound and check live replacement and failure | Existing R5 boundary. No new resource operation or general byte memory |
| Provider | Qualified ws_max_message component, typed selection and frame proof | Substitute the actual config referent, verify the reader in the same TU and bind its result and obligations to reached calls | Production check compares both historical reader receipt hashes. A synthetic alternate reader changes the selected field, offset and fallback |
| Source and arithmetic | Configured parses, admission audit, ordered lowering and typed correspondence, prior arithmetic lemmas | Closed operation grammar, typed control path, allocation symbol and header binding, proof replay | LP64, 576-byte receiver and prescribed offsets, one optional child, prescribed sequence and query shape. No arbitrary call or growth language |

The installation theorem and operation window do not depend on the target's name or the projected field value. They give a reusable local argument at that boundary. The delivered general verifier exposes the window only through the combined growth grammar. The synthetic renamed target kept the receiver layout and operation sequence. It demonstrates alternate provider binding, not independent production adoption of installation. A standalone first acquisition, a different record layout, or a call between acquisition and installation has no verification credit. In particular comp_ensure has pointer-to-pointer parameters and a loop. A shared use of realloc does not establish transferability.

## Cost and qualification

Measured by Git insertions over c467a29, including comments and whitespace, src adds 716 lines and removes five (431 native/build lines added and 285 reference lines added). Two Lean modules add 246 lines of definitions and proofs with 19 audited statements, alongside the 177 preceding feasibility statements. The contract is 111 lines, the qualification script 176, the audit 170 and the inventory change six. The normalized compact input occupies 1,528 JSON bytes including 455 for the reused provider object, compared by value with the original. One existing provider contract is reused in production. One further existing reader is used exclusively in the synthetic control. The only incremental modular caller obligation is B2, with no new trusted premise class.

The [focused pair](../../../ci/evidence/growth-2026-12-27/focused/qualification.json) took 2.88 s native and 79.35 s reference. The [release pair](../../../ci/evidence/growth-2026-12-27/release/growth/qualification.json) took 1.29 s and 33.04 s respectively. The full 52-control release entry took 153.2 s. The successful release script recorded 18,886 s, about 5 h 15 min. The original WebSocket rerun used 208.20 aggregate route seconds. These wall times are environment-specific. Earlier unsuccessful runs remain separate and receive no credit.

There was no separate active-time log for contract preparation or first production adoption. Neither figure can be recovered reliably from build timestamps. Observed adoption artifacts are one binding, one provider reuse, one registered property comparison, paired receipts and zero Keel edits. The earlier estimate of half to one engineer-day covers a future same-shape binding plus premise review only. It excludes verifier engineering and machine qualification. The proposed next protocol times these separately and counts unsupported cases.

## Frozen executable baseline

[Linux run 52077119586](https://github.com/artalis-io/crust/actions/runs/52077119586) completed successfully on 062251db4b29dd555f057933ce3be1b9dcee2ba7. The [five job conclusions](hosted.json) cover static, kernel, frontend, standalone and formal. The [frontend log excerpt](frontend-platform.txt) records both Apple-only CTest groups as blocked. The Darwin production growth entry and the complete 131/131 release are local macOS evidence. The hosted job result is not a second full release.

Freeze executable semantics and admission at that signed remote tip. Preserve the Keel pin, compiled-reference infrastructure, compiler settings, exploration and qualification limits, historical receipts and byte-mismatch refusal. Automatic byte-identical reproduction is open. Guarded reads, recursive providers, multiple owned resources, general symbolic memory, advanced dispatch and connection lifecycle remain deferred.
