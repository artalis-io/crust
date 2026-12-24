# Production adoption metrics

The goal is to lower the marginal engineering cost of verifying each additional production function. Every
production verification, completed or proposed, is recorded here with what it reused and what it needed.

**Units:**
- **Effort** is in multiples of the `on_body` dispatch adoption (L3d with its production site).
- **Premise classes** follow the receipts' rows (P0–P4 path; E3 permission; E11/E12 interface; I1 identity;
  N1 non-interference; T1 temporal; W member-write writability and separation; C imported read-only calls).

| Site | State | Reused unchanged | New annotations and contracts | Semantic extensions | New trusted premise classes | Effort |
|---|---|---|---|---|---|---|
| `on_body` (`http1_parser_llhttp.c:157–167`) | **Conditionally verified** (receipt `on_body`, kernel graph `b5182f44`) | L1 provider receipts, L3b summary, L3c binding | Path rows P0–P4, E11, E12, E3, N1, T1 | L3a–L3d (first use) | P0–P4, I1, E3, E11, E12, N1, T1 | 1 (reference) |
| S4 `conn_body_error` (`http_connection.c:553–557`) | **Conditionally verified** (receipt `conn_body_error`, kernel graph `f5626208`) | L3a–L3d, closed chain, buf_on_error L1 receipt | 1 contract row: embedded path step, 2 declared writes, 1 value formal | E1, E2 (first use); B1 fix | W0 (writability and separation of each written member) | implementation measured only with E2: 0.5 h combined (not S4's marginal cost); qualification 1.1 h; E1 one-time 3.1 h |
| S2 `conn_body_complete` (`:597–611`) | **Conditionally verified** (receipt `conn_body_complete`, kernel graph `fda80966`) | as S4, plus E1 and E2 | 1 contract row: path, 2 declared reads, 1 write, 1 import | declared reads, imported read-only call, unmodelled conditions (existing `edges`; no new kernel or Lean semantics) | W0; C0 (`kl_http_conn_resumed_this_iteration`, imported, not verified) | implementation 0.15 h, including its new capabilities; qualification 1.1 h |
| S1 `kl_http_request_body_complete` (`:613–620`) | **Stopped** (directive §5) | — | — | needs M1 direct-call contract application, M2 nullable intermediate level, M3 two access paths; M4 accessor expansion not built | — | — |
| S5 `kl_http_conn_body_cut` (`:2373–2402`) | Proposed | as S4 | as S4 | E1, E2, accessor expansion, pointer-formal local composition | frame enter and leave footprints (pending decision) | 1 (est.) |
| S3 `conn_deliver_owed` (`:626–642`) | Out of scope | — | — | needs the route handler call | — | — |

When a site is adopted, replace its estimate with the actual effort, and list any capability that had to be
added. Effort is wall clock on a heavily loaded machine; the per-component line counts, qualification effort and
verification runtimes are in [l3-completion-results.md](l3-completion-results.md) §10.

## Frozen production measurements at 98ca598 · 24 December 2026

The [L1 review](l1-executable.md) records the first meaningful resource-carrying loop verification in this subsystem. The original population and the two separate trials overlap. Their numerators must not be added.

| Track | Result | Scope |
| --- | ---: | --- |
| [Original HTTP response properties](../../ci/evidence/generality-l1-2026-12-24/rerun.json) | 0/52 | Frozen properties with the established direct-designation rerun convention |
| [Conditional read-only predicates](../../ci/evidence/scalar-fields-2026-12-22/) | 3/3 | stream_begun, stream_open and stream_can_begin under 14 reported premises per reader. E13 remains undischarged at the 14 identified direct sites. No resource transition credit |
| [Corrected resource loop](../../ci/evidence/l1-executable-2026-12-24/release/l1/qualification.json) | 1/1 conditional | hdr_append under the [explicit contract](../../tests/contracts/l1/append.l1), including external R5 and a stable, readable, initialized, disjoint source. Both production routes passed |

The corrected result proves guarded addition and doubling, monotone requested capacity, initialized logical length, retirement of each replaced lifetime even at the same address, original logical bytes on either result and exact appended bytes on success. A later failure keeps the current allocation, possibly larger than at entry. Neither termination nor caller discharge is established. The original failure property remains false. The [L0 result](../../ci/evidence/l0-executable-2026-12-22/qualification.json) is a separate conditional scalar-loop target.

| Original category | Population | Contract | Receiver | Signature | Layout | Lowered | Resource verified | Full property |
| --- | ---: | ---: | ---: | ---: | ---: | ---: | ---: | ---: |
| R | 6 | 5 | 5 | 3 | 3 | 0 | 0 | 0 |
| S | 22 | 21 | 21 | 10 | 10 | 0 | 0 | 0 |
| P | 8 | 1 | 1 | 1 | 1 | 0 | 0 | 0 |
| I | 16 | 9 | 9 | 3 | 3 | 0 | 0 | 0 |
| **Total** | **52** | **36** | **36** | **17** | **17** | **0** | **0** | **0** |

[All rows](../../ci/evidence/generality-l1-2026-12-24/audit.json) match the preceding scalar-field rerun, including refusal reasons. Layout is inferred from 17 downstream body diagnostics. The unchanged runner does not emit a layout flag. Both routes returned unsupported for every row. First reasons agree for 37. Fourteen differences concern form binding and one concerns chunk_framed_len, where native refuses the form and reference reaches a parameter check. Shared counts use the earlier refusal. The 17 body blockers are nine scalar conditions, five computed returns, one size_t initializer, one automatic declaration and one unsupported statement in the closed invocation. There are no partial proofs or verified premise counts on the original track. Total rerun wall time was 153.14 seconds, with 80.76 user and 65.20 system CPU seconds.

The [WebSocket server draft](../../tests/ownership_adoption/websocket-server/README.md) is awaiting methodology review. Its 33 proposed rows contribute no outcomes.
