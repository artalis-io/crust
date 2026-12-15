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
