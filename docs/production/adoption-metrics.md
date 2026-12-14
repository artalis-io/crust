# Production adoption metrics

The goal is to lower the marginal engineering cost of verifying each additional production function. Every
production verification, completed or proposed, is recorded here with what it reused and what it needed.

**Units:**
- **Effort** is in multiples of the `on_body` dispatch adoption (L3d with its production site).
- **Premise classes** follow the receipts' rows (P0–P4 path; E3 permission; E11/E12 interface; I1 identity;
  N1 non-interference; T1 temporal; plus footprint rows if E3 opaque calls are ever accepted).

| Site | State | Reused unchanged | New annotations and contracts | Semantic extensions | New trusted premise classes | Effort |
|---|---|---|---|---|---|---|
| `on_body` (`http1_parser_llhttp.c:157–167`) | **Conditionally verified** (receipt `on_body`, kernel graph `b5182f44`) | L1 provider receipts, L3b summary, L3c binding | Path rows P0–P4, E11, E12, E3, N1, T1 | L3a–L3d (first use) | P0–P4, I1, E3, E11, E12, N1, T1 | 1 (reference) |
| S4 `conn_body_error` (`http_connection.c:553–557`) | Proposed | L3a–L3d, closed chain | as `on_body`; `KlHttpConn` and `KlHttpRequest` layouts | E1, E2 | none new | 0.5 (est.) |
| S2 `conn_body_complete` (`:597–611`) | Proposed | as S4 | as S4 | E1, E2 | `resumed_this_iteration` footprint (pending decision) | 0.5 (est.) |
| S1 `kl_http_request_body_complete` (`:613–620`) | Proposed | as S4, plus S2 | as S4; contract-closure edge to S2 | E1, E2, accessor expansion | none new | 0.5 (est.) |
| S5 `kl_http_conn_body_cut` (`:2373–2402`) | Proposed | as S4 | as S4 | E1, E2, accessor expansion, pointer-formal local composition | frame enter and leave footprints (pending decision) | 1 (est.) |
| S3 `conn_deliver_owed` (`:626–642`) | Out of scope | — | — | needs the route handler call | — | — |

When a site is adopted, replace its estimate with the actual effort, and list any capability that had to be
added.
