# Proposal: `on_complete` and `on_error` dispatch (bounded, for review)

Status: **proposal only; nothing implemented.** L3 is frozen after hosted qualification. This proposes the minimum
extension that reuses L3's identity, binding and contract machinery and keeps `dispatch_closed_sound` closed.
Line references are to Keel `ee63966`.

## 1. Production call sites

All sites dispatch through the request's reader, `KlHttpBodyReader` (`http_body_reader.h`), to the buffered
reader's providers. `buf_on_complete` and `buf_on_error` are already verified in their own units, and their
receipts are committed.

| Site | Code | Call | What else the function does |
|---|---|---|---|
| S1 `http_connection.c:614–618` | `kl_http_request_body_complete`, parser without a connection | `req->body_reader->on_complete(req->body_reader)` | one call before it: `kl_http_request_conn(req)` |
| S2 `http_connection.c:598–610` | `conn_body_complete` | `br->on_complete(br)`, `br = c->req.body_reader` | reads `c->stream.read_paused`, `c->state`; calls `kl_http_conn_resumed_this_iteration(c)`; writes `c->body_complete_owed` on the other branch |
| S3 `http_connection.c:626–636` | `conn_deliver_owed` | `c->req.body_reader->on_complete(…)` | reads and writes other members of `c`; `kl_http_conn_frame_enter/leave`; calls after the dispatch |
| S4 `http_connection.c:553–557` | `conn_body_error` | `c->req.body_reader->on_error(…)` | writes `c->body_cut`, `c->body_error_status` before the dispatch |
| S5 `http_connection.c:2397` | the cut-body path | `c->req.body_reader->on_error(…)` | frame enter/leave; many writes to `c` before it |

The HTTP/2 sites (`http2_server.c:862, 881, 911, 1388`) are not in this proposal.

## 2. What already holds

- **Provider summaries.** Both summaries have two classes: retained and null, with no return value.
- **Admission.** A caller whose entry child is nullable is already admitted at both of its entry starts. This was
  established on the suite's case "a caller premising a nullable child", evaluated in the model:
  - at the live start and at the null start, every admission conjunct holds (`receiverReady`, `permissionOk`,
    `entryMatchesEntry`, `closureAt` including `closureChild`, `interfaceClosure`);
  - both starts get two successors.
- **Where the rejection comes from.** That case is still rejected, so the rejection arises after the dispatch.
  Every class applies whatever the caller's child state:
  - the retained class is applied to a null child, whose kept history needs a live child;
  - the null class is applied to a live child, which is imprecise, as the closure review recorded.
- **Path and binding.** The access path (`c->req.body_reader`, `req->body_reader`), the nullable root and the
  binding are L3d and L3c capabilities and are reused unchanged.

## 3. Minimum extension

### E1. Entry-keyed outcome classes (required for every site)

- **Summary:** each class also carries the child state at the provider's entry start (live or null). A return
  from the live start can only be in a live-entry class, and a return from the null start only in a null-entry
  class. Derivation is unchanged otherwise: `summaryKeys` gains one component.
- **Application:** at a dispatch, only the classes whose entry state is the caller's child state at the
  dispatch point are applied. That state is a live owner or replacement, or null, and admission already reads
  it through `borrowChildCurrent`. Admission itself is unchanged.
- **Soundness:**
  - `summary_covers` gains the entry state of the class;
  - `dispatch_summary_core` and `dispatch_closed_sound` quantify over provider returns from the entry start
    whose child state is the caller's (a restriction of the quantifier, not a new premise);
  - non-vacuity gains witnesses for null-entry classes.

  The remaining semantic premises (`hc`, `rangesC`, `hp`, `inst`) are unchanged.
- **Executable:** a Lean model and native kernel change, with native-against-Lean graph controls. The provider
  summaries change shape, so the summary digests in receipts need the same treatment as earlier format
  changes: historical receipts are kept byte for byte.

### E2. Member-disjoint accesses on path objects (S2 to S5)

- **The limitation:** L3d refuses any read or write of a path object other than the path's own reads.
- **The extension:**
  - allow reads of other members of a path object;
  - allow writes to members whose byte ranges, in the configured layout of that object's record, are disjoint
    from every member on the path.

  Identity (I1) still rests on no intervening write to the path's members, now checked by offset disjointness
  against the configured layout.
- **Requires:** the configured layout of `KlHttpConn` and `KlHttpRequest`, bound like the receiver's layout.
  It is checked by both correspondence checkers.

### E3. Opaque calls with an imported path-preserving footprint (S1 to S3, S5)

- **The extension:** a call to an unverified function is admitted only with a declared contract row. The row
  says the call writes nothing on the path, does not change the reader's interface, and does not retire it. It
  is an **imported premise**, per call, like P1–P3, never mechanized.
- **The calls:** `kl_http_request_conn`, `kl_http_conn_resumed_this_iteration`, `kl_http_conn_frame_enter`,
  `kl_http_conn_frame_leave`.
- **For review:** whether these four are accepted as premises, or whether their own verification should come
  first.

### Not proposed

- No general relational summaries.
- No connection-state invariants: `body_complete_owed`, frames and the event-loop ordering stay outside L3.
  Their branches are verified only as control flow.
- No HTTP/2 sites.
- No lifecycle composition.

## 4. Order and expected result

1. **E1**, with S1 as the first site. S1 needs E3 for one accessor call only.
2. **E2**, then S2 and S4.
3. **E3** for the frame calls, then S3 and S5.

Each site would be conditionally verified like `on_body`, under its imported interface, permission,
non-interference and temporal premises plus its E3 rows. **No obligation moves to discharged**, and no lifecycle
is promoted. F7 gains sites; C1–C3 stay open.

## 5. Risks

- E1 changes summaries in both engines and in the closed chain. It is the largest piece, but the proof follows
  the existing structure: the class, the return and its start.
- E2 adds layout configuration for two more records. A wrong layout would be caught by the binding checks, as
  for the receiver.
- E3 grows the imported premise set. Each row is explicit in the receipt and never manufactured.
