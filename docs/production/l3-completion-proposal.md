# Proposal: `on_complete` and `on_error` dispatch (revision 2, for final review)

Status: **proposal only; nothing implemented.** L3 is closed and its semantics are frozen, except for extensions
explicitly authorized from this proposal. Line references are to Keel `ee63966`. They were read from a fresh,
verified clone (`git rev-parse HEAD` = `ee63966d…`, clean tree).

**Correction to revision 1.** Revision 1 listed the operations around S1, S3 and S5 incompletely:
- S1's function also calls `conn_body_complete` (S2's function);
- S3 calls `kl_http_conn_carry_mark` and, after the dispatch, `conn_run_post_middleware_and_handle`;
- S5 calls `kl_http_conn_body_done` and `conn_end_keepalive`.

§1 lists every operation.

## 1. Production call sites

All five dispatch through the request's reader (`KlHttpBodyReader`, `http_body_reader.h`) to the buffered
reader's providers. `buf_on_complete` and `buf_on_error` are verified in their own units, with committed receipts.
Their summaries each have two classes, retained and null, with no return value.

| Site | Function (`http_connection.c`) | Dispatch | Every other operation in the function |
|---|---|---|---|
| **S1** | `kl_http_request_body_complete`, 613–620 | `req->body_reader->on_complete(req->body_reader)` (616), when `c` is null | **Calls:** `kl_http_request_conn(req)` (614). On the other branch, `conn_body_complete(c)` (619), which is S2's function. |
| **S2** | `conn_body_complete`, 597–611 | `br->on_complete(br)` (609), with `br = c->req.body_reader` | **Reads** `c->stream.read_paused` and `c->state`. **Calls** `kl_http_conn_resumed_this_iteration(c)` (605). **Writes** `c->body_complete_owed` on the non-dispatch branch. |
| **S3** | `conn_deliver_owed`, 626–642 | `c->req.body_reader->on_complete(…)` (636) | **Reads** `c->body_complete_owed`, `c->state`, `c->stream.read_paused`, `c->route->streaming_handler`, `c->router`. **Calls** `kl_http_conn_resumed_this_iteration` (630) and `kl_http_conn_carry_mark` (631). **Writes** `c->body_complete_owed`. **Frame:** `kl_http_conn_frame_enter`/`_leave`. **After the dispatch:** `conn_run_post_middleware_and_handle(c, c->router)`, which runs the route's middleware and handler. |
| **S4** | `conn_body_error`, 553–557 | `c->req.body_reader->on_error(…)` (556) | **Writes** `c->body_cut` and `c->body_error_status` before the dispatch. **No calls.** |
| **S5** | `kl_http_conn_body_cut`, 2373–2402 | `c->req.body_reader->on_error(…)` (2397) | **Reads** `c->body_cut`, `c->body_complete_owed`, `c->state`. **Calls** `kl_http_conn_body_done(c)` and `conn_end_keepalive(c)`. **Writes** `c->body_cut`, `c->body_complete_owed`, `c->res.stream_ended`, `c->res.conn_fd`, `c->res.tls`. **Frame:** enter and leave. A debug-only `assert`. |

HTTP/2 sites (`http2_server.c:862, 881, 911, 1388`) are not in scope.

**Already established, and reused unchanged:**
- the summaries and the binding (L3b, L3c);
- the access path and the nullable root (L3d);
- admission of a caller with a nullable child: on the suite's case, every admission conjunct holds at both of
  the caller's entry starts, as evaluated in the model;
- the closed soundness chain.

That case is rejected only *after* the dispatch, because every class applies whatever the caller's child state.

## 2. E1: entry-conditioned summaries (direction approved)

### Semantics

- **The entry state of a return:** the child state of the provider's entry start it comes from. `entryStarts P` is
  the live start, then the null start when the entry child is nullable. A provider without an entry child has
  one state.
- **Classes:** keyed by (value, child outcome, entry state). Derivation from verified returns is otherwise
  unchanged: one more component in `summaryKeys`.
- **The caller's child state at a dispatch:** read from the dispatch state's child binding. A live owner or an
  installed replacement is *live*; `.null` is *null*. Admission's `borrowChildCurrent` already rejects any other
  binding.
- **Applying classes:** only classes whose entry state is the caller's are applied. If the caller's state is not
  determined at the dispatch point, every class of every entry state it may be is applied. The model's
  path-sensitive exploration determines the binding at each point, so this union case is the rule for any future
  representation with an unknown child state.
- **No other information is used.** The filter uses only the child binding, never scalar facts. For example,
  `len > 0` does not imply a live child.

### Formal obligations

| Obligation | Statement |
|---|---|
| **F-E1.1 completeness** (filtering cannot exclude an applicable outcome) | For every normal return of `P` from an entry start whose child state is `s`, its class has entry state `s` (`summary_covers` extended). So the filter keeps it for every caller whose child state is `s`. |
| **F-E1.2 the class's entry state is the start's** | By construction of `summaryKeys`; proved, not assumed. |
| **F-E1.3 chain preserved** | `dispatch_summary_core`, `dispatch_summary_sound` and `dispatch_closed_sound` quantify over returns from the entry start whose child state is the caller's. Their conclusions (successor in `out`, facts, frame, whole-store ranges, prefix, history and identity) are unchanged. |
| **F-E1.4 premises unchanged** | `hc`, `rangesC`, `hp` and `inst` stay the only semantic premises. The start's child state matching the caller's is part of what *applicable* means, like `start` and `ret`: both states are model states and the match is decidable. It is not a premise about C. |
| **F-E1.5 non-vacuity** | Kernel-checked witnesses for live-entry and null-entry classes, at least retained-from-live, null-from-null and retained-from-null. Evaluated evidence on a nullable-child caller dispatching `buf_on_complete` and `buf_on_error`, at both of its starts, with valuations for the semantic premises. |
| **F-E1.6 no new trusted premise** | Checked by the axiom audit and the premise inventory of the receipts. |

### Executable change

Lean model and native kernel: summary keys and class application. Native-against-Lean controls:
- the suite's nullable-child caller becomes accepted;
- a live-child caller no longer receives the null-from-null class;
- a caller whose child is null receives only null-entry classes.

Existing receipts are kept byte for byte. A summary's shape changes, so receipts that record summaries carry a
new summary version.

## 3. E2: member-disjoint accesses (direction conditionally approved)

### Semantics

- **Footprints:**
  - The *storage footprint* of a member access is its byte range in the configured layout of the record it is
    in, including through embedded members (`c->req.body_reader` is one range of `KlHttpConn`). Layouts are
    configured and bound like the receiver's: same header path and content, the canonical type, and each
    member's offset and width checked by both correspondence checkers.
  - The *path footprint* is the union of the footprints of the members the access path reads
    (`c->req.body_reader`, `req->body_reader`).
- **Admitted on a path object:**
  - reads of any member whose footprint is determined by the configured layout. Each read yields a fresh,
    unconstrained value: no fact about a member's value is carried across a write to it, or across a call;
  - writes of a scalar or pointer *value* into a member whose footprint is disjoint from the path footprint.
- **Refused:**
  - any write overlapping the path footprint;
  - any write through a pointer other than the path itself, such as `c->frame_anchor->frame_top`;
  - accesses to unions, bit-fields, flexible arrays, packed or unconfigured records;
  - casts other than the path's declared designation;
  - taking a member's address.

### Formal obligations

| Obligation | How it is discharged |
|---|---|
| Access-path validity (P1–P3) and receiver identity (I1) | The path members' bytes are unchanged by every admitted write, by footprint disjointness (a layout lemma over configured offsets and widths). The no-intervening-write check is now per footprint instead of per object. |
| Intermediate object lifetimes | A scalar store neither ends nor begins a lifetime: no history transition. |
| Receiver identity and permission | The receiver (the reader) is a different object from the path objects (the existing path premises). Admitted writes are only into path objects, so loans and permissions are unchanged. |
| Interface binding validity (E11) | The reader's interface table is in the reader object, which is not written. |
| Unaffected caller resources | The model's store and history change only by the dispatch, as now (frame theorems unchanged). |
| Scalar and relational facts | Facts mention only modelled symbols. A read value is fresh, so no fact depends on a path object's member value, and nothing needs invalidating. A fact that would depend on one is refused. |
| Conservative refusal | Unsupported aliasing and overlapping or undetermined footprints are refused. There is no heap or alias analysis. |

### Configuration needed

The layouts of `KlHttpConn` and `KlHttpRequest`, the latter embedded at `req`. These cover the members read or
written at each site, and the path member.

## 4. E3: opaque calls (not implemented; for individual decision)

CRust today composes only *earlier verified static functions with void results and plain `int` arguments*
(`docs/frontend.md`, typed-memory route). Every other call needs an explicit supported contract. None of the
four calls has a qualified contract.

| Call | Site | Implementation and effects | Verifiable without extending CRust? | Applicable qualified contract? | Minimum footprint premise if neither | Guarantees that would depend on it |
|---|---|---|---|---|---|---|
| **`kl_http_request_conn(req)`** | S1, 614 | `static inline` in `include/keel/http_request.h:118`: `return (KlHttpConn *)req->_server_ctx;`. One read of a `void *` member of the path object, cast to `KlHttpConn *`. No writes. | **No.** A call with a pointer argument and a pointer result is not composable. But its body is exactly an L3d designated `void *` path read. **Recommended: a small frontend extension** expanding single-expression `static inline` accessors into path reads, needing E2 for the other member, verified with no premise. | No | Reads only `req->_server_ctx`, writes nothing, returns that value. | S1's path identity (I1) for `req->body_reader` and its frame. Nothing else. |
| **`kl_http_conn_resumed_this_iteration(c)`** | S2, 605; S3, 630 | Extern, `http_server_core.c:685`, in another unit. `kl_http_server_of_conn(c)` reads `c->stream.ctx` and subtracts `offsetof(KlHttpServer, ev)` (container-of pointer arithmetic). Then reads `s->carry_iter` and `c->carry_resume_iter`. `const` parameter, no writes, `int` result. | **No:** a cross-unit direct call, a non-receiver pointer formal, and container-of arithmetic. | No | Writes no byte of `*c`, of the reader object, or of the reader's buffer, and retires nothing. Its result is an unconstrained `int`. | S2's and S3's path identity (I1), the interface binding (E11), the receiver's permission and the frame across the call. The dispatch itself does not depend on the result, which only selects the branch. |
| **`kl_http_conn_frame_enter(c)`** | S3, S5 | `static inline`, `http_conn_internal.h:428`. Writes the thread-local `kl_http_frame_innermost`, `c->dispatch_depth`, and `c->frame_anchor->frame_top`: a member of the pool's first connection, which may be `c` itself. Returns a `KlHttpFrame` struct. | **No:** a thread-local global, a write through a second pointer that may alias `c`, and a struct result. | No | Writes only the thread-local frame pointer, `c->dispatch_depth`, and `frame_top` of the `KlHttpConn` that `c->frame_anchor` designates. None overlaps the path footprint, the reader object or its buffer. Retires nothing. | S3's and S5's path identity, E11, permission and frame. |
| **`kl_http_conn_frame_leave(c, f)`** | S3, S5 | `static inline`, `http_conn_internal.h:437`. The mirror image: restores the same three locations from `f`. | **No**, as for enter. | No | Same footprint as enter. | Same as enter. The return state after the dispatch (only for the code after it). |

**Further calls found in revision 2,** not among the four, also for decision:
- **`conn_body_complete(c)`** (S1, 619): static, pointer formal. Composable only with a contract or once local
  composition admits pointer formals. If S2 is verified, a source-bound contract-closure edge (the L1 mechanism)
  is the natural route.
- **`kl_http_conn_body_done(c)`** (S5): `static inline`, `int` result. It reads `c->request_body_complete`,
  `c->req.chunked` and `c->req.content_length`. The same accessor expansion as `kl_http_request_conn` covers it,
  with E2 reads and no premise.
- **`conn_end_keepalive(c)`** (S5): static void. It writes `c->req.keep_alive`, which shares the embedded
  `KlHttpRequest` with the path member, so disjointness is by footprint. It also writes `c->res.keep_alive` when
  `conn_head_committed(c)`, which is a further call. It needs local composition with a pointer formal, or
  inlining, plus E2.
- **`kl_http_conn_carry_mark(c)`** (S3): extern. It writes `c->carry_due` and increments
  `s->carry_due_count` through container-of.
- **`conn_run_post_middleware_and_handle(c, c->router)`** (S3, after the dispatch): runs route middleware and the
  handler. That is connection-level behaviour, **outside this proposal.**

## 5. Production reuse per site

Effort uses the `on_body` adoption as its unit (L3d with the production site, about one unit).

| Site | Reused unchanged | New annotations and contracts | Semantic extensions | New trusted premises | Estimated effort |
|---|---|---|---|---|---|
| **S4** `conn_body_error` | L3b summary of `buf_on_error`, L3c binding, L3d path and nullable root, the closed chain, receipt tooling | Contract rows like `on_body` (P0–P4 for `c → req.body_reader`, E11, E12, permission E3, N1, T1). Layout configuration for `KlHttpConn` and `KlHttpRequest`. | E1, E2 (two disjoint writes) | **None** beyond the `on_body` premise classes | 0.5 unit after E1 and E2 |
| **S2** `conn_body_complete` | as S4 | as S4 | E1, E2 (reads, one disjoint write) | `kl_http_conn_resumed_this_iteration` footprint, unless verified otherwise | 0.5 unit plus the decision on that call |
| **S1** `kl_http_request_body_complete` | as S4, plus S2 once verified | as S4 (path `req → body_reader`); contract-closure edge to S2 | E1, E2 (the `_server_ctx` read), accessor expansion | None, if accessor expansion and the S2 edge are accepted | 0.5 unit after S2 |
| **S5** `kl_http_conn_body_cut` | as S4 | as S4 | E1, E2 (five disjoint writes), accessor expansion (`body_done`), local composition with a pointer formal (`conn_end_keepalive`) | the frame enter and leave footprints | 1 unit |
| **S3** `conn_deliver_owed` | — | — | It needs the route handler call | — | **Out of scope** |

The one-time cost is E1 (about 1.5 units, mostly the proof update and witnesses), then E2 (about 1 unit). After
that, the marginal cost per site falls to about half the `on_body` cost.

**Recommended order:**
1. E1 with **S4**: no calls, two disjoint writes, so E2's write rule is exercised at once.
2. E2 complete, then **S2**, if the `resumed_this_iteration` footprint is accepted or verified another way.
3. Accessor expansion, then **S1** composing S2.
4. **S5**, only after a decision on the frame calls.

## 6. Unchanged scope

- No obligation is promoted: F7 gains sites but stays partial; C1–C3 stay open.
- No connection-level invariants, HTTP/2, general relational summaries or lifecycle composition.
- Imported interface and lifecycle premises stay premises.
