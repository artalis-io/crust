# Lifecycle ordering (C1–C3): Keel's TLA+ models as candidate external evidence

Status: **read-only assessment (2026-12-12); nothing implemented, nothing
promoted.** Keel `ee63966`, `verification/tla/`.

The obligations:

- **C1:** each factory success is destroyed exactly once on every connection
  path.
- **C2:** no callback after `destroy`.
- **C3:** no body view outlives the reader.

## 1. The selected production implementation

The reader's lifecycle at `ee63966`, every transition an indirect call through
the reader's vtable:

| Transition | Sites |
|---|---|
| Create | `http_connection.c:1079` (the route's factory). On a NULL return the request gets a 415. |
| Ops check | `http_connection.c:1084–1090`: a non-NULL reader missing an op is destroyed (if `destroy` is present) and discarded, with a 500 |
| Install | `http_connection.c:1092`: `c->req.body_reader = br` |
| Data | `http1_parser_llhttp.c:163` (llhttp `on_body`); `http1_chunked.c:138` (chunked decoder) |
| Complete | `http_connection.c:609` (`conn_body_complete`); `:616` (no-connection branch); `:636` (`conn_deliver_owed`, an owed `on_complete`) |
| Error | `http_connection.c:556` (`conn_body_error`, sets `body_cut` first); `:2397` |
| Destroy | `http_connection.c:235` in `conn_cleanup_body_reader`, which then sets `body_reader = NULL`. It is called from `:345` (connection close), `:406` (pool teardown) and `:1667` (keep-alive reset). Also `:1089` (the ops-check discard). |

**Correspondence of the models to this revision.** Each model's
`model-sync.txt` records the reviewed checksum of every file it models. For
`http1_reuse`, the recorded checksums of `http_connection.c`
(`3600156592-139446`), `http1_parser_llhttp.c` (`2950872336-9036`) and
`http1_chunked.c` (`2183324354-9229`) equal `cksum` of those files at `ee63966`.
The model's reviewed base is therefore this revision's code. That is Keel's
correspondence discipline, by review; it is not a refinement proof.

## 2. What the models state (relevant properties)

| Property (model) | Statement | Relevance |
|---|---|---|
| `NotifyOnce` (`Http1Reuse`, invariant in `MC_Main_CP/CT/RP/RT`) | `c.nt <= 1`: a request's reader gets `on_complete` at most once | Part of C2's ordering: no second completion |
| `BodyWhole` | No gap in the body given to a body core | Supports the append sequence's data order; not a resource property |
| `NothingFedPastEnd` | The parser gets nothing after its message's end | No `on_data` after the message end, which is a C2-adjacent ordering fact |
| `OneTerminal`, `OneDispatch` | At most one terminal per request; one dispatch | Request-level, not reader-level |
| `ReleaseOnce`, `DriveOnce`, `FrameOwn` | A re-entered frame does not end the connection again, and hands a response over once | Connection-level release, not the reader's `destroy` |
| `NoCompleteWhileStopped`, `OwedNotLost` | An owed `on_complete` is neither run while stopped nor lost | The order between data and completion |

**Stated by Keel as not modelled** (`http1_reuse/README.md`):

- "a request body's reader gets at most one `on_error`, never after
  `on_complete`, and none once the body was marked as ended in an error
  (`body_cut` …) | not modelled: a gap. No TLA+ property states exactly-once
  `on_error`; `BodyError` and `Die` carry no reader callback." Keel's
  evidence for it is C tests and review.
- "Which terminal callback a reader then gets on teardown (on_cancel's
  destroy only, a cut's on_error) is not modelled: `nt` counts on_complete
  only, and the tests check the rest."

The reader's **`destroy` is not a modelled action in any of the seven
models** (`async_op`, `comp_conn`, `completion_retire`, `dispatch_carry`,
`h2_linger`, `http1_reuse`, `server_teardown`). `server_teardown` models HTTP/2 stream destruction (`SessDestroy`),
not body readers.

## 3. Assessment per obligation

| Obligation | Model evidence | What would remain |
|---|---|---|
| C1 (destroy exactly once) | **None.** No model has the reader's `destroy`. The code pattern (`destroy`, then `body_reader = NULL`, at one helper called from close, teardown and keep-alive reset) is a review fact. | A model action for `conn_cleanup_body_reader`, with an invariant "each installed reader is destroyed exactly once before its slot is reused or freed", **or** mechanical verification of the helper and its callers (a connection-level capability) |
| C2 (no callback after destroy) | **Partial and indirect.** `NotifyOnce` and `NothingFedPastEnd` constrain `on_complete` and `on_data` within a request. Nothing relates them to `destroy`, and `on_error` is an explicit gap. | A model relating reader callbacks to the reader's destruction, plus the L3 binding (`req->body_reader` cleared at destroy) as the mechanical side |
| C3 (no view outlives the reader) | **None.** Body views handed to handlers (`http_connection.c:1335`) are not modelled. | View lifetime against the request and connection; out of reach of both the models and L1–L3 |

## 4. How the evidence could be used, and why it is not promoted

1. **Model-level properties are not C-implementation properties.** A TLC run
   establishes the property of the spec, within the configuration's bounds:
   the constants of each `MC_*.cfg`, the message counts, and the model's
   abstractions such as `Die` enabled in any state. Its link to the C code is
   Keel's review discipline (`model-sync.txt`, drift gate `check-tla-sync`),
   not a mechanical refinement.
2. **The properties that would matter are absent.** Neither C1 nor the
   destroy half of C2 is stated by any model. `NotifyOnce` covers
   `on_complete` only.
3. **Therefore nothing is promoted.** C1–C3 stay **open**. If used later,
   `NotifyOnce` (`MC_Main_*`, TLC 1.7.4 pinned) would enter as a labelled
   **external premise row**, carrying the property, the configs, the TLC
   version and SHA-256, the model-sync checksums above, and Keel's own stated
   gaps. It would never be counted as a production lifecycle guarantee.

## 5. Recommendation

- No event-ordering model in CRust now.
- The next mechanical step toward C1/C2 is L3, which gives the binding and its
  invalidation at destroy within one caller.
- If you want model evidence, the useful addition is **on Keel's side**: an
  action for `conn_cleanup_body_reader` and invariants for exactly-once
  `destroy` and no reader callback after it, in `http1_reuse`. Proposing that
  to Keel is outside this repository and is not done here.
