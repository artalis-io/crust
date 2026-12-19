# Next production adoption: S1 against the destroy-dispatch site (read-only proposal, for review)

Status: a proposal; nothing is implemented. It reads the pinned Keel `ee63966` clone, the S1 stop record
(`ci/evidence/l3-completion-2026-12-15/s1-stop-attempt.md`), S2's committed receipt
(`tests/ownership_adoption/keel/dispatch/ee63966dcffc/conn_body_complete.receipt.json`) and the lifecycle-ordering
assessment. It respects these freezes:
- general container-of reasoning stays deferred;
- no lifecycle semantics;
- synthetic M1 qualification is not production coverage;
- the production obligation classifications are unchanged.

## The two candidates

**S1, `kl_http_request_body_complete`** (`http_connection.c:613`, external linkage, the public request API):

```c
void kl_http_request_body_complete(KlHttpRequest *req) {
    KlHttpConn *c = kl_http_request_conn(req);                 // static inline: (KlHttpConn *)req->_server_ctx
    if (!c) {
        if (req->body_reader) req->body_reader->on_complete(req->body_reader);
        return;
    }
    (void)conn_body_complete(c);                               // S2, verified
}
```

**D, `conn_cleanup_body_reader`** (`http_connection.c:233`, static), called from connection close (`:345`), pool
teardown (`:406`) and keep-alive reset (`:1667`):

```c
static void conn_cleanup_body_reader(KlHttpConn *c) {
    if (c->req.body_reader) {
        c->req.body_reader->destroy(c->req.body_reader);       // consuming dispatch (buf_destroy, verified)
        c->req.body_reader = NULL;
    }
    if (c->head_copy) {
        kl_free(c->stream.alloc, c->head_copy, c->head_copy_len);
        c->head_copy = NULL;
        c->head_copy_len = 0;
    }
}
```

## S1 reassessed with M1 in place

The stop record named M1–M4. M1 is now built and qualified; the remaining requirements are minimal and specific.

| Requirement | What S1 needs | Size | New trusted premises |
|---|---|---|---|
| **Application of S2's qualified contract** | A direct call of S2 at path level 1, its result discarded with `(void)`. S2's path (root `c`, then `req.body_reader`, receiver nullable) is S1's path B from level 1. S2's root is non-null because S1 tests it. S2's E1–E12 and P rows are discharged by admission and composition; W0 (`body_complete_owed`) and C0 (`kl_http_conn_resumed_this_iteration`) are propagated with provenance; I1, N1, T1 are subsumed. Two small gaps: a designation-carrying step at the call's level, and the `(void)` form of a call statement. | small | none beyond S2's propagated W0 and C0 |
| **Bounded accessor expansion** (M4) | `kl_http_request_conn(req)`, a `static inline` single return of `(KlHttpConn *)req->_server_ctx`, lowered as the path step `_server_ctx` designating `KlHttpConn`. Both checkers bind the accessor's body exactly: one return, of an explicit cast, of a member load of its formal. | small | none |
| **Nullable intermediate access path** (M2) | `if (!c)` tests the value at level 1, which is not the receiver. Each nullable level gets an alternative: null, which premises nothing beyond it, or live. Today `entryRootNullable` is a single flag. | medium | none |
| **Conditional path premises** (M3, without container-of) | The two alternatives reach a reader by different paths. The null alternative uses path A (`req->body_reader`); the live one uses path B (`_server_ctx`, then `req.body_reader`) inside S2. Without container-of, the two receivers are unrelated, so each alternative premises its own entry record: E rows for path A conditional on `_server_ctx == NULL`, and S2's composed rows for path B conditional on it being live. The model needs an entry record per alternative (`entryStarts` keyed by the nullable level), with closure, composition and the soundness chain re-proved for the alternative-indexed form. | medium-large | per-alternative E rows for path A, stated under their condition |

General container-of reasoning (that `c->req` is `*req`) stays deferred. It would make the second record redundant;
without it the conditional premise is explicit and trusted.

## D, the destroy-dispatch site

| Requirement | What D needs | Size | New trusted premises |
|---|---|---|---|
| **Owning access path** | The consuming dispatch needs the caller to own R: E3 in its transfer form, held through the path member, not a loan. Owning callers exist for parameters (consumed records), not through a path. | medium | an ownership premise per path |
| **Consume-then-clear of the path member** | `c->req.body_reader = NULL` after the consumption. E2 forbids writing the path member, and I1/T1 assume a stable path. This needs a single NULL store after the receiver's consumption, with no later path read, ensuring the binding is cleared. | medium | revised I1/T1 wording |
| **A second owned allocation, held by the path root** | `kl_free(c->stream.alloc, c->head_copy, c->head_copy_len)`, then two field clears. This is an allocation owned by the connection (not the reader record), with its allocator instance and size in other members of the same object. It needs either multi-object ownership (the path root as an owner) or a new trusted owned-field premise class. | large | a pointer/size consistency premise ("`head_copy_len` is `head_copy`'s size"), unless proved |
| **Lifecycle adjacency** | D is the destroy step of open obligations C1 ("destroy exactly once") and C2 ("no callback after destroy"). Verifying D would establish the helper's part: one consuming dispatch on a live binding, and the binding cleared. C1 and C2 across its three callers stay open. That is lifecycle semantics, which is frozen. | — | — |

## Recommendation: S1 next

| | S1 | D |
|---|---|---|
| Production code verified | the public body-completion entry point; with S2, the first production chain of a separately verified callee | one static helper |
| Reuse of existing machinery | M1 as built, S2's receipt unchanged, L3c for the null-branch dispatch | L3b destruction, the buf_destroy summary |
| Semantic expansion | one medium-large capability (alternative-indexed entry records), plus two small ones | three: an owning path, a path-member clear, an allocation owned by the path root |
| Lifecycle exposure | none | direct (C1/C2), frozen |
| New trusted premises | conditional path-A E rows | ownership, path-clear, owned-field consistency |

S1 gives the most production verification progress for the least semantic expansion, and it is the first
production use of M1, the capability we have just paid for. D should follow later, after a separate decision on how
far lifecycle obligations may be approached.

**Proposed bounded S1 milestone (not authorized; for review):**
1. accessor expansion and the designation step at a call;
2. `(void)` discard of a call statement;
3. a nullable intermediate level with alternative-indexed entry records;
4. S1 verified by both routes, with S2 applied through M1, controls and the independent correspondence, as for S2.

Stop condition: if the alternative-indexed records cannot be made sound without container-of, stop and report.

Not in scope: container-of, D, lifecycle obligations, S3, S5, and promotion of synthetic nested-call evidence.
