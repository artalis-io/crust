# S1 (`kl_http_request_body_complete`): representation and soundness argument

Working design for the authorized S1 milestone. It is written before implementing increment D, as the directive
requires.

```c
void kl_http_request_body_complete(KlHttpRequest *req) {
    KlHttpConn *c = kl_http_request_conn(req);   // static inline: return (KlHttpConn *)req->_server_ctx;
    if (!c) {                                     // a parser driven without a connection
        if (req->body_reader) req->body_reader->on_complete(req->body_reader);
        return;
    }
    (void)conn_body_complete(c);                  // S2, its qualified contract applied (M1)
}
```

## Representation: finitely many independently admitted entry alternatives

S1's contract row carries `alternatives`, a list of entry specifications. Each is a complete single-entry contract
of the kind the routes already verify:

| Alternative | Condition, at entry | Access path to the reader | Entry record |
|---|---|---|---|
| A, no connection | `req->_server_ctx == NULL` | `req->body_reader` (receiver nullable) | the reader reached through path A, with its own E1–E12 |
| B, connection | `req->_server_ctx != NULL` | `req->_server_ctx` (designating `KlHttpConn`), then `req.body_reader`; level 1 premised non-null by P1 | the reader reached through path B, with its own E1–E12 |

**The condition** is a premise about one path-root member: `C<k>`, a new P-row kind, rendered under its
alternative. The member is the same one in every alternative, so the conditions are a null test and its negation.

**Verification.** Each alternative is verified by the existing pipeline, unchanged in semantics:
- lowering;
- both correspondence checkers;
- the native kernel and the Lean reference model.

It uses the alternative's own path, record and premises, and nothing from another alternative.

**Decided tests (increments C and D).** Under an alternative, the source's test of the condition member's value
is decided:
- in A, `c == NULL` holds;
- in B, P1 premises `c` non-null.

The lowering emits only the decided branch. Both correspondence checkers must establish independently that:
- the source test is exactly a null test of that member's value, through the bound accessor (increment B) or
  directly;
- the decided outcome is the alternative's condition;
- the other branch performs no operation the graph omits that could affect the verdict.

The other branch is excluded only because the alternative's premise contradicts it; it is never silently dropped.

**The receipt.**
- It records each alternative's own receipt, condition and premises, in order.
- The function is verified only if every alternative is verified, and only if the coverage check passes. Any
  alternative refused, or unaccounted for, refuses the function.
- Each alternative's premises are rendered under its condition (`under req->_server_ctx == NULL: …`). No
  alternative's premise appears unconditionally.

## Soundness argument

1. **Coverage.** The alternatives' conditions are `v == NULL` and `v != NULL` for the same entry value `v` of
   `req->_server_ctx`. Every execution satisfies exactly one.
   - This is checked mechanically: the route refuses any alternative set other than a null/non-null pair on one
     member, with the same root.
   - The value is stable for the duration of the call (I1, the path-read identity premise), so the condition at
     entry is the condition at the test.
2. **Per-alternative soundness.** Under its condition, each alternative is a single-entry verification. The existing
   theorems apply unchanged to its graph:
   - the L3 chain;
   - `dispatch_summary_sound` for A's dispatch;
   - `call_summary_sound` and `call_closed_sound` for B's application of S2, through M1.

   The graph's correspondence to the source on executions satisfying the condition is the checkers' obligation, as
   for every verified function. They add exactly one rule: the decided test.
3. **No leakage.**
   - Each alternative is a separate verification run: its own contract (path, record, condition), graph, kernel
     state and premises.
   - Nothing is carried between runs.
   - In particular, no allocation identity is inferred: path A's reader and path B's reader are two independently
     premised records. The convergence of both branches on `on_complete` is never used to relate them, and that
     needs no container-of reasoning.
   - A's condition says nothing about A's reader. Its receiver stays nullable and tested (`if (req->body_reader)`),
     so connection nullability is never used to infer reader nullability.
4. **Every alternative.** The function's verdict is the conjunction of the alternatives' verdicts. Its guarantees
   hold on every normal return of every alternative.

**Formal part.** The Lean model is not changed for alternatives. One new lemma states the lifting:
`alternatives_cover`. If each alternative's guarantees hold on the executions satisfying its condition, and the
conditions cover every entry, the guarantees hold everywhere. It also specializes this to a null/non-null pair.

**Non-vacuity.**
- Both alternatives' graphs are evaluated, as M1 did: A's dispatch, and B's direct call of S2 with S2's own nested
  dispatch.
- Each alternative must be accepted with at least one return class exercised.

## What stays out

- **Container-of:** that `c->req` is `*req`. Not used, and not needed: the two records are independent premises.
- **Ownership through paths, destroy, lifecycle:** deferred.
- **General casts and general inlining:**
  - only a cast of a designated `void *` path member's load to the designation;
  - only the single bound accessor body.

## Stop condition

Stop and report if any of these happens:
- coverage cannot be checked mechanically;
- a decided test cannot be bound by both checkers independently;
- an alternative's verification needs a fact from another alternative.

## Status (2026-12-18, frozen after increment C)

- **Increments A, B and C:** accepted and qualified. The snapshot is `~/.local/share/crust/evidence/s1-2026-12-18/frozen-a-c/`.
- **Correction to increment A:** only *synthetic* direct application was qualified, with a callee whose path is not nullable. Application of S2's actual contract was not established.
- **Alternative A:** conditionally verified (premise Q1), through both routes, by the development probe. This is not S1 coverage.
- **Alternative B:** refused with CR902. The summary model excludes nullable-entry providers, and S2's receiver is nullable. The extension is designed in `nullable-direct-application.md`, which is awaiting review.
- **S1 production coverage:** not promoted. Increment D is deferred until both alternatives are independently verified.

## Status (2026-12-19, after M1.2)

- **Alternative A:** verified through both routes under Q1 (production harness `keel_s1.py`).
- **Alternative B:** verified through both routes. It consumes S2's existing qualified contract (the committed receipt's digests) by `call_nullable` (M1.2; see `m1.2-results.md`).
- **The release:** 122/122.
- **Increment D (their combination) is deferred.** S1 is not promoted.
