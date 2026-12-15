# S1 `kl_http_request_body_complete`: stop report (directive §5)

```c
void kl_http_request_body_complete(KlHttpRequest *req) {      // http_connection.c:613-620, external linkage
    KlHttpConn *c = kl_http_request_conn(req);                 // static inline: (KlHttpConn *)req->_server_ctx
    if (!c) {                                                  // a parser driven without a connection
        if (req->body_reader) req->body_reader->on_complete(req->body_reader);
        return;
    }
    (void)conn_body_complete(c);                               // S2, verified (receipt conn_body_complete)
}
```

## Decision

S1 is not implemented. The directive's condition applies: consuming S2's contract at a direct call needs
substantially new semantics, and two more capabilities outside the authorized scope are also needed (M2 and M3
below). The authorized accessor expansion (M4) was not built either. On its own it would be unqualified code
surface with no verified use, because S1 cannot get past M1.

## Evidence

Running the current pipeline on the unmodified function gives a lowering refusal at `http_connection.c:613`
("expected allocation of a complete ordinary integer record") under both path contracts that S1 could declare:
- path B: `req->_server_ctx` designating `KlHttpConn`, then `->req.body_reader`;
- path A: `req->body_reader`.

The refusal is at the first statement, a call of an uncontracted function. It is generic: it shows where the
existing pipeline stops, not every missing piece. The structural analysis below names those.

## Missing capabilities, exactly

### M1 — direct-call contract application (the stop condition)

`conn_body_complete(c)` is a direct call of a verified function. Nothing in the model, the kernel or either
checker applies a verified function's contract at a direct call:

- **No term or admission for it.**
  - `Term.dispatch (slot recv provider …)` applies a provider summary only through the receiver's interface slot.
  - Its admission (`dispatchAdmitted`) and its soundness lemmas (`dispatch_summary_sound` and the closed chain)
    are stated over the interface table and the bound provider.
  - A direct call needs:
    - a new term, or a new admission without the interface lookup;
    - a binding by callee identity, pinned like a provider (unit, graph, contract);
    - re-proved soundness.
- **No discharge of the callee's premises.**
  - S2's receipt premises P0–P2, W0, C0, I1, N1, T1 and E1–E12 about its formal `c`.
  - At a call site, each must be established or implied by S1's own premises. Today premises are only trusted at a
    function's entry. A dispatch matches the provider's entry record against the caller's tracked record state,
    but no form exists for moving a callee's path, write, import, non-interference or temporal rows to a caller's
    obligations.
- **The callee's return value.** S2 returns `int` and S1 discards it. That part is simple, but it belongs to the
  same new term.

This is new executable semantics plus new proofs (a summary-application soundness theorem for direct calls), and a
new premise-discharge mechanism in both checkers. It is not an extension of existing modular machinery.

### M2 — nullable intermediate path levels

- `if (!c)` tests the value of `req->_server_ctx`, an intermediate path level.
- L3d premises every intermediate step to designate a live object; only the last step (the receiver) may be
  nullable and tested.
- Admitting it needs an alternative per nullable level, in the lowering, both checkers and the model's
  `entryRootNullable` (today a single flag).

### M3 — two access paths to the reader in one function

- The null branch dispatches through path A (`req->body_reader`). The other branch reaches the reader through path
  B (`req->_server_ctx` → `c->req.body_reader`), inside S2.
- A contract has one path and one entry record.
- Relating the two paths' receivers would need the fact that `c->req` is `*req` (`_server_ctx` points at the
  connection embedding this request). That is container-of reasoning, which the directive excludes.
- Without it, S1 would need two independently premised entry records, one per alternative, and the model has one.

### M4 — accessor expansion (authorized, bounded; not built)

- `kl_http_request_conn` is `return (KlHttpConn *)req->_server_ctx;`, a `static inline`, side-effect-free
  accessor in `include/keel/http_request.h:118-120`.
- An expansion would lower `kl_http_request_conn(req)` as the path step `_server_ctx` with the explicit designation
  `KlHttpConn`, after both checkers bind the accessor's body (a single return of an explicit cast of a member load
  of its formal, the cast target equal to the designation).
- Estimate: bounded frontend and checker work, comparable to E2's embedded step.
- It removes the first refusal only; M1–M3 remain.

## What would make S1 feasible

| Capability | Kind | New trusted premises | Rough size |
|---|---|---|---|
| M1 direct-call application | new term/admission, soundness proof, premise discharge in both checkers | none if discharged; otherwise rows per callee premise | large (comparable to L3b + L3c) |
| M2 nullable intermediate level | lowering, checkers, model entry alternatives | none (the null alternative premises nothing) | medium |
| M3 two paths / two records | model: alternative-specific entry records; or container-of (excluded) | per-alternative E rows | large |
| M4 accessor expansion | frontend, both checkers bind the body | none | small |

A narrower alternative avoids M1 and M3: treat S1's non-null branch as verified by S2's receipt alone, composed at
the receipt level rather than in the model. That is a documentation claim, not verification, and it is not
proposed as evidence.
