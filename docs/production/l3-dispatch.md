# L3: bounded indirect dispatch (L3a–L3d)

Status: implemented under the revised L3 authorization, with the corrections of the focused closure review
([l3-closure-review.md](l3-closure-review.md)); **returned for review, not committed.**
Keel `ee63966`. Proposal and design review: [l3-dispatch-proposal.md](l3-dispatch-proposal.md).

L3 checks one call shape, `R->slot(R, args…)`, as an application of the bound provider's verified
contract. It is not general function-pointer analysis, whole-program allocation tracking or lifecycle
ordering, and it claims nothing about abnormal exits or termination.

## Increments

| Increment | What it adds | Where |
|---|---|---|
| L3a | Interface identity per record lifetime; the established interface (the factory's export) versus a premised one (entry); record-write footprints checked against the configured table; destruction and reallocation end or keep the interface. | Lean `interfaceFootprintOk`, `exportedInterface`, `receiverInterface`; native kernel; `contracts/interface-identity-graphs` |
| L3b | Modular contract application. A provider's summary is derived from its verified normal returns: outcome classes of (returned value × child preserved / replaced / null), each with its unchanged members and its exit relations. Admission entails the provider's entry premises at the dispatch point. Changed members get fresh symbols, and preservation is distinguished from replacement. A consuming provider ends the lifetime. | Lean `summaryOf`, `dispatchAdmitted`, `dispatchStep`; native kernel; `contracts/dispatch-graphs` |
| L3c | Bounded cross-unit binding. The caller's contract pins each provider (function, linkage, unit digest, graph digest). The route verifies the provider in its own unit under the caller's exact configuration and binds it: compiler and configuration, definition and linkage, a shared header (path and content), the slot's canonical type and convention, and layout and table. Only then is the provider graph embedded. Dispatch lowering is added in both correspondence checkers. | `native_route.cpp`, `dispatch_binding.py`, both checkers; `platform/dispatch-source` |
| L3d | A stable read-only access path to the receiver, a nullable root, imported interface premises, and the unmodified production `on_body`. | Lean `nullRootStarts`, `nullRootInvocation`; lowering `pathLevel`; both checkers; `platform/production-keel-dispatch` |

## Summary semantics (L3b)

- **Derivation.** A summary is derived from the provider's own verified return states, never assumed.
  Every normal-return outcome is covered.
- **Outcome classes.** A class is keyed by (literal return value, child outcome). Outcomes with the same
  value but distinct child outcomes stay distinct classes, for example `0` with the child kept and `0` with
  it replaced.
- **Child outcomes.**
  - `preserve` keeps the child's lifetime, captured extent and prefix evidence.
  - `replace` introduces a fresh lifetime at a fresh destination, with a fresh extent symbol bound to
    `[1, 2^bits − 1]` and the prefix bound to the provider's post-state.
  - A failed reallocation is a `preserve` class: it never retires the original allocation.
  - `null` nulls the caller's child and ends its lifetime: a verified provider returns a null child only by
    ending a live one, or from a null one. This was corrected by the closure review; previously the class left
    the caller's child live.
- **Scalars.** Unchanged members keep their symbols. Changed members get fresh symbols that collide with
  none in use, ranged over their type, with the provider's exit relations re-expressed over them. A
  conditional relation splits into its two cases.
- **Scope.** No equality between invocations is assumed, there is no termination claim, and the summary
  covers normal returns only.
- **Refusals.** A provider whose returns cannot be represented this way is refused.

## The cross-unit binding (L3c)

The binding is recorded in each receipt as nine checks, checked independently by the native route and
the qualified route, with identical text in both:

1. the receipt is of the pinned function;
2. its unit is the pinned one (content sha256);
3. its verified graph is the pinned qualified one (sha256);
4. its effective contract is the pinned one: the sha256 of its unit-scoped normalized rows (added by the
   closure review, [l3-closure-review.md](l3-closure-review.md));
5. the same compiler identity and effective preprocessing configuration;
6. its definition is in its own unit with the pinned linkage;
7. the container and its interface base are declared by one shared header, with the same path and content in
   both units, outside both main files;
8. the slot's canonical type and calling convention are the definition's;
9. the configured record layout and interface table agree.

**Static names.** A static provider is scoped to its unit. No name is resolved in the caller's scope or in
any global scope. Contract rows are unit-scoped: a pinned provider's row binds only in its own unit's run,
and the rows that pin providers bind only outside it.

**Provenance.** The slot's binding to the provider is an E11 premise (imported). The provider's own
verification is mechanically established.

## Access paths, nullable root, imported premises (L3d)

The production site is Keel `ee63966`, `src/protocols/http/http1_parser_llhttp.c`, lines 157–167:

```c
static int on_body(llhttp_t *p, const char *at, size_t len) {
    LlhttpParser *lp = p->data;
    KlHttpRequest *req = lp->current_req;
    if (req->body_reader) {
        if (req->body_reader->on_data(req->body_reader, at, len) < 0)
            return -1;
    }
    return 0;
}
```

**Access path.** The contract declares the receiver's path from formal 0:

```
data (void *, explicitly designated LlhttpParser) → current_req → body_reader (nullable)
```

Each dereference is a separate premise row:

| Row | Premise |
|---|---|
| P0 | root |
| P1–P3 | steps: lifetime, readable storage, member identity and type, designation, stability |
| P4 | the receiver, null or `&R->base` |

The following are checked mechanically, by lowering and by both correspondence checkers:

- every read of the path is one of: a path local's initializer, the receiver's null test, or a dispatch's
  slot read or first argument;
- path locals are single-assignment and non-escaping;
- there is no write to any path object, and no cast other than the declared designation's implicit
  conversion;
- there is no volatile access;
- repeated typedefs must denote one type.

**Identity.** Receiver identity (I1) rests on the same storage being read with no intervening write
(checked) and on stability (premised). It never rests on structural equality alone.

**Nullable root.** The null alternative is checked separately, by the kernel and by Lean:
- the root is null and nothing else is premised;
- the actual null test (`present ROOT`) selects the alternative;
- every return from it must leave nothing live;
- no operation on the root, a dispatch included, has a transition from null.

`nullRootStarts_premise_nothing` and `nullRootInvocation_sound` state this.

**Imported interface.**
- E11 binds the slots to the providers.
- E12 names the exporting factory (`kl_http_body_reader_buffer`); its provenance is imported.
- Permission (E3), non-interference (N1) and temporal authority (T1) are separate rows. None of them is
  manufactured.

## Production receipt: `on_body`

| | Native route | Qualified route |
|---|---|---|
| Status | `native_verified` | `verified_with_trust`, Lean `accepted` |
| Kernel graph (with the embedded `buf_on_data`) | `b5182f44…` | `b5182f44…` |
| Binding of `buf_on_data` | 9/9 checks | identical |

- **Provider.** `buf_on_data`, verified in its own unit (`http_body_reader_buffer.c`, internal linkage),
  under its premised interface. Unit `8723c447…`, graph `ec788c94…`.
- **Premises.** E1–E12, P0–P4, I1, N1 and T1, plus the byte-source premises of `at` and `len` and
  allocator compliance.
- **Conditional scope.** The receipt holds only if the reader is the buffered reader with the interface
  its factory exported, or NULL. It makes no claim about arbitrary readers, llhttp, the connection layer's
  lifecycle or other callbacks.
- **Obligations.** F7 progress for this site only. F7 stays partial and C1–C3 stay open.

The receipt is produced by `tests/ownership_adoption/keel_dispatch.py`, with production controls:
- a pin for another function: refused;
- another effective contract pinned: refused;
- a shared loan, where the provider needs an exclusive one: rejected;
- an incorrect `void *` designation: refused;
- a substituted provider graph digest: refused.

## Formal results

- **Lean.** `ResourceCFG` has 659 theorems: 444 historical with unchanged statements, and 215 new.
  The closed chain (`dispatch_closed_sound`), U1–U3 and non-vacuity are in [l3-soundness.md](l3-soundness.md);
  the closure review's results are in [l3-closure-review.md](l3-closure-review.md).
  - The 356 audited historical theorems keep their axiom sets.
  - New theorems use only `propext` and `Quot.sound`. No `sorryAx`.
- **Native against Lean.** These suites compare the two on complete return states:
  - the interface identity, dispatch and nullable-root graph suites (`contracts/interface-identity-graphs`,
    `contracts/dispatch-graphs`);
  - the source suites through both routes (`platform/dispatch-source`, `platform/production-keel-dispatch`).
- **Independence.** Formal soundness does not rest on differential agreement. The kernel's verdict on an
  embedded provider is the provider's own: it is refused unless verified (`CR902`).

## Extensions: completion and error dispatch

E1 (entry-conditioned summaries), E2 (member-disjoint writes through access-path objects), and the S2
capabilities (declared reads, one imported read-only call, unmodelled conditions) extend L3d. They add two more
production sites: `conn_body_error` (S4) and `conn_body_complete` (S2). See
[l3-completion-results.md](l3-completion-results.md).

## Not in L3

Excluded:
- general function-pointer analysis and points-to;
- descriptor formals and general call frames;
- cross-unit body execution, since providers are applied by contract only;
- lifecycle ordering (C1–C3) and whole-program allocation tracking.
