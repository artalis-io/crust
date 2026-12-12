# L3 proposal: bounded indirect dispatch through factory-established interfaces

Status: **read-only proposal (2026-12-12); nothing implemented.** Keel `ee63966`.

L3 is approved in principle as a necessary capability. This document is the
implementation proposal for review. It builds on L1
([../contract-closure.md](../contract-closure.md)).

## 0. Scope

**In scope:** an indirect call `R->slot(R, args…)`, where `R` is the exported
first member of a record whose function-pointer slots were stored by a verified
factory and never rewritten afterwards. Such a call is checked as a call to the
verified provider the slot designates, through that provider's contract (L1's
closure at the call point), and nothing else.

**Excluded:**

- general function-pointer analysis;
- points-to analysis;
- a whole-program alias solver;
- any call through a pointer not produced by a verified factory's export;
- callbacks registered with external libraries (llhttp's `on_body` itself is
  reached through llhttp's settings table, which stays external);
- dispatch of a slot whose designator is not a verified provider.

## 1. What exists and can be reused

| Existing | Reuse |
|---|---|
| The factory's `store_function` into flattened `fn` members (`designator N name`; cells `fn:N` at the export) | **The binding's origin.** At every factory export, each slot holds the designator of a named function. `MeetsEntry` already reads the export's cells. |
| Borrowed-provider layouts leave the callback table unmodelled (`base` is not a member of the consumer layout) | **Slot preservation.** A provider admitted over such a layout has no operation that can address the table, but this is not yet a theorem (§3, S2). |
| `borrowHolds` / `borrowedExit`: the record in its entry lifetime at every return | **Interface identity across calls.** The record's lifetime, not its child's, is the interface's. |
| L1 `closureAt`, `entryMatchesEntry`, `closureBinding` | **Argument-to-premise composition** at the call point, and its source binding. |
| Local calls (`ProviderAt`, `prepareProvider`, `instantiateProvider`, `local_call_covers_provider`) | **Contract application** at a call: entry check, then the provider's guaranteed outcomes. Dispatch adds only the resolution of the callee. |
| The fortified-copy structural identity checks (`sameShape`, `shape()`) | **Receiver identity at the call:** the callee base and the first argument are the same expression. |

## 2. Proposed semantics

**Interface binding (new state, history only).**

```
binding : AllocationName → Option (Nat → Option ProviderId)
```

The binding records, per record lifetime, the designator held by each slot
ordinal.

- **Established** at a verified factory's export: the export's `fn` cells,
  for the record's lifetime.
- **Ended** by the record's release, which ends its lifetime and therefore its
  binding.
- **Never established** by a store in a caller. A `store_function` outside the
  factory that constructed the record **invalidates** the record's binding, so
  every later dispatch through it is refused.

**`dispatch SLOT RECV ARGS… @line`** (a new caller-graph instruction). It is
admitted only when all of the following hold:

1. `RECV` holds the record's first-member pointer: the binding's root, live, in
   the lifetime the binding names.
2. The binding at `SLOT` designates a provider `P` present in the program's
   provider table (`interface_provider ID GRAPH-DIGEST`, bound by the source
   binding to the designator's function definition).
3. `P`'s receiver formal is bound to `RECV` itself, and its other formals to
   `ARGS`. Formal types must match (§4).
4. `P`'s entry premises hold at the call point, by the L1 check
   (`closureAt` with the caller as the producer state). Byte-source premises
   are composed from the caller's own declared premises: a caller's
   `source_region`, `source_disjoint` and `source_unshared` rows, or refused.
5. Afterwards the caller's state is havocked to `P`'s guaranteed outcomes: the
   record given back in its lifetime, the exit relations and prefix as facts
   over fresh symbols, and the result value for an `int` result. The
   distinction between `0` and `-1` reaches the caller's branch.

**Destruction.** Dispatch to a slot whose provider consumes the record (`P` is
consumed-record, like `buf_destroy`) ends the record's lifetime, and with it
the binding. Every later dispatch through `RECV` is then refused: no live
binding. This is the mechanical form of "no callback after `destroy`", but
**only within one verified caller**. Across callers it is a lifecycle
property (C2).

## 3. Lean soundness obligations

| Obligation | Statement |
|---|---|
| S1 binding origin | At a verified factory export, the binding's slots equal the export's `fn` cells, so each designates the named function. |
| S2 slot preservation | A borrowed provider over a layout that does not model the slot range preserves those bytes: every admitted effect writes only modelled members (a new lemma over `storeHistory` and friends). So the binding is unchanged across every L1 closure step. |
| S3 resolution | `dispatch` admits only when the binding at `SLOT` resolves to `P`, and `P`'s graph is the one the table names (digest). |
| S4 contract application | A dispatch's outcomes are exactly `P`'s checked outcomes, instantiated at the call. This is the local-call theorem with resolution inserted (`local_call_covers_provider` generalised). |
| S5 invalidation | After a `store_function` to the record outside its factory, or after its release, no `dispatch` through it is admitted. |
| S6 reallocation | `resize_child` and the install change the child's lifetime only. The binding is keyed by the record's lifetime, so it is unchanged (M3's `borrowHolds` keeps the record's identity). |
| S7 legacy | Programs without `dispatch` are judged exactly as before. Historical statements and axioms are unchanged, as in M3–M5. |

## 4. Native implementation

- **Kernel.**
  - `Op::Dispatch`, with operands receiver, slot ordinal, provider id and
    arguments.
  - A `binding` map per record incarnation.
  - The provider table.
  - An exact port of the Lean step.
  - Serializer and reader support for `dispatch` and `interface_provider`.
- **Lowering.** `E->f(E, a…)` and `E->vt.f(E, a…)` only. Requirements:
  - the callee is a `MemberExpr` naming a function-pointer member of the
    interface type;
  - the first argument is the same expression as the member base
    (`sameShape`, as for fortified `memcpy`);
  - no casts on the callee;
  - the result is used only as an `int` comparison operand or discarded.

  Everything else is refused.
- **Signature compatibility.** The slot's pointee type and the designated
  definition's type must be compatible (C11 6.7.6.3p15): the same return type,
  the same number of parameters, each pair compatible, and no variadics. A
  call through an incompatible type is undefined behaviour (C11 6.3.2.3p8), so
  it is refused, never assumed.

## 5. Independent correspondence

Both checkers bind each `dispatch` to its source call:

- the call site and its line;
- the slot member's declaration (the interface type's field, by id);
- the receiver expression, structurally equal to the member base;
- each argument to its formal;
- the provider table entry to the designator's function definition (the
  factory's `store_function` names the same `FunctionDecl`);
- signature compatibility, by the AST's canonical types.

Traces must be identical, as for M3–M5.

## 6. Adversarial controls (proposed)

- **A slot rewritten after the factory** (`r->base.on_data = other;` in any
  verified caller): refused (S5).
- **A different receiver:** `a->on_data(b, …)` refused; `a->on_data(a2, …)`
  with `a2` a copy refused unless provably the same slot value.
- **A cast:** `((int(*)(void*,…))r->on_data)(r, …)` refused.
- **An incompatible signature:** a definition taking `unsigned len`, or a
  variadic definition, refused.
- **Dispatch after `destroy`** in the same caller: refused (no live binding).
- **A record not from a verified factory** (a formal premised only as "any
  pointer"): unsupported.
- **A slot designating an unverified function:** unsupported.
- **Positive controls:**
  - dispatch of `on_data` across a successful reallocation;
  - repeated dispatch in a loop body, bounded by the existing CFG unrolling,
    whose closure is L1's;
  - `on_complete` then `destroy`.
- **Byte-source composition:** a caller without `source_region` for the
  argument is refused. A caller with it is accepted, and the premise appears
  as the caller's trust row.

## 7. The smallest actual production site for initial qualification

| Site | Shape | Assessment |
|---|---|---|
| `http1_parser_llhttp.c:157–167` `on_body` | `lp = p->data; req = lp->current_req; if (req->body_reader) if (req->body_reader->on_data(req->body_reader, at, len) < 0) return -1; return 0;` | **Recommended.** It is the append site itself. One null test, one dispatch, one `int` test. Its byte-source premises come from llhttp's `on_body` contract, as caller premises. It needs entry premises that are not dispatch: `p->data` is the parser's `LlhttpParser`, `lp->current_req` is a live request, and `req->body_reader` is null or a **bound reader interface**. The last of these is the lifecycle's to discharge (C1/C2), and stays a premise in L3. |
| `http_connection.c:613–617` `kl_http_request_body_complete` (no-connection branch) | `if (req->body_reader) req->body_reader->on_complete(req->body_reader);` | Smaller dispatch, but the function's other branch calls the unverified static `conn_body_complete`, so the function as a whole is unsupported. |
| `http_connection.c:553–557` `conn_body_error` | Two stores to `KlHttpConn` members (a bit-field), then `on_error` | The stores need `KlHttpConn`'s layout (nested structs, bit-fields); outside the record profile. |
| `http_connection.c:233–237` `conn_cleanup_body_reader` | `destroy`, then `body_reader = NULL` | The natural C1 site. It writes a member of the embedded request, and needs the connection's layout. Second phase. |

**Recommendation.**

1. Qualify `dispatch` on fixtures (§6).
2. Then `on_body`, under explicit premises for `p->data`, `current_req` and
   the reader binding.

That would close F7 for that site (the call reaches `buf_on_data` with the
exported receiver), and nothing beyond it.

## 8. Missing capabilities beyond L3 (reported; not proposed)

- **Interface bindings stored in non-record memory.** `req->body_reader` is a
  field of `KlHttpRequest`, inside `KlHttpConn`. L3 takes "this field holds a
  bound interface or NULL" as an entry premise. Discharging it needs a
  connection-level invariant: the C1/C2 lifecycle.
- **Callbacks through external libraries' tables.** llhttp's settings
  (`on_body`) are external; they are not dispatch through a verified factory.
- **Concurrency.** Single-threaded dispatch is premised, as in L1 §7.
