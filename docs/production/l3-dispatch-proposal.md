# L3 proposal: bounded indirect dispatch through factory-established interfaces

Status: **proposal, revised for the final design review (2026-12-12);
implemented as L3a–L3d under the revised authorization — see
[l3-dispatch.md](l3-dispatch.md) for what was built and qualified.** Keel `ee63966`.

Indirect dispatch is approved in principle as a necessary capability. This
document is the implementation proposal for review. It builds on L1
([../contract-closure.md](../contract-closure.md)).

## 0. Scope and three identities

**In scope:** a call `E->slot(E, args…)`, where `E` designates the exported
first member of a record whose function-pointer slots were bound by a verified
factory and have not been invalidated since. The call is checked as a call to
the verified provider the slot is bound to, through that provider's contract,
and nothing else.

**Excluded:**

- general function-pointer analysis;
- points-to reasoning;
- whole-program alias analysis;
- calls through a pointer that is not the receiver's own slot;
- function pointers loaded into locals;
- callbacks registered with external libraries (llhttp's settings table stays
  external);
- slots bound to unverified functions.

Three identities are kept separate throughout. They are established by
different means and fail independently.

| Identity | Question | Established by | Not established by |
|---|---|---|---|
| **Target identity** | Which function does the call reach? | The binding of slot `k` in the record lifetime the receiver holds (§2). The factory stored a designator; the source binding ties it to one `FunctionDecl`. | The function-pointer *value*. Equal values in two records are not an identity of anything. |
| **Receiver identity** | Which record does the call act on? | The live allocation the caller holds at `E`, by its lifetime name (`AllocationName`, natively the incarnation). It is the same expression as the callee's base and the provider's receiver formal. | The pointer's numeric value, a copy's equality, or the slot's contents |
| **Lifecycle dispatch authority** | May this call happen now? | **Resource part (L3):** the binding is live (the record is live and not invalidated), and the caller holds the permission the provider's mode needs. **Protocol part (not L3):** for example, no `on_data` after `on_complete`, and no callback after `destroy` in *another* caller. That is C1/C2. | Anything L3 checks inside one verified caller |

## 1. What exists and can be reused

| Existing | Reuse |
|---|---|
| The factory's `store_function` into flattened `fn` members (`designator N name`; cells `fn:N` at the export) | **The binding's origin:** the export's cells name each slot's designator |
| `AllocationName` (Lean) and incarnations (native), which name record lifetimes; `borrowHolds` keeps the record in its entry lifetime at every return | **Interface identity:** keyed by the record's lifetime |
| M3's resize semantics: a replacement is a new *child* lifetime; the record's lifetime is unchanged | **Child reallocation preserves the interface** (§5) |
| `retire` / `afterEffect .destroy`, which end a lifetime | **Destruction invalidates the interface** (§5) |
| L1: `closureAt`, `entryMatchesEntry`, `closureBinding` | **Argument-to-premise composition** at the call point, and its source binding |
| Local calls: `ProviderAt`, `prepareProvider`, `instantiateProvider`, `local_call_covers_provider` | **Contract application** at a call. Dispatch adds only resolution through the binding. |
| `sameShape` / `shape()` (the fortified-copy review) | **Receiver identity at the source:** the callee base and the first argument are one expression |

## 2. Interface identity and factory-established bindings

**Representation (history only, no new store binding):**

```
interfaces : AllocationName → Option Interface
structure Interface where
  factory  : ProviderId                     -- the verified factory that established it
  table    : Nat × Nat                      -- byte range of the slot table in the record (offset, size)
  slots    : List (Nat × ProviderId)        -- slot ordinal ↦ verified provider (designator resolved)
```

**Established.** At a verified factory's `export_record`, and only there, the
record's lifetime name gets `interfaces name = some ⟨factory, table, slots⟩`.
The slots come from the export state's `fn` cells. Each designator resolves,
through the program's provider table (`interface_provider ID NAME DIGEST`), to
a verified provider graph. The source binding ties `NAME` to the `FunctionDecl`
the factory's `store_function` designates.

**Keyed by the record lifetime, never by a pointer value.** Two live records
with identical function-pointer values have two distinct `AllocationName`s and
two distinct entries. A dispatch resolves only the entry of the lifetime its
receiver holds. Invalidating one record's entry leaves the other's intact, and
using one record's entry for the other is impossible by construction: the
lookup key is the receiver's own lifetime. Equal designators lead to the same
*target* and a different *receiver*. The provider's contract is instantiated
on the receiver's own record, child and scalars.

## 3. Receiver lifetime and identity

`dispatch` requires, at the call point:

1. **A live receiver.** The caller's slot for `E` holds an owner, or a loan of
   the right mode, of a live allocation `a` (`live a = some r`).
2. **An interface.** `interfaces r.identity = some I`.
3. **The first argument is the receiver.** It is the same slot, `E`. The
   lowering admits only `E->f(E, …)` (§7).

A copy of `E` is a value, not a permission. Calling through it is admitted only
if the caller holds a permission bound to the same allocation, as for every
record operation today. A stale copy kept after destruction holds no
permission, so it is refused.

## 4. Slot immutability and alias restrictions

Immutability is **not** inferred from the factory's initialization. It is
maintained, and checked, in three ways.

- **Inside every verified program, a mechanical theorem (S2).** An admitted
  effect over a layout that does not model the slot table writes no byte of
  it. Every borrowed provider's layout leaves the table unmodelled (`base` is
  not a member). So no verified provider can change a slot, and every L1
  closure step preserves `interfaces`.
- **Inside verified programs that do model the slots, invalidation (S5).** Any
  `store_function`, store or byte write that reaches the table of a record
  with an interface sets `interfaces name = none`. This applies outside the
  factory that established it, and to a second store inside it after the
  export. A later dispatch through that record is refused. No write is
  "assumed harmless".
- **Outside verified programs, an external premise.** Unverified code holding
  the record could write a slot. This is already inside the standing premise
  "no external interference with tracked allocations", and at a production
  site it is stated as part of that site's interface premise (§9, P3). It is
  never discharged by L3.

**Alias restrictions (lowering and semantics):**

- the callee must be a member access on the receiver expression itself, not a
  function pointer held in a local, parameter, array or another record;
- no cast on the callee or on the receiver argument;
- no `&E->f` taken anywhere in the verified program (an escaping slot address
  is refused);
- the table's member type must be the interface type's own function-pointer
  member, by field id.

## 5. Child reallocation and destruction

- **Child reallocation preserves interface identity (S6).**
  - `resize_child` creates the child's replacement as a new child lifetime
    (`created k`), installs it in the record and re-relates the extent member.
  - The record's own lifetime name does not change: `borrowHolds` requires
    `live.identity = entry.identity` at every return.
  - The interface is keyed by the record's lifetime and the table lies in the
    record, not the child. So `interfaces` is unchanged by `resize_child`, by
    the install, by `copy_bytes` and by every store to modelled members.
- **Destruction invalidates it (S5).**
  - A consumed-record provider (`buf_destroy`) releases the record, which ends
    its lifetime (`retire`), and `retire` clears `interfaces` for that name.
    Within the caller, the receiver's slot is consumed, so no permission
    remains for a later dispatch.
  - A later allocation that happens to reuse the address has a fresh lifetime
    name and no interface unless a verified factory establishes one.
  - This gives "no dispatch after destroy" **within one verified caller**.
    Across callers it is lifecycle dispatch authority (C2), not L3.

## 6. Function signature compatibility, and indirect-call semantics

**Signature compatibility.** The slot's pointee type and the bound
definition's type must be compatible (C11 6.7.6.3p15): the same return type,
the same parameter count, each pair compatible after adjustment, no
variadics, and no unprototyped declarations. A call through an incompatible
function type is undefined (C11 6.3.2.3p8), so it is refused, never assumed.
The check uses Clang's canonical types in both checkers (§8).

**`dispatch SLOT RECV ARGS… @line`** (a caller-graph instruction) is admitted
only when all of the following hold:

1. §3 holds, so `I = interfaces r.identity`.
2. `SLOT` lies in `I.table`, and `I.slots` binds it to `P`.
3. The caller's permission matches `P`'s receiver mode:
   - exclusive: owned, or an exclusive loan with nothing else outstanding;
   - shared: at least a shared loan;
   - consumed: owned, transferred.
4. Argument-to-premise composition (below) holds at the call point.
5. Afterwards the caller's state is `P`'s checked outcomes, instantiated at the
   call (S4):
   - for a borrowed `P`: the record given back in its lifetime, its interface
     unchanged (S2), and the exit relations and prefix as facts over fresh
     symbols;
   - for an `int` result: the returned value, so `0` and `-1` reach the
     caller's branch distinctly;
   - for a consumed `P`: the record's lifetime and its interface ended.

**Argument-to-provider-premise composition** (L1's check, at the call point):

- **The receiver formal** is `RECV`. `P`'s E1–E7 are checked on the caller's
  state for that record by `entryMatchesEntry` and the structural part of the
  borrowed-return check. E8–E10 are checked by `closureAt`, with the caller as
  the producer state.
- **A `size` formal** is the caller's operand row.
- **A `byte_source` formal** has its region length, `disjoint` and `unshared`
  premises discharged from the **caller's own declared premises** for that
  argument: the caller's `source_region`, `source_disjoint` and
  `source_unshared` rows, with `n ≤ L` entailed by the caller's facts. If the
  caller has no such premise, the call is refused. The premise then appears
  as the caller's trust row, never as established.

## 7. Lean soundness obligations

| Obligation | Statement |
|---|---|
| S1 binding origin | At a verified factory export, `interfaces` of the record's lifetime has slots equal to the export's `fn` cells, each resolved to its named provider. Nothing else establishes an interface. |
| S2 slot preservation | An admitted effect over a layout that does not model the table range writes no byte of it. So every borrowed provider, and every L1 closure step, leaves `interfaces` unchanged. |
| S3 resolution and target identity | `dispatch` admits only when `interfaces` of the receiver's own lifetime binds `SLOT` to `P`, and `P`'s graph has the table's digest. Distinct lifetimes never share an entry. |
| S4 contract application | A dispatch's outcomes are exactly `P`'s checked outcomes instantiated at the call: the local-call theorem (`local_call_covers_provider`) with resolution inserted. |
| S5 invalidation | Any write reaching a bound table, outside its establishing export, clears the entry. A release of the record clears it. After either, no `dispatch` through that lifetime is admitted. |
| S6 reallocation | `resize_child`, the install, `copy_bytes` and modelled-member stores leave the record's lifetime name and its `interfaces` entry unchanged. |
| S7 legacy | Programs without `dispatch` or `interface_provider` are judged exactly as before. Historical statements and axioms are unchanged, as in M3, M4, M5 and L1. |

## 8. Native implementation, lowering and both correspondence checkers

**Native kernel (boundary: an exact port, no new analysis):**

- `Op::Dispatch` (receiver slot, slot ordinal, provider id, arguments);
- per-incarnation `interfaces`;
- the provider table;
- establishment at `ExportRecord`, invalidation at table writes and releases,
  resolution, and contract application by the existing local-call path;
- serializer and reader support for `dispatch` and `interface_provider`;
- Lean `canonState` extended with `interfaces` for the per-state differential.

**Lowering (`lowering.hpp`):** only `E->f(E, a…)` and `E->vt.f(E, a…)`, where:

- `f` is a function-pointer field of the interface type, by field id;
- the first argument is `sameShape` with the member base;
- there are no casts;
- the result is discarded or used as an `int` comparison operand.

Everything else involving a function pointer stays unsupported.

**Correspondence, Python (`allocator_correspondence.py`) and native
(`correspondence.cpp`).** Each `dispatch` is bound to:

- its call site and line;
- the slot member's declaration (field id);
- the receiver expression's structural identity with the member base;
- each argument to its formal;
- each `interface_provider` to the `FunctionDecl` the factory's
  `store_function` designates;
- signature compatibility by canonical types.

Traces must be identical in the two checkers. The L1 closure binding is
extended with the interface type, the table's byte range and the factory's
identity.

## 9. Adversarial controls

- **Two live records with identical function pointers:** one's slot is
  rewritten in a verified caller, so a dispatch through it is refused, while a
  dispatch through the other is admitted (S3, S5).
- **A slot written after the export**, inside the factory or elsewhere:
  refused (S5).
- **A different receiver:** `a->on_data(b, …)` is refused.
- **A function pointer** held in a local, array or another record: refused.
- **`&r->base.on_data` taken anywhere:** refused.
- **A cast** on the callee or the receiver: refused.
- **An incompatible signature:** `unsigned len`, a variadic definition, or an
  unprototyped declaration is refused.
- **Dispatch after `destroy`** in the same caller: refused. So is a dispatch
  through a stale copy of the pointer.
- **A record from no verified factory**, a formal premised only as "any
  pointer": unsupported.
- **A slot bound to an unverified function:** unsupported.
- **An exclusive provider dispatched under a shared loan:** refused.
- **A byte-source argument without the caller's `source_region`:** refused.
- **Positive controls:**
  - `on_data` across a successful reallocation, with the interface unchanged;
  - repeated `on_data`, whose closure is L1's;
  - `on_complete` then `destroy`;
  - `on_data` returning `-1`, with the caller's `< 0` branch taken.

## 10. The exact first production dispatch site

**`http1_parser_llhttp.c:157–167`, `on_body`, dispatch at line 163,** Keel
`ee63966`:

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

It is the append site itself: one null test, one dispatch of `on_data` (bound
to `buf_on_data`), and one `int` test. The call is admitted by `dispatch`.
**Three external premises remain at this site,** stated as entry premises of
`on_body` with provenance. L3 does not discharge them.

- **P1.** `p->data` designates the connection's `LlhttpParser`, live for the
  call. This is Keel's parser set-up: llhttp stores the user's `data`
  pointer.
- **P2.** `lp->current_req` designates a live `KlHttpRequest` for the call.
  This is Keel's parser and connection state.
- **P3.** `req->body_reader` is NULL, or the first member of a live record
  whose interface was established by the verified factory (the buffered
  reader's) and not invalidated. This covers lifecycle dispatch authority and
  unverified writers.
  - Keel installs it at `http_connection.c:1092` after the ops check, and
    clears it after `destroy` at `:236`.
  - Discharging P3 needs the connection-level invariant (C1/C2). It stays a
    premise.

The byte-source premises for `(at, len)` (llhttp's `on_body` contract, L2) are
separate. They are the caller's declared premises, composed into
`buf_on_data`'s by §6, and stated as `on_body`'s trust rows.

Discharged at this site, if qualified:

- **Target identity:** the call reaches `buf_on_data`.
- **Receiver identity:** `self` is the bound record.
- **The resource part of dispatch authority.**
- **F7 for this site,** and nothing beyond it.

## 11. Not proposed (reported)

- Discharging P1–P3: the connection-level invariant over `KlHttpConn` and
  `KlHttpRequest`, which is lifecycle (C1/C2).
- Callbacks through external libraries' tables.
- Concurrency. Single-threaded dispatch stays a premise (L1 §7).
- Any lifecycle or event-ordering semantics. These are deferred until
  dispatch is reviewed and qualified.
