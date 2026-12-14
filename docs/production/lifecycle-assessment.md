# Keel buffered reader: obligation inventory after M5, and a lifecycle proposal

Status: **read-only proposal (2026-12-12).** Keel `ee63966`. **Update: L1 is implemented for review**
([../contract-closure.md](../contract-closure.md)). The L3 proposal is
[l3-dispatch-proposal.md](l3-dispatch-proposal.md); the C1–C3 ordering assessment is
[lifecycle-ordering-assessment.md](lifecycle-ordering-assessment.md). The inventory below is unchanged by L1.
The 19 obligations are those of [http-body-reader-buffer.md](http-body-reader-buffer.md),
as tracked in [buffer-reader-lifecycle-assessment.md](buffer-reader-lifecycle-assessment.md).

## 1. Obligation inventory (19)

| Ob. | Meaning (abridged) | After M5 | How |
|---|---|---|---|
| X1 | data released at most once, with `cap`, same instance | Discharged | `buf_destroy` receipt |
| X2 | record released with its size, same instance | Discharged | `buf_destroy` receipt |
| X3 | no field read after the record's release | Discharged | `buf_destroy` receipt |
| F2–F6 | factory: null results, ownership, extent, designation, export | Discharged | factory receipt (alignment contract) |
| F1 | the allocator passes `kl_allocator_ops_valid` | Partial | The query is explored and dominates acquisition; allocator compliance is a trusted premise |
| F7 | the vtable names the functions callers rely on | Partial | Designators stored by the factory. One dispatch site, `on_body` (`http1_parser_llhttp.c:157–167`), verified under explicit premises (L3d, [l3-dispatch.md](l3-dispatch.md)); the slot's binding is an imported premise there, and no other dispatch site is covered |
| D1 | no `size_t` wrap | **Discharged** (M2c, M2d; `buf_on_data`) | Checked arithmetic in the production receipt |
| D2 | resize request positive, old size `cap` | **Discharged** (M3) | `resize_child` admission: `OLD` is exactly the captured extent; `NEW ≥ 1` entailed |
| D3 | resize failure preserves `data`, `cap`, `len` and the invariant | **Discharged** (M3, M4) | Failure edge unchanged; prefix evidence preserved |
| D4 | success retires the old buffer, installs the new one, updates `cap`; no observable broken state | **Discharged** (M3) | Pending replacement, window, discharge; no return while pending |
| D5 | copy inside `[0, cap)`; readable source; no overlap | **Discharged under explicit trusted caller premises** (M5) | Bounds, source length, authority and no gap are mechanical. Source readability, initialization, lifetime, non-overlap and non-interference are caller premises. |
| D6 | `len' ≤ cap` after the copy; the invariant at every return | **Discharged** (M4, M5) | Exit relations and the initialized prefix, checked at every return |
| C1 | each factory success destroyed exactly once on every connection path | Open | Needs the connection lifecycle (§3) |
| C2 | no callback after `destroy` | Open | Needs dispatch and ordering (§3) |
| C3 | no body view outlives the reader | Open | Needs view lifetime against the connection (§3) |

**Totals:**
- **14 discharged:** X1–X3, F2–F6 and D1–D6. D5 is discharged under explicit trusted caller premises.
- **2 partial:** F1, F7.
- **3 open:** C1–C3.

**Kinds of evidence, kept distinct:**
- **Verified providers (5):** `buf_destroy`, the factory, `buf_on_complete`, `buf_on_error`, `buf_on_data`.
- **Production-function receipts (8):** see [../qualification.md](../qualification.md).
- **Qualification checks:** runner counts; production-function checks stay at 6.
- **Compositions (1):** source-bound factory to `buf_destroy`, under explicit trusted premises.
- **Dispatch sites (1):** `on_body`, unmodified, both routes, under explicit premises (access path, nullable root, imported interface, permission, non-interference, temporal authority); conditional on the buffered-reader interface or NULL. F7 progress for this site only; F7 stays partial and C1–C3 stay open.
- **Complete lifecycles:** none.

## 2. The actual lifecycle at `ee63966`

| Transition | Site | Through |
|---|---|---|
| Create | `http_connection.c:1077–1079` | `c->route->body_reader(...)`, the route's factory pointer |
| Ops check | `http_connection.c:305–311` | every required op present (not that each is correct) |
| Data | `http1_parser_llhttp.c:163` (llhttp body callback); `http1_chunked.c:138` (chunked decoder) | `reader->on_data(reader, at, len)`; `(reader, data + i, forward)` |
| Complete | `http_connection.c:616`, `636` | `on_complete` |
| Error | `http_connection.c:556`, `2397` | `on_error` |
| Destroy | `http_connection.c:235` | `destroy` |

Every transition is an **indirect call through the reader's vtable**. The
source bytes come from **llhttp's parser buffer**, or from the chunked
decoder's input, inside Keel's connection read buffer.

## 3. What composition can discharge, and what it cannot

### L1. Contract closure between the reader's own functions (bounded; existing capabilities)

This is a mechanical check that each function's guaranteed exit state
satisfies the next function's entry premises. It uses the existing
composition machinery (`compose`, composition correspondence) and compares
contracts; it adds no new semantics.

| Edge | Obligation |
|---|---|
| factory → first `on_data` | The factory's exit record (live data child of `cap ≥ 1` bytes, `len = 0`, `max_size`, descriptor, alignment) establishes E1–E10 and the entry relations. `len = 0` makes the initialized-prefix premise trivial. |
| `on_data` → `on_data` (repeated) | **Exit ⇒ entry closure.** `buf_on_data`'s exit guarantees must imply its own entry premises: the receiver invariant (same record lifetime, live child from the instance, related to `cap`), `len ≤ cap`, `max_size > 0 ⇒ len ≤ max_size`, and the first `len` bytes initialized. All are among the M4/M5 exit obligations, so closure is a contract-level implication. One gap needs a precise answer: an `on_data` returning `-1` after a failed reallocation leaves the old child, and its exit obligations hold too. |
| `on_data`* → `on_complete` / `on_error` | Both are `(void)self` shared borrowed providers. Their entry premises follow from the closure. |
| any → `destroy` | `buf_destroy`'s entry premises (E1–E7) follow from the closure, through the same record and child relation. |

This would **discharge E1–E10 internally**, for the reader's own call
sequence, from the factory's mechanically established exit. It would not
discharge them for Keel's actual call sites.

**A synthetic sequential driver** (factory; `on_data` any number of times;
`on_complete` or `on_error`; `destroy`) can then be verified as a composition.
That is composition evidence, distinct from production call-sequence
verification.

### L2. The byte-source premises at the actual call sites (external)

- **Region, initialization and lifetime of `(at, len)`.** These are properties
  of llhttp's callback contract, and of Keel's read buffer while the parser
  runs. llhttp is an external C library and is not verified here. These remain
  **external contracts**: llhttp's documented `on_body` guarantee, and Keel's
  buffer ownership, stated as premise rows with provenance.
- **Non-overlap with the reader's record and child.** This holds if the
  connection read buffer and the reader's allocations are distinct
  allocations. Keel's allocation sites could establish it by
  allocation-provenance reasoning across `http_connection.c`, which is not
  currently in scope. **It remains a trusted premise** until whole-connection
  allocation tracking exists.
- **Non-interference.** No write to the parser buffer during `on_data`:
  single-threaded dispatch within one connection's event. This is an external
  premise about Keel's event loop.

### L3. Dispatch, ordering and exactly-once (missing capabilities)

| Obligation | Missing capability | Production obligation that requires it |
|---|---|---|
| F7, receiver identity | **Indirect-call dispatch.** A call through a vtable slot reaches the designator the factory stored, the slot is never rewritten, and `self` is the reader the factory exported. Today `fn` members are stored designators only: no load, call or dispatch. | `http_connection.c:1079` and every `reader->op(reader, …)` call |
| C1 (exactly-once destroy) | **Connection state-machine verification** across Keel's event-driven paths: request end, error, timeout, close | `http_connection.c:235` on every path that created a reader |
| C2 (no callback after destroy) | Dispatch plus **ordering across asynchronous events** | `http_connection.c:235` against `:556`, `:616`, `:636`, `:2397` and the parser callbacks |
| C3 (no view outlives the reader) | View lifetime across calls and events | body views handed to handlers (`http_connection.c:1335`) |

These are not reachable by reusing the existing verifier. **Indirect-call
dispatch** is the first missing semantic capability; per your instruction it
is reported here, not implemented. C1–C3 additionally need an event-ordering
model. Keel's own TLA+ models of connection and completion lifecycles
(`verification/tla`) are candidate **external evidence** for C1–C2, to be
cited as such and not re-proved.

## 4. Proposed sequence (for review)

1. **L1 contract closure** (no new semantics): factory → `on_data` →
   `on_data` → `on_complete`/`on_error` → `destroy`, as mechanical contract
   implications plus composition correspondence.

   Outcome: E1–E10 discharged for the reader's own sequence; a verified
   synthetic sequential driver.
2. **L2 external premise rows** for the actual call sites: llhttp's `on_body`
   region and lifetime, Keel's read-buffer ownership, single-threaded dispatch.
   Each with provenance; none claimed as established.
3. **Decision point: dispatch (L3).** A bounded indirect-call capability, if
   approved:
   - vtable slot immutability after the factory;
   - the call reaches the stored designator;
   - receiver identity.

   This is the exact capability needed to connect Keel's
   `reader->on_data(reader, …)` to the verified provider.
4. **C1–C3** remain open unless an event-ordering model is approved, or
   Keel's TLA+ evidence is accepted as an external premise.

**Deferred usability improvement (recorded):** the missing source-premise
diagnostics. A copy whose source lacks `disjoint` or `unshared` is refused as
"operation outside an exclusive receiver's authority", rather than naming the
missing premise.
