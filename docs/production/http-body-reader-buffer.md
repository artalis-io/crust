# Production target assessment: Keel `http_body_reader_buffer`

Status: assessment only. Nothing described here is implemented. The verifier
is frozen at `4ad0c7c`. Keel is pinned at
`10fad338355998829987d9dd51244799fd4ef087` and is not modified.

## Target

`src/protocols/http/http_body_reader_buffer.c` has 82 lines and five
functions. It accumulates an HTTP request body into a growable buffer owned
by a heap record. The record is reached through an embedded vtable header.

| Function | Lines | Resource behaviour |
|---|---|---|
| `kl_http_body_reader_buffer` (factory) | 55–82 | Validates the allocator. Allocates the record (`sizeof(KlHttpBufReader)`) and then the data buffer (`init_cap`, a minimum of 1024 and `max_size`). On data-allocation failure it releases the record. Stores four function pointers, the allocator, `len`, `cap` and `max_size`. Exports `&br->base`. |
| `buf_on_data` | 8–35 | Checks `max_size`. Grows with `kl_realloc(alloc, data, cap, new_cap)`, keeping the old buffer on failure. Copies `len` bytes with `memcpy(data + len, src, len)`. Updates `len`. |
| `buf_destroy` | 45–50 | Releases `data` with size `cap` if it is non-null, then releases the record with `sizeof`. |
| `buf_on_complete`, `buf_on_error` | 37–43 | No effect. |

The caller is `src/protocols/http/http_connection.c`. It creates the reader
through the route's factory pointer (`:878`) and validates the vtable
(`:884`). It feeds chunks and signals completion or error. It destroys the
reader through `destroy` (`:222`, `:888`).

## Current outcome

Every selected definition is refused with `unsupported`. No safety judgment
is made.

| Probe | Refusal |
|---|---|
| Factory, `buf_destroy` with an overlay contract | `CR851` contract declaration binding failed |
| `buf_destroy`, projecting the owned member | `CR851` unresolved owned member on `self` |
| `buf_on_data` | Translation unit not admitted: `string.h` is outside the admitted system headers |
| Minimal record with an allocator field (`r->alloc = a`) | `CR851` unsupported destination place |
| `kl_malloc(a, sizeof(Rec))` | `CR851` allocation request requires a positive literal extent |
| `kl_malloc(a, n)` with a runtime `n` | `CR851` contract declaration binding failed |

The probes were run with the frozen driver during the target inventory. They
are recorded in the inventory notes, not in this repository.

## Proof obligations

These are the obligations that a complete sequential lifecycle verdict would
have to discharge, grouped by function.

**Factory**

- F1. The allocator passes `kl_allocator_ops_valid`, so the dispatch
  preconditions of `kl_malloc`/`kl_realloc`/`kl_free` hold for the record's
  lifetime.
- F2. A null record result returns null and leaks nothing.
- F3. A null data result releases the record exactly once, with the same
  allocator instance and size, and returns null.
- F4. On success, the record owns the data buffer. The extent of `data`
  equals `cap`, `len = 0 ≤ cap` and `0 < cap`.
- F5. The stored allocator designates the instance that produced both
  allocations.
- F6. The exported `&br->base` carries ownership of the whole record. This
  requires the first-member projection to be a bijection with the record.
- F7. The vtable fields name the three functions whose contracts the caller
  relies on.

**`buf_on_data`** (requires exclusive access to a live record satisfying the
F4 and F5 invariant)

- D1. Every reachable `size_t` expression is free of wrap: `max_size - len`,
  `cap - len`, `len + len_in`, `cap * 2` and `len += len_in`. The guards make
  each one safe, but this must be proved from the path conditions.
- D2. Resize request: `new_cap ≥ len + len_in > 0`, and the request uses the
  current extent `cap` as its old size.
- D3. Resize failure preserves `data`, `cap` and `len` and the ownership
  invariant, and returns -1.
- D4. Resize success retires the old buffer. The new buffer is installed
  before any use, and `cap` is updated to the new extent.
- D5. Copy destination window: `[len, len + len_in)` is inside `[0, cap)` of
  the live owned buffer. The source window `[0, len_in)` is readable for the
  caller's borrowed `data`, and the two windows do not overlap.
- D6. After the copy, `len' = len + len_in ≤ cap`, and the invariant is
  restored on every return. The `max_size` reject path leaves the record
  unchanged.

**`buf_destroy`** (consumes the record)

- X1. The data buffer is released at most once, with size `cap` and the
  stored instance. A null `data` is not reachable under the invariant.
- X2. The record is released with `sizeof(KlHttpBufReader)` and the same
  instance, after the data.
- X3. No field is read after the record is released.

**Caller and lifecycle**

- C1. Each factory success is eventually destroyed exactly once on every
  connection path: success, error, reject, pool teardown, and an invalid
  vtable.
- C2. No `on_data`, `on_complete` or `on_error` call follows `destroy`.
- C3. A body view handed to the application does not outlive the reader.

## Capability matrix

| Obligation | Kernel | Lean replay | Source pipeline (`crust-contracts`) | Gap |
|---|---|---|---|---|
| Allocator-instance designation, sized release (F3, F5, X1, X2) | yes | yes | yes, for literal sizes, locals and allocator parameters | Allocator stored in a record field. `sizeof` extents. |
| Nullable creation with failure cleanup (F2, F3) | yes | yes | yes, literal sizes | `sizeof` and symbolic extents |
| Record owning a child with an extent relation (F4, D6) | yes: aggregate packages, `extent_relation` | yes: `close_restores_extents`, `drop_discharges` | no: CR851 on owned member projection and field destinations | Owned-field places and record invariants at the source level |
| Failure-preserving resize (D2–D4) | yes: `try_replace`, `resize_outcomes` | yes: `failure_preserves_storage`, `success_retires_old`, `byte_resize_at_reused_address` | not through allocator instances (README: restricted or experimental) | A resize row in the allocator-instance contract |
| Target `size_t` arithmetic under path conditions (D1, D2) | yes | yes: `verified_finite_prefixes`, `original_prefix_safe` | partial: typed arithmetic is admitted for literal and provider sites | Runtime operands loaded from record fields |
| Copy into an owned buffer window (D5) | partial: bounded views and byte windows | yes for windows: `windowAllowed_no_overlap`, `separate_no_common_byte` | no: `string.h` and `memcpy` are not admitted | A `memcpy` contract over a destination window and a borrowed source |
| First-member export and vtable (F6, F7) | native only: first-member interface instructions | no: not in the ResourceCFG profile | no | Projection and dispatch semantics |
| Lifecycle discharge in the caller (C1–C3) | no: callback retention and asynchronous retirement are design proposals | no | no | Planned research; outside the first qualification |

## Dependency graph

```text
 field-resident allocator place ──┐
 sizeof / symbolic extents ───────┼──> sized nullable creation in a record ──> factory (F1–F5)
 owned-field source places ───────┘                    │
                                                       ├──> record invariant (data ↔ cap, len ≤ cap)
 field-loaded size_t arithmetic ───────────────────────┤
 instance-bound resize contract ───────────────────────┼──> buf_on_data growth (D1–D4)
 memcpy window contract + string.h admission ──────────┴──> buf_on_data copy (D5, D6)
 record invariant + sized release ─────────────────────────> buf_destroy (X1–X3)
 first-member projection, vtable ──────────────────────────> export (F6, F7)     [deferred]
 callback retention / dispatch ────────────────────────────> caller lifecycle (C1–C3) [deferred]
```

The first qualification invokes the providers directly. F6, F7 and C1–C3 are
recorded limitations.

## Trust boundaries

**Resize (`kl_realloc`)**

- **Trusted:** `kl_realloc` dispatches to `a->realloc(a->ctx, ...)` of the
  designated instance (`src/allocator.c:22`, already cited for allocator
  instances).
- **Trusted, about the allocator implementation:** it returns either null,
  with the old block intact and still owned, or a fresh block of at least
  `new_size` bytes whose first `min(old, new)` bytes equal the old contents,
  with the old block retired. The default allocator inherits this from C
  `realloc` (`src/allocator_default_stdlib.c:17`). For a user allocator it is
  part of the `KlAllocator` contract, which Keel documents only as "Resize
  allocation".
- **Trusted, about the caller:** the `old_size` passed equals the block's
  true extent. The record invariant `cap = extent(data)` makes this
  checkable rather than assumed.
- **Checked:** the request is positive and representable. Both outcomes
  preserve ownership. Nothing reads the old pointer after success.

**Copy (`memcpy`)**

- **Trusted:** `memcpy` writes exactly `n` bytes at the destination and
  reads `n` from the source.
- **Checked:** window containment and non-overlap. The destination is
  exclusively owned. The source is a live borrowed view of at least `n`
  bytes. The source borrow is a caller premise from `on_data`'s contract,
  because the connection's chunk buffer is outside the first qualification.
- **Not claimed:** initialization or content of the copied bytes beyond the
  byte count.

## Cross-project applicability

The same capabilities recur, with a growable buffer that has a recorded
capacity, failure-preserving reallocation and an append copy:

- **bitnet.c:** the `bn_alloc.h` instance interface, already qualified for
  Stage B.
- **Hull:** byte buffers.
- **OTTO:** trace buffers in `shared/src/sh_trace.c`.

Each of the gaps above is general:

- field-resident allocators;
- `sizeof` extents;
- owned-field places;
- the resize row;
- the `memcpy` window.

None of them names Keel. Recurrence in each project has to be confirmed by
an inventory like this one before an extension is accepted. That has not
been done yet.

## Proposed first increment (not implemented)

**`sizeof` and field-loaded size operands as allocation extents, in the
source pipeline.**

`kl_malloc(a, sizeof(T))` and `kl_free(a, p, sizeof(T))` lower to the same
positive literal extent the pipeline already admits. Clang supplies the value
under the recorded target, and the receipt records it. The following stay
refused:

- runtime sizes, except a size loaded from a field bound by a declared
  extent relation;
- field-resident allocators;
- resize and copy.

Why this increment:

- It is the narrowest gap on the critical path.
- It reuses qualified semantics: allocator instances, literal sized creation
  and release, and the extent judgment. It needs no new formal primitive.
- It is observable on an unmodified production body: the record allocation
  and release in the factory and `buf_destroy`.
- It applies to every project that allocates records by `sizeof`.

Qualification would need:

- the probe `kl_malloc(a, sizeof(Rec))` moving from CR851 to verified with
  trust;
- adversarial fixtures that release with a mismatched `sizeof`, use the
  wrong instance, or use a type whose size differs across target profiles;
- Lean replay unchanged.

It does not by itself verify any function of the target.

## Adoption metrics baseline

| Metric | Baseline (frozen verifier) |
|---|---|
| Target functions verified (general pipeline) | 0 of 5 (3 with resource effects) |
| Obligations discharged | 0 of 19 (F1–F7, D1–D6, X1–X3, C1–C3) |
| Source adaptation (lines changed in Keel) | 0. Required to stay 0. |
| Contract and annotation burden | 0 lines committed. Probe overlays are not counted. |
| Verification time | not applicable (refused before replay) |
| Explicit external trust items | `kl_malloc`/`kl_realloc`/`kl_free` dispatch, allocator `realloc` contract, `memcpy` (expected, none yet exercised) |
| Native performance | unchanged by construction. Verification adds no runtime code. |
| Native behavioural tests covering the target | 7 `UTEST(buf, …)` cases in `tests/protocols/http/test_http_body_reader.c`, plus integration tests. No allocation-failure injection for resize. |
| Production evidence classes overall | production functions 3, production-interface callers 2, production lifecycles 0 |

## Reassessment after the `sizeof(T)` extension (2026-12-03)

The assessment above is preserved as written. This section reruns the target
after the single authorized extension,
[`sizeof(T)` allocation extents](../sizeof-extents.md). The comparison used
the frozen driver and the extended driver, with the same Keel revision, the
same overlay contracts and the macOS SDK headers.

### Results on the unmodified functions

| Function (contract form) | Frozen | Extended | First refusal |
|---|---|---|---|
| `kl_http_body_reader_buffer` (descriptor caller) | unsupported | unsupported | `CR851` contract declaration binding failed |
| `buf_destroy` (descriptor caller) | unsupported | unsupported | `CR851` contract declaration binding failed |
| `buf_destroy` (owned member `data`) | unsupported | unsupported | `CR851` unresolved owned member on `self` |
| `buf_on_data` (exclusive, owned `data`) | unsupported | unsupported | unsupported projected resource effects |
| `buf_on_complete`, `buf_on_error` (exclusive) | unsupported | unsupported | unsupported exclusive method effects |

With SDK headers, `buf_on_data` now gets past the `string.h` failure recorded
earlier. It then stops at the projected-effects contract form, before lowering.

**Change by stage:**

| Stage | Change |
|---|---|
| Admission | none |
| Lowering | none reached |
| Kernel verification | none |
| Lean replay | none |

**Newly verified functions:** 0 of 5. **Newly discharged obligations on the
production bodies:** 0 of 19.

### What the extension does establish for this target

- **Keel's own record type is now accepted.** A synthetic caller that
  allocates and releases `sizeof(KlHttpBufReader)` through Keel's real
  `kl_malloc`/`kl_free` contracts is verified with trust. Its correspondence
  confirms 72 bytes on arm64 macOS, and Lean replays it. The frozen driver
  refused the same caller (`allocation request requires a positive literal
  extent`). This is a probe, not production evidence.
- **Obligations whose size operand is now expressible:**
  - F3: record release on data-allocation failure, with
    `sizeof(KlHttpBufReader)`;
  - X2: record release in `buf_destroy`.

  Both remain undischarged on the production bodies because of the blockers
  below.
- **A blocker that was previously masked.** The factory's binding failure is
  not about sizes. The allocator-caller route binds only functions whose formals
  are all allocator descriptors:
  - a minimal caller with an extra `void *` formal is refused in the same way;
  - declaring both formals as descriptors is refused with `closed caller formals
    must be distinct allocator descriptors`.

  The factory's `const KlHttpRequest *` and `void *` formals therefore stop it
  before any of its allocations are examined. `buf_destroy` takes a
  `KlHttpBodyReader *`, not a descriptor, and its allocator is the record field
  `br->alloc`.

### Updated dependency graph

```text
 sizeof / symbolic extents ── sizeof(T) DONE; runtime sizes open ──┐
 non-descriptor formals in allocator callers [newly exposed] ──────┤
 field-resident allocator place (r->alloc = a; kl_free(r->alloc,…)) ┼──> factory (F1–F5)
 owned-field source places (r->data = kl_malloc(…)) ────────────────┘          │
                                                                               ├──> record invariant
 field-loaded size_t arithmetic ───────────────────────────────────────────────┤
 instance-bound resize contract ───────────────────────────────────────────────┼──> buf_on_data growth (D1–D4)
 memcpy window contract (string.h now admitted with SDK headers) ──────────────┴──> buf_on_data copy (D5, D6)
 field-resident allocator + record invariant + sized release ───────────────────> buf_destroy (X1–X3)
 first-member projection, vtable ───────────────────────────────────────────────> export (F6, F7)  [deferred]
 callback retention / dispatch ─────────────────────────────────────────────────> lifecycle (C1–C3) [deferred]
```

### Applicability to independent projects

The counts come from a lexical scan of allocator-like calls (`*malloc`,
`*alloc`, `*free`) that have a `sizeof` operand, excluding tests, examples,
benchmarks and vendored code. They are approximate.

| Project (revision) | Calls with `sizeof` | An argument exactly `sizeof(T)` | `sizeof` only inside expressions or arithmetic |
|---|---|---|---|
| Keel (`10fad33`) | 383 | 68 | 315 |
| bitnet.c (`ab9e8e8`) | 240 | 71 | 169 |
| OTTO (`ad177d2`) | 1,864 | 911 | 953 |
| Hull (`974ccd0`, local checkout, not pinned) | 3,295 | 1,242 | 2,053 |

The type-operand form recurs in every project, so the extension is general. In
every project, though, most `sizeof` uses are the expression form
(`sizeof *p`) or scaled (`n * sizeof(T)`), which remain refused. In each project
the same record-with-allocator pattern also needs the field-resident allocator
place before any function in it can verify.

### Recommended next step (not implemented)

**A field-resident allocator place.** This means storing an allocator descriptor
pointer into a field of a record that the same function has just allocated, and
using that field as the descriptor operand of a later acquisition or release:

```c
r->alloc = a;
d = kl_malloc(r->alloc, n);
kl_free(r->alloc, d, n);
```

This is exactly the `probe_field` refusal (`unsupported destination place`).

Why this step:

- **Critical path.** It is on the path of the factory (F5) and of `buf_destroy`
  (X1, X2).
- **Recurrence.** It recurs in every allocator-carrying record in Keel,
  bitnet.c, OTTO and Hull.
- **Reuse.** It can reuse the qualified designation semantics, so it needs no
  new formal primitive:
  - `AllocatorCopy` already transports designation;
  - `AllocatorRequire` already checks it.

On its own it verifies no target function either:

- The factory also needs non-descriptor formals and owned-field stores.
- `buf_destroy` also needs an entry contract over a record that carries its own
  allocator.

Admitting non-descriptor formals is smaller, but it would only move the
factory's refusal to the next construct, the `(size_t)user_data` cast and the
field stores. It is not independently justified.

## Reassessment after the owner-access experiment (2026-12-04)

The authorized allocator-field extension was stopped before implementation.
The owner `read`/`write` admission that it depended on was qualified in both
engines, but it confers no access to sized allocations. Sized allocations are
byte storage, and whole-owner access to them is refused by design. See
[owner-access-admission.md](../owner-access-admission.md). Neither the
admission nor the field lowering is in the baseline.

The [initialization model assessment](../initialization-model-assessment.md)
replaces the "field-resident allocator place" node of the dependency graph
with lifetime-bound member cells. That section has the updated graph.

| Measure | Result |
|---|---|
| Newly verified production functions | 0 of 5 |
| Newly discharged obligations | 0 of 19 |
| Trust changes | none |
| Formal-model changes | none |

## Reassessment after D1 typed records (2026-12-04)

The [D1 extension](../typed-records.md) was rerun on the target with the
qualified build (`68d6c27`). The Keel revision, overlay contracts and SDK
headers were the same as before.

| Function (contract form) | Before D1 | With D1 | First refusal |
|---|---|---|---|
| `kl_http_body_reader_buffer` (descriptor caller) | unsupported | unsupported | `CR851` contract declaration binding failed |
| `buf_destroy` (descriptor caller) | unsupported | unsupported | `CR851` contract declaration binding failed |
| `buf_destroy` (owned member `data`) | unsupported | unsupported | `CR851` unresolved owned member on `self` |
| `buf_on_data` (exclusive, owned `data`) | unsupported | unsupported | unsupported projected resource effects |
| `buf_on_complete`, `buf_on_error` (exclusive) | unsupported | unsupported | unsupported exclusive method effects |

All six statuses and reasons are identical to the previous rerun.

| Measure | Result |
|---|---|
| Newly verified production functions | 0 of 5 |
| Newly discharged obligations | 0 of 19 |
| Trust changes | none in any receipt |
| Formal-model changes | D1 only (typed cells; see [typed-records.md](../typed-records.md)) |

**What D1 does and does not enable here.**

D1 enables these operations in the closed `malloc`-record source profile:

- stores to mixed integer and data-pointer members, in any order;
- null and non-null pointer representations;
- `member != NULL` tests.

Among the `KlHttpBufReader` members, D1 can express:

- `len`, `cap` and `max_size` (`size_t`, an unsigned `long`);
- the bytes of `alloc` and `data`, as initialized data pointers.

None of that reaches the target, for these reasons:

1. **No allocator-instance route.** The target allocates through `kl_malloc`
   on the allocator-instance route. D1 typed records are admitted only in the
   closed `malloc` profile; the instance profile still excludes records.
   Joining them is part of D3.
2. **No identity or ownership from pointer cells.** A D1 pointer cell confers
   no allocator identity (`alloc`) and no ownership (`data`). Those are the D3
   member kinds.
3. **Nested callback struct.** The first member, `base`, is a nested struct of
   four function pointers. D1 refuses both nested aggregates and function
   pointers. Neither D2 nor D3 adds them, so this is an **unscheduled
   blocker**. It needs flattened member paths plus an opaque callback kind
   that confers no dispatch authority.
4. **Non-descriptor formals** still stop the factory and `buf_destroy`
   before lowering. This is independent of D1 to D3.

D2 is not on this target's path: the constructor writes every member and does
not zero the record. D2 matters for the roughly 80% of surveyed constructors
that zero first.

**Independence.** The implementation names no production type, member, layout
or allocator. Layouts come from Clang for whatever record the source declares.
All D1 fixtures are synthetic.

**Cost.** Existing graphs are unchanged, so existing state spaces and
verification times are unchanged. A typed record adds at most one cell per
member per live allocation; conditional initialization of k members can
multiply reachable states by up to 2^k within the existing 8,192-state bound.
The two full release runs took 2,200 s and 2,399 s on the same inventory. That
difference is host variance; no per-check budget changed.

**Trust.** No new `requires` lines. For typed records, the allocation-alignment
premise is the record's alignment (at most `malloc`'s guarantee, checked by
the frontend) instead of `int` alignment. It falls under the existing
"ISO C allocation family: suitably aligned" assumption. Member widths and
alignments come from the configured Clang, as `sizeof` did.

### Updated dependency graph

```text
 sizeof extents ─ DONE (macOS + Linux) ─────────────────────────────────┐
 D1 typed member cells (int / data pointer) ─ DONE (macOS + Linux) ─────┤
   ├─ D3 allocator-descriptor member kind ─────────────────────────────┤
   ├─ D3 owned-child member kind (reuses owned projections) ───────────┤
   ├─ D3 typed records inside the allocator-instance profile ──────────┤
   └─ nested aggregate paths + opaque callback kind [unscheduled] ─────┤
 non-descriptor formals in allocator callers [independent] ─────────────┼──> factory (F1–F5)
                                                                        │          │
                                                                        │          ├──> record invariant
 field-loaded size_t arithmetic ────────────────────────────────────────┼──────────┤
 instance-bound resize contract ────────────────────────────────────────┼──────────┼──> buf_on_data growth (D1–D4)
 memcpy window contract (byte prefix; unchanged) ───────────────────────┘          └──> buf_on_data copy (D5, D6)
 D3 member kinds + record invariant + sized release ───────────────────────────────> buf_destroy (X1–X3)
 first-member projection, vtable ──────────────────────────────────────────────────> export (F6, F7)  [deferred]
 callback retention / dispatch ────────────────────────────────────────────────────> lifecycle (C1–C3) [deferred]

 Other projects:
 D2 zero-fill rule ──> calloc/memset constructors and their cleanups (~80% of surveyed sites)
 unions, resource-bearing copies, allocator-by-value, per-element cells ──> unsupported
```

(The D1–D4 in `buf_on_data growth (D1–D4)` are this document's obligation
labels, not the typed-record increments.)

## Reassessment after D3a (2026-12-04, local, uncommitted)

The target was rerun with the D3a build, using the same Keel revision, overlay
contracts and SDK headers. All six contract forms give the same status and
reason as after D1.

| Measure | Result |
|---|---|
| Newly verified production functions | 0 of 5 |
| Newly discharged obligations | 0 of 19 |
| Newly expressible obligations (on synthetic probes only) | F2 and F3 with a typed record through a custom allocator: record released on failure with its captured instance and extent |
| Trust changes | Optional per-interface premise: "declared alignment guarantee of N bytes" |
| Formal-model changes | Admission compatibility condition and composition theorems; no new transitions |

**New production blocker: Keel declares no alignment guarantee.**

- `include/keel/allocator.h` documents `kl_malloc` only as "Allocate size
  bytes". `KlAllocator.malloc` is a user-supplied hook.
- D3a never infers alignment, so a Keel acquisition carries no alignment
  premise unless a contract declares one. Typed access to `KlHttpBufReader`
  through `kl_malloc` is therefore refused (`CR008`).
- Supplying the premise needs one of:
  - a documented guarantee in Keel's allocator contract (Keel's decision);
  - an explicit, project-level trusted declaration in the overlay contract,
    recorded as such.

Neither has been made.

## Reassessment after D3b (2026-12-04)

The target was rerun with the D3b build, using the same Keel revision, overlay
contracts and SDK headers. All six contract forms give the same status and
reason as after D3a.

| Measure | Result |
|---|---|
| Newly verified production functions | 0 of 5 |
| Newly discharged obligations | 0 of 19 |
| Newly expressible obligations (on synthetic probes only) | A record field holding an allocator descriptor, used to acquire and release storage through that field |
| Trust changes | None |
| Formal-model changes | One member kind, one cell value, two operations; no new premise or lifetime assumption |

The earlier blockers are reached first: contract-declaration binding for the
factory and descriptor destroy, the unresolved owned member, projected
resource effects, exclusive method effects, and the missing alignment
guarantee. D3b removes none of them.

## Reassessment after D3c (2026-12-04)

The target was rerun with the D3c build, using the same Keel revision, overlay
contracts and SDK headers. All six contract forms give the same status and
reason as after D3b.

| Measure | Result |
|---|---|
| Newly verified production functions | 0 of 5 |
| Newly discharged obligations | 0 of 19 |
| Newly expressible obligations (on synthetic probes only) | An owned pointer member of an instance-acquired typed record: nullable acquisition into it, installation, extraction, null assignment, and release with its captured instance and extent, with record release refused while a child is outstanding (the ownership part of F4 and the shape of X1) |
| Trust changes | None |
| Formal-model changes | One member kind (`own`), one header directive (`owned_field`), and a compatibility condition composing the existing local-storage shape with typed records in the instance profile. No new transition or premise. |

The earlier blockers are still reached first:

- contract-declaration binding for the factory and the descriptor destroy;
- the owned member on `self` in `buf_destroy`, which is reached through the
  receiver formal, not a locally acquired record;
- projected resource effects;
- exclusive method effects;
- the missing alignment guarantee.

Remaining production dependencies on the critical path:

- non-allocator parameter admission;
- the validity predicate;
- nested member paths;
- callback-member initialization;
- runtime-sized acquisition (`init_cap`);
- the `cap` ↔ extent relation;
- receiver entry with a record invariant and the first-member downcast;
- Keel's alignment contract.

## First production provider: `buf_destroy` (2026-12-05; frozen at `39fb492`)

The unmodified `buf_destroy` (lines 45–50) is `verified_with_trust` under the
frozen entry contract E1–E7. Details are in
[../consumed-records.md](../consumed-records.md) and
[buf-destroy-provider.md](buf-destroy-provider.md).

| Measure | Result |
|---|---|
| Newly verified production functions | 1 of 5 (`buf_destroy`), conditional on E1–E7 |
| Newly discharged obligations | X1, X2, X3 (3 of 19), conditional on E1–E7 |
| Trust changes | Seven explicit entry premises (`crust.entry.E1`–`E7`) for this provider. No allocator alignment premise, no new primitive and no axiom. |
| Formal-model changes | Consumed-record entry (`entry_record`, `entry_descriptor`, `entry_child`) on the consume-mode shape; a void provider result; a member-sized release checked against a history relation; unmodeled nested members in this route only |

**Not established.**

- That the factory, `buf_on_data` and the connection lifecycle establish
  E1–E7 at the call through `destroy`: F2–F7, D3, D4, D6, C1 and C2.
- Keel's allocator alignment guarantee, which remains an external dependency
  for discharging E1's alignment at the factory.
- Lifecycle evidence of any kind.


## Factory assessment (2026-12-05, local, uncommitted)

The factory route is implemented ([../exported-records.md](../exported-records.md)).

| Measure | Result |
|---|---|
| Newly verified production functions | **0.** The unmodified factory is refused (`CR008` at line 67): `kl_malloc` declares no alignment guarantee, so the first typed store has no alignment evidence. |
| Newly discharged obligations | **0** counted |
| Conditional assessment (not counted) | Under a labelled hypothetical premise `crust.dependency.keel-allocator-alignment`, the factory is `verified_with_trust`, and `compose` finds its exit compatible with `buf_destroy`'s entry. F2–F6 would then hold; F1 and F7 hold only partially (below). |
| F1 (partial) | Source-level correspondence evidence only: every acquisition follows a nonzero outcome of `kl_allocator_ops_valid(alloc)` with no intervening descriptor write. Neither engine attaches meaning to the query, and hook availability is not allocator compliance. |
| F7 (partial) | The four stored addresses are recorded, by name, in the graph. That later dispatch reaches them is not established. |
| Trust changes | The discarded `req`; the implementation-defined pointer-to-`size_t` conversion of `user_data` (every value treated as possible); the validity query's purity, checked by correspondence |
| Formal-model changes | Exported-record construction: scalar locals (`.value`), input tokens with ranges (`.range`), restricted comparisons, value-sized acquisition, relation establishment, function members, and the first-member export with its exit check. Theorems include `checkFactory_sound`, `factory_exit_meets_entry` and `factory_outcomes_meet_entry`. |

**What remains.**

- Keel's allocator alignment contract, assessed at the pinned revision and
  configured target, before any factory or composition result counts.
- Equivalence of `buf_destroy`'s canonical entry states with every state
  satisfying `MeetsEntry`.
- `buf_on_data` (Keel D1–D6), the connection lifecycle (C1–C3) and dispatch
  identity (F7).

## Factory under Keel's published alignment contract (2026-12-08; admitted)

Keel `e987b54d`. The factory's `kl_malloc` alignment is bound from
`KL_ALLOC_ALIGNMENT` = 8 in Keel's configured header. See
[keel-alignment-binding.md](keel-alignment-binding.md) §9.

| Measure | Result |
|---|---|
| Newly verified production functions | 1 (`kl_http_body_reader_buffer`): `verified_with_trust` with Lean replay, and `native_verified`; macOS arm64 |
| Newly discharged obligations | F2–F6 (5). The total is **8 of 19**: X1–X3 and F2–F6. |
| Partial, uncounted | F1 (the validity query is uninterpreted); F7 (designators recorded, dispatch not established) |
| Composition | Factory to `buf_destroy`: source-bound abstract provider composition, adding no obligation count. See [buffer-reader-lifecycle-assessment.md](buffer-reader-lifecycle-assessment.md) §3. |
| Trust changes | The published alignment guarantee replaces the hypothetical premise, as a trusted behavioural premise with provenance. Allocator compliance, including custom allocators', is not established. |

The remaining obligations, and the next milestone, are assessed in
[buffer-reader-lifecycle-assessment.md](buffer-reader-lifecycle-assessment.md).

