# Next production target after `buf_destroy`: factory or `buf_on_data`

Status: **read-only assessment (2026-12-05); nothing implemented.** Keel is
pinned at `10fad33` and unmodified. Obligation names follow
[http-body-reader-buffer.md](http-body-reader-buffer.md). "Keel D2" (resize
request) is not the CRust D2 milestone (zero initialization), which stays
frozen.

## Recommendation

**The factory `kl_http_body_reader_buffer`.**

- It is the only candidate that establishes `buf_destroy`'s premises. On
  success it builds exactly the state E1–E7 describe, except alignment.
  `buf_on_data` can only preserve a state that something else established.
- It needs no callback dispatch.
- Its new dependencies are equality-only and bounded. `buf_on_data` needs the
  frozen capabilities: general field-loaded arithmetic, an inequality
  invariant (`len ≤ cap`), instance-bound resize and `memcpy`.

## 1. Factory (lines 55–82)

**Entry contract.**

- `alloc` points to descriptor storage designating one instance *I*. Whether
  its ops are non-null is tested, not premised (F1).
- `req` is any pointer. It is only discarded with `(void)req`.
- `user_data` is any pointer. `(size_t)user_data` is treated as an
  unconstrained `size_t`. The conversion is implementation-defined
  (C11 6.3.2.3p6), and every value is handled.

**Exit contract.**

- Null result with nothing live and nothing leaked (F2, F3), on three paths:
  invalid ops, record acquisition failure, data acquisition failure.
- Otherwise the result is `&R->base` and carries ownership of *R*. *R* is
  `sizeof(KlHttpBufReader)` bytes from *I*, with:
  - `alloc` = the `alloc` formal;
  - `data` = a live child from *I*, of extent *K* = `init_cap`, where
    0 < *K* ≤ 1024 and *K* ≤ `max_size` when `max_size` > 0;
  - `cap` = *K*, `len` = 0, `max_size` = the converted `user_data`;
  - the four `base` members holding the four static designators.

**Premises of `buf_destroy` it establishes at its exit.**

| Premise | Factory |
|---|---|
| E1 | Record live, extent exact, layout as configured. **Alignment is not established.** It needs Keel's allocator contract (external, unchanged). |
| E2 | `&R->base` is the first member of *R* (the export, F6) |
| E3 | Ownership of *R* and its child passes to the caller; nothing else owns or borrows them |
| E4 | `R->alloc` designates *I*, which captured both allocations (F5). "Unmodified by other agents during the destroy call" stays a lifecycle premise. |
| E5 | Live child: the stronger of the two premised states (F4) |
| E6 | `cap` = captured extent, related at the store `br->cap = init_cap` (F4) |
| E7 | No loan or view escapes |

These hold only at the factory's exit. On the direct factory-to-destroy path
(Keel's reject path), the only remaining gaps are alignment and the caller
lifecycle (C1, C2, F7). On any path through `buf_on_data`, E5 and E6 still
depend on that function (Keel D3, D4, D6).

**Reusable qualified semantics.**

- D3a: `sizeof` acquisition through a declared instance.
- D3b: `store_descriptor` into a `desc` member.
- D3c: acquisition into an owned field with its null arm, and
  partial-construction cleanup (record release on child failure, as in the
  `two_children` fixture).
- Nullable creation (F2).
- The consumed-record entry inventory, as the exit predicate to match.
- The `related` history field and its invalidation rules.

**Minimum additional capabilities.**

1. **Producer exit (dual of P1).** A provider whose result is the first member
   of an owned record. The exit is checked against the same inventory that
   `entryStarts` builds for the consumer. Formally, the factory's exit states
   are contained in `buf_destroy`'s entry states. This composition theorem is
   the payoff.
2. **Runtime-sized acquisition with an extent token.** `kl_malloc(alloc,
   init_cap)` with *K* the value of `init_cap`, kept as an opaque token with
   equality only. No arithmetic.
3. **Relation establishment.** A store of the same token into an unsigned
   size-width member creates the `related` entry. Today only the entry
   premise creates one. All existing invalidations apply unchanged.
4. **Path-conditioned positivity and bound of the token.**
   `init_cap = min(1024, max_size)` when `max_size > 0` is written as compare
   and conditional assign. It needs comparisons of one scalar against a
   literal and the selection of one of two values: no addition or
   multiplication. Required for 0 < *K* (E5) and *K* ≤ `max_size`.
5. **Non-allocator parameters.**
   - `req`: discarded only.
   - `user_data`: one pointer-to-integer conversion, producing an
     unconstrained value.
6. **Validity guard (F1).** `kl_allocator_ops_valid(alloc)` as a pure guard
   with a trusted meaning ("ops non-null"). F1 is then discharged only as
   "the branch exists". The dispatch precondition of `kl_malloc` stays
   trusted.
7. **Write-only designator stores into the nested `base` member.** Four
   stores of static function designators. They are admitted only as writes
   within `base`'s interval, with no read, no call and no ownership.
   - Recording which designator each slot holds gives F7 in part: the vtable
     names these functions. Who calls them is lifecycle.
   - Without the recording, F7 stays open but E1–E7 are unaffected.

**No general callback dispatch is needed.** E1–E7 mention no vtable slot. The
designator stores need only a "no effect on modeled state" rule, which D1's
disjoint member intervals already justify.

**Remaining external trust.**

- Keel allocator alignment, for E1.
- `kl_malloc` returning a fresh block of the requested extent or null
  (existing D3a trust).
- That non-null ops make dispatch safe (F1).
- The `user_data` conversion. Every value is handled, so no premise on its
  value is needed.

**Obligations expected.**

- Discharged: F2, F3, F4 (`len = 0 ≤ cap`, `0 < cap`, extent = `cap`), F5,
  F6.
- In part: F1 (the guard) and F7 (designators recorded, not dispatch).
- Total with `buf_destroy`: 8 of 19, plus F1 and F7 in part. Also the
  factory-to-destroy composition at the provider level, which is still not
  lifecycle evidence.

## 2. `buf_on_data` (lines 8–35)

**Entry contract.**

- An exclusive, non-consuming receiver: `self = &R->base` of a live *R*.
- E1–E7 premised as for `buf_destroy`, except that ownership is lent, not
  transferred, and the child is live.
- In addition, invariants that `buf_destroy` does not need:
  - `len ≤ cap`;
  - `max_size > 0 ⇒ len ≤ max_size`.
- `data`/`len`: a borrowed, readable source of `len` bytes, disjoint from
  `R->data`'s window. Each object is at most `PTRDIFF_MAX` bytes, so the
  operands of `len + len_in` cannot sum past `SIZE_MAX`.

**Exit contract.**

- `-1` on the size-limit reject: record unchanged.
- `-1` on resize failure: `data`, `cap`, `len` and the relation unchanged
  (Keel D3).
- `0` on success, two ways:
  - growth: old buffer retired, new child installed, `cap` re-related to the
    new extent (Keel D4);
  - append: `len' = len + len_in ≤ cap` (Keel D5, D6).

**Premises of `buf_destroy` it preserves.** E1–E4 untouched; E5 kept live.
E6 is preserved on reject and failure. On success it is broken between
`br->data = new_data` and `br->cap = new_cap`, and must be re-established
before return. E7 at return. It **establishes none** of them.

**Reusable qualified semantics.**

- Lean `try_replace`/`resize_outcomes` (`failure_preserves_storage`,
  `success_retires_old`).
- Byte windows (`windowAllowed_no_overlap`).
- Typed arithmetic at literal and provider sites.
- The `related` field and its invalidations.

**Minimum additional capabilities.**

1. An exclusive non-consuming receiver entry, with an invariant to restore at
   every return. This is the same route `buf_on_complete` and `buf_on_error`
   would use.
2. Instance-bound resize through a descriptor member, with a size from a
   member. Resize today requires local entries and no record.
3. Field-loaded `size_t` arithmetic under path conditions (Keel D1, D2):
   - `max_size - len`, `cap - len`, `len + len_in`, `cap * 2`;
   - comparisons against `SIZE_MAX / 2`;
   - the `len += len_in` update.

   This is the frozen symbolic-arithmetic area.
4. An inequality relation `len ≤ cap` that survives the stores in this
   function: a mutable size relation (frozen).
5. Relation re-establishment after resize (capability 3 of the factory, plus
   the intermediate broken state).
6. `memcpy` with `string.h` admission: destination window `[len, len+n)`
   inside the owned child, and a borrowed source formal (Keel D5).
7. Admission of the borrowed byte-source formal `const char *data`.

**Remaining external trust.**

- `kl_realloc`'s failure-preserving contract: Keel documents only "Resize
  allocation".
- `memcpy`'s byte count.
- The caller's source borrow.
- Alignment and lifecycle, as for the factory.

**Obligations expected.** Keel D1–D6 (6 of 19), conditional on an entry
invariant that only the factory establishes.

## Comparison

| | Factory | `buf_on_data` |
|---|---|---|
| Reduces `buf_destroy`'s unestablished premises | Yes: establishes E1 (not alignment) through E7 at its exit | No: preserves E5 and E6 only |
| New capabilities | 7, all equality-only or write-only | 7, including four frozen areas |
| Frozen areas touched | One bounded relation establishment; literal comparisons on one token | General arithmetic, mutable inequality relation, instance resize, `memcpy` |
| Callback dispatch | Not needed | Not needed |
| Obligations | F2–F6, with F1 and F7 in part | Keel D1–D6 |
| Composition with `buf_destroy` | Factory exit ⊆ destroy entry: a provider-level theorem | None without the factory |

The no-effect callbacks `buf_on_complete` and `buf_on_error` are not
candidates. They discharge no obligation.
