# First production provider: Keel `buf_destroy`

Status: **implemented and locally verified (2026-12-05); see
[../consumed-records.md](../consumed-records.md).** Keel is unmodified. The
sections below record the reviewed proposal.

## 1. Selection

The three candidate providers in `src/protocols/http/http_body_reader_buffer.c`
compare as follows:

| | `buf_destroy` (45–50) | Factory `kl_http_body_reader_buffer` (55–82) | Append `buf_on_data` (8–35) |
|---|---|---|---|
| Resource effects | Two sized releases | Two acquisitions, failure cleanup, eight member stores, export | Resize, copy, arithmetic |
| Obligations it could discharge | X1, X2, X3 | F1–F5 (F6 and F7 only partially) | D1–D6 |
| New dependencies beyond the D3c baseline | 6, all bounded (§5) | At least 7: validity predicate (F1), non-allocator parameters (`req`, `user_data`), pointer-to-`size_t` conversion, runtime-sized acquisition (`init_cap`), symbolic arithmetic (`min`), nested callback-member stores, first-member export with ownership (F6) | At least 8: everything in the receiver entry, instance-bound resize, `memcpy` with `string.h`, borrowed byte-source formal, field-loaded `size_t` arithmetic under path conditions (D1), symbolic extents, invariant re-establishment |
| Frozen capabilities it needs | One bounded size relation (`cap` = extent of `data`), equality only | Symbolic arithmetic, general parameter admission, callback semantics, size relations | Symbolic arithmetic, size relations, resize |

**Selected: `buf_destroy`.** It is the shortest sound path to a verified
production function. Every dependency it needs is also on the factory's and the
append provider's paths, so none of the work is throwaway.

`buf_on_complete` and `buf_on_error` are smaller. They are each `(void)self;`
with no resource effect and none of the 19 obligations. They could follow from
the receiver-entry work (§5, P1), but would discharge nothing and are not the
target.

## 2. The provider

```c
static void buf_destroy(KlHttpBodyReader *self) {
    KlHttpBufReader *br = (KlHttpBufReader *)self;
    if (br->data)
        kl_free(br->alloc, br->data, br->cap);
    kl_free(br->alloc, br, sizeof(KlHttpBufReader));
}
```

**Configured declaration.**

- Linkage: internal (`static`); result `void`; one formal,
  `KlHttpBodyReader *self`.
- Record: `KlHttpBufReader`. On LP64 the members are:

| Member | Type | Offset |
|---|---|---|
| `base` | struct, four function pointers | 0 |
| `alloc` | `KlAllocator *` | 32 |
| `data` | `char *` | 40 |
| `len` | `size_t` | 48 |
| `cap` | `size_t` | 56 |
| `max_size` | `size_t` | 64 |

Clang's layout is authoritative and is checked by `record_members`.

- External contract, `kl_free`: `allocator_release` with descriptor 0, base 1,
  size 2. This row already exists in the overlay. Its NULL-no-op clause is not
  relied on.

## 3. Verification boundary

The result would state: **`buf_destroy`, unmodified, is memory- and
ownership-safe and discharges X1–X3 *under the entry contract below*.** It does
not claim that the contract holds at its callers.

**Entry contract (frozen 2026-12-04; explicit trusted premises).**

Every clause is a premise of the provider's verification and is listed in the
trust inventory. None is established by the provider or inferred from its
body. In particular, no clause follows from the cast in line 46.

- **E1. Containing record.** There is a live allocation *R* holding a complete
  `KlHttpBufReader` object, and the record is the whole allocation:
  - its captured extent is exactly `sizeof(KlHttpBufReader)`;
  - its base address is aligned to at least `_Alignof(KlHttpBufReader)`;
  - its layout is the configured, source-checked one.

  Alignment is a precondition of the entry. It is neither a property
  established by the cast nor an allocator guarantee, and no Keel allocator
  alignment premise is introduced.
- **E2. `self` and the record.** `self` is non-null and equals
  `&R->base`. The source checks that `base` is the first member, at offset 0,
  of type `KlHttpBodyReader`. The premise is that the object at `self` is the
  `base` of the live record *R* of E1. Offset 0 alone would not establish
  this. `self` and `br` designate one resource *R* with one owner.
- **E3. Ownership transfer.** The caller transfers ownership of *R* to the
  call, together with *R*'s obligation for any child it owns. The provider
  must discharge both at every normal exit. No other place owns or borrows *R*.
- **E4. Descriptor evidence.**
  - `R->alloc` is initialized and references descriptor storage *D*. *D* is
    valid, live and unmodified by other agents for the duration of the call,
    and designates allocator instance *I*.
  - *R* was captured from *I*.
  - The captured provenance of *R* and of its child is fixed by this premise,
    independently of the current contents of `R->alloc`.
- **E5. Owned child, nullable.** `R->data` is in one of two states:
  - null, owning nothing;
  - a live allocation *C* owned by *R* through its `data` member, captured from
    *I* with an extent *K* > 0.

  Both states are verified, as two replays of the same graph.
- **E6. `cap` equality.**
  - When *C* exists, `R->cap` holds *K*.
  - The relation names this record's `cap` member and this child's identity.
  - Any write to `cap`, and any move, release or replacement of *C* or *R*,
    invalidates it.
  - `cap` keeps one authoritative representation, its typed cell. The
    relation is a derived fact about that cell; it is not a copy of `cap`.
- **E7. No conflicting permissions.** At entry there is no outstanding loan or
  view of *R* or *C*.

`len`, `max_size` and `base` carry no assumption, and the provider does not
access them.

**Exit obligations.**

- Nothing is live at return: record and child are both discharged.
- **X1.** `data` is released exactly once, through the instance designated by
  `br->alloc`, with the size read from `br->cap`. The engines check that this
  equals the captured extent.
- **X2.** The record is released through the same instance with
  `sizeof(KlHttpBufReader)`, after `data`.
- **X3.** No member is read after the record release.

**Outside the boundary.** These are proved, if ever, by the factory
(F4–F6), the append provider (D3, D4, D6) and the caller lifecycle (C1, C2,
F7):

- that the factory and `buf_on_data` establish and preserve E2–E5;
- that `http_connection.c` passes the reader it created and calls `destroy`
  exactly once and last (C1, C2);
- that the vtable slot `destroy` names this function (F7);
- that Keel's allocator returns storage aligned for `KlHttpBufReader`. The
  alignment in E1 is part of C object validity at the cast; see §6.

## 4. Minimum receiver and field semantics

| Member | Role in `buf_destroy` | Required representation |
|---|---|---|
| `base` | Not accessed. Only the downcast's offset-0 fact. | Opaque member: no cell, no operation |
| `alloc` | Descriptor operand of both releases | D3b `desc` member, initialized at entry to the premised storage |
| `data` | Null test, release operand | D3c `own` member, installed at entry |
| `cap` | Release size | Its value is the child's extent token *K*. One representation: the extent slot, not a typed cell. |
| `len`, `max_size` | Not accessed | Integer members with no entry value (uninitialized cells), or opaque |

## 5. Vertical implementation plan (proposal)

Each increment is tied to the production operation it enables. Generic
synthetic fixtures over two interfaces come first in every increment; the
production run comes last.

| # | Extension | Production operation enabled | Obligation | Reuses |
|---|---|---|---|---|
| P1 | **Consumed-record provider entry** in the instance profile: a `void` provider whose entry inventory is a live typed record from a premised instance, discharged at return | The function boundary of `buf_destroy` | Precondition for X1–X3; exit discharge | `aggregate_drop` entry inventory (`initialStore`, `drop_discharges`); the F3 consume-clause contract schema; void local providers |
| P2 | **First-member downcast** `T *br = (T *)self` with source-checked offset 0 and type | Line 46 | E1 binding | `first_member` layout facts from interface export (native and source only today) |
| P3 | **Entry-initialized members:** a `desc` member referencing premised storage, and an `own` member with an installed child | `br->alloc`, `br->data` at entry | X1, X2 instance; X1 ownership | D3b descriptor cells and load checks; D3c owned fields; descriptor-formal premise text |
| P4 | **Entry extent relation** `cap` = extent(`data`): a member kind whose only representation is the extent token, used as the size of `release_sized` | `kl_free(…, br->cap)` | X1 size | Package `extent_relation`, `equalExtent`, `destroySized` with an extent operand; the release-evidence check |
| P5 | **Opaque member** kind for never-accessed members such as nested `base` | Layout of `KlHttpBufReader` | Layout soundness | `record_members` layout probe |
| P6 | Production run on the unmodified source with an overlay entry contract | All of `buf_destroy` | X1–X3 | — |

P4 is the only step that touches a frozen area (size relations). It is
unavoidable: the release size is read from the member, so its equality with
the captured extent must be premised and then used. It is entry-only and
equality-only, with no arithmetic.

The null-entry variant of E4 is checked as a second replay of the same graph,
with no new semantics.

**Not required:**

| Capability | Why `buf_destroy` does not need it |
|---|---|
| Factory construction | The entry contract replaces it; establishing the contract is outside the boundary. |
| Callback dispatch | `buf_destroy` neither reads nor calls `base` members. |
| Runtime-sized acquisition | It acquires nothing. |
| Resize | It does not grow. |
| Full scalar arithmetic | The only size is a token compared for equality. |
| D2 zero initialization | No member is read before its entry value. |
| Keel alignment contract | Not as a CRust premise (§6). |

**Adversarial controls planned.** These are synthetic, over two interfaces:

- release with `len` instead of `cap`;
- record released before `data`;
- double release of `data`;
- a missing `data` release (leak);
- a read after the record release;
- release through a sibling descriptor member;
- a downcast to a record whose first member is not the base;
- `data` released with a literal of the wrong size;
- coordinated graph corruptions that swap `cap` and `len`, or `data` and a
  sibling owned member.

**Expected production result.**

- **Functions:** 1 of 5 (`buf_destroy`), `verified_with_trust` under E1–E7.
- **Obligations:** X1–X3, 3 of 19. All are conditional on the stated entry
  contract.
- None of F1–F7, D1–D6 or C1–C3.

## 6. Keel alignment

E1's alignment is not an allocator guarantee assumed by CRust. It is part of
the validity of the object designated by the entry pointer, required by C at
the cast (C11 6.3.2.3p7). It is stated as an entry premise and appears in the
trust inventory.

Discharging it at the caller needs Keel's allocator contract to guarantee
`_Alignof(KlHttpBufReader)` for `kl_malloc` (the factory path, F2–F5). That
stays an **external dependency** on the separate Keel allocator-contract
workstream. CRust introduces no alignment premise for `kl_malloc`.

## 7. Dependency graph (minimum)

```text
 P1 consumed-record entry ─┬─ P2 first-member downcast ──┐
                           ├─ P3 entry desc/own members ─┤
                           ├─ P4 entry extent relation ──┼──> buf_destroy (X1–X3 under E1–E7)
                           └─ P5 opaque member ──────────┘
 Keel allocator alignment contract (external) ─────────────> caller-side discharge of E1 (factory path)
 Factory F4–F6, append D3/D4/D6, lifecycle C1/C2, F7 ──────> caller-side discharge of E2–E5 [not in scope]
```
