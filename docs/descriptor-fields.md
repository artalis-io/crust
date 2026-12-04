# D3b: allocator-descriptor fields

Status: **implemented and locally qualified on arm64 macOS** (release tier,
59 of 59). It is not committed, not pushed and not hosted-qualified. D3c and
D2 have not been started.

D3b lets a typed record store a pointer to an allocator descriptor, and lets
later code use a descriptor read back from that field to acquire or release
storage. It works inside the composed typed-record and allocator-instance
semantics of [D3a](typed-instances.md).

It adds:

- one member kind;
- one cell value;
- two operations.

It adds no new resource model, verification profile or allocator lifetime
assumption.

## Authoritative representation

Each member has exactly one authoritative representation, fixed by the
record's layout:

| Member type | Authoritative cell |
|---|---|
| integer | the value |
| data pointer | the representation: `null` or `nonnull` |
| pointer to a declared allocator interface's descriptor type | the descriptor storage referenced (`desc`) |

A descriptor member is **never** also an opaque pointer cell:

- `store_pointer` and `test_pointer` on a `desc` member are unsupported in
  both engines.
- `store_descriptor` and `load_descriptor` on a `ptr` member are unsupported.

**Derived properties are not stored in the cell.**

- **Designation.** A descriptor member's designation is derived on use from
  the referenced storage's current designation, by the existing allocator
  semantics. It is not a second copy that could disagree.
- **Size relations.** Future size relations can therefore attach to an integer
  cell as a derived relation, without a second authoritative copy of the
  field.

## Why the cell holds a reference, not a designation

In C, `r->alloc = pool` stores a *pointer to descriptor storage*. It does not
copy the descriptor. If the cell recorded the designation at the time of the
store, the cell and the storage could later disagree:

- the storage can be written after the store;
- a write to descriptor storage removes its designation under the existing
  semantics;
- the field would still claim the old designation.

That would be unsound. The cell therefore records **which storage** the member
points to. A use through the member reaches that storage, and that storage's
*current* designation decides acquisition and release.

This satisfies each of the authorized requirements:

- **A store establishes the designation:** the stored reference designates
  what its storage designates.
- **A load retrieves what the reaching store established,** checked against
  the cell.
- **An overwrite replaces the reference.** It changes no existing allocation:
  the instance required to release an allocation is the one captured at its
  acquisition, which typed stores never change
  (`executed_typed_store_preserves_evidence`).
- **A reference copied out survives the record.** Releasing the record retires
  the cell, not the storage. The storage stays live and keeps its designation
  for the whole invocation, under the existing allocator-instance contract
  ("its instance and context stay live … during the invocation"). No new
  allocator lifetime assumption is introduced.

## Operations

```text
typed_record … desc:64:OFFSET:ALIGN …
store_descriptor OWNER REC MEMBER BIT_OFFSET STORAGE @L
load_descriptor  LOAN  REC MEMBER BIT_OFFSET STORAGE @L
```

**`store_descriptor`**

- Requires direct or exclusive write authority to the record, as every member
  store does.
- `STORAGE` must be an allocator slot.
- The cell becomes `.descriptor STORAGE`.

**`load_descriptor`**

- Requires a shared loan of the record.
- Succeeds only if the cell holds exactly `.descriptor STORAGE` in the current
  lifetime. Otherwise:
  - an uninitialized member gives `CR008`;
  - a reference to other storage gives `CR006` in the kernel and "rejected" in
    Lean.
- The ownership projection is unchanged.
- The graph then uses `STORAGE` in `allocator_require` and `release_sized`,
  whose existing rules check the designation and the captured instance.

**Scope.** Both operations are admitted only inside the allocator-instance
profile, where descriptor storage carries a designation.

The claim is a static operand, matching how `allocator_require` names its
instance. A member that references different storage on different paths can
therefore be verified only where the claim holds on every path. Otherwise one
path is rejected. This limits completeness, not soundness.

## Formal properties (Lean)

| Theorem | Statement |
|---|---|
| `descriptor_effects_preserve_store` | Both operations leave the whole ownership store unchanged: no owner, loan or `designates` binding is created or altered, so no ownership or authority over the allocator or its allocations is conferred |
| `descriptor_load_preserves_history` | A load leaves the allocation history unchanged |
| `descriptor_load_reads_reference` | A load succeeds only through a shared loan, on a checked `desc` member of the live lifetime, whose cell holds exactly the claimed reference |
| `storeDescriptorRecord_frame` | A descriptor store preserves every sibling cell |
| `stores_write_their_own_kind` | A descriptor store writes exactly its reference; a pointer store writes a pointer cell. Null, zero and opaque values never become a descriptor reference. |
| `executed_typed_store_preserves_evidence` | Extended to descriptor stores: identity, captured allocator, extent and alignment of every allocation, the fresh-name supply and the ownership store are preserved |
| `observed_legacy_history` | Now also excludes descriptor stores |

These still apply unchanged:

- the D3a composition theorems;
- the D1 frame and authority theorems;
- release retirement of cells: a record release retires its lifetime, and a
  reacquisition starts with no cells.

## Source profile

Inside the allocator-instance route, for a record acquired through a declared
interface:

| Admitted | Form |
|---|---|
| Store | `r->d = desc` where `desc` is a descriptor formal, `&local_descriptor`, a local alias, or another descriptor member read |
| Allocator operand | `alloc(r->d, …)` and `release(r->d, …)` |
| Local alias | `T *saved = r->d;` |

Refused, as unsupported:

- `r->d = NULL` and `r->d = 0`;
- any cast of an opaque pointer to a descriptor;
- any other descriptor-member use.

Source correspondence (`allocator_correspondence.py`, on its existing path
traversal) independently establishes:

- the member's declaration and kind: `desc` comes from the field type equal to
  the interface's declared descriptor pointer type;
- the containing record and its layout;
- each store's source operand, bound to the graph's storage slot;
- each member read;
- that the allocator operand of every later acquisition or release is that
  read's claimed storage.

The engines, not correspondence, check that the claim matches the cell.

## Qualification

Two checks are registered: `contracts/descriptor-fields-graphs` and
`contracts/descriptor-fields`. Both use synthetic fixtures over the two
synthetic D3a interfaces (`pool`, `arena`). They are not production evidence.

**Graphs.** 23 hand-written graphs; the kernel and Lean agree on every one.
Graph-level only, with no counterpart in the admitted source subset:

- a load claiming storage other than the stored reference;
- a sibling member read with the other member's claim;
- stores through a shared loan or while a reader is live;
- pointer, integer and opaque-pointer operations on a `desc` member, and
  descriptor operations on a `ptr` member;
- descriptor stores or claims naming a non-allocator slot;
- descriptor members outside the instance profile.

**Source fixtures (18).**

| Outcome | Fixtures |
|---|---|
| Verified (9); native values equal, leak-free over 5 schedules | `store_release`, `field_allocates`, `two_instances`, `copied_before_overwrite`, `copied_before_release`, `overwrite_restored`, `siblings`, `reacquire`, `arena_box` |
| Rejected, `CR008` (3) | `uninitialized`, `conditional`, `stale_reacquire` |
| Rejected, `CR006` (2); native release mismatch | `overwrite_before_release`, `wrong_member` |
| Rejected, `CR001` (1); native sanitizer report | `after_destruction` |
| Unsupported (3) | `null_member`, `zero_member`, `opaque_member` |

**Correspondence-only mutations (2).** Each graph is accepted by both engines
but refused by source correspondence:

- a same-typed sibling member substituted in a read;
- the stored designation and its later use changed together (coordinated
  corruption of the store and the use).

## Still excluded, and relevant to D3c

- **Owned-child members** are still excluded. Typed cells require no `shape`,
  and instance creations admit no field destination.
- **One representation per member** is now explicit for integer, data-pointer
  and descriptor members. Owned children (`shape` and owner slots) and size
  metadata (`Extent` slots) remain separate representations. D3c must not let
  an owned member also be a typed cell.
