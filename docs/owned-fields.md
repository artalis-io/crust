# D3c: ownership-bearing record members

Status: **qualified on arm64 macOS (release tier, 61 of 61, two runs) and
x86-64 Linux (hosted run 47427767018) at `cceab5a`; frozen as the qualified
baseline.** D2 has not been started.

D3c lets a typed record acquired through a declared allocator interface own
child allocations through its pointer members, as in `r->data =
alloc(r->alloc, n)`. It composes three existing pieces:

- the **installed-child relationship** of the local aggregate-storage route
  (`aggregate_storage`, field-destination acquisitions, `fieldAccess`,
  `childrenVacant`, `clearFields`);
- **typed records** (D1, D3a);
- **allocator instances**, including descriptor members (D3a, D3b).

D3c adds:

- one member kind, `own`;
- one header directive, `owned_field CHILD REC MEMBER`;
- a compatibility condition admitting the composition in both engines.

It adds no transition, cell value, verification profile, resource model,
trusted primitive or axiom.

## Authoritative representation

| Member type | Authoritative representation |
|---|---|
| integer | the cell value |
| data pointer | the cell: `null` or `nonnull` |
| pointer to a declared allocator interface's descriptor type | the cell: the referenced descriptor storage |
| owned pointer (`own`) | **the child owner slot only**; it never has a cell |

An owned member is never also a pointer, descriptor or integer cell:

- every cell operation checks its own member kind, so `store_member`,
  `store_pointer`, `test_pointer`, `store_descriptor` and `load_descriptor`
  on an `own` member are unsupported in both engines
  (`owned_member_has_no_cell`);
- with owned members present, typed cell access is admitted on the record
  root only, never through a child.

**Field states** are the child slot's binding:

| State | Binding | Meaning |
|---|---|---|
| Uninitialized | `empty`, never written in this record lifetime | no test, release or extraction is admitted |
| Null | `null`, after a failed acquisition or `r->f = NULL` | tests false; confers no ownership; release is refused |
| Live child | `bytes (some instance) extent …`, installed | the record holds the child's release obligation |
| Extracted or discharged | `empty` again, after a move out or a release | no test, release or extraction is admitted |

Uninitialized and discharged share a binding. They admit exactly the same
operations, so distinguishing them would change no verdict. Null or zero
assignment yields `null`, which is vacant and never an owner.

**Derived properties are not stored separately.** A child's identity, captured
instance, extent and alignment live in its allocation evidence, as for any
allocation. An integer member such as `size` is an independent cell, and no
relation between it and the child's extent is asserted. A release size is
checked against the captured extent, not against any member.

### Size metadata

D3c does not need size relations. Every child release is checked against the
child's *captured* extent (`release_sized`, `CR008` on mismatch). A size member
is then just an integer cell: storing or loading it cannot change what a
release requires. A future relation such as `cap` = extent of `data` would be
a derived constraint between a cell and an allocation's evidence. It would not
be a second representation of either, so D3c does not block it. Keel's
`cap` ↔ `data` relation (F4, X1, D2) remains out of scope.

**Two defects found during D3c, with permanent regressions.**

- The kernel accepted an acquisition into a child slot that had no field
  destination, when no other block used one. The graph "acquisition into a
  field without a destination" covers it.
- Lean accepted a child without an `owned_field` declaration, by inferring the
  projection from an acquisition's destination. The graph "child without an
  owned-field declaration" covers it.

Both engines now take declarations only from the header. No instruction adds
or completes one.

## Compatibility condition

Both engines admit `aggregate_storage` together with a typed record only
inside the allocator-instance profile, and only when:

- the shape's children are exactly the `owned_field` slots;
- each `owned_field` names one distinct `own` member of the configured record;
- the root is not a child;
- every acquisition into a child carries its field destination, matching the
  declaration, and is preceded by the evaluated descriptor check;
- the only moves are between a child and a slot outside the shape
  (installation and extraction), and `set_null` applies only to a child.

In Lean this is `ownedFieldsCompose`. In the kernel it is the
`ownedComposition` check in `checkInstructionForms`. Acquisitions cannot add
undeclared projections.

## Semantics reused unchanged

| Requirement | Existing rule |
|---|---|
| Installation transfers ownership to the record | Field-destination `createSized`, or a `move` into the child slot |
| Direct acquisition into a field | `createSized … (some (record,projection))`: fresh allocation, `installed` relation in the history |
| Failed acquisition creates no obligation | The failure edge binds `null` |
| A live child cannot be overwritten | `createSized`, `move` and `setNull` require a vacant destination (`CR002`) |
| Extraction vacates the field | `move` sets the source `empty` |
| No double ownership | `move` transfers the binding; the source is vacated |
| Record release with an outstanding child is refused | `releaseResource` requires `childrenVacant` (kernel `CR003`) |
| Child release needs its captured instance and extent | `release_sized` against the allocation evidence (`CR006`, `CR008`) |
| A descriptor overwrite does not change provenance | The captured instance lives in the allocation evidence. Descriptor stores preserve it (`executed_typed_store_preserves_evidence`). |
| No resurrection on retire or reacquire | Record release clears every child slot (`clearFields`); history identities differ |
| Conflicting access | Child access requires an owned, unlent record (`fieldAccess`, kernel `CR003`) |

## Formal properties (Lean)

All new theorems are in the `OwnedFields` section of `ResourceCFG.lean`.

| Theorem | Statement |
|---|---|
| `owned_member_has_no_cell` | Pointer, descriptor and integer cell operations all fail on an `owned` member |
| `owned_acquisition_outcomes` | Acquisition into a field requires a vacant child, write authority to the record and the declared projection. Success installs a fresh allocation; failure binds `null`, which is not an owner. |
| `occupied_field_refuses_installation` | An occupied field refuses acquisition, move and null assignment |
| `owned_move_transfers` | Installation and extraction move exactly the source binding into a vacant destination and leave the source `empty` (conservation, uniqueness) |
| `record_release_requires_discharged_children` | A record with any non-vacant child cannot be released |
| `record_release_clears_children` | A successful record release leaves every child field `empty` (non-resurrection) |
| `lent_record_blocks_children` | While the record is lent, its children cannot be released, moved or nulled (conflicting access) |
| `composed_children_are_owned_members` | Inside the composition every child is a declared `owned` member of the configured record |

These existing results apply unchanged:

- `close` for a plain return requires every slot vacant (complete discharge);
- `sized_creation_outcomes` and the D3a release-evidence theorems;
- `executed_typed_store_preserves_evidence`, including descriptor stores;
- the D1 frame and authority theorems.

## Source profile

For a record acquired through a declared interface, a data-pointer member is
**owned** if the function anywhere assigns it an acquisition result or a local
object pointer. The lowerer and the correspondence checker each classify this
syntactically and independently.

| Admitted | Form | Graph |
|---|---|---|
| Acquisition into the member | `r->f = acquire(d, n);` | `allocator_require`; `try_alloc_sized CHILD … field ROOT REC MEMBER` |
| Null test | `if (r->f)`, `if (!r->f)` | `present CHILD` |
| Release through the member | `release(d, r->f, n);` | `release_sized CHILD …` |
| Installation | `r->f = local;` (a tracked local owner) | `move LOCAL CHILD` |
| Extraction | `T *x = r->f;` | `move CHILD X` |
| Null assignment | `r->f = NULL;` or `r->f = 0;` | `set_null CHILD` |

These forms are refused as unsupported:

- any other operand assigned to an owned member, such as another member, a
  cast of an opaque pointer or a parameter;
- member-to-member transfer;
- owned members of more than one record owner;
- comparisons other than plain truth tests.

## Qualification

Two checks are registered: `contracts/owned-fields-graphs` and
`contracts/owned-fields`. Both use synthetic fixtures over the two synthetic
D3a interfaces (`pool`, `arena`). They are not production evidence, and no
Keel alignment premise is involved.

**Graphs.** 48 hand-written graphs; the kernel and Lean agree on every one.

- 10 are accepted, including:
  - direct acquisition with its null arm;
  - two children through two instances;
  - installation and extraction;
  - acquisition through a loaded descriptor member;
  - a copy-out before a descriptor overwrite;
  - an integer member beside a live child;
  - reacquisition with a fresh child.
- 26 are rejected, covering:
  - wrong instance or extent;
  - an outstanding child at record release;
  - a leak at return;
  - double release;
  - acquisition, move or null assignment over a live child;
  - release of an uninitialized or null field;
  - double installation;
  - use of a local after installation, and of a field after extraction;
  - descriptor overwrite after acquisition;
  - typed access through a child;
  - field access while the record is lent;
  - access after record release;
  - a stale null field or child after reacquisition;
  - a test of an uninitialized field, extraction from an uninitialized or
    discharged field, and a test after release or extraction without an
    explicit null assignment. Discharge never stands for writing NULL.
- 12 are unsupported: kind misuse, moves outside installation and extraction,
  and malformed or missing declarations, destinations and descriptor checks,
  including an acquisition into an undeclared slot.

Graph-level only, with no admitted source form:

- loan conflicts on the record;
- typed access through a child;
- sibling-to-sibling and root-to-field moves;
- cell operations on `own` members;
- malformed `owned_field` declarations;
- missing destinations or descriptor checks.

**Source fixtures (22).**

| Outcome | Fixtures | Native confirmation |
|---|---|---|
| Verified (8) | `acquire_release`, `two_children` (with partial-construction cleanup), `install_local`, `extract`, `through_member`, `null_members`, `reacquire`, `arena_crate` | Values equal, leak-free over 5 schedules |
| `CR002` | `overwrite_live` | Leak |
| `CR001` | `double_release` | Abort |
| `CR003` | `outstanding_child` | Leak |
| `CR006` | `wrong_instance`, `descriptor_overwrite` | Release mismatch |
| `CR008` | `wrong_extent` | Release mismatch |
| `CR001` | `after_record_release` | Sanitizer |
| `CR001` | `after_child_release`, `stale_reacquire`, `null_release`, `local_after_install` | Not observable natively. The harness allocator accepts a NULL release. `local_after_install` is a conservative rejection: releasing through the local after installation is a use of a moved owner. |
| `CR004` | `extracted_leak` | Leak |
| Unsupported (2) | `opaque_member` (another member assigned), `sibling_move` (member-to-member transfer) | — |

**Correspondence-only mutations (2).** Each graph is accepted by both engines
and refused by source correspondence:

- same-typed sibling members exchanged consistently in the acquisition
  destinations and `owned_field` declarations;
- the installation removed and the release redirected to the local, a
  coordinated corruption of the ownership-bearing operands.

## Still excluded

- Nested member paths, callback members, symbolic extents, resize, `memcpy`
  and non-descriptor formals (as planned for D3).
- Size relations between a cell and a child's extent (Keel F4, X1, D2).
- Loops in the owned-field route: forward control flow only, as in the
  existing projected-acquisition route.
