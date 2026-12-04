# Typed aggregate initialization

Status: **D1 (mixed integer and data-pointer records) qualified on arm64 macOS
and x86-64 Linux** ([record](qualification.md)). D2 (whole-record zero initialization), D3 (resource-bearing
fields) and D4 (production adoption) are authorized but not started.

The [initialization model assessment](initialization-model-assessment.md) chose
this design (Option D). It extends the existing per-field initialization model,
the integer-record cells, rather than adding a parallel mechanism.

## What is kept apart

| Property | Where it lives | D1 change |
|---|---|---|
| Field initialization | One cell per member of the live allocation: `ScalarRecord.cells` (Lean), `AllocationRecord.cells`/`pointers` (kernel) | Cells are typed: `int v` or `pointer (null \| nonnull)` |
| Typed value evidence | The cell's value | Integer values of any admitted member type; pointer representation only |
| Allocation identity and lifetime | `AllocationHistory` (`AllocationName.created n`), kernel `incarnation` | None. Cells still belong to one lifetime and start empty in every fresh one. |
| Ownership and borrowing authority | Store bindings, loans, `canStore`, `permitted` | None. Member stores need direct or exclusive authority, and loads and tests need a shared loan, exactly as before. |
| Allocator identity and provenance | Allocator families, designations | None. D1 has no allocator-bearing member. |

**Initialization never grants authority.** In Lean, the ownership projection of
both new operations is the identity: `pointer_effects_confer_no_authority`
states `apply p s (.storePointer ..) = some s` and
`apply p s (.testPointer ..) = some s`. A pointer cell is evidence that the
member's representation was written, and whether it is null. It is never
evidence of pointer validity, of the pointee's lifetime, of ownership, of
allocator identity or of callback identity.

**Field identity is declaration-bound and lifetime-bound.**

- A cell is addressed by (record declaration, member ordinal) inside the live
  allocation at an owner slot.
- Releasing the allocation retires its lifetime. A later acquisition into the
  same slot, the same C variable or the same numeric address gets a fresh
  lifetime with no record object, so every member is uninitialized again.
- Two allocations never share cells.

**The initialized prefix is unchanged.** Untyped byte storage still uses the
contiguous prefix (`.bytes fam k initialized`, kernel `prefixes`). Member
cells and the byte prefix are independent. D1 adds no bridge between them, so
no byte operation creates typed evidence.

## Semantics added

**Layout.** `typed_record REC BYTES ALIGN POINTER_BITS KIND:BITS:OFFSET:ALIGN...`

- `KIND` is `int`, `uint`, `long`, `ulong`, `llong`, `ullong` or `ptr`.
- The legacy `integer_record` form remains. It denotes the same structure with
  every member the signature's `int`. The frontend emits it for all-`int`
  records, so existing graphs and receipts are unchanged.

A layout is valid (`IntegerRecordLayout.valid` in Lean; `checkInstructionForms`
in the kernel) when all of the following hold:

- every member lies inside the record at its own alignment;
- the record alignment is a multiple of each member alignment;
- members are in declaration order with pairwise disjoint intervals;
- integer widths are 16, 32 or 64 bits;
- pointer members have exactly the target pointer width.

Bytes outside every member interval are padding. They belong to no member and
carry no evidence.

**Member stores and loads.** `store_member` and `load_member` now accept any
admitted integer kind, which must equal the declared member kind. Stores are
**value-preserving**: the operand must be representable in the member type. A
signed member already required this through the checked conversion. An
unsigned store that would wrap is refused rather than modelled. For all-`int`
records the rule is unchanged.

**Pointer members.**

- `store_pointer SLOT REC MEMBER BIT_OFFSET null|nonnull @L` writes a
  representation constant. It needs the same authority as an integer member
  store.
- `test_pointer LOAN REC MEMBER BIT_OFFSET @L` evaluates `member != NULL` to an
  `int` through a shared loan. It is refused unless the member's cell holds a
  pointer value in the current lifetime. Its definition origin is the separate
  `pointerTest`, never a field read.
- `nonnull` is admitted only for pointers to storage outside every tracked
  resource:
  - a string literal;
  - the address of a file-scope object;
  - the decay of a file-scope array.

A pointer into a tracked allocation, a parameter or a loaded pointer is
refused.

**Lean theorems added or generalized:**

| Theorem | What it states |
|---|---|
| `updatedCells_frame` | A cell write preserves every other cell |
| `updatedCells_written` | The written cell holds exactly the stored value |
| `storeRecord_frame` | Generalized to mixed member kinds |
| `storePointerRecord_frame` | Sibling preservation for pointer stores |
| `executed_pointer_sibling` | As `storePointerRecord_frame`, on the executed instruction |
| `executed_pointer_frame` | A pointer store changes only its backing allocation's content: the store, the fresh-name supply and every other live allocation are unchanged |
| `pointer_effects_confer_no_authority` | Both pointer operations leave the ownership store unchanged |
| `observed_legacy_history` | Now also excludes pointer stores |

## Source profile (frontend and correspondence)

The configured route is unchanged: one fresh `malloc` record, standard `free`,
no parameters. Within it the frontend now also admits:

- records with signed or unsigned `int`, `long` and `long long` members, and
  unqualified data-pointer members;
- `r->m = <int expression>` into a wider or unsigned integer member, through
  Clang's implicit integral conversion;
- `r->p = NULL`, `r->p = "literal"`, `r->p = file_scope_array` and
  `r->p = &file_scope_object`;
- `x = (r->p != NULL)` in either operand order.

Still refused:

- `char`, `short`, `_Bool`, enum, floating, array, union and struct members;
- function-pointer members;
- qualified members;
- other pointer comparisons or uses;
- reads of non-`int` integer members into locals;
- pointer values derived from resources or parameters;
- over-aligned records.

Source correspondence (`typed_memory_correspondence.py`) derives every member's
kind, width and alignment independently of the lowerer:

- the kind comes from Clang's JSON AST;
- width and alignment come from separate `sizeof`/`_Alignof` probe
  compilations (`Translation.type_sizes`, `Translation.type_alignments`);
- offsets come from a separate record-layout dump.

It then compares the graph's header, every store, load and pointer test,
including which member and which representation, against the source on both
allocation outcomes.

## Graph-level and source-level capability

Some behaviour is verified only on hand-written graphs. It is a property of
the engines, not a supported C construct:

- **Conditional initialization.** Members initialized on some paths only are
  correctly rejected or accepted at the join. The source profile has no
  value-dependent branch that could initialize a member conditionally.
- **Allocation replacement.** The release-and-reacquire into the same owner
  slot is correctly treated as a fresh lifetime. The source profile admits a
  single allocation.

Neither is reported as a supported C construct.

## Still unsupported

Unchanged, and refused rather than approximated:

- unions;
- copies of records containing resource-bearing members;
- allocators stored by value;
- callback dispatch;
- per-element cells in arrays of structs;
- replacement (`realloc`) of a typed record;
- whole-record byte operations over padding.

## Qualification

Two checks are in the canonical inventory:

- `contracts/typed-records-graphs`: hand-written graphs; the kernel and Lean
  must agree, and Lean derives returned values;
- `contracts/typed-records`: synthetic source fixtures through the configured
  driver, with native AddressSanitizer values and correspondence mutations.

These are synthetic qualification fixtures, not production evidence. Results
are recorded in [qualification.md](qualification.md).
