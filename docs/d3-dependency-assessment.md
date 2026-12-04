# D2/D3 ordering, composability and the buffer-reader critical path

Status: architectural and dependency assessment only, 2026-12-04. Nothing here
is implemented. It changes no IR, kernel rule, Lean definition, receipt or
qualification result.

Inputs:

- D1 as qualified at `68d6c27` ([typed-records.md](typed-records.md));
- the [initialization model assessment](initialization-model-assessment.md);
- the [buffer-reader assessment](production/http-body-reader-buffer.md),
  whose obligation labels F*, D*, X* and C* are used below;
- the pinned Keel source (`10fad33`), read without modification.

## 1. Ordering: D3 before D2

**D2 is not a semantic prerequisite of D3.**

- A D3 member cell starts uninitialized in every fresh lifetime, as D1 cells
  do. An owned-child or allocator-descriptor member becomes initialized only
  through an explicit store of its kind. Nothing in D3 needs to read a member
  that was never stored.
- The Keel buffer reader never zeroes its record. Its constructor stores every
  member before use, so D2 is not on this target's path.

**The dependency runs the other way.** D2 must define what zero-fill means for
every member kind:

| Kind | Zero-fill gives |
|---|---|
| integer | `0` |
| data pointer | `null`, under a target premise |
| owned child | absent: no child and no release obligation |
| allocator descriptor | designates nothing |

The last two rows only exist after D3. Building D2 first would mean defining
zero for kinds that don't exist yet, or revisiting D2 when D3 lands.

**Implementation-structure dependency:** none. D2 is a single new transition at
the same site as the D1 cells. It does not constrain how D3 is built.

**Recommendation.** Implement D3 first. Defer D2 until the first complete
sequential production lifecycle is established, then implement it as the
generality step for zero-first constructors. Those are about 80% of the
surveyed constructors, but not this target.

## 2. Why typed records and allocator instances are separate routes

### The semantics are already shared

Both routes execute over one Lean state and one kernel state:

| Component | Lean | Kernel |
|---|---|---|
| Ownership and borrowing | `Store` bindings: `owner`, `bytes`, `loan`, `view` | `bindings` |
| Allocation identity and lifetime | `AllocationHistory` (`AllocationName`, `next`, `live`) | `AllocationRecord.incarnation` |
| Captured allocator and extent (and alignment) | `LiveAllocation.evidence : AllocationEvidence` | `AllocationRecord{allocator, extent, alignment}` |
| Field cells | `LiveAllocation.object` (`ScalarRecord`) | `AllocationRecord.cells`/`pointers` |
| Allocator-instance designation | `Binding.designates` in the store | `State.designations` |
| Byte initialization | `.bytes fam k initialized` | `prefixes` |
| Owned children | `AllocationHistory.installed` | `AllocationRecord.installed` |

Release in either route retires the same `LiveAllocation`. The legacy
`destroy_with` and the instance `release_sized` both end the lifetime, and
with it its cells.

### The separation is in admission

**Lean:**

- `instanceProfile` (`ResourceCFG.lean`, the definition near line 3175)
  requires `shape`, `integerRecord`, `sharedFormal`, `projection`,
  `localEntries`, `allocatorAlignments` and `relations` to be absent.
- `decodeFunctionGraphForEntry` requires `instanceProfile` whenever allocator
  instances are declared.
- The invocation op filter admits typed-member operations when
  `integerRecord.isSome`, and instance operations when instances are
  declared. On its own it would compose. The `instanceProfile` guard is what
  excludes the combination.
- `checkedMember` requires `p.shape.isNone`, so typed cells exclude the
  owned-children resource tree.
- `.resize` requires local entries and no `integerRecord`.

**Kernel:**

- The `instanceProfile` flag in `checkInstructionForms` has the same
  exclusions.
- Its per-profile instruction whitelist differs between the two routes.

**Frontend:** three disjoint source routes.

| Route | Requires |
|---|---|
| Allocator-instance callers | every formal is an allocator descriptor |
| Closed `malloc` record | no formals; standard `malloc`/`free` only |
| `storageReceiver` aggregate | a record whose members are all pointers |

**Correspondence:** three separate checkers, one per route:

- `allocator_correspondence.py`;
- `typed_memory_correspondence.py`;
- the aggregate path of the latter.

**Where the guards came from.** Each route was qualified separately, and the
guards kept each qualification closed. Nothing in the shared semantics
requires them. The one semantic gap is alignment, in §3.

### Classification

| Separation | Kind |
|---|---|
| `instanceProfile` excludes typed records | Structural (admission) |
| Typed cells need `allocation.alignment`, which comes only from `allocator_alignment` rows keyed by a family slot. Instance acquisitions have none. | **Semantic: missing premise** |
| Typed cells exclude `shape` (owned children) | Structural, with one semantic question: how the D3 owned kind relates to `installed` |
| Separate correspondence checkers | Structural, but most of the work |
| Frontend routes disjoint by formals | Structural (the "non-descriptor formals" blocker) |
| `resize` only with local entries | Structural (admission), plus a missing instance resize contract row |

## 3. Composability

**Principle.** A typed-field operation depends only on:

- a live allocation whose captured extent covers the record;
- alignment evidence that covers the record's alignment;
- the authority the operation needs: direct or exclusive for a store, shared
  for a load or test.

It does not depend on the allocation's provenance: standard family, declared
allocator instance, or owned child of another record.

The orthogonal components and their compatibility conditions:

| Component | State | Compatibility condition with typed cells |
|---|---|---|
| Allocation identity and lifetime | `AllocationHistory` | Cells belong to exactly one `LiveAllocation` and die with it. Already true. |
| Allocator instance and captured extent | `evidence.allocator`, `evidence.extent`, `designates` | `layout.bytes ≤ extent`. Already checked by `checkedMember`. |
| Alignment | `evidence.alignment` | Must be present and a multiple of the record alignment. **New source** for instance allocations: an explicit, per-interface alignment guarantee declared in the allocator contract and captured at acquisition. This is a trusted premise, as `malloc`'s guarantee is today. |
| Typed aggregate layout | `IntegerRecordLayout` | Program-global and declaration-bound. No change. |
| Spatial access permission | Member interval inside the extent, plus loans | Member access is the bounded access. Whole-owner `read`/`write` on byte storage stays refused (the [owner-access experiment](owner-access-admission.md)). |
| Field initialization | Cells | Independent of byte prefixes. D1 adds no bridge. |
| Scalar and opaque pointer value evidence | `CellValue` | Values carry no authority. Already proved (`pointer_effects_confer_no_authority`). |
| Resource-bearing fields (D3) | New cell kinds that **refer to** existing authority: `installed` for owned children, `designates` for descriptors | The authority stays where it is today. The cell records which member holds it. |
| Borrowing and ownership | Store | Unchanged. |

**Can this be done incrementally? Yes.**

- Each relaxation only admits graphs that are refused today. An already-admitted
  graph keeps its exact transition sequence, so its verdict, witness and
  receipt are unchanged.
- D1 showed this in practice: the legacy `integer_record` form, five
  identical receipts and an identical regression.

**Recommended structure.** Replace the exclusion guards with compatibility
conditions on the components. Don't add a "typed instance profile".

Concretely:

- Lift `integerRecord` and `allocatorAlignments` out of `instanceProfile`.
- Admit typed-member operations wherever a layout is declared, subject to the
  alignment-evidence condition.
- Keep every other exclusion until a later step needs it.

Correspondence is where composition costs most. The allocator checker and the
typed-memory checker each enumerate source paths and compare event sequences.
The composable form is one path enumerator with pluggable event classes
(acquire/release, member store/load/test, descriptor copy). Extending the
allocator checker with the member events, and retiring the duplicated paths
later, is the incremental way to get there.

**Not proposed:**

- a general merge of all profiles;
- shared inputs or local providers inside instance invocations;
- changes to scalar-graph exploration;
- any rewrite of qualified checkers.

## 4. Bounded D3 proposal

Three steps, each qualified on its own like D1: kernel and Lean agreement,
Lean theorems, synthetic fixtures, both platforms.

### D3a. Typed records in allocator-instance allocations

A compatibility step, not a new kind.

**Formal:**

- The allocator contract declares an alignment guarantee for the interface.
- The acquisition captures it in `evidence.alignment`.
- `instanceProfile` no longer excludes `integerRecord`. The kernel follows.

**Theorem obligations:**

- the existing `checkedMember`, frame and release theorems hold unchanged;
- a new lemma: the alignment captured at an instance acquisition equals the
  contract premise.

**Source:**

- the allocator-instance route admits a record allocation
  (`T *r = acquire(d, sizeof(T))`) and D1 member operations on it;
- `allocator_correspondence.py` gains the member events.

**Negative controls:**

- a record wider than the extent;
- missing or insufficient alignment premise;
- member access after `release_sized`;
- stale cells after reacquisition through a different instance;
- a member store through a shared loan.

### D3b. Allocator-descriptor member kind

**Cell value:** `descriptor (instance)`.

**Operations:**

- `store_descriptor r m d` copies `d`'s designation into the cell, like
  `allocator_copy` into storage.
- `load_descriptor l m d'` copies the cell's designation into a descriptor
  slot `d'` through a shared loan.

`allocator_require` and `release_sized` then use `d'` unchanged.

**Lifetime:** the cell dies with the record. A stale cell cannot designate
anything for a new record. This replaces the unsound-by-convention field-slot
design of the earlier experiment.

**Theorems:**

- a descriptor cell's designation equals that of the source descriptor at the
  store;
- a load reproduces it;
- no operation creates designation from a non-descriptor value;
- zero-fill, if D2 comes later, yields "designates nothing".

**Negative controls:**

- allocator substitution: storing `a` and releasing through a cell loaded
  while it held `b`;
- a same-typed sibling descriptor member swapped;
- a descriptor read from an uninitialized cell;
- a descriptor read from a released record;
- a descriptor read after reacquisition.

### D3c. Owned-child member kind

**Cell value:** `owned`. The authority itself remains the existing
`installed (receiver lifetime, member, child lifetime)` relation.

**Operations:**

- Storing a fresh owner into the member moves the owner's authority into the
  record. The source slot is vacated, as in the existing field installation.
- Loading the member for release or borrowing resolves the installed child.
- An overwrite while a child is installed is refused.
- Releasing the record while a child is installed is refused (`CR004`).

This needs the cell/`shape` exclusion replaced by the compatibility condition
"owned members are the shape's children".

**Theorems:** reuse `checkBoundRelease`, `hasProjectedRelease`,
`old_field_unusable` and the installed-uniqueness invariants; add the cell/
`installed` correspondence lemma.

**Negative controls:**

- double release through the member;
- a leak on record release;
- an overwrite that leaks;
- use after the child's release;
- zero-derived ownership: a `null` or uninitialized owned member never
  authorizes a release.

**Out of D3:**

- nested member paths;
- callback members;
- symbolic extents;
- resize;
- `memcpy`;
- non-descriptor formals.

## 5. The complete known critical path for the buffer-reader lifecycle

Each dependency is classified by what it needs:

- **Reuse:** existing semantics, already qualified in some profile.
- **Source:** frontend lowering, contract or correspondence work.
- **Formal:** new formal semantics.

| # | Dependency | Keel site | Class | Notes |
|---|---|---|---|---|
| 1 | Non-allocator parameter admission | factory `req`, `user_data` | Source; Reuse | `req` is unused. `(size_t)user_data` is an unconstrained entry `size_t`, which the typed scalar profile already models as an entry value. Needs admission alongside descriptors. |
| 2 | Allocator validity predicate | `kl_allocator_ops_valid(alloc)` | Source (contract) | A pure predicate row. Its meaning (F1) is a trusted contract premise; the branch is ordinary. |
| 3 | D3a: typed records in instance allocations | `kl_malloc(alloc, sizeof(KlHttpBufReader))` | Formal (alignment premise); Source | §4 |
| 4 | Nested aggregate member paths | `br->base.on_data` … | Source; small Formal | Flatten nested members to paths with offsets. Cells keyed by path. |
| 5 | Opaque function-pointer initialization | `br->base.* = buf_*` | Formal (small) | A `callback (initialized)` cell, like D1 `nonnull`. **It confers no callback identity, dispatch correctness or retention claim.** |
| 6 | D3b: allocator-descriptor member | `br->alloc = alloc`; `kl_free(br->alloc, …)` | Formal; Source | §4 |
| 7 | Runtime-sized allocation | `kl_malloc(alloc, init_cap)`, `init_cap = min(1024, max_size)` | Reuse (symbolic extents, typed scalar profile); Formal (capture at instance acquisition) | Sized release must equal the captured symbolic extent |
| 8 | D3c: owned-child member | `br->data = kl_malloc(…)` | Formal; Source | §4 |
| 9 | Extent relation `cap` ↔ extent of `data` | F4, X1, D2 | Reuse (`extent_relation`, `close_restores_extents`) | Must compose with cells (5 and 8) |
| 10 | Initialized-through `len ≤ cap`, prefix of `data` ≥ `len` | F4, D5, D6 | Reuse (`initializedThrough`, `scalar_initialized`) | Typed scalar profile |
| 11 | Field-loaded `size_t` arithmetic | D1 | Reuse (checked arithmetic); Source | Operands loaded from cells |
| 12 | Failure-preserving replacement | `kl_realloc(br->alloc, br->data, br->cap, new_cap)` | Reuse (`try_replace`, `failure_preserves_storage`); Formal (instance resize contract row) | D2–D4 |
| 13 | Checked copying | `memcpy(br->data + br->len, data, len)` | Reuse (views, prefix append); Source (`memcpy` window contract, borrowed source) | D5 |
| 14 | Exclusive receiver entry with record invariant | `buf_on_data`, `buf_destroy` (`self` cast to `KlHttpBufReader *`) | Reuse (`aggregate_mut`, `aggregate_drop`); Source (first-member downcast) | The downcast is the inverse of 15 |
| 15 | First-member export | `return &br->base` | Formal (not in the invocation profiles) | F6 |
| 16 | Destruction | `buf_destroy` | Depends on 6, 8, 9, 14 | X1–X3 |
| 17 | Caller discharge | factory, then `destroy` | see below | C1 |

**Callbacks: initialization versus identity.**

- Dependency 5 establishes only that the four members were written with
  addresses of functions. That is enough for the constructor's
  initialization obligations.
- Knowing *which* function each member designates is callback identity. That
  is F7, and it needs a declaration-bound function-designator value plus a
  link from that designator to the provider's verified contract.
- Proving that a call through the member reaches that provider is dispatch
  correctness.
- Proving what the caller keeps and when it stops calling is retention, C2.

None of these three is in the proposed steps.

**First complete lifecycle with direct provider calls.** `buf_on_data`,
`buf_on_complete`, `buf_on_error` and `buf_destroy` are `static`. No caller
outside `http_body_reader_buffer.c` can call them directly; Keel reaches them
only through the stored function pointers. So:

- **Through production entry points only.** A complete lifecycle needs
  callback identity and dispatch: dependency 5 extended to F7, plus C1.
  That is beyond D3.
- **Through direct calls to static providers.** This is possible only from a
  harness that includes the unchanged `.c` file in the same translation unit.
  The verdict would be *production-interface-caller* evidence, not a verified
  *production lifecycle*. The minimum scope for that harness is dependencies
  1–16 without 15: the harness keeps the `KlHttpBufReader *` and never
  exports through `base`.

**Minimum for the first sequential lifecycle (same-TU harness):** D3a–c
(3, 6, 8), plus 1, 2, 4, 5, 7, 9, 10, 11, 12, 13, 14 and 16. That covers obligations
F1–F5, D1–D6 and X1–X3. Of the 19, it leaves F6, F7 and C1–C3 open.

## 6. Expected obligations discharged per step

Nothing in a production function verifies until the factory's formals (1) and
its predicate (2) are admitted. Before that, each step yields only synthetic
fixtures plus a production-interface probe of the same shape.

| Step | Production functions verified | Obligations newly expressible (on probes) | Obligations discharged on production bodies |
|---|---|---|---|
| D3a | 0 | F2, F3 with a record allocation | 0 |
| D3b | 0 | F5; X2 with the release through the field | 0 |
| D3c | 0 | F4 (ownership part); X1 (shape) | 0 |
| + 1, 2, 4, 5, 7, 9 (factory prerequisites) | the factory: F1–F5 | — | 5 (F1–F5) |
| + 14, 16 (destroy) | `buf_destroy` | — | 3 (X1–X3) |
| + 10–13 (append) | `buf_on_data` | — | 6 (D1–D6) |
| `buf_on_complete`, `buf_on_error` | need only 14 | — | none of the 19 apply |
| 5 extended to F7, 15, dispatch, C1–C3 | lifecycle | — | F6, F7, C1–C3: research, not proposed |

These are expectations, not commitments. Each will be measured as D1 was.

## 7. Risks of profile proliferation

- **Combinatorial qualification.**
  - Each special profile multiplies the inventory and the correspondence
    checkers. The three existing source routes already duplicate path
    enumeration and header checks.
  - A "typed instance" profile would add a fourth route. The next target that
    combines different features would want a fifth.
- **Silent semantic divergence.**
  - The same operation can mean different things in different profiles. For
    example, alignment evidence exists in one route and is absent in another.
  - A feature then appears to work while being unsound or vacuous in a
    neighbouring route.
  - The owner-access experiment was exactly this kind of mismatch.
- **Target-shaped design.** A profile built to admit one production record
  encodes that record's accidents: member order, the absence of zeroing,
  static callbacks. Compatibility conditions on shared components don't.
- **Receipt meaning.** A receipt names a profile implicitly through its graph
  header. Many overlapping profiles make it harder for a reader to know which
  semantics a receipt certifies.

**Mitigation, as recommended above:**

- replace exclusion guards with explicit compatibility conditions, one at a
  time, each qualified;
- move correspondence towards one path enumerator with event classes;
- keep the legacy wire forms so existing receipts keep their meaning.

## 8. Recommendation summary

1. **Order:** D3 (a → b → c) before D2. Defer D2 until the first sequential
   lifecycle exists.
2. **D3a first:** typed records in instance allocations, by compatibility
   condition. It adds one trusted premise: the allocator interface's alignment
   guarantee.
3. **Then D3b, D3c.** Expect no production obligation discharged until the
   factory prerequisites 1, 2, 4, 5, 7 and 9 also land.
4. **Callbacks:** treat callback identity and dispatch (F7, C1–C3) as
   separate research. Classify any lifecycle verdict reached before them as
   production-interface-caller evidence from a same-TU harness.
