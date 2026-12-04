# D3a: typed storage independent of allocation provenance

Status: **qualified on arm64 macOS and x86-64 Linux.**

- Commits: `e9ded36` (engines), `ea29cf8` (frontend and correspondence) and
  `5db0943` (registration and documentation).
- Commit `5db0943861f38ee249f899119498a61924bf493b`, tree
  `51bd9c2c3e3192976497fc42f4a44f97e8fe65c9`.
- Release tier on macOS: 57 of 57.
- Hosted run 47322262687 passed all four jobs.

D3b, D3c and D2 have not been started.

The [D3 dependency assessment](d3-dependency-assessment.md) chose this step. It
makes the [D1 typed member cells](typed-records.md) available to allocations
made through declared allocator instances. It does so by replacing a
mutually exclusive admission guard with an explicit compatibility condition.
There is no combined profile, no production-specific route and no new
resource model.

## What changed

**Formal model (both engines).**

- The allocator-instance profile no longer excludes a configured typed record
  or alignment premises.
  - Lean: `instanceProfile`.
  - Kernel: the `instanceProfile` flag in `checkInstructionForms`.
- In their place is one **compatibility condition**: every `allocator_alignment`
  premise must name a declared allocator instance.
- The existing check still applies: each premise must be bound to an
  acquisition by that instance.
- Typed-member operations were already admitted wherever a record is
  configured, so they now apply to instance allocations unchanged.

No instruction, transition, cell kind or release rule was added. The wire forms
`typed_record`, `integer_record` and `allocator_alignment` already existed.

**Alignment premise.** Typed access needs the live allocation's captured
alignment evidence. In the existing semantics that evidence comes only from an
`allocator_alignment A N` premise, captured into the allocation at each
acquisition by `A`. D3a sources that premise from the allocator contract:

- The `allocator_acquire` row may declare `"alignment": N` (a power of two,
  at most 65536). It states the alignment of every successful acquisition
  through that interface.
- The premise is bound to the interface and its acquisition operation. The
  frontend attaches it only to the instance that performs an acquisition into
  a record-typed pointer whose members are then accessed.
- It is recorded in the receipt's `requires`, for example:
  `allocator contract pool_alloc: declared alignment guarantee of 16 bytes for
  every successful acquisition (a declared premise, not proved of the
  implementation)`.
- **It is a declared guarantee, not a proved property.** Nothing in CRust
  inspects the allocator's implementation. The native harness only exercises
  allocators written to honour the declaration.
- It is never inferred from allocator names, pointer types, allocation sizes or
  native runs.
- Without a declared guarantee no premise is emitted, and both engines refuse
  every typed access (`CR008`). They also refuse when the declared alignment is
  below the record's.

**Source.**

- An instance acquisition into `struct T *` records the record type. Nothing is
  bound until a member of the record is accessed.
- At the first access, the D1 layout is bound and the alignment premise
  attached.
- Instance graphs that never access a member are byte-identical to before.
- The admitted member operations are those of D1, plus:
  - `int` locals initialized from a member load or `member != NULL`;
  - `return` of such a local.
- One configured record per invocation, as in D1.

**Correspondence.**

- `allocator_correspondence.py` now covers typed-member operations **on its
  own path traversal**:
  - the same acquisition-outcome enumeration;
  - the same event comparison;
  - the same source-to-slot bijection.
- The new events are member store, pointer store, load and pointer test. Each
  load or test must be bracketed by exactly one shared loan.
- The record header is compared with a row derived independently by the new
  shared module `record_members.py`, from the AST, a separate record-layout
  dump and separate `sizeof`/`_Alignof` probes.
- Each alignment premise must name an acquiring instance and equal the
  contract's declared value.
- `typed_memory_correspondence.py` now imports its member classifier from the
  same module. Nothing else was duplicated, and neither checker was rewritten.

## Composition theorems (Lean)

| Theorem | Statement |
|---|---|
| `typed_effects_preserve_store` | `storeMember`, `loadMember`, `storePointer` and `testPointer` all have the identity ownership projection. No owner, loan or `designates` binding changes, so no ownership, borrowing or allocator designation is conferred or altered. |
| `installObject_preserves_allocation` | Installing a record keeps every lifetime's identity and captured evidence (allocator, extent, alignment) and the fresh-name supply. No retired lifetime is revived, because absent lifetimes stay absent. |
| `executed_typed_store_preserves_evidence` | An executed typed store changes no allocation's identity or evidence, no fresh name and nothing in the ownership store. |
| `typed_reads_preserve_history` | Loads and pointer tests leave the allocation history unchanged. |
| `checkedMember_requires_evidence` | Typed access requires the live lifetime, a valid configured layout, captured alignment that is a multiple of the record alignment, and a captured extent covering the record. |

The D1 theorems still apply unchanged: sibling frames, sibling-cell
preservation and no-authority pointer cells.

## Graph-level and source-level capability

**Source fixtures** are synthetic. They run over two independent synthetic
interfaces:

| Interface | Descriptor position | Copy semantics | Declared alignment |
|---|---|---|---|
| `pool` | first formal | copies preserve the instance | 16 bytes |
| `arena` | last formal | copies designate nothing | 8 bytes |

**Graph-only cases.** These have no counterpart in the admitted source subset.
They are reported as graph-level capability, not as supported C:

- loan conflicts during a store;
- alignment premises on another or non-instance allocator;
- premises on instances that never acquire.

## Still excluded

The allocator-instance profile still excludes:

- local providers;
- aggregate packages and owned children (`shape`), which is D3c;
- shared inputs;
- projections;
- extent relations;
- typed scalar graphs.

These guards remain mutually exclusive until a later step needs them.

## Qualification (arm64 macOS, local)

| Check | Result |
|---|---|
| `contracts/typed-instances-graphs` | 19 hand-written graphs; the kernel and Lean agree on all 19; Lean derives 3 returned values |
| `contracts/typed-instances` | 17 fixtures over 2 interfaces: 7 verified (Lean value = native ASan value, all 5 acquisition-failure schedules leak-free, the declared premise appears exactly once in `requires`); 8 rejected (`CR008` uninitialized read, `CR001` read after release, `CR008` stale reacquisition, `CR006` wrong instance, `CR008` wrong size, `CR008` short extent, `CR008` no declared alignment, `CR008` weak declared alignment); 1 unsupported (two records); native runs confirm read-after-release, wrong instance and wrong size |
| Correspondence-only corruptions | 6 graphs accepted by both engines and refused by correspondence: same-typed sibling load, pointer representation flip, premise stronger than the contract, changed member alignment claim, extent and release size changed together, acquiring and releasing instance changed together |

**First full run (failed, preserved).** The release tier gave 56 passed and 1
failed: `contracts/sizeof-extents`. Results are in
`/private/tmp/crust-d3a-qual/results` on the qualification host.

- The fixture `undersized_access` changed outcome, from unsupported to rejected
  by both engines with `CR008`, as described in
  [sizeof-extents.md](sizeof-extents.md). The cause is D3a admitting typed
  access in the instance route.
- Correction: that fixture's expectation in
  `tests/contracts/sizeof_extents/suite.json`. Nothing else changed.

**Final full run (passed).** The release tier gave 57 passed, 0 failed and 0
blocked:

- production-function: 3 passed;
- production-interface-caller: 2 passed;
- total time: 2,212 s;
- the snapshot manifest was unchanged at the end of the run.

**Receipts and graphs unchanged.** 19 receipts were compared on status,
ownership, requirements, guarantees, lowering (including the graph), source
correspondence and contract digest. All are identical:

- against the committed ones: Stage A (2), Stage B (1), typed memory (2);
- against the qualified D1 run: D1 typed records (7), `sizeof` extents (7).

**Remaining mutually exclusive admission guards.** Still in `instanceProfile`
and the kernel flag:

- local entries;
- `shape` (aggregate packages and owned children);
- shared inputs;
- projections;
- extent relations;
- typed scalar graphs.

Also unchanged:

- typed cells still require `p.shape.isNone`;
- `resize` still requires local entries and no record.

None of these was needed for D3a.
