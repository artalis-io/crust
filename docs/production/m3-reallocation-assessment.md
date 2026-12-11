# M3 assessment: allocator-instance reallocation in record providers

Status: **assessment (2026-12-10), implemented as M3 (uncommitted, for review):** see
[../receiver-reallocation.md](../receiver-reallocation.md). Two refinements were made in
implementation, per the authorization:
- §6's separate `SYMBOL` operand is replaced by capturing `NEW`'s own symbol as the
  replacement's extent;
- the install and re-relation are bound to the successful resize by an explicit
  `PendingReplacement`, discharged only by the extent store, with a restricted window and
  no return while pending.

R2–R4 are published at Keel `ee63966` (PR #595): see
`tests/ownership_adoption/keel/kl_realloc.contract.ee63966.json`. The assessment below is
otherwise unchanged. It covers
`buf_on_data` lines 33–36 at Keel `cab77b02`. It sits in the context of
[buffer-reader-lifecycle-assessment.md](buffer-reader-lifecycle-assessment.md)
(obligations D2–D4) and [../scalar-assignment.md](../scalar-assignment.md) §6.

```c
33  char *new_data = kl_realloc(br->alloc, br->data, br->cap, new_cap);
34  if (!new_data) return -1;
35  br->data = new_data;
36  br->cap = new_cap;
```

## 1. Keel's published `kl_realloc` contract (`cab77b02`, `include/keel/allocator.h`)

**Published:**

| Guarantee | Where |
|---|---|
| A failed realloc returns NULL and leaves the original block allocated and unchanged, at its old size and alignment, still owned by the caller | The allocator obligations, and the `kl_realloc` documentation ("On failure the original allocation is left intact and still owned by the caller") |
| A successful realloc returns a block aligned to `KL_ALLOC_ALIGNMENT`, whether it moved or not, grew or shrank | The allocator obligations |
| `new_size > 0` is a precondition: "Keel never resizes to zero, and a zero size is not part of the allocator contract … its outcome is unspecified" | `kl_realloc` |
| The call goes through the allocator instance passed (`a->realloc(a->ctx, …)`) | `src/allocator.c` |

**Not published.** These are reported as missing; none of them is assumed:

| Missing guarantee | Consequence for CRust |
|---|---|
| **Content preservation:** the first `min(old_size, new_size)` bytes are kept | The new child's initialized prefix must be **0**, not `min(initialized, new)`. That is harmless for `buf_on_data`'s safety, because `memcpy` writes and nothing reads. A later "`len` bytes are initialized" invariant (for readers of the body) would need Keel to publish preservation. |
| **Success transfers the old block:** after a successful call the old pointer is no longer owned by the caller and must not be used or freed | Implied by "Resize allocation" and the failure clause, but not stated. CRust needs it to retire the old lifetime. Until Keel states it, it would be an explicit trusted premise (as the failure clause already is). |
| **`ptr == NULL`:** `kl_realloc` says "Existing allocation (may be NULL)", but the allocator obligations do not say what `realloc(ctx, NULL, old_size, n)` does | `buf_on_data` never reaches it (§3), so it is not needed. A contract admitting a null child must refuse the call. |
| **`old_size` must equal the block's current size** | A precondition implied by "Previous allocation size". CRust **checks** it, not assumes it: the old size must be the child's captured extent, through the E6 relation (`cap` holds the child's extent symbol). |

### Keel's own assessment (2026-12-10, read-only, at Keel `main` `d15a0b23`)

The Keel workstream assessed these questions at CRust's request and changed
nothing in Keel.

| Guarantee for a successful realloc of a non-null block to a positive size | Keel's finding |
|---|---|
| (a) Alignment | **Published** for every allocator, default and custom (`allocator.h:16`, `:19–20`) |
| (b) `new_size` usable bytes | **Implied** only |
| (c) The old allocation's lifetime ends | **Absent:** no wording anywhere |
| (d) The first `min(old, new)` bytes are preserved | **Absent:** only a UEFI README mentions copying. Whether added bytes are initialized is not stated either. |
| (e) Failure leaves the original intact and owned | **Published** for every allocator (`:21–22`, repeated at `:124–125`) |
| (f) Instance provenance | **Implied** only. If it is ever stated, "same instance" can only mean the same ops and ctx: the vtable is copied by value (`:90`), and Keel itself frees a reallocated block through a copy. |

- **Pointer identity versus lifetime.** Nothing says whether an equal address
  is a new or the same allocation. No Keel call site relies on the address:
  all 37 `kl_realloc` sites reassign from the result and never use the old
  pointer after success, `buf_on_data` included.
- **`ptr == NULL`.** Every in-tree implementation treats it as
  `malloc(new_size)`, and about 20 call sites pass NULL with `old_size` 0.
  This is consistent but **unstated**.
- **Zero size.** A stated precondition, never checked at run time. Every call
  site's arithmetic gives a positive size. Implementations differ on 0 (UEFI
  frees and returns NULL), so it stays outside the contract.
- **Implementations.** All 63 in-tree realloc hooks meet (a)–(f) at block
  level. UEFI guarantees only 8-byte alignment. Some test allocators have
  bookkeeping bugs that affect only their own counters.
- **Status.** A documentation-only amendment stating (b), (c), (d), (f) and
  the NULL behaviour is drafted on the Keel side. It is **not reviewed or
  published**. Until it is merged, (b), (c), (d) and (f) are unpublished.

### Keel's amendment at `ee63966` (assessed 2026-12-10, read-only; **not promoted**)

**The revision.**
- `ee63966dcffc2f9392d22fb4d2d8f1f1cf8a3278`, tree `b9c3bd60…`, PR #595.
- A good signature from the maintainer key (fingerprint `…F0F8DBD206844EC1`).
- On `origin/main`, descended from `cab77b02`.
- Between `cab77b02` and `ee63966`, the files of `buf_on_data`'s translation
  unit change in **comments only**: `allocator.h`, and one field comment in
  `http_body_reader.h`. `http_body_reader_buffer.c` is unchanged.

**Published wording** ("Obligations of every allocator", `allocator.h:19–37`;
`kl_realloc`, `:135–139`), for a live block from this allocator at `old_size`
and `new_size > 0`:

| Premise | Wording at `ee63966` |
|---|---|
| R1. Failure | "returns NULL and leaves the original block allocated and unchanged (its contents, its size and its alignment), still owned by the caller", released with `old_size` |
| R2. The old lifetime ends | "The original allocation has ended, even when the returned pointer equals ptr: the caller must not access, resize or free it, and no pointer into it kept from before the call stays valid" |
| R3. Same allocator | "The block belongs to the same allocator …, who releases it through that allocator with size new_size". "The same allocator means the same ops and the same ctx", and a by-value copy is the same allocator. |
| R4. Extent | "a block of **at least** new_size usable bytes". CRust's captured extent `new_size` is therefore a lower bound, which is sound. |
| Alignment | Aligned to `KL_ALLOC_ALIGNMENT`, whether the block moved or not |
| Contents | The first `min(old_size, new_size)` bytes are preserved; bytes past `old_size` are indeterminate. Now published, but **not used in M3** (decision D2: initialized prefix 0). |
| `NULL` | `realloc(ctx, NULL, 0, new_size)` behaves as `malloc(ctx, new_size)`. Published, but **excluded from M3**. |
| Zero size | Still outside the contract |

**Qualification state at assessment.**
- The PR checks on this SHA passed: CI, CodeQL and TLA+ (`TLA+` after one
  rerun, run 48539823743).
- The post-merge `push` runs on `main`, verified by CRust with `gh run list`,
  all succeeded except Benchmark:
  - CI (48557507528), TLA+ models, CodeQL, Docs and OpenSSF Scorecard: success;
  - Benchmark: failed, as below.
- The `push` Benchmark run (48557507344) failed before any Keel code was built
  or run, as CRust confirmed from the job log:
  - Linux epoll failed in its "Install deps (Linux)" step. `apt-get update`
    fetched only the packages.microsoft.com index, then
    `apt-get install -y wrk` failed with "Unable to locate package wrk".
  - io_uring and kqueue were cancelled.

  This is a runner-environment failure, unrelated to the change. Keel reports
  that the previous five `main` Benchmark runs succeeded.

**Not promoted.**
- R2–R4 stay classified as approved generic premises, with this revision
  recorded as their candidate published source.
- Promotion to "published by Keel at `ee63966`" needs:
  - post-merge CI on `main`: **complete**, all green except the Benchmark
    environment failure;
  - a CRust pin proposal for `keel-alignment` (currently `cab77b02`);
  - your approval.
- No pin moves.

## 2. What CRust already has

| Need | Existing semantics | Gap for M3 |
|---|---|---|
| Success and failure outcomes, failure preserving the original | Lean `resizeBytes` with `FailureEffect.preserve`; theorems `resize_outcomes`, `resize_live_inventory`, `failure_preserves_storage` (via `replacement`); native `Guard::Resize` with `ResizeFailure::Preserve` | The byte profile only: the size must be a **literal** (`p.literals.lookup key`), and the binding must be `.bytes`. The entry child is `.owner (some inst)` with a symbolic captured extent. |
| A fresh lifetime, independent of numerical address (same or different address) | `byte_resize_at_reused_address`: even when the addresses are equal, the lifetime differs and old views expire; `success_retires_old`, `old_field_unusable` | Reusable as stated: CRust identifies allocations by lifetime (native incarnation), never by address |
| Captured instance provenance | Sized acquisition in the instance profile: `allocator_require` checks that the evaluated descriptor designates the instance, and the result captures it (`allocatorTag(instance)`) | Resize must use the same designation check on `br->alloc` and capture the same instance |
| Outstanding loans and aliases | Resize requires the old slot `permitted` (no loan) and a vacant result; `resize_excludes_active_view` | Reusable. For the receiver, the exclusive borrow (E3) already excludes caller loans into the record and its child. |
| Temporary ownership before installation | The result slot `tmp` owns the new lifetime, and `old ≠ tmp` | Reusable: `new_data` is a local owner until line 35 |
| Installation into an owned member | `Move` of a local owner into an owned field (owned-children and factory routes) | Outside the M1 exclusive authority list, which allows release through the member and nulling only |
| The extent relation (E6) re-established by storing the captured symbol into `cap` | `store_value` relates `cap` to an installed child whose captured extent is exactly the stored symbol (M2b), **creation only** (`relatesTo` requires the factory's `ownedExtents`) | Must apply to a child installed in the receiver's record lifetime |
| A symbolic, positive new size | `positiveKey` (a literal, or a token whose range excludes 0); M2c/M2d path facts | The resize request should accept a symbol whose positivity is **entailed** by the path facts (`1 − new ≤ 0`) |
| The receiver invariant at every return | `borrowChild` (Lean) and `borrowedReturn` (native): the child must be **the entry child** (`identity = .incoming c.slot`; native `incarnation == entry`), from the instance, installed, related to `cap`, with no loan | A reallocated child has a fresh lifetime, so it always fails (`CR007`). See §4. |

The legacy literal-profile route (`resize_nullable_positive` → `try_resize`,
`docs/conditional-allocation.md`) is Python-only and keyed on heap families,
not allocator instances. Its theorems carry over; its front end does not.

## 3. Zero size and null `ptr` on the production path

- **`new_cap > 0` holds on the reallocation path.** It is derivable with
  M2c/M2d facts alone, needing no allocator limit or caller bound:
  - the branch condition `len > br->cap − br->len` gives `len ≥ 1`, so
    `need = br->len + len ≥ 1` and `need > cap`;
  - lines 28–29 give `new_cap ≥ need`;
  - line 31 lowers `new_cap` to `max_size` only when `max_size > 0`, and then
    line 18 has established `need ≤ max_size`.

  So `new_cap ≥ need ≥ 1` on every path reaching line 33. M3 should **check**
  `new_size > 0` as an entailed obligation, like checked arithmetic, and
  refuse otherwise.
- **`br->data` is never null on this path.** The factory never exports a null
  `data`: it returns NULL instead (lines 79–82). It allocates
  `init_cap = min(1024, max_size)` when `max_size > 0`, and 1024 otherwise,
  which is positive. No provider nulls the child:
  - `buf_on_data` keeps it on failure;
  - `buf_on_complete` and `buf_on_error` do nothing;
  - only `buf_destroy` releases it.

  `buf_on_data`'s contract can therefore premise a **live** (non-nullable)
  child, a premise the factory's exit establishes. A nullable child would
  reach `kl_realloc(…, NULL, cap, …)`, whose allocator semantics are
  unpublished, so it must be refused.

## 4. The receiver invariant

**What stays fixed:**
- the receiver's identity and lifetime: the record (`e.root`) keeps its
  incoming lifetime, instance, extent, evidence and descriptor;
- the caller's ownership (`borrowHolds` already checks all of this);
- the authority model: an operation list per receiver mode.

**Proposed generalization of `borrowChild` / `borrowedReturn`.** Replace "the
child is the entry child" by "the child is live from the premised instance,
installed in this record lifetime at its owned member, related to its extent
member, and not loaned". Concretely, keep every current conjunct except
`identity = .incoming c.slot` (natively, `incarnation == entry`), which
becomes:
- `installed c.slot = (incoming root, member, child.identity)`;
- `related c.slot = (incoming root, cap)`, for the child's **current**
  lifetime.

**This is not a weakening, for three reasons:**
- **Coverage.** The entry premise (E5/E6) only ever stated "a live child,
  installed and related". The identity was never visible to the caller,
  which holds the record exclusively and so holds no alias of the child.
- **No leaks or orphans.** The existing "every other slot vacant" conjunct
  still excludes a leaked old child or an orphaned `new_data`.
- **Single source of replacements.** The only way to obtain a different child
  is the authorized resize. Acquisition stays outside the exclusive list.

**Suspension.** Between a successful resize (old child retired, member
vacated) and line 36 (`cap` re-related), the invariant does not hold. That
is admitted because the invariant is checked **at every return**, as now, and
there is no return, call or dispatch in between. A return on that interval
would fail:
- with a vacated member: `CR007`;
- with the old extent relation: `CR008`.

The failure edge (line 34) returns with the original child untouched, which
satisfies the invariant under the preserve policy.

## 5. Allocator contract premises (approved 2026-12-10 as generic premises)

M3 uses only what is listed here. **Approved:** R1–R4 as a generic
reallocation contract, each recorded with its actual provenance, and the
configured alignment guarantee preserved.

**Production gating.** Production evidence that depends on R2–R4 is **not**
admitted until Keel's allocator-contract amendment is merged and qualified.
Its exact revision and wording will then be assessed, and a premise is never
promoted automatically.

The generic implementation and its synthetic qualification may proceed after
the implementation review.

**Allocator-instance identity** is Keel's ops-and-ctx semantics, never
descriptor-address equality. This is the existing CRust model
([../allocator-instances.md](../allocator-instances.md)):
- an instance is what a descriptor *designates*;
- a whole-descriptor copy designates the same instance only under
  `copy: same_instance`, justified because dispatch reads only `ops` and
  `ctx`.

The resize captures the instance designated by `br->alloc` at the call, and
R3 states that the result belongs to that instance.

| Premise | Status in Keel at `cab77b02` | Use in CRust |
|---|---|---|
| **R1. Failure preserves:** NULL, with the original block allocated, unchanged and owned by the caller | **Published** for every allocator (`allocator.h:21–22`, `:124–125`) | The failure edge leaves the store unchanged: identity, extent, provenance, installation and evidence |
| **R2. Success transfers:** the old block's lifetime ends and the returned block is the caller's | **Absent** (Keel assessment, item c). Every Keel call site behaves accordingly. | An explicit trusted premise row in the receipt, until Keel publishes it |
| **R3. Same instance:** the result belongs to the same allocator, meaning the same ops and ctx, and is released through it | **Implied** (item f). `kl_realloc` calls `a->realloc` (`src/allocator.c:22`); the vtable is copied by value. | An explicit trusted premise row. The instance is the one the receiver's descriptor designates, as for `release_sized`. |
| **R4. Extent:** the result has `new_size` usable bytes | **Implied** (item b) | An explicit trusted premise row: the result's captured extent is the request |
| Alignment (configured `KL_ALLOC_ALIGNMENT`) | **Published** (`allocator.h:19–20`) | Preserved as a premise of the result, with the same derived binding as `kl_malloc`. Not needed for a `char` buffer. |
| Content preservation | **Not published** | **Not used:** the new initialized prefix is 0 |
| `ptr == NULL` | Unspecified for allocators | **Excluded:** M3 admits a non-null child only |
| `new_size = 0` | Unspecified | **Excluded:** M3 requires `new_size ≥ 1` entailed on the path |

R2–R4 are the same kind of behavioural premise as today's allocator trust for
`kl_malloc` and `kl_free`. They are stated in the receipt and are never
silently assumed. If Keel publishes them, the rows cite Keel instead.

## 6. The M3 implementation, in six steps

**Scope:**
- a non-null child of an exclusive borrowed receiver;
- a positive requested size;
- the `preserve` failure policy;
- the allocator designated by the receiver's descriptor member.

Nothing else: no null or zero-size realloc, no consuming policy, no shrinking
special case, no realloc of locals or of the receiver itself, and no content
preservation.

**Decisions requiring approval** are marked **[D*n*]**; §6.7 lists them all.

### Step 1: an instance-bound child resize

**Resource semantics** (new in form; it reuses the byte-resize model):

- **Graph.** `resize_child CHILD TMP ALLOC OLD NEW SYMBOL @L yes no`, a
  terminator with two edges, like the existing `try_resize` (`Guard::Resize`)
  **[D1]**.
- **Preconditions**, each refused if it fails:
  - `CHILD` is the premised child slot of an exclusive receiver, live (an
    owner, not null), from the premised instance, installed in the receiver's
    record lifetime at its owned member, related to the extent member, with no
    loan and no view;
  - `ALLOC` designates that instance (a preceding `allocator_require` on the
    descriptor member, as for `release_sized`), with instance identity by
    designation (`copy: same_instance`);
  - `OLD` denotes exactly the child's captured extent symbol: a check, not an
    assumption **[D3]**;
  - `NEW` is a ranged symbol whose positivity `1 − NEW ≤ 0` is entailed by M2c
    `pathEntails` **[D4]**;
  - `TMP` is a vacant local owner;
  - `SYMBOL` is a fresh symbol slot.
- **The `yes` edge** (R2, R3, R4):
  - the child's lifetime ends: the member is vacated, and its installation and
    relation end, as `success_retires_old` already does for byte resizes;
  - `TMP` owns a **fresh lifetime** (native: a new incarnation) from the same
    instance, with captured extent `SYMBOL`;
  - the defining equality `SYMBOL = NEW` is added to the path facts;
  - the initialized prefix is **0** **[D2]**;
  - numerical address equality is never consulted.
- **The `no` edge** (R1): `TMP` is null, and every other binding, history and
  fact is unchanged.

**Lean / native boundary:**

| | Lean (`ResourceCFG.lean`) | Native (`src/kernel`) |
|---|---|---|
| Representation | A new `Term.resizeChild` with a `resizeChild` step function. `resizeBytes` is unchanged. | A new `Guard::ResizeChild` and its reader directive. `Guard::Resize` is unchanged **[D10]**. |
| Store and history | `relocate` (as `resizeBytes`); `history.live`, `installed` and `related` updated for the old and fresh lifetimes | `allocations` / `incarnation` / `installed` / `related`, `extents`, `prefixes`, `facts` |
| Admission | `entryComposes`: an exclusive receiver with an entry child and path facts; operand kinds | `checkInstructionForms`: the same, with the same refusal codes |

**Formal soundness obligations** (new theorems; no existing statement
changes):

- `resizeChild_outcomes`: exactly the two stores above.
- `resizeChild_failure_preserves`: the `no` store equals the input except at
  `TMP`.
- `resizeChild_success_retires`: the old child slot is vacant, the old
  lifetime is no longer live, and `TMP` holds a live owner whose lifetime is
  fresh (not equal to any live or prior lifetime), with the same instance and
  extent `SYMBOL`.
- `resizeChild_positive`: an admitted resize has `1 − NEW ≤ 0` under every
  valuation satisfying the context (via `pathEntails_sound`).
- `resizeChild_excludes_loans_and_views`: an analogue of
  `resize_excludes_active_view`.

**Correspondence:** none in this step (graph-level only).

**Qualification controls** (kernel and Lean, with return states):

- Success, with a fresh lifetime.
- The same-address case: the lifetime is still fresh.
- The failure edge preserving the store.

Refused:
- a zero or unentailed `NEW`;
- `OLD` not the captured extent;
- a wrong instance (an undesignated allocator, a copy without
  `same_instance`);
- a loaned child, or one with a view;
- a null child;
- an occupied `TMP`;
- a reused `SYMBOL`;
- a shared receiver;
- a consumed-record provider.

**Production progress:** none yet. It enables line 33.

### Step 2: installing the result into the vacated member

**Resource semantics** (reused): the existing `Move` of a local owner into an
owned field. For an exclusive receiver it is admitted only when:
- the child member is vacant, by a preceding `resize_child` on this path;
- `TMP` is a live owner from the premised instance;
- the record is the receiver's own lifetime.

The installation becomes `(root lifetime, member, TMP's lifetime)`, and `TMP`
becomes vacant.

**Lean / native:** the existing `move` step (Lean) and `Op::Move` (native),
with the receiver admission added to both authority lists **[D6]**.

**Formal obligations:** `installChild_installs` (the installed tuple names
the fresh lifetime) and `installChild_requires_vacant`.

**Correspondence:** none in this step.

**Controls:** refused:
- installation into an occupied member;
- installation of a foreign-instance owner;
- installation without a preceding resize;
- installation into another member;
- a double install.

**Production progress:** enables line 35 (`br->data = new_data;`).

### Step 3: re-relating the extent member

**Resource semantics** (reused and extended): `store_value RECORD CAP NEW`
relates the extent member to the installed child when `NEW`'s symbol is
exactly the child's captured extent. This is the factory rule `relatesTo`,
extended from the factory's `ownedExtents` to the receiver's record lifetime
**[D11]**.

It establishes the E6 relation only, never `len ≤ cap`.

**Lean / native:** `relatesTo` (Lean) and the native relation update in
`StoreValue`, with the receiver case added.

**Formal obligations:**
- `relateChild_requires_captured`: a relation exists only when the stored
  symbol equals the captured extent;
- `relateChild_current_lifetime`: the relation names the child's current
  lifetime.

**Correspondence:** none in this step.

**Controls:** refused:
- storing a symbol other than the captured extent (`CR008` at return);
- storing before the install;
- storing into another member.

**Production progress:** enables line 36 (`br->cap = new_cap;`).

### Step 4: the generalized receiver exit invariant

**Resource semantics** (changed definition) **[D5]**.

In Lean `borrowChild` and native `borrowedReturn`, "the child is the entry
child" (`identity = .incoming c.slot`; natively, `incarnation == entry`)
becomes "the child's **current** lifetime is installed in this record lifetime
at its owned member and related to its extent member".

Every other conjunct is kept:
- the child is from the premised instance, with no loan;
- the root's identity, lifetime, instance, extent, evidence and descriptor
  are unchanged;
- a shared receiver's record cells are unchanged;
- every other slot is vacant, so no leaked old child or orphaned `TMP`.

**The intended exit invariant**, at every return of an exclusive (or shared)
borrowed provider:
- the receiver record is the caller's incoming lifetime, unchanged in
  identity, instance, extent and evidence;
- its descriptor designates the premised instance;
- its owned child is live (or null, if and only if the entry premise admits
  null) from the premised instance;
- that child is installed in this record at its member, related to the
  declared extent member, and not loaned;
- nothing else is live.

**Lean / native:** `borrowChild` and `borrowHolds` (definitions), and native
`borrowedReturn`.

**Formal obligations:**
- `borrowedProviderInvocation_sound` and
  `borrowedScalarProviderInvocation_sound` keep their **statements**. Their
  **meaning** broadens through the changed `borrowHolds` definition: a
  replaced child is now accepted. This needs explicit approval **[D5]**.
- New: `borrowChild_entry_case`: the entry child itself still satisfies the
  invariant, so every prior acceptance stands.

**Suspension, confined.** The invariant does not hold from the `yes` edge
until Step 3. Within that interval:
- **Refused:** a return (`CR007` while the member is vacant; `CR008` while the
  member is unrelated).
- **Excluded:** another resize, a release or a loan of the vacated member
  (`old_field_unusable`), and calls (outside receiver authority).

**Authority** **[D6]**. The exclusive list gains exactly `resize_child` of the
premised child, `move` of its result into that member, and `store_value`
re-relating the extent member. Unchanged:
- the receiver is never released, moved, exported or re-pointed;
- acquisition stays outside;
- the shared list is unchanged.

**Correspondence:** none in this step.

**Controls:**
- Every M1, M2a, M2b, M2c and M2d qualification case keeps its verdict.
- Refused:
  - a return with the member vacant;
  - a return with an unrelated member;
  - a leaked `TMP`;
  - the old child released and not replaced;
  - a replaced child from another instance;
  - a shared receiver attempting any of Steps 1–3.

**Production progress:** none by itself. The success path can now return.

### Step 5: the front end

**Contract** **[D8]**. The `kl_realloc` row:
`{"effect": "allocator_resize", "parameter": {"descriptor": 0, "base": 1,
"old_size": 2, "new_size": 3, "on_failure": "preserve", "copy":
"same_instance"}}`.
- It is normalized identically in Python `function_effects` and native
  `native_route`.
- R2–R4 are emitted as explicit receipt premise rows, with provenance text
  ("absent" / "implied in Keel at …") **[D7]**.
- The configured alignment premise is kept with its derived binding.

**Lowering:**
- `T *x = kl_realloc(r->alloc, r->data, r->cap, n);`, with `r` the receiver
  and `n` a `size_t` local, lowers to:
  - the descriptor load;
  - `allocator_require`;
  - a `load_value` of `cap` claiming the child's extent symbol;
  - `resize_child CHILD x-slot ALLOC cap-local n-local SYMBOL`.
- `if (!x) return K;` selects the `no` edge **[D12]**.
- `r->data = x;` lowers to Step 2, and `r->cap = n;` to Step 3.
- Anything else is refused:
  - another base expression;
  - an old size other than the receiver's extent member;
  - a size not a `size_t` local or value;
  - any other use of `x` before installation.

**Correspondence** (both checkers, identical traces):
- the call is bound to the contract row;
- the descriptor operand is the receiver's descriptor member;
- the base is the receiver's owned member;
- the old size is a load of the declared extent member;
- the new size is the provider value bound to `n`;
- the null test is bound to the failure edge;
- the install and the re-relation are bound to the same `x` and `n`.

**Coordinated corruptions** must be refused by both checkers:
- the old-size member swapped (contract and graph);
- a base from another member;
- a store of another value into `cap`;
- the failure and success edges swapped;
- an install into another member.

**Production progress:** lines 33–36 can be lowered and correspond.

### Step 6: qualification

- **Graphs.** A new `contracts/receiver-resize-graphs`, covering the Step 1–4
  controls, with kernel and Lean verdicts and return states.
- **Sources.** A new `contracts/receiver-resize`.
  - Fixtures for success, failure, every refusal above, and coordinated
    corruptions.
  - Concrete runs under ASan, using a failure-injecting allocator to reach
    both edges.
  - Synthetic only.
- **Production (synthetic).** A transcription of `buf_on_data` at `cab77b02`,
  lines 15–37, expected to verify in both routes.
- **The production function** is unmodified and stays refused at line 39
  (`memcpy`, M5). The inventory counts are unchanged.
- A focused qualification during implementation, then one full release-tier
  regression at the milestone boundary.

**Expected production progress after M3:** the reallocation and installation
of `buf_on_data`'s child verify **synthetically**, under R1–R4.

`buf_on_data` remains unverified, because of:
- `memcpy` and the byte source (M5);
- `br->len += len`;
- the `len ≤ cap` exit relation (M4).

### 6.7 Decisions requiring approval

| | Decision |
|---|---|
| **D1** | `resize_child` is a two-edge terminator, mirroring `try_resize` |
| **D2** | A successful resize's initialized prefix is 0 (no content preservation) |
| **D3** | The old size must be the child's captured extent symbol (checked) |
| **D4** | The new size's positivity must be entailed by M2c path facts (checked) |
| **D5** | `borrowHolds` / `borrowedReturn`: the entry-child identity is replaced by the current installed and related lifetime. Theorem statements are kept; their meaning broadens to accept a replaced child. |
| **D6** | The exclusive authority gains exactly `resize_child`, the install `move` and the re-relating `store_value`; the shared authority is unchanged |
| **D7** | R2–R4 are explicit receipt premises, with their Keel provenance ("absent" or "implied"). Production evidence that depends on them waits for Keel's amendment. |
| **D8** | The `allocator_resize` contract row and its normalization in both normalizers |
| **D10** | A new native `Guard::ResizeChild` and Lean `resizeChild`; the byte-profile resize is untouched |
| **D11** | `relatesTo` is extended to the receiver's record lifetime |
| **D12** | Only the `if (!x) return K;` failure shape is lowered |

**Dependency on Keel's amendment.** The amendment now exists at `ee63966`
(§1); it is assessed but not promoted.
- **Generic implementation and synthetic qualification:** none.
- **Production receipts depending on R2–R4:** blocked until the amendment is
  merged and qualified, and its exact revision assessed.
- **M3 itself:** no production-function receipt changes, because
  `buf_on_data` is still refused at line 39. So the gate binds at M5, or at
  any earlier production use of `resize_child`.

## 7. Recommendations to Keel (not blocking M3)

State in the allocator contract:

1. that a successful `realloc` transfers ownership of the old block;
2. whether the first `min(old_size, new_size)` bytes are preserved;
3. what `realloc(ctx, NULL, old_size, new_size)` means, or that `ptr` is
   non-NULL.

Item 2 is needed before any "initialized `[0, len)`" reasoning about the body
buffer.
