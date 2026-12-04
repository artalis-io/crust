# Initialization model assessment

Status: research and design assessment only, 2026-12-04. Nothing here is
implemented. It changes no IR, kernel rule, Lean definition, receipt or
qualification result.

## Question

Is the existing initialized-prefix abstraction sufficient for ordinary
production C aggregate initialization? If not, what is the smallest general
abstraction that is?

**Answer.** The prefix is not sufficient, and no single byte-level refinement
of it is sufficient either. The recommended abstraction generalizes something
the model already has: **declaration-bound member cells attached to an
allocation lifetime**. Today these exist only for flat records of a single
signed `int` type. The initialized prefix stays the representation for
untyped byte storage and is reused inside array members. Normalized interval
sets are not recommended at this stage.

The trigger was the [owner-access experiment](owner-access-admission.md):

- A sized allocation is raw bytes with a zero-length initialized prefix.
- No whole-owner operation can read or write it.
- The only existing write path, a bounded byte view, must start at or before
  the current prefix end.

## 1. Five properties that must stay separate

| Property | Meaning | Where the current model holds it |
|---|---|---|
| Spatial permission | Which bytes of which live allocation an operation may touch | Owner and loan bindings; bounded views (`windows`, `bounded`, `CInt.within`, `CInt.separate`); integer-record layout checks in `checkedRecord` |
| Initialization evidence | Which bytes or members have been written in this lifetime | `.bytes fam k initialized` (Lean) / `prefixes[slot]` (kernel), with a contiguous prefix; integer-record cells (`Option` per member) |
| Typed value evidence | What value a member holds | Integer-record cells (`ScalarRecord.cells`); root scalars (`loadRoot`/`storeRoot`); kernel `AllocationRecord.cells` |
| Allocator identity | Which allocator instance a descriptor designates | Allocator slots and the designation map (`designates`, `allocator_copy`/`require`/`invalidate`); family on owners |
| Resource lifetime | Which allocation a place refers to, distinct from address or C variable | `AllocationHistory` (`AllocationName.created n`, `next`), kernel `incarnation`; `installed` for owned children |

These are already separate in the model. Every candidate below is judged by
whether it keeps them separate:

- Initialized pointer bytes are never pointer validity, allocator identity or
  callback identity. `verified-initialization.md` already states this for byte
  representation.
- Typed evidence implies initialization, never the reverse.
- Every kind of evidence is scoped to one allocation lifetime.

## 2. What the current model can express

| Mechanism | What it gives | Limits relevant here |
|---|---|---|
| Sized acquisition | A fresh lifetime, family, extent and a zero-length prefix | No zero-filled acquisition (`calloc`) |
| `init_bytes` through an exclusive bounded view | Grows the prefix to `max(prefix, end)`; Lean `initialize`; theorems `initialize_preserves_allocation`, `initialize_preserves_inventory_and_bounds`, `write_covers_new_bytes` | The write must start at or before the prefix end. A gap is rejected even when the C is valid. |
| Shared view read | `initialized_read`: the read lies inside the prefix | Bytes only; no type or value |
| `prefix_result` | Export of at least N initialized bytes (`exported_initialization`) | Prefix-shaped |
| Replacement | Prefix preserved up to `min initialized size` | Typed cells are forgotten |
| Integer-record cells | Per-member typed value, keyed by the live allocation's identity. Sibling preservation (`storeRecord_frame`). Load needs a shared loan and an initialized cell. A fresh lifetime starts with all cells empty. | All members are one signed int type (16/32/64-bit), flat, with an allocator alignment premise. Not combined with the byte prefix. Excluded from the allocator-instance profile. |
| Owned projections and `installed` | An owned child installed into a declared member of a receiver lifetime | Separate profile |
| Allocator designations | Identity transport between descriptor slots | Slots are C storage places with no tie to a record lifetime |

## 3. Production evidence

Two read-only surveys of pinned exports (`git archive`; no repository was
modified) catalogued the ten pattern categories.

**Revisions:**

- Keel `10fad33`
- Hull `45544e3`; vendored code excluded
- bitnet.c `ab9e8e8`
- OTTO `ad177d2`; own code only

The counts come from regex classification of single-struct heap allocations
by what follows them. They are approximate.

| Project | Single-struct heap sites | Zeroed before any field write | Field by field on uninitialized memory | Of those, out of declaration order or leaving a gap |
|---|---|---|---|---|
| Keel | 59 | 47 (`memset`; Keel has no `calloc`) | 12 | 7 (five are the list-push idiom: `next`, declared first, is written last) |
| Hull | 137 | 109 (96 `calloc`-family, 13 `memset`) | 22 | about 9 |
| bitnet.c | 31 | 25 (22 `calloc`, 3 `memset`) | 6 | 0 (in declaration order, or delegated to a zeroing init) |
| OTTO | 127 | 107 (`calloc`) | 20 | 6 |

**Findings that decide the design:**

1. **Zero-filling first dominates (about 80%).** Failure and destroy paths in
   zeroed constructors routinely read fields that were never assigned, relying
   on the zeroing. Examples:
   - Keel `batch_destroy`;
   - Hull `hl_unix_exchange_free` and `mp_destroy`;
   - OTTO `CTRenderContext` cleanup.

   A model without zero-fill evidence cannot verify these cleanups.
2. **Field-by-field constructors break a strict prefix in about half the
   cases:**
   - out-of-order writes: Keel watcher list nodes, Hull `HlLuaAsyncCont`, OTTO
     `ct_render_create` and `sh_step_create`;
   - members never written: Hull `HlLuaAsyncCont` leaves
     `base.set_handler_promise` (offset 24) unwritten, then writes `lua`
     (offset 32);
   - padding holes: Keel `KlKqueueState`, Hull `HlMappedBuffer`, bitnet.c
     `BnSampler`, OTTO `CTOSMWay`. **Even writes in declaration order skip
     interior padding**, so a strict byte prefix rejects them.
3. **The Keel buffer body reader is the easy case.** It writes all nine members
   in declaration order (`base` callbacks at 0–24, `alloc` at 32, then `data`,
   `len`, `cap`, `max_size`), has no padding and is 72 bytes. A byte prefix fits
   it spatially. It still needs typed evidence for `alloc` (allocator identity)
   and for `data` (owned child), which bytes cannot provide.
4. **Whole-struct byte operations on records are rare.** The only byte
   comparison found is over a padding-free `uint8_t[16]` key. Struct copies
   (`s->config = *config`, `memcpy(clone, src, sizeof *src)`) do occur, mostly
   from zeroed sources. The OTTO clone duplicates owned pointers.
5. **Further shapes exist, with low counts:**
   - tagged unions (OTTO `SHRng`, bitnet.c GGUF values);
   - fixed arrays partly filled (Hull `SysCtx.cc[PATH_MAX]` by `snprintf`);
   - members initialized by a callee through `&p->member` (Keel `kl_http_sse_begin`,
     `kl_turn_join`);
   - an allocator stored by value as a vtable-and-context struct (bitnet.c
     `BnPromptCache`).

**Apparent defects in the exact patterns at issue.** These are from reading
the source and have not been confirmed by running anything:

- bitnet.c `gguf.c:143` and `:284`: after a mid-array parse failure, the free
  loop frees uninitialized `strings[j].str`. I checked this one in the source.
- OTTO `locus/src/lc_serialize.c:203–221`: an entry pointer into a pool that is
  later reallocated.
- OTTO `surge/src/sg_parallel.c:52–55`: a cleanup that frees owned pointers
  duplicated by `memcpy`.

## 4. Pattern classification

Each pattern falls into one of three classes:

- **Existing:** expressible today.
- **Source-level:** existing semantics, plus frontend lowering or contract
  work.
- **New semantics:** needs a new kernel or Lean rule.

| Pattern | Prefix model today | With the recommended member cells |
|---|---|---|
| Field by field, declaration order, no padding, plain data | Existing in bytes (byte views per member). Typed values: no. | Existing rule, generalized |
| Same, with padding holes | **New semantics** (prefix rejects the gap) | Padding is no member. Covered. |
| Out-of-order field writes | **New semantics** | Covered (sibling frame) |
| Zero-fill whole extent (`memset(p,0,sizeof *p)`) | Existing (one contiguous `init_bytes`) | Bytes: existing. Zero-valued cells: **new semantics** (zero-fill rule plus a target premise that all-zero bits are a null pointer) |
| `calloc` | **New semantics**: acquisition with full prefix (allocation contract) | Same rule as zero-fill, applied at acquisition |
| Partial construction and failure cleanup that reads only written fields | Only if the written fields form a prefix | Covered |
| Cleanup that reads zeroed but unassigned fields | Bytes only; no null evidence | Covered by zero-valued cells |
| Conditional field initialization | Per-path prefix | Per-path cells (explicit-state exploration, as today) |
| Field overwrite (scalar) | Rewrite inside the prefix | Cell update (existing for int) |
| Field overwrite (owned pointer, e.g. `br->data = new_data` after growth) | Existing `try_replace`/resize with prefix preservation | Existing owned-projection rules; the cell records the installed child |
| Allocator identity in a pointer field | **Not expressible** (bytes carry no identity) | An allocator-designation member cell. Replaces the field-slot design. |
| Allocator stored by value (vtable plus context) | Not expressible | Not covered: needs aggregate identity (deferred) |
| Callback members | Bytes only | An opaque initialized cell. Initialization only, never callback identity. Dispatch stays unsupported. |
| Ownership transfer out of a field | Existing (move, owned projections) | The cell keeps the initialized pointer value but no ownership. Authority comes only from `installed`. |
| Allocation replacement of a field buffer | Existing (`min initialized size`) | Existing |
| Replacement of the record itself (`realloc` of a struct) | Prefix kept; cells forgotten | **New semantics**: keep cells that lie wholly inside the new extent |
| Nested aggregates | Bytes only | **Source-level**: layout flattened to member paths from Clang, under the same declaration binding |
| Fixed array member partly filled | Bytes only, if it forms a prefix | Each array member carries its own initialized prefix (the existing abstraction at member scope) |
| Arrays of structs grown and filled at `count` | Existing for bytes | Element cells need indexed member places: **new semantics**, later |
| Member initialized by a callee through `&p->member` | Unsupported | **Source-level and contract**: an out-parameter initialization contract |
| Struct copy and `memcpy` of a record | **New semantics** | **New semantics**: cell transport for plain members; owned and identity members refused unless moved |
| Tagged unions | Bytes only | **New semantics**: active-member tracking (deferred) |
| Whole-record `memcmp`/hash/`fwrite` including padding | Refused (padding is never initialized) | Refused. That is correct, and stays explicitly unsupported. |

## 5. Candidate abstractions

### A. Existing bounded byte views with independently initialized ranges

Each member write becomes `init_bytes` through its own view, and initialized
ranges are tracked per view.

- **Soundness obligations:**
  - The existing ones.
  - Each view's own initialized state must survive park and resume, and must
    expire at replacement and release.
  - Overlapping views must agree.
- **Ownership and borrowing:**
  - Views already interact correctly with loans and replacement.
  - However, initialization would belong to a *descriptor*, not to the
    allocation. A new view over the same bytes would not see it.
- **Lifetime:** retirement of views (`same_address_view_expires`) is reused.
- **Lean theorems:** `initialize_*` and `initialized_read` would be restated
  over per-view state. The prefix theorems change meaning.
- **State space:** grows with the number of views per allocation.
- **Verification complexity:** moderate. View declarations multiply per member
  (`arith_window` rows).
- **Backward compatibility:** poor. It moves initialization off the allocation,
  so existing witnesses change.
- **Verdict:** not general. Initialization is a property of the storage, not of
  a descriptor. It provides no typed, identity or zero evidence.

### B. Normalized set of initialized byte intervals

Replace `initialized : Nat` with a canonical, sorted, merged list of disjoint
intervals.

- **Soundness obligations:**
  - Normalization is canonical (equal sets have equal representations).
  - Insertion covers exactly the written bytes.
  - Reads require containment.
  - Replacement truncates at the new extent.
- **Ownership and borrowing:** unchanged. Initialization stays on the
  allocation.
- **Lifetime:** cleared at release and at fresh acquisition, as the prefix is
  now.
- **Lean theorems:**
  - `write_covers_new_bytes`, `initialize_preserves_inventory_and_bounds`,
    `initialized_read`, `exported_initialization` and the replacement theorems
    are restated over intervals.
  - A prefix is the interval set `{[0,p)}`, so a refinement lemma would carry
    the old statements over.
- **State space:** per-path interval sets. Conditional initialization of k
  members gives up to 2^k distinct sets per allocation, within the existing
  8,192-state budget. Canonicalization keeps equal sets identical.
- **Verification complexity:** low to moderate. It touches the byte layer only.
- **Backward compatibility:** good, if `[0,p)` keeps the witness spelling
  `aN:K:p`.
- **Verdict:**
  - It fixes out-of-order writes and padding holes **spatially**.
  - It provides no typed values, no allocator identity, no owned-child
    authority and no zero evidence.
  - Every production constructor that needs verification here also needs those.
  - A useful generalization, but not sufficient, and not needed by any surveyed
    pattern that member cells do not already cover.

### C. Declaration-bound typed member cells (generalized)

Generalize `IntegerRecordLayout`/`ScalarRecord` to heterogeneous flat records.
The member layout comes from Clang and is checked like `sizeof`. Each member
has a **kind**, and its cell is `uninitialized` or holds evidence of that
kind:

| Member kind | Cell evidence | Confers |
|---|---|---|
| integer (any admitted width or signedness) | value | value only |
| data pointer | `null` or `opaque` | initialization only, never validity |
| owned child | the `installed` child lifetime (existing) | ownership through existing rules only |
| allocator descriptor | the designated instance | allocator identity |
| callback | `opaque` | initialization only; dispatch unsupported |
| fixed array of bytes or scalars | its own initialized prefix | bytes only |

Behaviour:

- Cells belong to the live allocation (`AllocationHistory.live`, kernel
  `incarnation`).
- Release and fresh acquisition discard them, as integer-record cells are
  discarded today.
- A stale cell can never confer authority on a new lifetime, even at the same
  address or in the same C variable. This also answers the allocator-field
  lifetime question in the earlier authorization: the field slot design tied
  identity to a C storage place, and cells tie it to the allocation.

Assessment:

- **Soundness obligations:**
  - Layout: every member interval lies within the extent, the intervals are
    pairwise disjoint and correctly aligned. This generalizes the existing
    `checkedRecord` guard.
  - Sibling frame for a store (generalizes `storeRecord_frame`).
  - Load requires an initialized cell of the expected kind.
  - Typed evidence implies member initialization.
  - No byte operation creates typed or identity evidence.
- **Ownership and borrowing:**
  - Store needs `canStore` (direct owner or exclusive loan), as `storeMember`
    does.
  - Load needs a shared loan (`loadMember`).
  - Owned-child and allocator members delegate to the existing rules rather
    than adding new authority.
  - Since a member store *is* the bounded access, no whole-record permission is
    introduced.
- **Lifetime:**
  - Cells are erased at release and replacement (existing).
  - Allocator-descriptor cells are invalidated when the record is released.
    That comes for free, because the cell is part of the lifetime.
- **Lean theorems:**
  - Generalize `storeRecord`, `checkedRecord`, `storeRecord_frame`,
    `observed_history` and the history freshness/uniqueness induction.
  - The existing integer-record profile becomes the single-kind special case,
    with an equality lemma.
  - Prefix theorems are untouched.
- **State space:**
  - Cells holding concrete integer values multiply states (as today).
  - Kinds `opaque` and `null` are single values.
  - Allocator cells range over declared instances.
  - Conditional init of k members gives at most 2^k cell patterns, within the
    existing budget.
- **Verification complexity:** moderate. Most of it is generalizing existing
  proofs, plus a member-kind table in the graph header.
- **Backward compatibility:**
  - Integer-record graphs and receipts keep their meaning if the new header is
    a superset with the old form accepted as is.
  - Byte-prefix graphs are unaffected.
- **Not covered:** zero-fill. Section D covers it with one extra rule.

### D. Hybrid: member cells over records, prefix for byte storage

Candidate C, plus:

- **Bytes stay as they are.** The initialized prefix remains the
  representation for untyped byte storage (data buffers, `memcpy` windows,
  views). It is reused for array members. It is the existing efficient
  specialization, kept as is.
- **Zero-fill rule (one new transition).** An exclusive write of zero bytes over
  the whole extent sets the byte prefix to the extent. This is the existing
  `init_bytes` behaviour. It also sets every member cell to its kind's zero:
  integer 0, pointer `null`, allocator `none`, owned `none`, callback `null`.
  - Pointer zero needs one explicit trusted target premise: the all-zero bit
    pattern is the null pointer representation. It is stated per target in
    `requires`, like the `sizeof` layout fact.
  - `calloc` is the same rule applied at acquisition, as an allocation contract
    property.
- **One-way bridge.**
  - A typed member store also extends byte initialization over that member's
    interval, so typed implies initialized.
  - A byte write never creates typed evidence; it only invalidates the cells
    it overlaps.
- **Deferred and explicitly unsupported:**
  - unions;
  - indexed element cells;
  - record-to-record copies with owned or identity members;
  - allocator-by-value aggregates;
  - callback dispatch.

Assessment:

- **Soundness obligations:** C's, plus:
  - zero-fill soundness (cells equal the decoding of all-zero bytes under the
    premise);
  - bridge coherence (byte writes never strengthen typed evidence).
- **Ownership and borrowing:** as in C. Zero-fill needs exclusive access to the
  whole extent, exactly as a whole-extent `init_bytes` does now.
- **Lifetime:** as in C.
- **Lean theorems:**
  - C's, plus a zero-fill lemma.
  - The prefix theorems are unchanged because the byte layer is unchanged.
- **State space:** as in C. Zero-filled records start in one canonical state.
- **Verification complexity:** C plus one rule.
- **Backward compatibility:** as in C. No existing graph uses member kinds or
  zero-fill.

## 6. Comparison

| | A. Views with ranges | B. Interval set | C. Member cells | D. Cells and prefix hybrid |
|---|---|---|---|---|
| Out-of-order writes | partly | yes | yes | yes |
| Padding holes | yes | yes | yes | yes |
| Typed values | no | no | yes | yes |
| Allocator identity in a field | no | no | yes | yes |
| Zero-fill and `calloc` cleanups | no | bytes only | no | yes |
| Stale evidence after release or reuse | per view | cleared | cleared with the lifetime | cleared with the lifetime |
| Keeps the prefix guarantees unchanged | no | refined | yes | yes |
| New semantics | per-view initialization | interval byte state | generalized typed cells | C plus zero-fill |
| Reuses existing proofs | little | prefix theorems restated | integer-record theorems generalized | same as C |
| Surveyed constructors covered (estimate) | low | spatial only | about the 17–20% field-by-field share | most of both groups (zeroed and field by field), except unions, by-value allocators and record copies; not measured |

## 7. Recommendation

**Adopt D:**

- declaration-bound member cells on the allocation lifetime, generalizing the
  existing integer-record cells to heterogeneous flat records with typed member
  kinds;
- one zero-fill rule with an explicit null-representation premise;
- the initialized prefix kept unchanged for byte storage and array members.

It is the smallest abstraction found that covers:

- out-of-order and padded construction;
- failure cleanup in both zeroed and unzeroed constructors;
- allocator identity in a field, without a separate field slot tied to a C
  storage place;
- invalidation by lifetime rather than by lowering convention.

It weakens no initialization check. Member access is itself the bounded
spatial access, so it adds no whole-record permission. It keeps every existing
prefix theorem and receipt.

**Interval sets (B):** don't adopt them now. Revisit only if untyped byte
buffers written out of order turn up as a production blocker. None of the
surveyed patterns needs them once records are typed.

**Suggested qualification order, if authorized:**

1. Generalize member cells: Lean definitions and theorems, kernel
   `AllocationRecord.cells`, a differential suite. No frontend work.
2. Add the zero-fill rule and the null-representation premise, with
   adversarial graphs (partial zero-fill, zero-fill without exclusivity, byte
   write after a typed store).
3. Frontend lowering of member stores and loads for admitted kinds, with
   independent correspondence of the record declaration, member path, offset
   and kind against Clang.
4. Then the allocator-descriptor member kind inside the allocator-instance
   profile, and the Keel buffer-reader rerun.

## 8. Updated production dependency graph

This replaces the "field-resident allocator place" node of the
[buffer-reader graph](production/http-body-reader-buffer.md). That node is now
modelled as a member-cell kind rather than as a separate allocator slot.

```text
 member cells (heterogeneous flat records, lifetime-bound) [recommended, not authorized]
   ├─ zero-fill rule + null-representation premise ─────────┐
   ├─ allocator-descriptor member kind ─────────────────────┤
   ├─ owned-child member kind (reuses owned projections) ───┤
   ├─ opaque callback member kind (initialization only) ────┤
   └─ frontend member lowering + correspondence ────────────┤
 non-descriptor formals in allocator callers ───────────────┼──> factory (F1–F5)
 sizeof extents ─ DONE (macOS + hosted Linux) ──────────────┘          │
                                                                       ├──> record invariant
 field-loaded size_t arithmetic ───────────────────────────────────────┤
 instance-bound resize contract ───────────────────────────────────────┼──> buf_on_data growth (D1–D4)
 memcpy window contract (byte prefix; unchanged) ──────────────────────┴──> buf_on_data copy (D5, D6)
 member cells + record invariant + sized release ─────────────────────────> buf_destroy (X1–X3)
 first-member projection, vtable ─────────────────────────────────────────> export (F6, F7)  [deferred]
 callback retention / dispatch ───────────────────────────────────────────> lifecycle (C1–C3) [deferred]

 Beyond the Keel target (other projects):
 zero-fill rule ──> calloc/memset constructors and their cleanups (~80% of surveyed sites)
 struct copy semantics, unions, indexed element cells, allocator-by-value ──> deferred, unsupported
 owner read/write admission in the instance profile ──> CLOSED: no access to byte storage
                                                        (docs/owner-access-admission.md)
```

**Production status, unchanged:** 0 of 5 buffer-reader functions verified; 0
of 19 obligations discharged. The obstacle ahead of the factory is still
**non-descriptor formals** in allocator callers. The member-cell work does not
remove it; both are needed before F1–F5.
