# Receiver child reallocation (M3)

Status: **implemented and qualified locally (2026-12-10); uncommitted, for
review.** M3 implements the six-step proposal of
[production/m3-reallocation-assessment.md](production/m3-reallocation-assessment.md)
with decisions D1–D8 and D10–D12 and the requirements of the M3
implementation authorization. It is general: nothing in the model, the
kernel, lowering or correspondence names Keel.

M3 adds one resource operation, a child resize, and the replacement it
starts. It adds no content preservation, initialized-prefix evidence,
relational mutation, dispatch or callback reasoning, and it does not change
the byte-profile resize (`try_resize`).

## 1. The operation

In an **exclusive** borrowed receiver with path facts:

| Source | Graph |
|---|---|
| `T *x = resize(d, r->child, OLD, NEW);` (an `allocator_resize` interface) | the loads of `OLD`'s member (if any), then `resize_child CHILD TMP ALLOC OLD NEW @L yes no` with `yes = no` |
| `if (!x) return K;` (required as the next statement, no else) | `present TMP` |
| `r->child = x;` | `move TMP CHILD` (the install) |
| `r->extent = NEW;` | `store_value ROOT … EXTENT NEW` (the re-relation) |

`allocator_resize` is a contract role:
`{"effect": "allocator_resize", "parameter": {"descriptor", "base", "old_size", "new_size"}}`
for `void *f(D *, void *, size_t, size_t)`, with `evidence: assumed`.

**`resize_child CHILD TMP ALLOC OLD NEW`** (Lean `resizeChildAdmitted`,
`resizeChildStores`; native `Guard::ResizeChild`) is admitted only when:

- `CHILD` is the premised child of an exclusive receiver, live, **installed**
  in the receiver's record lifetime at its member and **related** to its
  extent member, and no replacement is pending;
- `OLD` denotes **exactly the symbol the extent member holds**: the child's
  captured extent (§2);
- `ALLOC` designates the child's instance;
- `TMP` is a vacant local owner, and neither slot is lent;
- the path facts entail `NEW ≥ 1`.

**Failure** (`no`): every binding, lifetime, installation, relation and
evidence is unchanged; `TMP` is null (R1).

**Success** (`yes`): the child's lifetime is retired and its slot vacated
(R2). `TMP` owns a **fresh** lifetime from the same instance (R3), capturing
`NEW`'s symbol as its extent (R4), with no initialized prefix. Freshness is
that of the lifetime supply, independent of any numerical pointer. A pending
replacement is recorded (§3).

## 2. Extent symbol consistency (authorization §1)

There is no separate symbol operand. The replacement captures `NEW`'s own
symbol directly as its requested extent. Lifetime freshness (a new
`AllocationName`) is independent of the extent symbol.

The re-relation stores `NEW`, and the discharge requires the stored symbol to
equal the replacement's captured symbol **exactly**. No symbol identity is
manufactured. A distinct symbol that is arithmetically equal (for example
`n + 0`) is refused: the graph and source controls show this.

## 3. Replacement authorization (authorization §3)

A successful resize records

```
PendingReplacement { receiver, child, retired, replacement, inst }
```

That is: the receiver's record lifetime, the child member's slot, the
retired child lifetime, the replacement lifetime and the allocator instance.
The requested extent is the replacement's captured symbol in the store.

It is **discharged only** by a value store that satisfies every condition
below (Lean `storeValueBookkeeping`, native `StoreValue`):

- it stores into the receiver's extent member, on the record root;
- the child member's slot holds exactly the replacement lifetime, from
  exactly the recorded instance, which is the install, a plain `move`;
- the stored symbol is exactly the replacement's captured symbol.

The discharge records the installation and the relation, and clears the
pending record.

While a replacement is pending, in a program that resizes its child:

- a block may contain only `move`, `store_value` and scalar computations
  (`pendingAllows`). Loans, loads, releases, nulling, calls and descriptor
  operations are refused (Lean `evaluateEffects`, native `CR003`);
- any other value store is refused (`CR008`);
- a second resize is refused (`CR008`);
- no provider returns (`borrowHolds_no_pending`; native `CR008`).

The install itself is authorized statically. In an exclusive receiver a
`move` is admitted only when its destination is the child member and its
source is the temporary of some `resize_child` of that child (Lean
`entryComposes`, native exclusive authority). Same-allocator provenance alone
never authorizes it. The authority extension is these three operations:
`resize_child`, that `move` and the extent `store_value`.

## 4. Receiver exit invariant (authorization §2, D5)

`borrowHolds` dispatches on the program:

- **A program that does not resize its child: `borrowHoldsLegacy`**, the
  M1–M2d invariant, unchanged. The child is the entry child (the native check
  compares incarnations).
- **A program that does: `borrowHoldsReplacing`.** It is the same invariant,
  except that "the entry child" becomes "the child's current lifetime, from
  the premised instance, unlent, installed in the entry record lifetime at its
  member and related to its extent member". It also requires that no
  replacement is pending.

Every other conjunct is shared:
- the receiver's lifetime, evidence, declaration and descriptor;
- caller ownership (nothing else live);
- for a shared receiver, every cell unchanged.

Shared receivers cannot resize, so shared authority is unchanged.

**Historical guarantees.** Unchanged statement text is not relied on alone,
because predicates changed meaning (§6).

## 5. Theorems (Lean, `formal/lean/ResourceCFG.lean`)

| Theorem | Statement |
|---|---|
| `resizeChild_outcomes` | The two stores exactly, with every admission premise: the child's instance designated, distinct vacant unlent slots, the extent kinds, positivity |
| `resizeChild_failure_preserves` | On failure every binding but the temporary is unchanged |
| `AllocationHistory.resizeChild_failure_history` | On failure the history is unchanged |
| `AllocationHistory.resizeChild_success_history` | On success: the child retired; the temporary's lifetime `.created next`, distinct from every lifetime live before (the retired child's included), with no object; the supply advanced; the pending record exactly as stated |
| `resizeChild_positive` | The path facts entail `NEW ≥ 1` |
| `resizeChild_frame`, `resizeChild_admitted` | A resize runs only under its history conditions: exclusive receiver, premised child, none pending, installed and related, and `OLD` equal to the extent member's symbol |
| `pending_window` | While pending, a block with any other effect is not executed |
| `discharge` | The only discharge, with its exact conditions; it records installation and relation and clears the pending record; everything else is unchanged |
| `resource_pending`, `AllocationHistory.afterEffect_pending`, `AllocationHistory.afterEdge_pending_other` | No effect but a value store, and no terminator but a resize, changes the pending record |
| `borrowHolds_no_pending` | No provider that resizes its child returns with a replacement pending |
| `borrowHoldsLegacy_receiver`, `borrowHoldsLegacy_shared_unchanged` | The pre-M3 statements, verbatim, of the legacy invariant |
| `borrowHoldsReplacing_receiver`, `borrowHoldsReplacing_shared_unchanged` | The same for the generalized invariant, with the child by its current lifetime and no replacement pending |
| `borrowHolds_receiver`, `borrowHolds_shared_unchanged` | The dispatch: the legacy conclusion when the program does not resize, the generalized one when it does |
| `borrowHolds_legacy`, `evaluateEffects_legacy`, `bookkeeping_idle`, `resource_idle`, `legacy_idle_edge`, `legacy_reach_idle`, `evaluateEffects_idle`, `AllocationHistory.entry_idle` | Legacy preservation (§6) |
| `evaluateEffects_fold`, `AllocationHistory.withPending_bounded`, `executionHistory_pending`, `transition_history` | Supporting lemmas |

Trusted axioms are preserved:
- all 281 public theorems present at HEAD have exactly the same axioms as
  before (compared one by one);
- the 29 new theorems are constructive: 20 depend on `[propext, Quot.sound]`,
  6 on `[propext]`, and 3 on no axioms. None uses `Classical.choice`.
  Five of them first did, through a `by_cases` on an existential, through
  `List.all_eq_false`, and through the pre-existing private
  `resourceTransition_projects`, which uses `Exists.choose`. Their statements
  are unchanged; they are re-proved through `executionHistory_pending` and
  `transition_history`;
- there is no `sorry`.

## 6. Legacy invariant preservation (authorization §2, §5)

**Statement changes against HEAD:** 3 of 369; 0 removed; 29 added.

- `childReleaseReturn` and `scalarStoreReturn` gain the premise
  `p.resizesChild = false`. Their block evaluation is the guarded
  `evaluateEffects`, and the premise makes the guard inert. The two
  certificate templates that apply them (`child_return.lean.in`,
  `write_return.lean.in`) discharge it by `rfl` on their concrete programs,
  so **the generated certificate statements are unchanged**.
- `borrowHolds_receiver`'s child conjunct becomes
  `if p.resizesChild then borrowChildCurrent … ∧ pending = none else borrowChild …`.
  The legacy branch is the previous conclusion.

**Unchanged text, changed definitions.** 93 theorems with unchanged text
mention a definition M3 extended:
- `AllocationHistory` (a new field);
- `successors`, `frameTargets` and `afterEdge` (a new terminator);
- `executionHistory` (the discharge);
- `evaluateEffects` (the window);
- `borrowHolds` (the dispatch).

They were all re-proved. Their meaning for legacy programs is fixed by these
theorems:

1. `evaluateEffects_legacy`: a program that does not resize its child has its
   blocks evaluated exactly by the pre-M3 fold. The window guard is
   conditional on `p.resizesChild`.
2. `entry_idle`, `resource_idle`, `legacy_idle_edge`, `legacy_reach_idle`: a
   legacy program never has a replacement pending at any reachable point, so
   `bookkeeping_idle` makes every value store's bookkeeping the pre-M3 one.
3. The new `successors`, `frameTargets` and `afterEdge` cases are reached only
   by the `resizeChild` term, which a legacy program does not contain. The
   decoder admits it only in an exclusive borrowed receiver with path facts.
4. `borrowHolds_legacy`: `borrowHolds = borrowHoldsLegacy` for a legacy
   program, and `borrowHoldsLegacy_*` carry the pre-M3 statements verbatim.

So every previously admitted provider profile is checked by exactly its
previous semantics and exit predicate. Natively, `borrowedReturn` keeps its
previous code path for programs without a `ResizeChild` block, and the window
and discharge are reached only through a pending record, which only
`ResizeChild` sets.

The regression results in the M3 report confirm this. Every earlier graph
suite and control passes unchanged. One generated-certificate failure
(`owned-children-f3`) was found during focused qualification, corrected (the
conditional guard and the template argument) and requalified.

## 7. Native kernel, lowering and correspondence

**Native** (`src/kernel`): `Guard::ResizeChild` (reader `resize_child`),
`PendingReplacement` in `State` (ordered, so states differing in it are never
merged), the window check at block start, the discharge in `StoreValue`, the
generalized `borrowedReturn`, and the static admission and authority checks.
Error codes:
- `CR008`: admission, positivity, a stale or other extent, an incomplete
  sequence, a return while pending;
- `CR003`: the window, loans;
- `CR006`: designation;
- `CR001` / `CR005`: moves of vacant or null owners;
- `CR900`: forms outside the profile.

**Lowering** (`src/frontend/lowering.hpp`):
- the `allocator_resize` contract role;
- `resizeInto`;
- a resize result may be declared in a nested scope;
- the restricted failure shape: the statement after the resize must be
  `if (!x) return K;`, with no else, or lowering refuses.

Install and re-relation reuse the existing owned-member move and value store.

**Correspondence:** both independent checkers bind the following to the
source, with identical traces:
- the designation, the original child and the old extent;
- the requested extent and both outcomes;
- the install and the re-relation.

There are no Keel-specific textual exceptions.

## 8. Keel contract and pin (authorization §7)

The `keel-alignment` pin moves from `cab77b02` to `ee63966`:
- Keel PR #595, merged and signed (key F0F8DBD206844EC1), on `main`;
- Keel CI run 48557507528 succeeded;
- the Benchmark workflow failed installing `wrk` and never ran.

**Dependency changes.** Of the 56 analysed dependencies, only
`keel/allocator.h` and `keel/http_body_reader.h` changed, and both changes are
comment-only (token-identical without comments).
`http_body_reader_buffer.c` and the configured `alloc_config.h` are unchanged,
and the derived alignment binding (`KL_ALLOC_ALIGNMENT = 8`) is
re-established by both routes.

**The contract binding.** R1–R4 are bound to the published text, with line
ranges and blob, in `tests/ownership_adoption/keel/kl_realloc.contract.ee63966.json`.
That file also separates three kinds of statement:
- **published obligations:** assumed premises, not verified of any allocator;
- **caller obligations:** the ones CRust checks;
- **published behaviour outside M3:** content preservation, `NULL`/0 and
  alignment.

**Receipts.** New version-2 receipts are in `keel/alignment/v2/ee63966dcffc/`
and `keel/borrowed/ee63966dcffc/`. The provenance record hashes the
`cab77b02` and `e987b54d` receipts, which are unchanged.

## 9. Production (authorization §8)

`rr_fragment` is the transcription of `buf_on_data` lines 15–37 at `ee63966`,
over `pool_realloc` with the R1–R4 contract. It verifies by both routes,
with identical correspondence. Its concrete runs pass with the reallocation
succeeding and with it failing (injected). This is **synthetic fragment
evidence**, not production-function evidence.

`buf_on_data` itself remains refused, at line 39 (the `memcpy` of the byte
source; M5). Production evidence counts are unchanged.
