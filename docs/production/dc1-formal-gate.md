# DC1/DC2 formal feasibility gate: results (for review)

Status: **the gate passed.** Authorized for one working day on 2026-12-20; it ran from 11:30 to 12:19. The file is `formal/lean/DirectRecord.lean` (1,925 lines, 128 theorems, uncommitted). It is compiled against the **unchanged** model: `ResourceCFG.lean` is byte-identical to the committed file (sha256 `8677ad48…`). Every theorem depends only on `propext` and `Quot.sound`, or a subset of them: no `Classical.choice`, no `sorry`, no new axiom. Evidence is in `~/.local/share/crust/evidence/dc1-formal-gate-2026-12-20/`, including the full per-theorem axiom audit.

Nothing of DC1 or DC2 is implemented. No executable semantics, kernel, checker or contract form changed.

## 1. The question

**What the model fixes about the root.** The borrowed-receiver model starts every run with the root as an allocation of the entry instance. The store binding is `.bytes (some e.inst) e.key 0`. The live evidence is `entryRoot`, with allocator `e.inst`, extent `sizeof`, and the premised alignment.

**Why direct records strain this.** A direct record may live in stack, static, embedded or heap storage. So DC1 must not premise that allocation fact.

**What the gate asks.** Can artificial root-allocation provenance influence the verifier at all?

## 2. Definitions (in the gate file, over the unchanged model)

- **`rebaseFrame r a`** and **`rebasePoint r a`** replace the allocator of the root slot `r` with an arbitrary `a`. They act on both the root's store binding and its live evidence. Nothing else changes: not the identity, extent, alignment, object, any other slot, or the child.
- **`DC1Op`** is the operation set of `entryComposes`' borrowed lists:
  - borrow and finish;
  - member loads, pointer tests, descriptor loads, defined scalars;
  - member stores and value stores;
  - checked arithmetic;
  - the M5 copy into the child;
  - the M3 install move;
  - nulling the child.

  Each operation carries the side condition that the slots it writes are not the root.
- **`DC1Term`** is the set of DC1 terminators: branch, edges, return, impossible, the null test, comparisons over path facts, and the M3 child resize.
- **`DC1Program`**: every block uses only DC1 operations and terminators.
- **Excluded from this gate:** dispatch, direct calls and nullable calls (out of DC1's scope by design), and release of a nullable child by member (`releaseMember`, see §5).
- **`Inv r`**: the root's binding allocator equals its evidence allocator, and a pending child replacement never names the root.
- **`Canon r x`**: the root, wherever it is a bytes binding and in its live evidence, names allocator `x`.

## 3. Theorems (exact statements in the file)

| # | Theorem | Statement (abridged) |
|---|---|---|
| 1 | `executeInstruction_rebase` | `Inv r f → DC1Op p r op → executeInstruction p (rebaseFrame r a f) op = (executeInstruction p f op).map (rebaseFrame r a)` |
| 2 | `executeInstruction_inv`, `frameSuccessors_inv` | every DC1 instruction and every DC1 terminator preserves `Inv` |
| 3 | `frameTargets_rebase`, `frameSuccessors_rebase`, `afterEdge_rebase` | DC1 terminators, and the history update on each edge, commute with the rebase |
| 4 | `evaluateEffects_rebase`, `allNextPoints_rebase`, `evaluateOutcomeAt_rebase`, `evaluateReturnAt_rebase` | whole blocks and returns commute |
| 5 | `checkOutcomes_rebase`, `checkOutcomes_rebase_scalar` | for every resume predicate `R`: `checkOutcomes k p ps R fuel (rebasePoint r a q) = checkOutcomes k p ps (R ∘ rebaseFrame r a) fuel q` |
| 6 | `entryStarts_canon_inv` | every entry start of the model satisfies `Inv` and is `Canon e.root e.inst` |
| 7 | **`dc1_root_allocation_unobservable`** | for every DC1 program, entry start `q`, allocator `a` and fuel: `borrowedProviderInvocation p fuel q = checkOutcomes .void p [] (fun f _ => borrowedExit p (rebaseFrame e.root e.inst f)) fuel (rebasePoint e.root a q)`, and the same for `borrowedScalarProviderInvocation` (int-result providers) |

**Reading theorem 7.** The verifier's actual verdict on the canonical start equals its verdict from a start whose root has an arbitrary allocator.
- **No transition observes the root's allocator.** The equality holds for every admission guard, resource transition, allocator-instance check, permission check, lifetime update, arithmetic fact and extent check on the path.
- **The one exception is the exit check.** `borrowHolds` compares the root's allocator with its entry value, the "given back in its entry lifetime and evidence" clause. The theorem normalizes exactly that clause and nothing else.

**What each requirement rests on:**

| Requirement | Basis |
|---|---|
| Admission outcomes | `entryComposes` and the decoder's guards are functions of the program, not the frame, so the rebase cannot reach them |
| Resource transitions | theorems 1 and 3 |
| Allocator-instance checks | the child's checks still use `e.inst` and are unchanged by the rebase. Only the owned child carries the allocator provenance (E4d) |
| Ownership permissions | loans and views are unchanged; `permitted` is invariant |
| Lifetime guarantees | the root's identity `.incoming root` is preserved and is all the transitions read. The child's lifetimes are unaffected |
| Arithmetic and extent | path facts, ranges and the root's captured extent are untouched. `checkedMember` still requires `layout.bytes ≤ extent`, which E1d premises (storage holding the complete object) |
| Exported guarantees | theorem 7 and the normalized exit |

**Borrowed object identity versus owned allocation identity.** The two stay distinct. The root's object identity drives every transition. The root's allocation provenance is unobservable. The child's allocation identity and instance are tracked exactly as before.

## 4. Non-vacuity witnesses (kernel-checked by `decide`)

Two DC1 programs, each admitted by the model's own borrowed-route admission (`entryComposes`, `interfaceFootprintOk`):
- **`wS`** (shared): a shared loan of the root, a read of its descriptor member through `checkedMember` (the root-allocator self-check), the loan ended.
- **`wX`** (exclusive): an exclusive loan, a u64 value defined and stored into a record member, the loan ended.

Kernel-checked for each:

| Fact | `wS` | `wX` |
|---|---|---|
| accepted by the canonical verifier | ✓ | ✓ |
| the rebase moves the root to another allocator (slot 4) | ✓ | ✓ |
| accepted from the rebased root, with the normalized exit | ✓ | ✓ |
| **rejected** from the rebased root with the unchanged exit check | ✓ | ✓ |
| theorem 7 instantiated, all hypotheses discharged (`wS_instance`, `wX_instance`) | ✓ | ✓ |

The rejection row is the evidence that the exit check is the single observer. It reads the root's allocator only as "the entry allocator".

## 5. Limits of the gate (stated, not hidden)

1. **Child release by member is not covered.** `releaseMember` (release of a nullable child) goes through `hasProjectedRelease`, which is `private` to `ResourceCFG.lean`. Covering it from a separate file would need `import Lean`, to name the private constant. It was left out of `DC1Op` rather than reached for. Nothing in that path reads the root's allocator (it reads the bound child's loan and receiver), but this is **not** mechanized. DC1's first scope therefore excludes child release by member. Neither `hdr_append` nor the `buf_on_data` shape uses it.
2. **The model cannot express non-allocated storage.** It has no binding for a root that is not an allocation: `.bytes none` is incoherent. What is mechanized is that **which** allocation provenance the root has is unobservable. That the root is never released, moved or exported is enforced separately by `DC1Op` and by `entryComposes`, which forbid those operations on the root in a borrowed program. So the fictional allocation fact is used by nothing. E1d's remaining claims are exactly what the transitions do use: complete-object storage of `sizeof(T)`, aligned, live, and one identity.
3. **Frontend, correspondence and the native kernel are not covered.** The gate concerns the formal model. The binder, both correspondence checkers and the native kernel port are implementation steps (§6).
4. **DC2 needs nothing from the model.** A `const` receiver maps to the existing shared mode, which `wS` exercises. `const` adds no model premise. Ownership, deep immutability and non-interference stay explicit premises (E3, E7, non-interference) and are never inferred from `const`.

## 6. Recommendation: implement DC1 and DC2 (after review)

The non-observability argument holds, so borrowed object identity does **not** need to be separated from allocation ownership in the model. The recommended implementation is the proposal (`direct-container-proposal.md`), with three adjustments from the gate:

1. **Premises.** The direct premises E1d, E2d and E4d as proposed. Each receipt cites `dc1_root_allocation_unobservable` as the bridge from the model's root to E1d.
2. **Scope.** Exclude `releaseMember` from direct programs until a follow-up covers it, for example by moving the gate's theorems into `ResourceCFG.lean`, where the private definition is reachable.
3. **Qualification.**
   - Register `DirectRecord.lean` in the formal audit, with its axiom set pinned to `{propext, Quot.sound}`.
   - Add a native-kernel differential: rebased versus canonical entry on every DC1 qualification graph, mirroring the witnesses.
   - Keep the proposal's regression, positive and negative controls.

**Expected outcome (unchanged from the proposal).**
- Admission movement on the benchmark.
- At most trivial verification (V-T: `stream_begun`, `stream_open`, `stream_can_begin`).
- No meaningful resource verification on `keel-http-response-52` until loop reasoning lands (`loop-assessment.md`).
