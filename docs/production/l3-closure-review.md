# L3 focused closure review

Status: **review complete, with corrections; returned for review; nothing committed.**
Keel `ee63966`.

This document responds to the L3 focused closure review directive. The exact Lean statements cited
below are collected in §A at the end, with their line numbers in `formal/lean/ResourceCFG.lean`.

## Corrections made in this review

Three corrections change executable semantics. Their scope and requalification are in §6.

1. **A null provider outcome now ends the caller's child.** This was a soundness defect in L3b, present in
   both engines.
   - **Before.** An outcome class whose provider returned with its child null (`ChildOutcome.null`) left the
     caller's child binding and allocation lifetime unchanged.
   - **Why that was wrong.** A verified borrowed provider can return with its child null only by ending a live
     child: nothing else may be live at its return. So a caller with a live child would have kept a buffer
     the provider had released.
   - **Now.** The class nulls the caller's child and retires its lifetime. In Lean this is `classStore` and
     `keptHistory` (the new `.null, some c` branch); in native, the class store's `ChildOutcome::Null` branch.
   - **Effect on qualification.** The synthetic L3b case "append, then completion through dispatch" (`buf_on_data` then
     `buf_on_complete`, whose summary has a null-child class from its null-child entry) is now
     **rejected**. It had been accepted only through the defect.
   - **Production.** The `on_body` receipt is unaffected: `buf_on_data`'s classes are preserve and replace
     only.
2. **The provider's contract is pinned.** Each dispatch provider pin now names `contract_sha256`: the digest
   of the provider run's *effective contract*, its unit-scoped normalized rows serialized canonically
   (compact, keys sorted). Both routes report `effective_contracts_sha256`, and the binding has a ninth check
   comparing the two (§3).
3. **The wording of used size inputs is corrected** (§5).

Proof-only additions, which change no executable semantics: `dispatchHistory_frame`, `set_other`,
`fresh_other`, `withObject_other`, `classStore_null_child`, `classStore_replace_child`,
`dispatchFacts_per_class` and `conditionCombos_cons`.

**Lean totals.** `ResourceCFG` now has 495 theorems: 444 historical with unchanged statements, and 51 added
in L3.
- The 356 audited historical theorems keep their axiom sets.
- The added theorems use only `propext` and `Quot.sound`. There is no `sorryAx`.

## 1. Resource-summary soundness

### What is established formally

| Property | Theorem(s) | Statement (abridged; exact in §A) |
|---|---|---|
| Normal-return enumeration is complete | `returnOutcomes_complete` | Every `Returns` path of the provider appears in its enumerated outcomes. |
| A summary exists only for an accepted provider, built from its returns | `summaryOf_spec` | `summaryOf P = some S` implies `P` is accepted and `S = summarize … keyed`, with `keyed` computed from `returnOutcomes` over every entry start; for a consuming provider, `consumerAccepted`. |
| **Coverage (S4)** | `summary_covers` | Every return of a summarized borrowed provider, from any premised entry state, is admissible, and lies in a class with its returned value and its child outcome. Every member the class lists as unchanged is unchanged at that return (`cl.unchanged` is the intersection over the class, `intersectAll_sub`). |
| Destruction | `summary_consumes` | A consuming summary comes from a provider with no receiver, every return of which leaves nothing live. |
| Declarations transported unchanged | `summary_declarations` | Entry record, layout, interface, table, receiver mode, inputs and source premises are the provider's own. |
| Admission establishes the provider's entry premises | `dispatchAdmitted_spec` | Admission implies the target lookup, receiver root, `receiverReady`, interface slot binding, table, permission, `entryMatchesEntry`, `closureAt` (E8–E10 and relations over the caller's path facts) and `interfaceClosure`. |
| Fresh symbols and lifetimes do not collide | `freshBindings_fresh`, `dispatch_child_fresh`, `dispatchHistory_unique`, `dispatchHistory_retired` | Bound symbols are drawn from the dispatch's fresh list. A replacement's identity `.created h.next` is no live allocation's. Uniqueness and retirement are preserved. |
| **Null child** (new) | `classStore_null_child` | A null-outcome class leaves the caller's child binding `null`. |
| **Replacement provenance** (new) | `classStore_replace_child` | A replacement child is bound to the receiver's premised instance `e.inst` with a fresh symbol as captured extent. |
| **Per class** (new) | `dispatchFacts_per_class` | Every successor of a dispatch is one class's own: the caller's rows, then that class's exit relations over its post-call symbols, then one assignment of its conditional relations. No successor combines two classes. |
| **Conditional relations** (new) | `conditionCombos_cons` | Each assignment takes, per conditional relation `x > 0 ⇒ a ≤ b`, either `x ≤ 0` or both `x ≥ 1` and `a ≤ b`. |
| History well-formedness | `dispatchHistory?_parts`, `dispatchHistory_bounded`, `dispatchHistory_pending` | Boundedness and the pending replacement are preserved. |

### Each property the directive lists

**Retained child: same allocation identity, same captured extent.** Holds by construction.
- The `preserve` branch of `keptHistory` changes only the root's object and the child's prefix bound. The
  child's live allocation, with its identity and captured extent, is unchanged.
- Natively, the preserve branch updates only `prefixBounds`.
- A child counts as preserved only when its history identity is its incoming one (`childOutcomeAt`).
- There is no separate theorem for the retained child itself. `dispatchHistory_frame` covers every *other*
  slot.

**Replacement child: fresh, non-colliding lifetime.**
- The new lifetime is `.created h.next`, which `dispatch_child_fresh` shows collides with no live allocation.
- The captured extent is a fresh symbol (`classStore_replace_child`), ranged from 1.
- Uniqueness is preserved (`dispatchHistory_unique`).
- The record keeps its lifetime; the child is installed at its member and related to its extent member
  (`withRelated`).

**Null child: no live allocation evidence.**
- The binding is null (`classStore_null_child`).
- The lifetime is retired (`keptHistory`, `.null` branch); `dispatchHistory_unique` and
  `dispatchHistory_retired` cover the retirement.
- This is the corrected defect above.

**Allocator-instance provenance.**
- A replacement is captured from `e.inst`, the receiver's premised instance (`classStore_replace_child`).
- Every other allocation keeps its evidence and provenance (`dispatchHistory_frame`).
- Admission requires the provider's descriptor premise to hold in the caller (`closureAt`, E4).

**Scalar extent relationships.**
- A replacement's captured extent is the fresh symbol of the extent member: native `capJ`, Lean
  `capIndex S` in `classStore`.
- The new lifetime is related to that member of the record's unchanged lifetime.
- When the extent member is unchanged in a class, `classStore` refuses a replacement in it.
- The exact identification "extent symbol = the extent member's fresh symbol" holds by construction;
  `classStore_replace_child` states only "a fresh symbol".

**Initialized prefix bounded by the live allocation.**
- The prefix evidence of a kept or replaced child is the initialized member's post-call symbol, or the
  child's prior evidence when the provider establishes none.
- The evidence means "at least the first min(S) bytes", and every byte access is bounds-checked against the
  live allocation's extent. So the evidence never vouches for bytes outside the allocation.
- A provider that also declares `len ≤ cap` (as `buf_on_data` does) gives the stronger fact as a row.

**Facts from mutually exclusive returns are never combined.** `dispatchFacts_per_class`: each successor
carries one class's facts only. Within a class, the unchanged members are the intersection over the
class's returns (`intersectAll_sub`, used by `summary_covers`).

**Conditional exit relations.** `conditionCombos_cons`. There is exactly one successor per assignment,
and `splitCount` checks the count.

### What is not established formally

**Superseded by the final soundness closure.** The end-to-end theorem is now proved:
`dispatch_summary_sound`, with its companion theorems, in [l3-soundness.md](l3-soundness.md). It has explicit
side conditions and one missing executable admission condition (fresh symbols that are extent literals). The
text below records the state at the time of this review.

There is **no single end-to-end simulation theorem**. Such a theorem would state that, for every concrete
provider return reached from a state the caller's dispatch state admits, the caller's successor state
over-approximates the concrete post-state: symbols interpreted by the provider's values, and the class's
relations true of them.

Soundness instead rests on the composition of the results above:
- coverage (S4);
- each class's application (per class, null child, replacement, freshness);
- the frame;
- provider acceptance, which checks the declared exit relations at every return (`borrowedExit` through
  `returnAdmissible`, in `summary_covers`).

The link "the class's added rows are true of the provider's values at that return" is argued from
provider acceptance, not proved as a single lemma.

The native and Lean differential agreement (identical verdicts and complete return states) is independent
supporting evidence, and is not relied on for soundness. This gap is the one open formal item of §1.

## 2. Caller frame preservation

**Formal results.**
- `dispatchHistory_frame` (new): for every slot other than the receiver's root and its owned child, the
  dispatch leaves the slot's live allocation unchanged (identity, evidence, captured extent, provenance),
  along with its installation and its extent relation.
- `classStore_unaffected`: every store slot other than the fresh symbols, the root and the child keeps its
  binding, including loans, permissions and allocator designations.
- `dispatchFacts_per_class`: the caller's path-fact rows are kept whole in every successor.

**Facts about modified receiver state.**
- Symbols are immutable values; the receiver's changed members are rebound to fresh symbols
  (`keptHistory` cells, native `rootRec.symbols`).
- Rows about the old symbols stay true of those symbols, and describe nothing about the members' values
  after the call.
- Nothing about the fresh symbols is assumed beyond their range and the class's declared exit relations.

**Controls** (`contracts/dispatch-graphs`, native against Lean):
- **frame:** a fact about an unrelated input (`len ≤ 100`), established before a dispatch, still admits a
  checked `len + 1` after it. Accepted by both, with identical return states.
- **frame control:** without that fact, the same `len + 1` is rejected by both.
- **stale facts:** a provider whose contract carries no exit relations. The entry relation `len ≤ cap` over
  the old symbols cannot re-establish the caller's exit relation over the fresh ones. Rejected by both.

The borrowed record profile does not admit unrelated caller allocations. An acquisition in a borrowed
provider is refused (`borrowed_receivers/graphs.py`: "borrowed provider acquires"). So the unrelated
caller resources a dispatch can meet are the allocator descriptor, scalar inputs and their facts, and the
byte-source premises. The frame theorem covers allocations in general.

## 3. Provider identity

**Before this review**, the eight binding checks pinned the function, linkage, unit digest and graph
digest. The provider's contract was bound only indirectly:
- the provider run used the caller's contracts file;
- its graph embodies the semantic parts of its contract (entry and exit declarations, source premises,
  interface, receiver mode).

Contract rows that do not shape the graph, such as another release interface the provider never calls,
could therefore be substituted without changing any pinned identity.

**The identity chain is now:**

1. **function name and linkage:** the definition is found only in its pinned unit, never by name in the
   caller's scope or any global one;
2. **unit:** the content sha256 of the pinned translation unit;
3. **graph:** the sha256 of the provider's verified graph;
4. **effective contract** (new): the sha256 of the provider run's unit-scoped normalized rows. Both routes
   compute it independently, by the same canonical serialization;
5. **configuration:** compiler identity and effective preprocessing profile;
6. **shared header:** the container and interface base, identical by path and content in both units,
   outside both main files;
7. **slot type and convention:** the slot's canonical type and calling convention equal the definition's;
8. **layout:** the configured layout and interface table agree.

The provider's receipt is produced afresh by the route, in a separate process, under the caller's
configuration. It is never accepted as an input file.

**Substitution controls** (`platform/dispatch-source`, both routes):
- another unit with the same static name;
- another unit digest pinned;
- another graph pinned;
- a substituted contract with the provider's graph unchanged (refused by check 4);
- external linkage pinned for a static definition.

In production (`platform/production-keel-dispatch`): another function's pin, another effective contract
pinned, and a substituted graph digest.

## 4. Contract scoping

**Rules.** These are implemented twice, independently: Python `dispatch_binding.in_unit_of`, native
`inUnitOf`.
- The row of a function pinned as a dispatch provider binds only in that provider's own run.
- A row that pins providers (a dispatching caller) binds only outside the pinned providers' runs.
- With no pins, no row is filtered.

**The properties the directive lists:**
- **Caller premises do not leak into provider verification.** The caller's row pins its providers, so it is
  outside every pinned provider's run. Its pins and entry are absent from the provider's effective contract,
  and the digest shows it.
- **Provider premises do not leak into caller verification.** A pinned provider's row is outside the caller's
  run. The caller sees the provider only through its summary and the binding.
- **Ambiguous or duplicate declarations are refused.** Controls: duplicate provider rows, and a caller and
  provider of one name (the rows cannot be told apart). Both are refused by both routes.
- **No relevant declaration disappears from both runs.** A row leaves the caller's run only when it is a
  pinned provider's, and then it is in that provider's run. A row leaves a provider's run only when it pins
  providers, and then it is in the caller's run. Rows of neither kind are in every run.
- **Historical single-file contracts keep their interpretation.** With no pins, scoping filters nothing.
  Every historical check passes unchanged in the requalification (§6).

**Independent coverage of the effective scope.** Each route reports the digest of its effective scope
(`effective_contracts_sha256`). The source harness recomputes both digests, the caller's and the
provider's, with its own third implementation of the rules. It requires all three to agree for every
accepted case.

## 5. Trust wording correction

- **Size formal discarded or unused:** the historical wording, unchanged:
  `any size_t value; no bound is assumed; not used, except discarded`.
- **Size formal used:**
  `any size_t value; no bound is assumed; used only as lowered: a scalar operand (checked arithmetic,
  comparisons, copy lengths) or an argument passed to a verified provider; no property of its value is
  assumed beyond its type`.

No new assumption is introduced: the text only says where the value is used. It is decided syntactically,
by a use of the formal outside a void cast, in the one lowering both routes share.

**Receipt versions.** The committed historical receipts are preserved byte for byte. Only
`keel/borrowed/ee63966dcffc/buf_on_data.receipt.json` carries the v1 line.

`platform/production-keel-borrowed` compares a newly generated receipt with the committed one in two separate
checks, and never reports the normalized comparison as raw byte equality:

1. **Bounded difference.** The raw bytes differ only by the authorized v1 size wording:
   - every v2 occurrence is a size formal's line (its premise key `=crust.provider.` precedes it);
   - there are exactly as many as the committed receipt has v1 lines.
2. **Normalized equality.** After replacing exactly those lines by the v1 wording, the receipts are equal.

The status, premises, guarantees, graph, correspondence record and verdicts are all inside the compared
text, so no change to them can pass through the normalization. When the raw bytes are equal, the check reports
raw equality instead.

The new `on_body` receipt is regenerated with the v2 wording.

## 6. Qualification record

Every run is kept. "Valid" means binaries and sources were unchanged for its duration.

| Run | Result | Valid evidence? |
|---|---|---|
| L3c boundary, self-contained | 85 passed, **1 failed** (`contracts/native-correspondence`) | Valid; the failure is recorded |
| L3c boundary, platform | 5 passed | Valid |
| `native-correspondence` requalification attempt | 2 passed, **1 failed** | **Invalid**: binaries rebuilt during the run |
| `differential_dbg.py` (diagnostic copy, since deleted) | diagnostic only | Not qualification |
| dispatch-source, L3c runs q1 / q2 / q3 | q1 setup failure (fixtures); q2 18/19; q3 19/19 + 15/15 | q1: failed setup. **q2 invalid** (binary rebuilt during it). q3 valid |
| dispatch-source with L3d cases | 32/32 + 15/15 | **Invalid**: Python checker sources edited during it |
| L3d boundary | 86 + 6 passed | **Not counted**: documentation sources edited during it; executables unchanged |
| Release regression run 1 (immutable snapshot) | 109 passed, **2 failed** (ASan: dangling receipt JSON key in the native route) | Valid; failure recorded |
| Release regression run 2 (immutable snapshot) | **111/111 passed**; pins, trees and manifest verified | Valid |
| Closure requalification, focused (this review) | self-contained **86/86**; platform **5/6**: `platform/dispatch-source` failed one case (duplicate provider rows: both routes refused, but the reason texts differed by Clang's trailing "1 error generated.", which one route's capture keeps) | Valid: artifact and working-tree fingerprints unchanged |
| `platform/dispatch-source` rerun, after normalizing Clang's summary line in the harness's reason comparison | **35/35** source cases, **15/15** correspondence controls | Valid: fingerprints unchanged |

**The L3c failure.** The Python correspondence checker crashed ("structural") on a mutated `entry_record`
line with a missing operand, where the native checker refused explicitly. The cause predates L3.
My Lean edits changed the mutation vocabulary, which shifted the seeded mutations and exposed it. Fixed in
Python by checking the length first, in the native checker's order.

**The ASan defect.** The native route keyed the receipt's slot map with `StringRef`s into the AST. Fixed by
owning the keys, and confirmed clean on an ASan build before release run 2.

**Requalification for the corrections.**
- **Affected executable semantics:**
  - dispatch outcome application (null class), in Lean and the native kernel;
  - the provider binding and both normalizers (contract pin);
  - lowering trust text (used size formals).
- **Affected checks:**
  - `contracts/dispatch-graphs`;
  - `platform/dispatch-source`;
  - `platform/production-keel-dispatch`;
  - `platform/production-keel-borrowed` (v1 mapping);
  - the native-route and correspondence differentials (normalizer, trust text);
  - Lean-based checks.
- **Completed:** the fingerprinted closure requalification: 86/86 self-contained, and 6/6 platform after the
  `dispatch-source` rerun. In that run, `platform/production-keel-dispatch` passed 25/25, and
  `platform/production-keel-borrowed` matched its committed v1 receipts byte for byte through the documented
  mapping.
- **Proposed:** one complete release regression over the corrected snapshot, using the immutable-snapshot
  wrapper, before commit.

## 7. Inventory

Unchanged:
- 14 discharged;
- F1 and F7 partial;
- C1–C3 open.

Recorded additionally: **one conditionally verified production dispatch site**, `on_body`. Its imported
interface, permission, non-interference and temporal premises are premises, not mechanically established
production facts. No production lifecycle verification is claimed.

## 8. Next milestone (read-only): the remaining buffered-reader dispatch sites

All five sites use the shared header (`KlHttpBodyReader`, `KlHttpBufReader`). Line references are to
Keel `ee63966`.

| Site | Shape | Existing capabilities | External premises | Missing capability |
|---|---|---|---|---|
| **Factory dispatch**, `http_connection.c:1077–1094` | `br = c->route->body_reader(alloc, &c->req, user_data)`, then `if (!br) …; if (!vtable_valid(br)) { if (br->destroy) br->destroy(br); … }; c->req.body_reader = br` | L1 factory receipt (exported record, established interface); L3c binding | the route's factory slot is the buffered-reader factory; `alloc` valid | (a) dispatch through a *function-pointer member that is not the receiver's own interface* (the route's factory slot), with a pointer result; (b) the export transported into a caller-owned place (`c->req.body_reader = br`); (c) `vtable_valid`'s four null tests and the guarded `destroy` |
| **Chunked `on_data`**, `http1_chunked.c:138` | `reader->on_data(reader, data + i, forward)`, with `reader` formal 3 and `data` a byte source | L3b summary; L3c binding; L3d nullable root (`if (forward > 0 && reader)`) | as `on_body`, plus the decoder's state | (a) a receiver formal other than formal 0; (b) a byte-source argument at an offset (`data + i`, needing `i + forward ≤ len` against the caller's region); (c) the caller's writes to another record (`dec->state`, `dec->total_body`, …) beside the receiver |
| **`on_complete`**, `http_connection.c:609, 616, 636` | `br->on_complete(br)` with `br = c->req.body_reader` (an access path), void | L3b summary (classes preserve and null); L3d path and nullable root | as `on_body` | (a) **precision:** classes keyed by the provider's entry child state (the null-child class comes only from a null entry), without which a live-child caller is rejected (see the corrected defect); (b) admission of a caller whose child may be null at the dispatch (a recorded limitation); (c) the connection-state conditions guarding the call (`body_complete_owed`) are outside L3 |
| **`on_error`**, `http_connection.c:556, 2397` | as `on_complete` | as `on_complete` | as `on_body` | as `on_complete`; also the frame-enter/leave calls around it (`kl_http_conn_frame_enter`), unverified calls in the same function |
| **`destroy`**, `http_connection.c:235` (and 1089) | `c->req.body_reader->destroy(c->req.body_reader); c->req.body_reader = NULL;` | L3b consuming summary (destruction ends the lifetime); L3d path | as `on_body`, plus ownership (not a loan) of the reader through the path | (a) a consuming dispatch through an access path: the caller must *own* the reader through `c->req.body_reader` (an ownership premise on a path, not a loan), and the following store of NULL must retire the path's value; (b) the guarded `br->destroy` at 1089 needs a function-pointer null test |

**Reuse first.**
- The `on_complete` and `on_error` sites need only the precision refinement (entry-keyed classes) and
  null-child admission. Both are within L3's semantics.
- The `destroy` site needs path ownership.
- Chunked `on_data` needs formal ordinals other than 0, offset byte sources and a second record.
- Factory dispatch needs non-interface function-pointer calls with a pointer result.

**Connection-level invariants that would discharge the imported premises.** These are not proposed for
implementation:
- **Interface (E11/E12):** `c->req.body_reader` is either NULL or the value returned by the route's factory
  for this request, unmodified since. That needs the factory-dispatch site plus a store-to-path invariant.
- **Permission (E3):** exclusive loans by the connection for each callback. That needs the connection's
  ownership of the request and its reader across the event loop.
- **Non-interference (N1):** single-threaded event-loop ownership of the connection. The prior assessment
  established that single-threaded dispatch alone does not establish non-overlap of the byte source with the
  reader.
- **Temporal authority (T1):** no callback after `destroy`, and `destroy` exactly once per factory success.
  These are C1 and C2, which need lifecycle ordering and are out of scope.

## A. Exact statements

`ResourceCFG.lean:13555`
```lean
theorem returnOutcomes_complete {p : Program} : ∀ {fuel q outs f r}, returnOutcomes p fuel q = some outs →
    Returns (providerKind p) p q f r → (f, outcomeInt _ r) ∈ outs
  | 0, _, _, _, _, h, _ => by simp [returnOutcomes] at h
  | fuel+1, q, outs, f, r, h, ret => by
    by_cases terminal : atReturn p q = true
    · simp only [returnOutcomes, terminal, if_true] at h
      cases hev : evaluateOutcomeAt (providerKind p) p q [] with
      | none => simp [hev] at h
      | some pair =>
        simp only [hev, Option.map_some', Option.some.injEq] at h
        subst h
        cases ret with
        | here hr _ =>
          rw [hev] at hr
          cases hr
          exact List.mem_singleton_self _
        | next hs _ _ =>
          rw [terminal_has_no_successors terminal] at hs
          cases hs
    · simp only [returnOutcomes, terminal, if_false, Bool.false_eq_true, bind, Option.bind_eq_some, guard, failure,
        pure, Option.some.injEq] at h
      obtain ⟨next, hn, _, _, results, hres, rfl⟩ := h
      cases ret with
      | here _ term => rw [hn] at term; cases term
      | next hs mem rest =>
        rw [hn] at hs
        cases hs
        obtain ⟨y, hy, my⟩ := mapM_option_some_of_mem hres _ mem
        exact List.mem_flatten.mpr ⟨y, my, returnOutcomes_complete hy rest⟩

def childOutcomeAt (p : Program) (f : BlockValues) : Option ChildOutcome := do
  let e ← p.entryRecord
  let c ← e.child
  let root ← f.history.live e.root
  let object ← root.fields
  match f.store[c.slot]? with
  | some .null => some .null
  | some (.bytes (some _) k _) => if object.cells[c.cap]? = some (some (.symbol k)) then some .replace else none
  | some (.owner (some _)) => do
    let live ← f.history.live c.slot
    if live.identity = .incoming c.slot then some .preserve else none
  | _ => none

def unchangedAt (p : Program) (f : BlockValues) : List Nat
```

`ResourceCFG.lean:13676`
```lean
theorem summaryOf_spec {P S} (h : summaryOf P = some S) :
    ∃ e l, P.entryRecord = some e ∧ P.integerRecord = some l ∧
      ((P.receiver.isNone = true ∧ consumerAccepted P = true ∧ S = consumedSummary e l P) ∨
       (P.receiver.isNone = false ∧ providerAccepted P = true ∧ ∃ outs keyed,
          (entryStarts P).mapM (returnOutcomes P (P.blocks.length + 1)) = some outs ∧
          summaryKeys P outs.flatten = some keyed ∧ S = summarize e l P keyed))
```

`ResourceCFG.lean:13721`
```lean
theorem summary_covers {P S} (h : summaryOf P = some S) (borrowed : P.receiver.isSome = true) {q f r}
    (start : q ∈ entryStarts P) (ret : Returns (providerKind P) P q f r) :
    returnAdmissible P f = true ∧ ∃ cl ∈ S.classes, cl.value = outcomeInt _ r ∧ childOutcomeAt P f = some cl.child ∧
      ∀ m ∈ cl.unchanged, m ∈ unchangedAt P f
```

`ResourceCFG.lean:13746`
```lean
theorem summary_declarations {P S} (h : summaryOf P = some S) :
    P.entryRecord = some S.entry ∧ P.integerRecord = some S.layout ∧ P.entryInterface = S.iface ∧
      P.interfaceTable = S.table ∧ P.receiver = S.receiver ∧ P.providerInputs = S.inputs ∧
      P.sourceRegions = S.regions ∧ P.sourceDisjoint = S.disjoint ∧ P.sourceUnshared = S.unshared
```

`ResourceCFG.lean:13756`
```lean
theorem summary_consumes {P S} (h : summaryOf P = some S) (c : S.consumes = true) :
    P.receiver = none ∧ ∀ q ∈ entryStarts P,
      OutcomePath .void P [] (fun _ => True) (fun g _ => g.store.all vacant = true) q
```

`ResourceCFG.lean:13950`
```lean
theorem dispatchAdmitted_spec {p f slot recv provider args current fresh test}
    (ok : dispatchAdmitted p f slot recv provider args current fresh test = true) :
    ∃ S e I, p.dispatchTargets.lookup provider = some S ∧ p.entryRecord = some e ∧ e.root = recv ∧
      receiverReady p f = true ∧ receiverInterface p f = some I ∧ I.slots.lookup slot = some provider ∧
      S.iface = some I.slots ∧ S.table = some I.table ∧ permissionOk p S = true ∧
      entryMatchesEntry p (dispatchStub S) = true ∧ closureAt p (dispatchStub S) f = true ∧
      interfaceClosure p (dispatchStub S) f = true
```

`ResourceCFG.lean:13779`
```lean
theorem freshBindings_fresh {S cl fresh bits pairs} (h : freshBindings S cl fresh bits = some pairs) :
    ∀ k ∈ pairs.map Prod.fst, k ∈ fresh
```

`ResourceCFG.lean:13969`
```lean
theorem dispatch_child_fresh {h : AllocationHistory} (prior : h.Bounded) :
    ∀ i y, h.live i = some y → y.identity ≠ .created h.next
```

`ResourceCFG.lean:13790`
```lean
theorem classStore_unaffected {p s S cl fresh st e j} (h : classStore p s S cl fresh = some st)
    (he : p.entryRecord = some e) (notFresh : j ∉ fresh) (notRoot : j ≠ e.root)
    (notChild : ∀ c, e.child = some c → j ≠ c.slot) : st[j]? = s[j]?
```

`ResourceCFG.lean:13831`
```lean
theorem classStore_null_child {p s S cl fresh st e c} (h : classStore p s S cl fresh = some st)
    (he : p.entryRecord = some e) (hc : e.child = some c) (keep : S.consumes = false) (null : cl.child = .null)
    (inside : c.slot < s.length) : st[c.slot]? = some .null
```

`ResourceCFG.lean:13853`
```lean
theorem classStore_replace_child {p s S cl fresh st e c} (h : classStore p s S cl fresh = some st)
    (he : p.entryRecord = some e) (hc : e.child = some c) (keep : S.consumes = false) (rep : cl.child = .replace) :
    ∃ k ∈ fresh, ∀ b, st[c.slot]? = some b → b = .bytes (some e.inst) k 0
```

`ResourceCFG.lean:13883`
```lean
theorem dispatchFacts_per_class {p s S fs rows cur fr test yes no out q}
    (h : dispatchFacts p s S fs rows cur fr test yes no = some out) (mem : q ∈ out) :
    ∃ cl ∈ S.classes, ∃ plain conds st combo, dispatchRelations p S cl cur fr = some (plain, conds) ∧
      classStore p s S cl fr = some st ∧ combo ∈ conditionCombos p conds ∧
      q = ⟨dispatchTarget test cl.value yes no, st.set fs (.facts (rows ++ plain ++ combo))⟩
```

`ResourceCFG.lean:13906`
```lean
theorem conditionCombos_cons {rx rab rest combo} :
    combo ∈ conditionCombos p ((rx, rab) :: rest) ↔
      ∃ r ∈ conditionCombos p rest, combo = rx :: r ∨ combo = rowSub (rowConst p 1) rx :: rab :: r
```

`ResourceCFG.lean:2874`
```lean
theorem dispatchHistory_frame {p o pr cur fr e i} (he : p.entryRecord = some e) (notRoot : i ≠ e.root)
    (notChild : ∀ c, e.child = some c → i ≠ c.slot) :
    (h.dispatchHistory p o pr cur fr).live i = h.live i ∧ (h.dispatchHistory p o pr cur fr).installed i = h.installed i ∧
      (h.dispatchHistory p o pr cur fr).related i = h.related i
```

`ResourceCFG.lean:2832`
```lean
theorem dispatchHistory?_parts {p o pr cur fr h'} (run : h.dispatchHistory? p o pr cur fr = some h') :
    h'.pending = h.pending ∧ (h.Bounded → h'.Bounded)
```

`ResourceCFG.lean:2845`
```lean
theorem dispatchHistory_bounded {p o pr cur fr} (prior : h.Bounded) : (h.dispatchHistory p o pr cur fr).Bounded
```

`ResourceCFG.lean:3139`
```lean
theorem AllocationHistory.dispatchHistory_unique {p o pr cur fr} (u : h.Unique) (bound : h.Bounded) :
    (h.dispatchHistory p o pr cur fr).Unique
```

`ResourceCFG.lean:3247`
```lean
theorem AllocationHistory.dispatchHistory_retired {p o pr cur fr} (expired : h.Retired name) :
    (h.dispatchHistory p o pr cur fr).Retired name
```

`ResourceCFG.lean:2851`
```lean
theorem dispatchHistory_pending {p o pr cur fr} : (h.dispatchHistory p o pr cur fr).pending = h.pending := rfl

-- L3 review (caller frame): the history primitives a dispatch uses change only the slot they name.
theorem set_other {slot i a} (ne : i ≠ slot) :
    (h.set slot a).live i = h.live i ∧ (h.set slot a).installed i = h.installed i ∧
      (h.set slot a).related i = h.related i
```

`ResourceCFG.lean:12059`
```lean
theorem nullRootStarts_premise_nothing {p : Program} {q : ExecutionPoint} (start : q ∈ nullRootStarts p) :
    (∀ i, q.history.live i = none) ∧ q.history.pending = none
```

`ResourceCFG.lean:12069`
```lean
theorem nullRootInvocation_sound {p : Program} {fuel q} (ok : nullRootInvocation p fuel q = true) :
    (p.voidResult = true ∧ OutcomePath .void p [] (fun _ => True) (fun f _ => f.store.all vacant = true) q) ∨
    (p.voidResult = false ∧ OutcomePath .scalar p [] (fun _ => True) (fun f _ => f.store.all vacant = true) q)
```
