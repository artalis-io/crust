# Provider composition: canonical entry-state adequacy (assessment)

Status: **read-only assessment (2026-12-05). Nothing implemented.**

**Question.** `buf_destroy` is verified by `safeProviderInvocation` from its
canonical entry states (`entryStarts`). Does that verification apply to every
admissible factory exit state that satisfies E1–E7 (`MeetsEntry`)? What is the
minimum needed to establish it?

**Answer.**

- **No, not yet.** Satisfying `MeetsEntry` does not by itself make the
  canonical verdict apply. The exit state differs from every canonical start in
  ways the semantics can observe in principle (§2). Nothing in the model yet
  relates runs from different starts.
- **The existing semantics are sufficient.**
  - The provider checker is a decision procedure over *any* start point:
    `safeProviderInvocation_sound` holds for every `q`.
  - The exit state is concrete except for token ranges.
- **Proposal:** a checked, general provider-composition result. The consumer is
  run from a faithful transport of each actual exit state (§4). This needs no
  new transition semantics and no general simulation theory.

## 1. What a consumed-record provider's execution reads

The profile admitted by `entryComposes` is:

- **operations:** `borrow .shared`, `finish`, `loadDescriptor`, `defineScalar`,
  `releaseSized`, `releaseMember`;
- **terms:** `present`, `edges`, `ret .plain`.

| Operation | State read |
|---|---|
| `present c` | Child binding class (live or null); `fieldAccess` (record owned, unlent) |
| `borrow .shared`, `finish` | Bindings and loans of the record (`permitted`, `rooted`, `mayLendChildren`) |
| `loadDescriptor L rec m st` | Record binding `.bytes (some a) _ _`; live record evidence (allocator = `a`, extent ≥ layout size, alignment > 0 and a multiple of the layout alignment); record object declaration; the cell at member `m` = `.descriptor st` |
| `releaseMember c d rec m off` | `designated p s d` (the binding of the descriptor storage slot, and the declared instances); child binding family; `childrenVacant`; `permitted`; `history.related c` and `history.installed c` compared with the record's and child's identities; offset 0 |
| `releaseSized r d …` | `designated`; record binding family; `childrenVacant`; record evidence allocator and extent compared with the executed size |
| `ret .plain` plus the post | Every binding vacant |

**Never read** by this profile:

- `history.next` (no acquisition) and `contentEpoch` (no field loads);
- live entries other than the record and child;
- the child's own evidence (`releaseMember` uses only the relation);
- cells other than the descriptor member;
- the initialized-prefix count;
- vacant bindings of other slots (`.range`, `.value`, `.extent`, `.null`).

Retired allocations leave `live` entirely (`retire` sets `none`), so history
holds no tombstones that could match a name.

## 2. How a factory exit differs from every canonical start

| Aspect | Canonical start (`entryStarts`) | Factory exit (`MeetsEntry`) | Relevant? |
|---|---|---|---|
| Slot numbering | The consumer's slots (e.g. child 3) | The factory's slots (e.g. child 7); extra slots | **Yes:** the consumer's graph names its own slots |
| Allocation identities | `.incoming root`, `.incoming child` | `.created k` | Only through equalities (`installed`, `related`): invariant under an injective renaming |
| Child binding | `.owner (some I)` | `.bytes (some I) K 0` | Observationally equivalent for `present`, family, `owner`, `vacant` and release |
| Record evidence alignment | Exactly the premise | A multiple of the premise (the allocator guarantee) | Only divisibility by the layout alignment is read; both satisfy it |
| Record cells | Descriptor cell only; consumer ordinals | Every member; factory ordinals; `fn` cells inside the consumer's unmodeled `base` | **Yes:** ordinals and the record id differ. Only the descriptor cell is read. |
| Descriptor storage | Consumer's instance slot, designating itself | Factory's instance slot, designating itself; the cell names the factory slot | **Yes:** the slot names differ. The designation is invariant under renaming. |
| `installed` projection | `⟨consumer record, owned ordinal⟩` | `⟨factory record, owned ordinal⟩` | **Yes:** `checkRelatedRelease` compares `proj.record` |
| `related` | (record, consumer extent ordinal) | (record, factory extent ordinal) | **Yes:** compared with the consumer graph's member ordinal |
| Child extent | No evidence; relation only | Key token or literal; no evidence; relation | The relation is what the release uses |
| `cap` value | No cell | `.symbol K` | Not read |
| `next`, `contentEpoch` | 0 | Arbitrary | Not read |
| Other permissions | None | None (`exportRest`: every other slot vacant) | Equal |
| Retired resources | None | Removed from `live` | Not observable |

So the relevant differences are all **renamings**: slots, member ordinals with
the record id, the descriptor storage slot, and projections. Identities differ
only up to an injective renaming. The remaining differences are unread state
or observationally equivalent forms.

## 3. Options

**(a) A general canonical-start adequacy theorem.**

- Statement: for programs in the consumed-record profile, if two execution
  points are related by R (consistent renaming of slots, ordinals and
  identities; `.owner` ~ `.bytes` on owned slots; evidence alignment
  divisibility; unread state arbitrary), then
  `OutcomePath … post q → OutcomePath … post q'`.
- Cost: renaming-invariance lemmas for `apply`, `executionHistory`,
  `checkedMember`, `designated`, `permitted`, `rooted`, `mayLendChildren`,
  `fieldAccess`, `childrenVacant`, `relocate`, `clearFields` and the
  `successors` arms, across six effects and three terms.
- No such theory exists in the model. Slot exchange (`exchangeStore`,
  `exchangeSlots`) is used only at local-call boundaries, with no invariance
  theorem.
- Proving it with the full relation is a substantial proof effort, comparable
  to the existing frame theorems.

**(b) Checked composition from a faithful transport (preferred).**

- Run the consumer's own checker from a transport of each actual successful
  exit state.
- It is general: any exported-record construction and any consumed-record
  provider whose declarations `compose`.
- It needs only definitions and modest lemmas (§4).

## 4. Proposal: checked provider composition

**O1. Transport (definition).** `transportExit f p c : Option ExecutionPoint`.

- Its slot map comes from the matched declarations: record, instance and
  child; key symbol to key symbol. The consumer's other slots start `.empty`.
- Identities are kept.
- The record object is re-indexed by offset onto the consumer's layout and
  declaration. Cells of the consumer's unmodeled storage are dropped.
- The descriptor cell's storage is renamed through the slot map.
- `installed` and `related` are re-indexed onto consumer ordinals.
- Evidence is kept exactly, including the actual alignment.

**O2. Faithfulness (lemmas).**

- The transported point agrees with the exit state, through the renaming, on
  everything §1 lists as read:
  - bindings of record and child;
  - record evidence;
  - the descriptor cell and its designation;
  - child and record identities;
  - `installed`, `related`;
  - absence of loans.
- Every untransported factory slot is vacant (`exportRest`), so discharge of
  the transported store discharges everything the factory exported.
- This is the adequacy statement, stated of the actual exit state.

**O3. Composed checker and soundness.**

- `checkComposition p c fuel q` explores the factory like `checkFactory`. At
  each export it requires `transportExit` to exist and the consumer's checker
  to accept from it.
- `checkComposition_sound` (from `checkFactory_sound` and
  `safeProviderInvocation_sound`): every factory path ends in NULL with nothing
  live, or in an export whose transport begins an `OutcomePath` of the
  consumer ending with every binding vacant.

**O4. Runner and qualification.**

- A `compose-run` command.
- Graph controls in which the consumer is rejected from the transported state
  but accepted from canonical starts, and the reverse.
- Native confirmation is already exercised by the synthetic harness.

**Remaining trust after O1–O4.**

- The call-boundary correspondence: the C call `destroy(&r->base)` passes the
  exported record. The transport's slot map models that parameter passing,
  as local-call linking does today.
- E4's "descriptor unmodified by other agents" between factory exit and the
  destroy call: a lifecycle obligation.
- Keel's allocator alignment contract.
- F7 dispatch (the vtable slot calls `buf_destroy`), and C1/C2.

**Not needed:** new transitions, arithmetic, size relations, callback
semantics, or changes to the canonical verification of `buf_destroy`.

**Cost estimate.**

- O1 and O3 are definitions plus a soundness proof in the style of
  `checkFactory_sound`.
- O2 is about eight extraction and agreement lemmas in the style of the
  `MeetsEntry` proofs.
- Lean compile overhead is expected to be small (on the order of the factory
  theorems).
