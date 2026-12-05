# Checked provider composition (producer exit → consumer entry)

Status: **implemented and qualified locally.** The assessment is
[production/provider-composition-assessment.md](production/provider-composition-assessment.md).

**The result.** A consumed-record provider (the consumer) is checked by its own
checker from a transport of **each actual successful exit state** of an
exported-record construction (the producer). No canonical entry state is used.

**What is not added.** No resource transition, trusted primitive, axiom or
general simulation theory.

**Engines.** Composition itself is checked by Lean only
(`composition_engine`: Lean `checkComposition`; no native counterpart). It is
not independently verified by two engines. Each provider is verified on its own
by the native kernel and by Lean, as before (`provider_verification`). Both
fields appear in the composition report and the Keel assessment.

## Composition theorem (Lean, `section Composition`)

`composition_outcomes`: if `checkComposition p c fuel cfuel q = true`, then
every path of the producer `p` from `q` ends in one of two ways:

- **NULL with every binding vacant.** This covers rejected input and failed
  construction, independently verified. The consumer is never invoked.
- **An export of `r`,** where:
  - the producer's exit check `checkExport p f r` holds on the actual exit
    state `f`;
  - `f` meets the consumer's entry premises (`MeetsEntry p c f r`, from
    `factory_exit_meets_entry`);
  - `f` transports to a consumer state `t` (`transportExit p c f = some t`);
  - every path of the consumer `c` from `t` ends with every binding vacant
    (`OutcomePath`, from `safeProviderInvocation_sound`).

**Supporting results.**

- `checkProducer_sound` is the generic producer checker; `checkFactory` is one
  instance of it.
- `transportExit_spec`, `transport_obligations` and `transport_preserves` give
  the preservation properties (below).

The new results depend only on `propext` and `Quot.sound`.

## The transport

`transportExit p c f`. The slot map is:

- record → record, instance → instance, record extent symbol → record extent
  symbol, child → child, by the matched declarations;
- every other producer symbol → a fresh consumer slot past the consumer's own,
  so that tokens and their ranges travel.

The transport is refused unless every one of these holds:

| Condition | Why |
|---|---|
| `exitMatchesEntry p c` | Same record size and alignment, an exit alignment that is a multiple of the entry premise, and every member the consumer models present in the producer at the same offset and kind. The descriptor, owned and extent members must sit at the same offsets. |
| `consumerProfile c` | The consumer uses only the admitted operations (below) |
| `onlyExported` | Every producer binding other than the record and child is vacant, and no other allocation is live: nothing is discarded |
| The producer's instance slot is `.empty` | Its designation is itself, as for the consumer's declared instance |
| Distinct record and child slots, inside the consumer's slots | No obligation is merged or lost |
| `childLinked` | The producer's child is installed in this record lifetime through the member the consumer's projection names, and related to the member the consumer's extent names, at the same offsets |
| Record object of the producer's declaration | Cells are re-indexed by offset onto the consumer's members. A cell of the consumer's unmodeled storage (the `fn` members of `base`) is not carried. Members are matched by offset and kind, so a function cell is never carried into a consumer member. |
| Every carried cell, owner and evidence transports | `.descriptor` storage and `.symbol` keys are renamed; `.int` and `.pointer` values are kept. A slot without an image refuses the transport. |

**Preservation (`transport_obligations`, `transport_preserves`).**

| Property | Statement |
|---|---|
| Obligations: none created, duplicated or discarded | The producer's non-vacant bindings are exactly its record and child. The transported state's non-vacant bindings are exactly the consumer's record and child, both owners, in distinct slots. |
| Identity and lifetime | The record and child keep their allocation identities. The name supply (`next`) is kept. No other allocation is live in the transported state. |
| Evidence is not strengthened | The record's evidence is the producer's: extent and alignment equal, allocator renamed. The child's evidence exists exactly when the producer's does. |
| Extent relation and installation | `related` and `installed` name the same identities, with members re-indexed by offset. The producer's relation is to the member at the consumer's extent offset. |
| Permissions | No loan or view exists: every other binding is vacant |
| Bindings | The record's and child's owner bindings are carried as they are (`.bytes` stays `.bytes`, with its initialized count). Nothing is normalized to `.owner`. |

**Unread state that is not carried.** Every item is justified by the
consumer's admitted operations, none of which reads it:

- vacant bindings of other producer slots;
- `fn` cells of the consumer's unmodeled storage;
- `contentEpoch`, which is carried anyway.

Retired allocations have no tombstones (`retire` removes them from `live`), and
the name supply is carried, so freshness is unaffected.

## Consumer profile

| Admitted | What it observes in the transported state |
|---|---|
| `present` | The child's binding class |
| `borrow .shared` and `finish` of the record | Loans and bindings |
| `loadDescriptor` | The record's binding and evidence, and the descriptor cell |
| `defineScalar` | — |
| `releaseSized` | The designation, the record's or child's binding family, the evidence extent and allocator |
| `releaseMember` | The designation, the child's binding family, `installed`, `related` |
| `edges`, `ret .plain` | — |

**Refused (composition `unsupported`):** every other operation or terminator,
including member loads and stores, pointer tests, moves, null assignment,
acquisition, byte or view access, local calls, scalar and package operations.

## Source binding

`src/contracts/composition_correspondence.py` binds the composition to the
source. It works independently of the lowerer.

- **One configured translation unit.** Both functions are in the same source
  file under the same compiler configuration: the same compile arguments and
  the same translation profile (compiler identity, target, flags, include and
  system directories, and the digest of the snapshotted header namespace).
- **Same declaration.** Both contracts name the same container, and it resolves
  to the same declaration. Each side is a separate AST parse, and AST node ids
  are process-local, so identity is established from stable source evidence:
  the declaring file and the declaration's source offsets.
- **Cross-translation-unit composition is unsupported** and refused.
  Structural similarity, matching type spellings, identical member lists and
  matching layout offsets are never accepted in place of declaration identity.
- **Same members.** The descriptor, owned and extent members are the same
  named members in both contracts.
- **Each graph's ordinal is exactly that member's declaration** in its own
  configured layout. The producer's layout flattens the callback table; the
  consumer's leaves it unmodeled.
- **First member.** The producer's result and the consumer's receiver are
  pointers to the container's first member, at offset 0, of the same type.
- **Alignment.** The producer's exit alignment is a multiple of the consumer's
  premise.

Matching names or offsets alone are not accepted.

**Future capability (not implemented).** Cross-translation-unit composition
needs independently qualified C type compatibility (C11 6.2.7, recursively over
nested types, tags and bit-fields) and linkage correspondence between the
units. It will be implemented only when a selected production target requires
it.

## What composition is not

The result is **abstract provider composition**. It is not:

- **a verified direct C call sequence.** The transport's slot map models
  passing the exported pointer as the consumer's formal. That the C program
  makes such a call, once and last, is not established.
- **verified indirect dispatch.** That the vtable slot calls the consumer is F7
  dispatch, not established.
- **a complete production lifecycle** (C1–C3).

**Assumptions at the C call boundary.**

- The consumer is called with exactly the producer's exported pointer.
- No intervening code changes the record, its child or the descriptor storage.
  E4's "unmodified by other agents" is a lifecycle obligation.
- The declared allocator contracts, including any alignment guarantee, hold.
