# Exported-record construction: the Keel buffer-reader factory route

Status: **implemented and qualified locally; not committed.**

- **Production result:** the unmodified Keel factory is **refused**, because
  Keel declares no allocator alignment guarantee (§5).
- **Conditional assessment:** under an explicitly labelled hypothetical
  alignment premise, the factory is verified and its exit is compatible with
  `buf_destroy`'s entry. That result is never counted as evidence.

The frozen contract is in
[production/buffer-factory.md](production/buffer-factory.md).

A construction checks its allocator descriptor with a declared pure query and
acquires one typed record from the declared instance. It then:

- derives a bounded capacity from a converted opaque input;
- stores static function designators into the record's callback table;
- acquires the owned child with that capacity;
- either releases what it holds and returns NULL, or returns the record's
  first member, carrying the ownership of the record and its child.

## Additions (A–G)

Each addition is in the native kernel, the Lean model, the frontend lowering
and the independent source correspondence. None adds an axiom, a trusted
primitive, general arithmetic, a mutable size relation or callback dispatch.

| | Addition | Representation and rule |
|---|---|---|
| A | First-member export | `exit_record ROOT INST KEY ALIGN`, `exit_descriptor MEMBER STORAGE` and `exit_child CHILD EXTENT_MEMBER` on a construct-mode typed record. `export_record ROOT` checks every exit premise on the actual exit store and history, then moves the record and its child out together. The projection creates and drops no ownership. |
| B | Runtime-sized acquisition | `try_alloc_sized DST INST LOCAL …`. The allocation is keyed by the immutable symbol the local denotes when executed (Lean: `createValue`). A token's current range must exclude zero. A later reassignment of the local cannot change that key. |
| C | Relation establishment | `owned_extent CHILD REC MEMBER` declares an owned field's extent member. `store_value OWNER REC MEMBER LOCAL` writes the symbol into that member's cell. It relates the child only if the child is installed in this record lifetime through its declared projection and was captured with exactly that symbol. Every existing invalidation applies. |
| D | Restricted comparisons | `compare_branch OP L R …` on target-width unsigned operands: a local or a constant. Constants are compared exactly. A token compared with a constant has its range refined on each edge (disequality removes only an endpoint), and empty edges are pruned. Comparing two independent tokens is unsupported. |
| E | Parameters | `token T BITS` and `value_input LOCAL T`: the token of the one converted input, produced once, spanning `[0, 2^BITS − 1]`. A discarded formal produces no graph operation; correspondence checks that its only use is the discard. |
| F | Validity query | `query DESC yes no`: a pure query of a descriptor formal, with both edges explored. Purity is checked against the inline definition by correspondence. |
| G | Designator members | Member kind `fn`, from a nested struct of function pointers flattened at its own offsets. `designator ID NAME` names a static function. `store_function OWNER REC MEMBER ID` writes it. There is no load, call or dispatch. |

**Scalar locals in Lean.** A scalar local is a new binding, `.value k`, that
names a symbol and carries no arithmetic key. It is not the package metadata
binding `.extent k`. This keeps `effect_keys` (the arithmetic profile's key
invariant) true without changing its statement. The new effects and terms are
refused by the arithmetic and consumer profiles.

## Formal properties (Lean)

| Theorem | Statement |
|---|---|
| `checkFactory_sound` | A checked factory's every path ends in an outcome satisfying `exportHolds`: NULL with every binding vacant, or a checked export |
| `checkExport_parts`, `exportRoot_facts`, `exportDescriptor_facts`, `exportChild_facts`, `exportRest_facts` | Unfold a checked export into its premises on the exit state |
| `factory_exit_meets_entry` | If the factory's exit declarations match a consumed-record provider's entry declarations (`exitMatchesEntry`), every checked export satisfies `MeetsEntry`. That is the provider's E1–E7 stated of the factory's **own exit store and history**: the same record lifetime and evidence; the descriptor cell designating the capturing instance; the same child lifetime, installation and extent relation; the extent member holding the child's captured symbol; a positive extent; nothing else live or lent. Members are mapped by configured offset. |
| `factory_outcomes_meet_entry` | Every outcome of a checked factory is either NULL with nothing live (rejected input or failed construction) or an export meeting the provider's entry |
| `compareTargets_pc`, `relateExtent_form`, `FactoryPath.mono` | Supporting lemmas |

- These depend only on `propext` and `Quot.sound`.
- The alignment conjunct of E1 holds through the allocation's evidence. That
  evidence exists only through a declared allocator alignment guarantee, which
  is the remaining external premise.
- Not established:
  - that `buf_destroy`, verified from canonical entry states, behaves the same
    from every state satisfying `MeetsEntry`;
  - any production call sequence or lifecycle.

## Allocator validity (F1): source-level evidence only

- Correspondence requires that every acquisition follows, on its path, a
  nonzero outcome of the declared descriptor query on the same descriptor.
- A descriptor write after the query voids that evidence.
- The kernel and Lean explore both query outcomes. They attach no meaning to
  either, and establish no designation, validity or allocator compliance from
  it.
- Hook availability is not allocator compliance.

## Lean compilation cost

Measured on the same machine, one compile at a time:

| Model | Seconds |
|---|---|
| Frozen baseline (`39fb492`) | 1218 |
| This route, first clean compile | 1372 (+12.6%) |
| With the compatibility theorems | 1345 (+10.4%, with a parallel native build) |

An earlier apparent regression (over 25 minutes) was contention from parallel
compiles: the baseline also exceeded 25 minutes under the same contention.

- The decoder's new cases sit in separate helpers, outside the main decoder
  match.
- No proof was weakened, no limit was raised and no theorem was skipped.
