# Allocation lifetimes and scalar result evidence

## Identity audit

| Layer | Representation | Consequence |
|---|---|---|
| C frontend and canonical contracts | Actual parameter and field declarations, scoped ordinals, target int width and Clang field offset. | These identify a place and its representation. They carry no allocation freshness or initialized value. |
| C++ ownership kernel | Owner, allocator, metadata and loan slots in a block-entry state. Move retargets dormant views; destruction and replacing success retire them. | A slot represents its current occupant. A closed finite-state witness may revisit an equal store. Store equality cannot validate a detached field summary. |
| Common wire CFG | Creation and replacement sites and their ordered successor alternatives; projected read operands and literal or instruction-defined exits. | A static site can execute repeatedly. A success and a failure may have the same destination PC. The graph does not assign identities by address or by block number. |
| Closed Lean witness | Current bindings, family, extent token, initialized prefix and rooted permissions. | State-local resource judgments continue to use their prior semantics. Comparing two closed witnesses supplies no cross-invocation identity evidence. |
| Function proof | The common block executor is observed with a ghost allocation history. Imported names are scoped to one invocation. Fresh names use an increasing occurrence number disjoint from imported names. | The provider proof quantifies over incoming stores and histories. Actual binding transports the existing caller history when renumbering places. A nested call cannot establish freshness by restarting the counter. |
| Scalar results | Existing typed C integer expressions read evaluated parameters or block-local executed definitions. A load records argument, member, lifetime, content epoch and instruction. Result origin also records the block and its dynamic visit. | Conversions use the existing typed evaluator. A return cannot resolve a definition in a different block or on a previous visit. Equality of scalar values cannot establish a projected-result contract. |

The old single-window generation/epoch and mutation-package models describe their own restricted protocols. They do not allocate names for the common CFG. `AllocationHistory` introduces no runtime state. Replaying a closed ownership graph does not require serializing an ever-increasing counter on a loop.

## Transition and evidence rules

* Successful creation assigns the next name with no initialized field cells. Failure consumes no name. A move transports the current name and cells; destruction removes them.
* Replacing success retires the old allocation and creates a new name even at the same extent. G3.6 byte transfers retain their checked prefix up to the new size. No typed field value is inferred from that prefix. Preserving failure keeps the old identity and fields; consuming failure retires them.
* An executed generic write, initializing write or scalar-metadata store conservatively discards cached field values, including values reached through aliases. The initial implementation invalidates all field-value observations for such writes. Resource lifetimes stay intact. This may lose precision for unrelated allocations.
* Reading requires a current shared permission and an owning backing binding in the resource store. The field observation must match the history's live name, content epoch, record, member and type. Initialized contents come from that history. A stamp is insufficient on its own.
* Freshness is relative to an execution. Entry establishes bounded and unique names. Both instruction and edge updates preserve those properties. Retirement of the unique live name excludes that name from later reads, through arbitrarily many admitted transitions. `InvocationReach.erase` relates the observed path to the common resource executor.
* Call binding renumbers the existing frame bijectively and transports the history, preserving allocation names. It checks the evaluated argument in the original caller frame and discharges the provider premises in the renumbered frame. Cross-translation-unit declarations must still denote the verified provider. External writers require a separate noninterference guarantee.

## Provider evidence

The proof producer suggests two finite paths for the declared nullable effect. The common Lean semantics check every block footprint, the full successor list, and every terminal computation. A branch has to cover every successor for the actual incoming state. The proof quantifies over all field values admitted by the target type. The postcondition checks the outgoing ownership store and history as well as the exact origin of the result. Unused successors in an unreachable block do not become obligations for an impossible entry state.

Lean elaborates the proposed proof with warnings treated as errors. A separate checker module requires a `GraphProof` of the judgment selected from the audited public declaration. It compares the independently decoded graph structurally with the proved graph and checks the reported axiom inventory. Only internally generated modules built from fixed tactics and validated integer operands are compiled. This is not a service for running arbitrary Lean submissions. The source receipt separately records source/configuration evidence, the raw graph digest, checker and model digests, and the proof text. Source correspondence still relies on the configured Clang frontend and layout.

The wire boundary currently admits direct signed-int member returns, literal fallbacks and same-block load definitions. The formal evaluator also admits typed parameters, integer operations and explicit conversions. Those formal expressions do not imply C lowering or production replay coverage for additional source constructs. Closure of the old block-entry witness still refuses the new function-boundary graph.

## Historical general receipts

| Receipt or qualification family | Status within published scope | Reason |
|---|---|---|
| G1 constructor, cleanup, aggregate return and release controls | Unaffected | The obligations concern the current ownership inventory and allocation family. No historical field-value observation is imported. |
| G2 replacement and sized release | Unaffected | Success/failure and extent relationships are checked on their corresponding resource transitions. This does not certify reuse of a typed field result after mutation. |
| G3 acquired-resource views, parked views, first-member projections and nested borrows | Unaffected | Permissions and backing places are checked in the current store; success retires the old view under the stated allocator assumptions. Acquired inventory remains an entry premise. |
| Empty-inventory constructor and initialized-prefix export; G3.6 conditional allocation | Unaffected | The prefix is stored in the live binding. Fresh creation starts uninitialized; replacement explicitly derives the new prefix. |
| G3.5 numerical and G4 constructor-local metadata judgments | Unaffected | Their admitted numerical snapshots and reached-site semantics do not establish persistent scalar contents of an arbitrary record. |
| Existing linked acquisition and package-import receipts | Unaffected for their exact linked calls; additional qualification required for general reuse | A verified constructor postcondition for one call cannot be attached to a different allocation based on slot, extent, public type or equal metadata. The older acquisition receipt already distinguishes constructor, client and destructor arithmetic profiles. |
| Detached initialized-field environment across retirement or write | Proof repair required for any proposed caller claim | The slot-reuse and exclusive-write counterexamples reproduce the ownership store. Prior shared-inspection reports explicitly withheld caller verification. |
| Specialized production certificates | Outside this general-engine replay | Their original proof-engine labels and assumptions remain in force. |

No published receipt was identified that grants a typed caller field read solely from stale detached evidence. No historical receipt was withdrawn.

## Remaining caller obligation

In the separate C caller, evaluating the allocation size and performing `owner->accepted = 19` must establish a write to the aligned, in-bounds scalar subobject of the **new** allocation. The current generic write can invalidate value evidence; it has no typed stored-value operand with which to establish that cell. The byte initializer establishes a range but cannot supply an integer value or C effective type. The opaque read rule also deliberately refuses an untyped byte allocation. Arbitrarily filling the field environment at the call would assume the constructor/write proof. The C caller therefore remains unverified even when native sanitizer execution, body admission and formal call binding succeed.

The linked evidence reviewed includes the [G1 scope](g1.md), [G2 mutation and destruction profile](g2.md), [G3 borrowed-view and interface receipts](g3.md), [conditional replacement review](g36-review.md), [symbolic numerical qualification](g35-qualification.md) and [linked acquisition receipt](../tests/contracts/runtime_bytes/acquisition-receipt.json). Historical evidence retains its original model and tool hashes. This review changes no archived judgment.

### Source evidence for a typed store

The configured Clang operand audit records direct assignments to ordinary
`int` members through a structure pointer. Each assignment site binds the
destination member expression, its base expression, the enclosing declaration,
the field ordinal and the RHS **after** C assignment conversion. Layout values
are in target bits. The JSON AST comparison checks the operand edges, occurrence
and field identity against the configured Clang visitor. Both depend on Clang's
interpretation of the translation unit and ABI.

On the arm64 caller fixture the three assignments select, in order, ordinals
0, 1 and 0, at offsets 0, 32 and 0 in a 64-bit structure. This operand audit
does not export an initialized cell. Allocation alignment and dynamic write
authority cannot be obtained from the alignment of a record declaration.

Two distinct common-CFG obligations remain for the separate caller:

* A typed store must check the backing object's type, extent, alignment,
  permission and converted RHS in the current frame. The history step must
  preserve allocation identities while updating the destination cell. All
  history predicates currently used by `nextPoint_history` are stated over
  `afterEffect`, which is independent of the evaluated RHS. The existing
  byte initializer forgets all typed observations. Retaining the other
  non-overlapping initialized fields matters even for the fixture: the
  second assignment initializes a sibling before the first field is read.
* The provider precondition includes an ordinary shared access. The current
  opaque-access rule rejects a backing `bytes` allocation even when an
  initialized range is present. A typed load from that allocation requires
  a checked subobject access path. Relaxing opaque access for all byte
  allocations would authorize reads that have no corresponding typed store.

The caller judgment stays open until both obligations compose through execution
and independent replay.

For the narrow caller, the proposed entry to typed storage is a fresh base
pointer from a suitably aligned allocator, the configured complete ordinary
structure layout, and a checked store through the matching member lvalue.
The destination interval must fit both the designated object and the current
allocation. The layout's alignment is a requirement on the actual allocation.
A successful member assignment can establish only the selected cell. Retaining
a sibling value requires its independently declared non-overlapping interval in
the same live object. This restriction excludes unions, bit-fields, packed
layouts, volatile accesses and overlapping or retyped storage from the proposed
first store proof.

Call-site replay has a further integration obligation. The conclusion of
`verified_shared_call` is a checked path in the **provider** graph. A caller
proof must carry that path's returned scalar into the definition produced at
the actual call site and then replay the caller continuation. Invoking the
binding theorem in isolation does not prove the comparisons in the caller's
final return.
