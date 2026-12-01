# Public borrowed results and symbolic indexed reads

An owning result transfers a discharge obligation. A borrowed result conditionally establishes access to storage already owned by the receiver. A null result creates zero permissions. A successful shared result pins its backing owner until the loan ends. These two effects have different success transitions even when their result pointers have identical C types.

## Public contract supported by the source linker

A version 4 `borrow_bytes` declaration accepts optional Boolean `nullable` and an optional `parameters` array with one `size` entry. The receiver is parameter zero. Its returned field, fixed initialized prefix and character pointer ABI must agree with the verified constructor, getter definition and public declaration. The scalar argument can control the returned discriminator. It supplies no range guarantee by itself. Existing getters default to a nonnull result. Getter implementations are checked by declaration identity and admitted exits; imported declaration text alone cannot establish the effect.

On each call the linked ownership graph considers both outcomes of a nullable summary. Its success edge binds a fresh shared loan. Its null edge carries no loan. This conservative choice allows verification without knowing the provider's branch predicate in the caller. It can refuse a safe client that depends on a stronger result/argument correlation. The caller must test the actual returned binding. A different call's successful discriminator establishes no permission for this call. Lexical exit discharges only loans created in that scope. The independent graph witness checks the linked ownership transitions. The getter's C-to-summary correspondence is a separate frontend assumption.

## Symbolic index checked by the common CFG

The typed graph instruction `scalar_slice_read child loan offset length index` requires an active scoped loan with that exact descriptor. The arithmetic checker proves that the range still fits within the current child's capacity and initialized prefix and that the view-relative index denotes a byte in the captured interval. The absolute byte conclusion follows from both inequalities. Constant or variable reassignment after binding cannot alter immutable term definitions. The constructive finite-prefix argument applies to the admitted constructor graph. The public fixed-prefix graph and the symbolic constructor graph retain separate arithmetic verdicts.

## Open composition obligations

The public client currently reads literal indices from the verified fixed-prefix summary. A public symbolic result needs a substitution of provider-proved range and backing identities into the caller's current package and evaluated scalar arguments. Pool indices from separately serialized functions are local to those graphs. Reusing an integer term identifier across the boundary could attach a valid proof to an unrelated value. The runtime-length public getter, indexed opaque-client read, and post-resize public read therefore remain unsupported. The symbolic loan currently pins the whole child. The separate numerical disjointness theorem by itself cannot authorize simultaneous exclusive access. Mutable postconditions must also be reestablished for the live replacement on every admitted outcome.

## Qualification boundary

A verified getter body is required for the new nullable source profile. A trusted external symbolic getter, exclusive result permission, parked descriptors and nested public reborrows are outside this contract. The caller cannot treat a post-replacement descriptor as valid by comparing pointer addresses. There is currently no public symbolic restoration judgment for either preserving or consuming failure.

The complete [runtime-capacity lifecycle](../tests/contracts/runtime_bytes/) remains a static refusal. Native execution exercises its distinct outcomes. The [frozen corpus](../tests/ownership_adoption/corpus/local.json) records per-definition results and compilation inputs for seven projects. It counts three json-c definitions, one conditional HTSlib client judgment and thirteen unsupported functions. Historical production certificates contribute zero entries to the verified-function numerator.
