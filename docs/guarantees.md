# Guarantee ledger

Implementation evidence is scoped to typed IR and to constructs the frontend actually lowers. See formal/ for the exact theorem statements and evidence. No implementation correspondence theorem has been established.

| Guarantee | Specified | Implemented | Tested | Formally established in abstract model | Implementation correspondence | Limitations |
|---|---|---|---|---|---|---|
| O1 unique owner | yes | kernel | transfer, duplicate | unique owner by representation | open | fresh creation assumed |
| O2 conservation | yes | kernel | overwrite, transfer | conditional move equation | open | one direct ownership-bearing field |
| O3 valid access | yes | kernel | owner/loan access | guarded execution semantics | open | handle access only |
| O4 use after move | yes | kernel | invalid source | open general preservation | open | no hidden aliases |
| O5/O6 destruction | yes | kernel | repeat destruction and invalid reads | open general preservation | open | external destructor trusted |
| O7/O8 loan modes | yes | kernel | shared and exclusive conflicts | guards and executable examples | open | explicit end |
| O9 exclusion during loan | yes | kernel | destroy under loan | destruction guard theorem | open | tracked loans only |
| O10 lifetime | partial | loans and region children | invalid use, reset, parent move | isolated generation lemma | open | no escaping child references |
| O11 discharge | normal exit | kernel | branch and loop obligations | executable exit check | open | no eventual-release claim |
| O12 boundaries | partial | explicit primitive contracts | unknown call rejection and inventory | open | open | no linked definition validation |

The independent review corpus lives in tests/review. The manifest in ci/ covers only the named TU under the fixed driver. Full source histories, broader configuration support and a full proof review remain qualification work.

Nullable owner creation is implemented with two correlated successor states. Null carries no discharge obligation. Testing a moved or uninitialized place fails. The sequential Lean model does not yet express nullable branching.

## Compositional milestone

| Guarantee | Specified | Implemented | Tested | Formally established in abstract model | Implementation correspondence | Limits |
|---|---|---|---|---|---|---|
| Allocator compatibility | yes | immutable allocator capabilities and path-specific origins | wrong origin, null, moves, joins | deep release rejects incompatible child allocator | open | distinct parameters may alias at runtime |
| No lost field obligation | yes | field owner and parent loan | partial cleanup, conflicts and deep release | installation conserves the ordered list of live allocations, shallow release excludes installed children | open | direct field with typed staging |
| Borrowed interface lifetime | yes | explicit first-member projection tied to parent | conflicting access, destruction, interior release | modeled projected borrow excludes dispatch | open | integer-only payload and conservative whole-parent loan |
| Destructor compatibility | yes | immutable singleton callback table with exact typed deep contract | wrong target, repeated consumption, wrong allocators | successful abstract dispatch consumes tree | open | linked effect trusted, mutable per-object tables unsupported |
| Header boundary | fixed profile | bounded snapshot and AST analysis | nested guards, hidden effects, shadowing | outside calculus | open | no general system or platform preprocessing |
| Owning interface export | yes | explicit terminal export with a checked layout and allocator summary | null and nonnull exits, double authority, wrong allocator, unresolved consumer | abstract projection preserves tree and excludes second projection | open | no import/recovery rule for a verified C caller |

## M8 production profile

| Guarantee | Specified | Implemented | Tested | Formally established in abstract model | Implementation correspondence | Known limits |
|---|---|---|---|---|---|---|
| Private package preserves base, allocator and extent through export | yes | source interpreter and C++ seal checker | real-source mutations, 512 private witnesses | seal and abstract projection lemmas | bounded witness agreement | one child, captured symbolic sizes |
| Client move and shared borrow preserve exclusive ownership | yes | opaque C client and C++ replay | separate-TU clients and exhaustive bounded traces | client composition under certified implementation | per-operation Lean, concrete and C++ agreement | no unconstrained alias or reentry |
| Consuming dispatch discharges the installed package | yes | independently extracted private destruction trace and checked callback binding | actual Keel bodies and alternative providers | modeled dispatch and complete discharge | release records compared, C refinement open | no intervening unverified mutation |
| Production source admission | selected native C11 configuration | frozen header namespace and original-type audit | source mutations and preprocessing parity | outside calculus | partial AST event multiset validation | no whole-link or cross-platform proof |

See [production qualification](m8.md) for the exact verification boundary and reproducible command.

## M9 mutable lifecycle

| Guarantee | Specified | Implemented | Tested | Formally established in abstract model | Implementation correspondence | Known limits |
|---|---|---|---|---|---|---|
| Exclusive open and valid close on either result | yes | production method and public client | actual Keel, conflicting loan, failure with changed state | public validity across sequences | bounded intermediate-state agreement | synchronous normal exits |
| Generation, provenance and extent after replacement | yes | path-sensitive replacement and offset validation | same-address, relocation, stale base and stale interior | preservation on failure and invalidation on success | concrete hook behavior trusted | positive extent, disjoint input |
| Public length bound across calls | yes | factory, method and client checks | repeated calls, move, overflow and incorrect replay | composition of entry and exit inequalities | independently replayed client bounds | static literal spans in C client |
| Updated package discharge | yes | parametric destructor replay | old-size and incomplete cleanup mutations | exact child and parent release ledger | native receipt for ordinary destructor operands | post-mutation lowering correspondence open |
| Multi-field nullable destruction | conditional precondition | generic field and helper interpreter | 32 multipart inventories and source mutations | open | open | establishing entry invariant throughout parser remains open |
