# C11 annotation and contract reference

## Choosing a verification entry point

Use `crust check` for the public C annotation subset. Use `crust-contracts` for a provider and client with a JSON resource overlay. Both lower ownership effects into the typed CFG. Their C admission rules and contract interfaces differ. For example, the annotation frontend can check an arena reset, and the byte-view overlay can check a replacement with an initialized prefix. A guarantee established by one entry point applies to the source, compiler profile and assumptions recorded in that judgment. [Public header](../include/crust.h) · [Annotated frontend](../src/frontend/frontend.cpp) · [Contract driver](../src/contracts/check.py)

The internal header helper `CR_DETAIL(s)` emits a Clang declaration annotation in analysis mode and expands to nothing during production compilation. Applications should use the public declarations below.

An annotated **handle** in the inventory below is an unqualified pointer to an unqualified struct. Ordinary C scalar values carry no ownership permission. The annotation frontend admits a restricted set of scalar expressions, including integer parameters used as branch conditions. A declaration annotation attaches to a Clang declaration. It does not impose a transitive C type qualifier, initialize an object or change its representation.

## Public vocabulary

The **kind** column identifies a designation, a primitive permission or place, a source marker, or a convenience contract. The CFG column also gives the formal interpretation. In the shared Lean model, allocation corresponds to `Effect.alloc` or `Term.create`, transfer to `Effect.move`, borrowing to `Effect.borrow`, access to `Effect.access`, end to `Effect.finish`, release to `Effect.destroy`, and export to an `Exit` value. A family argument distinguishes default and allocator-specific effects. The formal checker validates the graph supplied to it. Native signature checks, actual allocator behavior and layout extraction require separate evidence. [Shared Lean CFG](../formal/lean/ResourceCFG.lean) · [Kernel](../src/kernel/kernel.cpp)

| Annotation | Kind and admitted site | Lowering, precondition and state effect |
|---|---|---|
| `CR_VERIFIED` | Designation on a file-scope function definition | Checks all reachable supported returns. The baseline C signature returns void, with unannotated int or named allocator parameters. The designation adds no runtime or CFG operation. |
| `CR_OWN` | Primitive owner place on a direct automatic handle or supported struct field | Declares an owner slot. Creation, move-in and discharge establish its successive states. A local may start empty. A live destination cannot be overwritten. For the single-field annotation profile, installing a child takes a hidden exclusive loan on the parent and moves the child into a dedicated slot. The package overlay admits a larger field inventory. |
| `CR_BORROW` | Primitive shared permission on a direct automatic handle | The initializer establishes `shared source loan` against a live matching owner, region child, parent loan or admitted field/projection. A secondary pointer parameter of a marked borrowed-result function may also carry this annotation for a call-scoped shared loan. Multiple shared permissions permit reads. Writes, destruction and ownership transfer require compatible authority. |
| `CR_MUT` | Primitive exclusive permission on a direct automatic handle | The corresponding `exclusive source loan` requires absence of conflicting loans and allows writes through the loan. A direct named parent loan may supply a derived permission when its mode permits. The parent resource retains its owning obligation. |
| `CR_MOVE(x)` | Source marker in owner/region transfer, consuming argument or supported field operation | The frontend checks that the controlling and selected operands of the C11 generic selection designate the same place. Assignment emits `move`; a consuming call can emit `destroy` directly for the moved place. A move preserves resource identity and vacates its source. A field projection must identify the same field on the same base. |
| `CR_END(x)` | Source marker on a tracked loan | Emits `end x`. The binding loses its permission and may no longer be used. Other shared loans remain live. Ending a parent requires all derived permissions to have ended. |
| `CR_ALLOCATOR` | Primitive immutable allocator-capability parameter on a verified definition | Creates an allocator slot. Explicit allocator calls use that parameter's identity. A distinct parameter cannot substitute even if actual pointers might alias. The manifest assumes capability validity and stability through final release. |
| `CR_ARENA` | Primitive region owner on an automatic struct handle | Allocating initializes a region slot. Moving transfers ownership and redirects membership links. Reset retains the region and expires its members. Final destruction consumes it. |
| `CR_CHILD` | Primitive region-member place on an automatic handle | `region_alloc region child` initializes a fresh member binding. It can be borrowed and accessed while its parent lifetime permits. The region bears the release obligation. Individual release and arbitrary child pointer copying are unsupported. |
| `CR_INTERFACE` | Projection marker on an embedded struct field | The annotation frontend admits the direct first field of a plain complete struct with a restricted integer payload. Borrowing its address borrows the owner's slot. An owning export uses the established zero-offset origin. A separate package profile links an opaque first-member owner across translation units. |
| `CR_RETURN_INTERFACE` | Verification and return designation on a file-scope definition | Checks explicit null or `&owner->member` returns with a single admitted origin member and at most one allocator parameter. `export_null`, `export` or `export_with` transfers the corresponding obligation. Verifying this annotated definition alone does not establish an importing client's contract. |
| `CR_DEEP_CALLBACK` | Convenience dispatch marker on a function-pointer field | Requires a singleton static const dispatch table, explicit initializer, compatible function type and one resolved external deep destructor. The call expands to that destructor's effects. The trust inventory records the target and dispatch slot. |
| `CR_TRUST_CREATE` | Assumed external nullary constructor | `alloc owner`. Assumes a fresh nonnull default-domain resource and no escape or hidden aliases. |
| `CR_TRUST_TRY_CREATE` | Assumed external fallible nullary constructor | `try_alloc owner` forks to fresh default-domain ownership or known null. Presence tests refine the path. On failure existing obligations survive. |
| `CR_TRUST_DESTROY` | Assumed external consuming function returning void | `destroy owner` requires a live default-domain resource, explicit move at the call and absence of conflicting loans. Consumes the permission once. |
| `CR_TRUST_INSPECT` | Assumed external unary observer returning void | `read arg` checks a live readable owner, child or loan. The external effect must honor the borrowing rules and keep no alias afterward. |
| `CR_TRUST_MUTATE` | Assumed external unary mutator returning void | `write arg` checks exclusive access through an owner, child or mutable loan. The call may change ordinary payload. It must preserve the modeled resource obligations and leave no retained access. |
| `CR_LIFETIME_SOURCE` | Primitive result-origin relationship on one borrowed-result function parameter | Lowering resolves the annotated parameter declaration to a positional input, then resolves the corresponding direct actual argument to a tracked place. A result loan depends on that place. Renaming parameters preserves the relationship. |
| `CR_TRUST_RETURN_SHARED` | Assumed external borrowed-result contract | The original unary `T *(T *)` form elides the source. An explicitly marked source also admits call-scoped shared pointer inputs and plain int inputs. At a call with a `CR_BORROW` destination, emits `shared` from the designated actual place. Assumes the returned pointer is valid under that permission. |
| `CR_TRUST_RETURN_MUT` | Assumed external exclusive borrowed-result contract | The corresponding unary or explicitly sourced contract creates an `exclusive` loan in a `CR_MUT` destination. Secondary shared arguments must remain borrowable during loan creation. |
| `CR_TRUST_ALLOC_TRY_CREATE` | Assumed external `T *make(A *)` | `try_alloc_with dst allocator` yields a fresh owner tagged with that allocator or known null. For an admitted field-bearing parent the contract also assumes an initially empty ownership inventory. |
| `CR_TRUST_ALLOC_DESTROY` | Assumed external `void release(A *, T *)` | `destroy_with owner allocator` validates the allocating capability and consumes a moved local or supported field. Releasing the field ends the hidden occupancy loan. Shallow release of its parent must ignore discharged pointer bits. |
| `CR_TRUST_ALLOC_DEEP_DESTROY` | Assumed external destructor with parent allocator, child allocator and moved parent | For the admitted one-owned-field layout, expands to child `destroy_with`, hidden-loan `end`, parent `destroy_with`. Assumes the external implementation performs exactly these releases in this order. |
| `CR_TRUST_ARENA_CREATE` | Assumed external nullary arena constructor | `alloc region` establishes a fresh nonnull region and the obligation to discharge it. |
| `CR_TRUST_ARENA_ALLOC` | Assumed external allocation taking a region and returning a member handle | `region_alloc` creates an individual tracked member linked to the live region. Requires an empty child destination. Membership grants no exclusive permission over other children. |
| `CR_TRUST_ARENA_RESET` | Assumed external unary reset returning void | `reset region` requires no conflicting child loans, retires the current members and leaves the region owner live. A subsequent allocation may reuse an address. |
| `CR_TRUST_ARENA_DESTROY` | Assumed external consuming arena destructor returning void | `destroy region` takes a moved region, excludes outstanding child loans, expires all its members and consumes the region owner. |

The four arena effects have C++ CFG semantics. The executable shared Lean resource witness profile currently omits region and child slots. The smaller ownership model separately proves the generation property `reset_invalidates`. That property alone does not certify the C++ membership transfer, frontend lowering or concrete allocator. [Region implementation](../src/kernel/kernel.cpp) · [Generation property](../formal/lean/Ownership.lean)

Every row uses application-independent rules. The annotated deep destructor, singleton table, single owning field and restricted first-member shape are legacy **schemas**. They encode narrow layouts and signatures. No application symbol or fixed source location is required. The annotation frontend and overlay frontend still have distinct admission and call-summary logic. Their common CFG gives them a shared execution target without establishing that those two frontends implement identical source semantics.

## Declarative overlays

This grammar describes the baseline JSON input accepted by the versioned validators. Each object has exactly the displayed keys. Object member order is immaterial. Identifiers name bindings, records, fields or families within their respective namespaces. The parser rejects duplicate JSON keys. Nonempty declaration maps have at most 64 entries. Linkage, canonical C types and resolved field declarations impose additional checks after parsing. [Schema](../src/contracts/schema.py) · [ABI validation](../src/contracts/abi.py) · [Byte-view profile](../src/contracts/view_source.py)

```text
v1/v2       = {version, primitives, resources, functions}
primitives  = map(function-name, {effect, family})
resources   = singleton-map(resource-name, {record, family, fields})
fields      = map(field-name, field)
field       = {kind:"owned_array", count:size-field}
            | {kind:"size"} | {kind:"scalar", equals:0}
            | {kind:"callback", from_parameter:parameter-index}
            | {kind:"first_member", record:public-tag}           [v2 only]
functions   = map(function-name, entry)
entry       = {effect:"construct", resource, parameters}
            | {effect:"consume", resource, evidence}
            | {effect:"client", parameters}
            | {effect:"mutate", resource, parameters}           [v2 only]
```

Versions 1 and 2 require one constructor, consumer and client. Version 2 additionally requires one mutator with parameter roles `["package","size"]`. Version 1 accepts parameter roles `"int"` and `"callback"`. Version 2 adds `"size"` and the mutator receiver. The package declares at least one owned array with a count field. A concrete `void **` array owns its backing allocation. The checker requires separate evidence before reading or disposing of its elements. Version 2 requires distinct count fields and permits one opaque first-member projection.

Primitive effects are `allocate_nullable` and `release`, with `replace_positive` added in version 2. A positive-size replacement may end the old lifetime even at the same numerical address. Failure preserves the original resource under the assumed primitive contract. The method must independently reestablish its declared field obligations. Both versions accept `evidence:"definition"` to require checking the provider destructor. The client can compose this contract with construction alone in v1. Version 2 accepts `evidence:"assumed"` only for an external destructor with no visible provider definition. Version 1 retains its legacy assumed destructor behavior, including when the same translation unit contains a body. The consumer entry and the trust inventory report whether the body was visible. An assumed receipt establishes no judgment about that body. The presence of an effects object alone establishes no implementation behavior. [Provider/client example](../tests/contracts/effects.json) · [Definition-checked projection](../tests/g3/projected.json)

```text
v3 = {version:3, profile:"acquired_byte_views", record, entry, family,
      fields:map(field-name, byte-field), views:map(function-name, view),
      primitives:map(function-name, primitive)}
byte-field = {kind:"owned_bytes", count:size-field, initialized_prefix:n}
           | {kind:"size", entry:n} | {kind:"scalar", entry:n}
view       = {backing:field-name, offset:0, length:n, permission:mode}
mode       = "shared" | "exclusive"
primitive  = {effect:"replace_positive", family} | {effect:"release", family}
```

Here `n` is an integer admitted by the target bounds. A view has positive length. The specialized entry inventory supplies a heap-owned record with distinct live children, each child's exact capacity and initialized prefix. The frontend checks the actual getter return against the backing field, and reads against the known initialized prefix. Between source accesses a view is parked; access reacquires permission. Parked descriptors may survive preserving failure, and successful retirement clears them. The generic CFG can also represent nonzero constant byte offsets. Source support for arbitrary offset expressions, conditional outputs and general symbolic ranges requires additional work. [Complete acquisition overlay](../tests/g3/hts/contract.json)

## Choosing primitive semantics

Use declaration identity to resolve a place, and model resources by allocation lifetime. An allocation can change owning place without changing lifetime. A successful replacement can keep a numerical address while ending the old lifetime. Model initialized storage and allocation extent separately. A pointer copy that creates access authority needs a loan or a transfer. Copyable scalar data needs neither.

Keep ownership, shared/exclusive permissions, region membership, explicit transfer and loan end as the core source vocabulary. Verification designation and evidence status belong on definitions or contracts. Treat constructors, destructors, projected returns and arena operations as typed effect signatures. Favor a named source parameter resolved to its declaration for a borrowed result. For a conditional source, require a checked branch-indexed contract before accepting the return. Several input pointers with the same C type do not establish which one backs a result.

An outlives relation bounds the period of valid access. A derived permission must lie within the parent's lifetime and the backing resource's current lifetime. Joining paths requires the obligation on every incoming path. Ending an alias can end an underlying loan only when all other retained authorities have been excluded. CRust additionally requires disposition of owned resources at supported normal exits. Affine transfer alone establishes only the absence of duplication.

Do not reserve public spellings for raw pointers, a general copy qualifier, arbitrary predicates or async capabilities. A raw escape would need an individually inventoried boundary. Concurrent access, pinned addresses, interior mutability, callback retention, general nonlexical lifetimes and general spatial safety remain separate obligations.

## Examples and migration

This function uses the original shorthand API. Both external functions appear in its trust inventory. The borrow's lexical C scope extends past its explicit permission end.

```c
#include "crust.h"
struct Item { int count; };
CR_TRUST_CREATE struct Item *make_item(void);
CR_TRUST_DESTROY void drop_item(struct Item *);

CR_VERIFIED void use_item(void)
{
    CR_OWN struct Item *item = make_item();
    CR_BORROW struct Item *reader = item;
    CR_END(reader);
    drop_item(CR_MOVE(item));
}
```

Moving `drop_item(CR_MOVE(item))` before `CR_END(reader)` violates destruction exclusion. Replacing the borrow declaration with `CR_OWN struct Item *other = item;` attempts to copy an owning permission. Replacing the final release with `return;` leaves the owner live. Each change has a distinct ownership obligation. [Executable lifecycle examples](../tests/frontend/lifecycle.c)

An explicit origin can be the second pointer. In the following declaration the function assumes read-only, call-scoped access to `other`; its result may remain valid after that argument’s temporary loan ends. The argument for `backing` must outlive the result’s live permission.

```c
CR_TRUST_RETURN_SHARED struct Item *get_item(
    CR_BORROW struct Item *other,
    CR_LIFETIME_SOURCE struct Item *backing);
```

Changing the source parameter's name does not change this relationship. Removing its marker from this multiargument contract makes the source ambiguous and verification refuses the call. A function choosing either input conditionally needs an additional result relation. The current marker designates a single source. The external function’s declared behavior, including absence of retention through `other`, remains trusted. Its declaration alone cannot prove that its implementation returns the claimed input.

For an existing annotated API, inventory which functions the build actually trusts, then preserve its established effects, null outcomes and allocator relationships while changing spellings. Move layout and scalar relationships to a versioned overlay when the required source profile admits the API. Check both the provider and an independent calling translation unit before changing evidence from assumed to definition. Use the same compiler profile and compare coverage, the trust inventory and the production C build after migration. Keep historical certificates under their original engine and source revision.

The public API remains experimental. Applying an ordinary C `const` qualifier alone has no ownership or lifetime implication. Using a different macro spelling or stacking annotations on a declaration does not compose effects unless the frontend defines and checks that precise combination.

## Production expansion

The declaration markers vanish when `CRUST_ANALYSIS` is absent. Both expression markers use C11 generic selection. In `CR_MOVE(x)`, only the selected expression `(x)` can evaluate runtime side effects. The normal surrounding context governs lvalue conversion, array decay and function designator conversion. In `CR_END(x)`, the controlling expression carries the static binding and the selected expression is `(void)0`. Evaluating an end marker never calls a function or reads a volatile object through its operand. Arguments must still be syntactically and semantically admissible C expressions. The verified frontend restricts them further to the tracked forms in the inventory. No allocator call, pointer clearing or runtime bookkeeping is inserted. [C11 draft N1570, §6.5.1.1 paragraphs 3–4](https://www.open-std.org/jtc1/sc22/wg14/www/docs/n1570.pdf#page=97)

An older `CR_END(x)` used `((void)(x))`; that expansion evaluated side effects. In existing unverified C, migrate `CR_END(next())` by making the intended call explicit; the updated marker erases it. Replace handwritten `(void)loan` used for permission termination with `CR_END(loan)` so the analyzer sees the inert end operation. Both a C alias and a scalar temporary are subject to ordinary C semantics after erasure. Ownership invalidation is enforced during verification.

### Checking a borrowed-result provider

A translation-unit-local provider can establish the origin directly. Both parameter names can change without altering the contract.

```c
static CR_VERIFIED CR_BORROW struct Item *choose(
    CR_BORROW struct Item *other,
    CR_LIFETIME_SOURCE struct Item *backing)
{
    return backing;
}
```

The admitted definition has a single return of the selected parameter. Returning `other` violates the contract even when the pointer types match. `CR_MUT` selects an exclusive return permission. The coverage report lists checked provider definitions in `verified_borrowed_returns` and external assumptions in `trusted_borrowed_returns`. The caller applies the shared CFG borrow operation. Clang declaration binding and recognition of the complete provider body remain source-to-CFG obligations.

### Closed construction of initialized storage

Overlay version 4 derives byte facts from an empty entry. An owned byte field declares its capacity field, exact positive byte extent and a positive guaranteed prefix within that extent. A borrow_bytes contract names the resource and field and requires a checked direct-return getter. The constructor and client take no arguments. The consumer requires definition evidence. The two primitive effects are allocate_nullable and release on a named family. The field facts are postconditions checked at successful export. The client can read only the exported prefix. [Complete contract](../tests/contracts/initialized/effects.json) · [Verification rules and scope](verified-initialization.md)
