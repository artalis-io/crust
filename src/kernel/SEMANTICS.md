# Sequential kernel v1

A program has fixed, whole local slots of owner or loan kind. Every slot starts empty. A concrete state maps occupied owner slots injectively to fresh resource identities, and occupied loan slots to a live identity and shared/exclusive mode. Empty represents the absence of a usable permission, including before initialization and after consumption. Bits in C storage can persist after permission loss. Only validated lowering may treat a C operation as an IR instruction.

| Instruction | Required state | Effect |
|---|---|---|
| alloc a | empty owner a | Bind a fresh live resource. A trusted frontend effect must establish freshness and successful creation. |
| move a b | occupied owner a without loans, empty owner b | Transfer its identity to b and clear a. |
| destroy a | occupied owner a without loans | End this identity's lifetime and clear a. |
| shared a b | occupied owner a without an exclusive loan, empty loan b | Bind a shared loan on that identity to b. |
| exclusive a b | occupied owner a without any loan, empty loan b | Bind an exclusive loan to b. |
| end a | occupied loan a | Remove precisely this loan. Every subsequent use requires a new permission. |
| read a | occupied slot, and if an owner, no exclusive loan | Preserve state. |
| write a | occupied exclusive loan or occupied owner without loans | Preserve state. |

Execution enters block zero. Each block sequences all its instructions. Each outgoing edge is a possible successor, irrespective of past branch choices. Zero successors means an obligatory normal return with all slots empty. The IR can express repeated allocation, transfer and release in loops. All operations, even unreachable ones, receive schema validation. Branch predicates, pointer projections, borrowed returns and external loans have no IR encoding.

The abstract state at a block entry is a set of complete valuations, ordered by inclusion with union as join. Bottom is empty. Each live resource is represented by its current owner slot under a bijective renaming of live concrete identities. Loan targets name that canonical owner. Destroyed identities can be forgotten because no remaining reference can observe them. Moving an owner renames its represented resource and requires there be no loan to update. Even two live allocations at the same loop site have distinct canonical identities if held in separate owner slots. Aliasing through storage outside this representation invalidates the abstraction. Proving its absence or rejecting the C operation is a frontend obligation.

The worklist processes each new (block, valuation) pair once. For O owners and L loan slots, each block has at most 2^O × (1 + 2O)^L valuations, including impossible ones. Exceeding the implementation budget gives unsupported. Convergence does not imply program termination. Leak checking applies only at normal returns. A violation is witnessed by a path in the IR, which can include infeasible source branches. Diagnostic lines refer to the failing instruction when supplied. Diagnostics include the shortest discovered block-entry path to the failed obligation. Source-level permission histories and refinement proofs are pending.

Under the whole-slot model, successful instructions preserve injectivity by fresh allocation and destructive transfer. Loan creation checks compatibility and never creates an owner. The last owner can disappear only at destruction, when all loans are absent. These are design arguments pending machine-checked correspondence.

The standalone `crust-ir` executable reads the canonical listing from stdin. Status codes are 0 (verified), 1 (obligation failed) and 2 (unsupported or malformed). Slot names in dumps are numeric so alpha-renaming source locals preserves the listing. The reader limits a line to 4 KiB and the non-newline content to 1 MiB. The kernel accepts at most 128 slots, 8192 blocks and 8192 visited block-state pairs.

Build the optional parser and kernel fuzz target with a Clang distribution that supplies libFuzzer:

```sh
clang++ -std=c++17 -O1 -g -fsanitize=fuzzer,address,undefined -Isrc/kernel \
  src/kernel/kernel.cpp src/kernel/reader.cpp tests/kernel/fuzz_reader.cpp -o /tmp/crust-fuzz
/tmp/crust-fuzz -runs=5000 /tmp/crust-ir-seeds
```

Supply a seed directory containing canonical IR listings. The harness round-trips parsed programs and checks that the verdict and serialization are stable. This oracle detects parser and serialization inconsistencies. A common semantic error in both evaluations can pass.

## Region extension

A region slot owns a lifetime-bearing resource. A child slot holds the sole direct access capability to a distinct fresh object allocated by that region. Child places support shared and exclusive loans by the ordinary object rules. Region handles provide no direct read or write authority to child payloads.

* alloc on an empty region creates a fresh arena. region_alloc r c requires a live region and an empty child slot, and binds a fresh object with parent r. Creation is total in this IR.
* move between region slots transfers the arena and relabels all child parent links. Loans continue to name their original child.
* reset r requires that no child of r has a live loan and clears every child binding belonging to r. destroy r performs the same invalidation and consumes the region owner. Other regions and their children retain their permissions.
* Child places cannot be moved or individually destroyed under this profile. A later allocation may reuse an invalidated child place. Clearing all old capabilities before reuse implements observationally fresh generations without an unbounded generation counter. This requires complete tracking of child references and forbids escape.

The finite state argument extends by multiplying the original bound by at most 2^R × (1+R)^C for R region slots and C child slots, and replacing O with O+C in the loan-target factor. The implementation discards the transfer state on any failing guard. The Lean generation lemma addresses generation invalidation only. The region transfer, loan and reuse rules require a separate correspondence argument.

## Nullable owner creation

The guarded terminator `try_alloc a @line yes no` accepts an owner slot with no current permission, including a known-null pointer. It explores both normal outcomes. The success edge binds a fresh uniquely owned resource. The failure edge stores a known-null initialized pointer with no resource or outstanding obligation. Both edges may name the same successor: disjunctive state union preserves the distinct valuations. The abstract owner component now has three values (unavailable, owned, known null); replace the old 2^O factor by 3^O.

The terminator `present a @line yes no` accepts only an initialized owner pointer. A live owner takes the first edge, a known-null pointer takes the second. An uninitialized, moved or destroyed owner rejects the test. On null, reads, writes, moves out, loans and destruction fail. Moving into a null owner and reinitializing it with total or nullable creation are permitted. Return permits null because that path has no resource to discharge. Region and child creation remain total. The concrete soundness assumption for nullable creation is a binary contract: success guarantees freshness and exclusivity, failure returns exactly null and creates no caller obligation.

## Allocator identity

An allocator slot names an immutable allocator parameter. The caller and allocation contract must supply a valid allocator whose identity and dispatch behavior remain stable until release. The IR never binds, transfers or destroys the allocator parameter. It uses the parameter index as a symbolic name. Distinct parameters may alias at runtime. A universal judgment requires valid cleanup also for executions where their values differ, so matching requires the same parameter.

The guarded terminator `try_alloc_with owner allocator @line success failure` has the nullable creation rule with an additional postcondition. Success records the supplied allocator on the newly owned resource, and failure records only null. A move transfers the allocator requirement together with ownership. `destroy_with owner allocator @line` requires the recorded allocator, a live owner and no outstanding loans. Generic destruction requires generic allocation. Either direction of mismatch rejects with CR006. The allocator provenance participates in the complete state used by joins, so two live values in the same slot from different allocators remain distinguishable. With P allocator parameters the owner component has at most P+3 values, and the finite state bound replaces 3^O by (P+3)^O. These rules have kernel regression coverage. The Lean model and C++ correspondence proof do not yet cover allocator provenance.

## Owning interface results

An optional program header `interface_result Wrapper base View` describes the enclosing struct tag, projected member name and result struct tag within one translation unit. The frontend must check that every nonnull return selects this exact first member of this exact enclosing definition. The ownership kernel trusts this structural typing from lowering.

Every reachable normal exit of such a program must end in exactly one result operation. `export a @line` transfers a live generic owner to the result. `export_with a domain @line` transfers a live owner with its allocating domain. The transfer revokes the local permission, keeps the enclosing resource live and passes its future release obligation together with the projected interface. The operation requires all loans on the owner to have ended. All nonnull result sites must name a single compatible allocator contract. An `export_null @line` returns no capability and cannot discharge a live owner. All other local obligations must still be empty at return. A void program cannot export a result. Exports outside the final instruction of a terminal block fail schema validation.

The abstract transfer drops the binding from local state only at the outgoing function boundary. The result instruction, header and allocator parameter preserve the caller-visible transfer in serialized IR. These are typed effects, not a caller import rule, layout proof or guarantee that unverified code will discharge the exported obligation. Multiple layouts behind one result signature and export of a parent with an installed owned field require a stronger result summary.

The aggregate-result extension, fixed child places and witness format are specified in the [G1 resource semantics](../../docs/g1.md). Existing IR programs have no implicit result tree.

## Bounded byte views

`size_bits W` selects a 32- or 64-bit target size. `extent_literal K N` states the exact byte interpretation of immutable extent symbol K. The producer of a CFG must establish this interpretation. `view_range V OFFSET LENGTH shared|exclusive` declares a nonempty interval for typed slot V. All quantities fit the unsigned target width. The checker verifies containment with subtraction before granting a permission. Sources with symbolic extents lacking exact byte evidence are currently unsupported.

`view_bind OWNER V @L` requires a vacant V, a live sized allocation, an accessible field when applicable, and compatible existing permissions. Views into the same allocation conservatively overlap. Shared views allow reads; exclusive views allow reads and writes within the declared bytes. A source access must separately establish its location and initialization within that interval. `view_park V @L` releases access authority and keeps the static association with the current allocation lifetime. `view_resume V @L` rechecks the association, bounds and loan conflicts. `end V @L` forgets an active or parked descriptor.

Moves reject active loans and retarget parked descriptors to the destination place. Destruction, package export and successful replacement reject conflicting active loans and erase every parked descriptor of the discharged or replaced allocation. Positive-size replacement failure preserves descriptors. An erased slot cannot resume; only a new bind creates another view. This representation has a finite state space without address comparisons or wrapping generation counters. A witness uses S, X, P or Q followed by the owner slot, offset and length to identify active shared, active exclusive, parked shared or parked exclusive views respectively. The unchanged CFG fixes the descriptor and allocation association on each reachable edge.

An aggregate contract may carry one `first_member Origin Field Interface 0` clause. This associates its abstract owner with the declared zero-offset projection through construction, mutation and consumption. It introduces no second owner. The origin and interface tags must differ. A member can have the same spelling as either tag because C gives members their own namespace. The corresponding witness repeats the exact tuple immediately after its header. The independent checker must reject a missing or substituted tuple. These names and the literal zero are abstract layout premises; establishing the actual fields, declarations and byte offset in C belongs to frontend admission.

### Sized creation and initialization

`try_alloc_sized D A K @L yes no` requires a vacant owner place D, allocator A and positive literal size symbol K. The literal must fit the declared target `size_bits`. Success allocates a fresh lifetime with exclusive owning permission, allocation base D, family A, extent K and initialized prefix zero. Failure sets D to null with no resource or byte facts. Freshness uses the calculus's canonical owner representation: at each reachable state a live owner names a distinct lifetime. Move transports all these facts. Destruction clears them, including parked descriptors. No previous lifetime's permission survives recreation in the same slot.

`init_bytes V @L` represents an actual write of every byte in the statically specified window V. It requires an active exclusive view of a sized-created allocation. View acquisition checks the nonempty interval against the allocation's exact extent using ordered subtraction. For the restricted prefix domain, the write must start at or before the current initialized prefix. The new prefix is the maximum of the old prefix and the checked endpoint. A gap is rejected even if a later operation might fill it. Reads through active views require the entire window inside the established prefix. Unsized accesses through the owner or a derived traditional loan cannot justify a read or a write of tracked bytes. Storage initialized by previous contracts before graph entry retains its original separate source-level initialization obligations.

`prefix_result D K N` may occur once per owned result place D in an `aggregate_result` schema. At every successful export the live owned place must actually hold an allocation of extent token K and an initialized prefix of at least N bytes. N must fit within the positive literal value of K. These claims supply no entry facts. Failure branches must still close all ownership obligations. Successor states are compared with their complete prefix inventories, so a conditional write does not establish a fact on a path that skipped it. The canonical witness cell for a tracked live allocation is `aA:K:N`. Representation validity of user-defined data and logical contents require additional evidence. Replacement of a tracked initialized allocation currently fails closed.

A constructor may declare `extent_relation FIELD META K` for a field with matching `prefix_result FIELD K N`. Its metadata place begins uninitialized. A source store to the field holding the child capacity emits `extent_set K META`, requiring an exclusively accessible live root. Export checks both the metadata equality and the allocation/prefix facts. Moving or destroying a constructor root forgets its metadata, preventing a later allocation in that place from inheriting an old scalar value. A headerless composed graph admits a literal-symbol assignment to an extent slot without making claims about C object layout. Its separate constructor graph establishes the relationship to the actual field.

## Conditional byte allocation

`set_null S @L` writes an initialized null pointer into an empty or already-null owner place. It cannot discard an allocation. Field access requires a live, exclusively available parent. A never-written or moved-out slot must be initialized before it can serve as nullable input.

`try_resize S T A K POLICY @L yes no` requires distinct owner slots, a vacant local result T, allocator A, and a positive target-representable literal byte count K. It admits an initialized null S or an exclusively available byte allocation with known extent, initialization prefix and allocator A. An aggregate root and a result stored directly in an aggregate field are excluded. Both outcomes are checked, including when yes and no name the same block.

| Input | Success | Failure with `preserve` | Failure with `consume` |
|---|---|---|---|
| Null | T owns a fresh base of K bytes, initialized prefix 0; S stays null | S and T are null | S and T are null |
| Live | T owns a fresh base of K bytes, prefix min(old prefix,K); S loses permission | S retains its exact allocation, prefix and parked descriptors; T is null | S loses permission and its parked descriptors; T is null |

Active loans prevent the call. Success on live input retires all parked descriptors of that lifetime, including when the allocator returns the same machine address. Byte facts follow the result on a subsequent move. Witness states use the existing allocator/extent/initialized-prefix encoding. A CFG author or trusted primitive contract selects the failure policy; an implementation using a different policy requires a distinct contract or verified wrapper. The literal rule does not admit a zero-size request or an unknown extent.

## Metadata on constructor paths

An independent metadata place uses the existing extent-token store. Moving or destroying the enclosing resource discards its field facts. The constructor declares an exact scalar result or relates it to the established prefix of a named child. Each returning path closes those obligations separately. Reading scalar fields requires access to the live root, including in the scalar arithmetic profile. Bounds and ownership remain separate. The wire forms, capture semantics and current source subset are specified in [G4 resource metadata](../../docs/symbolic-storage.md).

In the symbolic constructor CFG, `scalar_slice child loan offset length @line`
creates a shared loan on a live byte-storage child. Offset and length identify
immutable typed `size_t` terms. The independent checker proves that length is
positive and fits in both the remaining allocation and the remaining initialized
prefix at this instruction. It resolves both limits from the same live child.
The native ownership transition excludes conflicting writes, moves and destruction
until `end loan`. The operation `scalar_slice_read child loan offset length index @line` accesses
one initialized byte at backing offset `offset + index`. A readable loan slot
has one child/offset/length descriptor at every definition. The checker
requires that loan to be active, checks the entire captured interval against
the live child and proves `0 <= index < length`. The two offsets have different
units of reference. The mathematical sum is below the allocation extent by
these bounds. Untyped reads through the loan remain unsupported. This is a private CFG operation with whole-child shared permission.
Separate-client export and simultaneous range-sensitive exclusive loans remain open.
