# Common execution architecture repair

**Decision for review.** Replace the operand-free resource instruction as the unit of function execution. Keep one typed CFG and give it an instruction transition that reads evaluated operands from the current invocation. Keep the existing resource-only checker as a projection for its admitted fragment. This change crosses the C++ IR, wire decoder, Lean step semantics and certificate generator. A local change to any one of them cannot qualify the caller.

## Evidence for the decision

| Boundary | Current behavior | Consequence |
|---|---|---|
| C++ IR and kernel | `Instruction` carries overloaded integer operands. Field loads and integer returns live in `Program::readFields` and `intReturns`. The dumper uses them; the closed ownership checker explicitly refuses these function-boundary operands. Its worklist merges states by bindings, extents and prefixes. | Keep that equivalence for old closed graphs. Two invocations with the same resource shape and different captured scalars cannot be merged on that key. |
| Wire to Lean | `parseProgramCore` turns `read_field` into `.access arg false` plus an entry keyed by block/instruction. It admits `return_value` only from a field instruction in the **current block**. `decodeFunctionGraph` requires a shared formal. | Neither an empty-entry caller nor an ordinary cross-block scalar return fits the function certificate decoder. |
| Resource transition | `applyWithHistory` runs `apply` on the ownership store and computes `afterEffect` separately. The latter sees the old history and an effect. It has no evaluated RHS. `observed_store` and `observed_history` prove those exact projections. Opaque access rejects byte-backed allocations. | A witness-side store update or a more permissive read would contradict the transition used by those theorems. |
| Scalars and exits | `evaluateEffects` starts with an empty list of definitions on each block visit. `nextPoint` carries the resulting resource store and history across the edge. `evaluateReturnAt` computes the effects from block entry to obtain the return frame. | A block-entry computation is coherent today. Combining it with a new instruction cursor and then running it again at exit would duplicate stores and calls. |
| Modular calls | `verified_shared_call_returns` proves existence of a reachable provider return. The branch case of `CheckedPath.return_witness` can select the first feasible successor. | This establishes a real return for the existing receipt. Using that existential to pick a favorable result for an arbitrary caller is unsound. |
| Source and import | The configured audit binds the three assignment operands and checks declared ABI layouts. Clang IDs belong to one parse; the provider graph's record ordinal belongs to its own declaration environment. | A callee receipt, a matching tag string or a layout digest alone cannot connect a caller's C declaration to that provider. |

Relevant implementations are the [C++ instruction and program types](../src/kernel/kernel.hpp), [closed resource analysis and serializer](../src/kernel/kernel.cpp), [common Lean model and decoder](../formal/lean/ResourceCFG.lean), [configured layout validation](../src/admission/translation.py), and [function proof discovery](../src/contracts/function_proof.py).

Adding another side table would keep the old resource step authoritative while placing the decisive store and call effects elsewhere. Replacing the whole verifier would discard working permission rules, allocation outcomes and typed arithmetic. Targeted consolidation changes the authoritative step and keeps those rules as its components.

Independent review also identified a concrete migration hazard in the C++ dumper. At an instruction with a field decoration it prints the field load and skips ordinary opcode serialization. At a block with a return decoration it prints the scalar return ahead of the original terminator. During legacy import, reject a field decoration on a destroy and a scalar-return decoration on a conditional branch **before** normalization. Otherwise serialization can discard the very contradiction that independent replay should detect. The review found no receipt exhibiting either malformed combination. [Serializer](../src/kernel/kernel.cpp#L999)

## Execution and operands

A program contains target semantics, declarations, checked imports, typed operations and original CFG edges. Bind each definition to a function and instruction site. Use typed tagged operands for scalar uses, resource places, field projections, call targets and successor arguments. Keep the existing typed integer expression and conversion nodes. Source maps identify the C occurrence responsible for an instruction; they do not supply a missing operand.

One invocation carries an instruction cursor, incoming bindings, an executed scalar environment and its access to the resource store and allocation history. A transition evaluates its designated operands in C-permitted order, checks obligations, and commits the resulting resource updates and scalar definition together. A terminator consumes that resident state exactly once. Failure to establish an obligation refuses the judgment. A semantic failure outcome such as a null allocation result is a real successor. The proof must cover it.

For the first release, admit acyclic scalar-producing CFGs and direct nonrecursive calls. Retain the old proved loop fragment under its existing admission. A def must dominate its use and precede it within a block. Represent a merge with typed block parameters and an explicit argument on **every** incoming edge. Check both the static binding and the actual incoming edge at replay. Definitions have an invocation-local occurrence at execution. A callee invoked twice has distinct activations even if it runs the same load instruction twice. A caller local that is reassigned gets a new scalar definition. Never use a matching value or a last-written global slot to select a definition. These restrictions require neither general SSA optimization nor a new numerical solver.

## Memory transition

Use the existing allocation history as the home for current typed cells. The owner place resolves to a live allocation name. The allocation carries its captured extent, allocator-provided base alignment, admissible object-access history and current cells. Each cell binds a nominal projection, its checked interval and a target-typed value to that allocation lifetime. Presence represents initialization. An observed scalar is an immutable copy with an executed origin. Access permission remains in the loan/resource state. The same bytes must never authorize two incompatible simultaneous object interpretations.

For the initial profile restrict places to base pointers into fresh, suitably aligned storage and ordinary named structs of supported integer members. Check the complete record fits, the selected member fits the record, the allocation's alignment guarantee suffices for the record, and the member offset satisfies its own alignment. Use the existing overflow-safe range checks with explicit bit-to-byte conversion. Reject packed or over-aligned cases without a proved guarantee, unions, bit-fields, flexible tails, character reinterpretation, raw escapes, and overlapping or incompatible typed access. A typed store through a validated member lvalue establishes the selected cell. A pointer cast, `sizeof` expression or successful byte initialization establishes no such cell. This restricted rule requires an explicit source-level justification for designating the subobject of allocated storage. The C-to-CFG boundary continues to include configured ABI and frontend correspondence. [C11 draft N1570 §§6.2.8, 6.5 ¶¶6–7, 6.5.2.3 and 7.22.3](https://www.sigbus.info/n1570)

| Executed operation | Required transition |
|---|---|
| Store | Resolve the actual owner or exclusive permission. Check lifetime, object access, target range, alignment and absence of conflicting loans. Evaluate the RHS definition and assignment conversion. Replace the exact destination cell. Retain another cell only for a compatible object and a proved disjoint interval. Preserve unrelated allocations. |
| Load | Resolve shared or stronger authority to the same live backing, declaration and range. Check initialized current cell, compatible type and layout. Bind its typed value to a scalar definition at this instruction. Reuse shared read exclusion and preservation; keep opaque access restricted. |
| Free or successful replacement | Retire the old lifetime. Successful replacement gets a fresh name even on address reuse. Carry only the byte initialization allowed by the allocator contract. Initially drop all typed cells on successful replacement. Existing scalar copies remain values of the caller. |
| Replacement failure | A preserving contract retains the live allocation and its current cells. A consuming contract retires them. Both outcomes respect active loan conflicts. |
| Other writes | Invalidate overlapping observations, or conservatively forget cells where the affected range cannot be bounded. Historical observation stamps never grant fresh read authority. Padding cannot be exported as readable typed data. |

An allocator's alignment guarantee comes from a verified or explicitly trusted allocation contract. A declaration gives the alignment the access needs. Receipts must show both independently. No object-wide initialization follows from the first member assignment.

## Modular calls and linking

A direct call carries a bound declaration, evaluated arguments, conversions and an optional result definition. Its semantic transition instantiates a verified provider with the actual permissions and allocation names, executes or applies its proved return relation, restores the framed caller state, and binds the returned scalar at the caller's call site. Source argument side effects with unresolved sequencing remain unsupported. The result records its caller occurrence and callee return origin. Parameters, arithmetic results, loads and calls all use the same scalar environment. Old scalar copies remain usable after loan end and free; dereferences still check the current heap.

Prove the continuation for **every** feasible provider return and outgoing frame. A summary is usable when its proof covers every return of the exact bound graph and the caller continuation is safe for every outcome it admits. A singleton result optimization requires a uniqueness proof. Prove progress for the admitted finite call fragment as well, so an empty result relation cannot certify a stuck call. Start with a read-only framed effect; resource-changing postconditions can subsequently instantiate the same rule. Trusted external effects remain explicit and distinct from verified imports.

Within a TU, bind through Clang semantic declarations. Across TUs, resolve actual linkage, compatible prototypes, parameter pointer qualifiers and target calling conventions. For complete records in the restricted profile, check tag, corresponding ordered member names and compatible types, alignment specifications, and configured size, alignment and offsets. Preserve scope when resolving the originating declaration. Use this checked correspondence to translate the graph-local field ordinal. Opaque incomplete public types can transport only the obligations in their public interface; private field operations require a complete compatible definition at the point that performs them. Bind provider graph, contract, compilation profile and linkage evidence to the import; reject an ambiguous symbol, redirect or mismatched provider. A source digest identifies bytes for the receipt. Compatibility and graph verification are separate checks. [C11 draft N1570 §§6.2.2, 6.2.7 and 6.7.6.3](https://www.sigbus.info/n1570)

## Migration and release gates

1. **Canonicalize instruction operands.** Decode historical wire graphs into tagged operations. Preserve old admission and receipt identity. Round-trip all existing field, scalar and resource operands through both decoders. Remove the field/return side maps from executable programs once lowering and replay agree. Reject unknown or duplicate result IDs and incomplete operation forms.
2. **Replace block execution with one cursor transition.** Reuse the current resource and arithmetic rules. Prove that the new transition simulates the old admitted projection, including stuck operations, both allocator outcomes, and framing. Reprove the scalar return and lifetime results on that transition. The G3.5 finite-prefix theorem keeps its original domain until a bridge covers the new consumers.
3. **Carry scalar definitions across edges.** Verify dominance, typed merges, dynamic argument binding and definition provenance. Test values surviving a destroy, same-valued values from different sites, unavailable predecessor definitions, and skipped short-circuit operands. Retire the block-local return evaluator once legacy replay uses the same cursor.
4. **Execute typed stores and loads.** Add only the memory footprint and evaluated operand needed by the common step. Replay stores to fields 0, 1, 0. Check that the second store preserves field 0 and the third preserves field 1. Mutate extent, supplied alignment, type, conversion, operand, allocation, lifetime, overlap and permission independently. Require failure with either of two readers live and success after both end.
5. **Link and apply verified calls.** Compare separately parsed compatible declarations, then permute same-layout fields or link a different provider and require refusal. Use a provider with two possible returns and a caller safe on just one to catch existential summary application. Reject cross-call substitution even for equal-valued results. Independently validate the lowered call target, source uses and branch edges, including coordinated edits to graph and witness.
6. **Qualify the unchanged caller.** Its source contains five call sites: the initial null inspection and four named results on allocation success. Replay the null result, allocation failure and success, three assignments, both simultaneous readers, individual loan ends, fresh read after mutation, free, and the original short-circuit comparisons. Require exact return and zero outstanding local obligations on every feasible exit. Evaluate the body, static ownership, provider replay and caller replay separately.
7. **Freeze and compare.** Seal verifier, proofs and fixtures by content; build outside the sealed namespace. Rerun the old receipts, clean sanitizer and consumer-free suites, differential/formal suites, the original Keel 100 and four cross-project probes. Keep native execution supplementary. Publish no stronger status for a category until its projection and witness obligations pass.

## Complexity and assurance accounting

| Component | Measured baseline or current structure | Target and removal criterion |
|---|---|---|
| Execution representations | C++ abstract ownership state, Lean closed-store execution, and an invocation overlay with a separate history update | One authoritative operand-bearing invocation transition. Keep abstract exploration and its proved legacy projection. Remove overlay-only transfers. |
| Scalar state | Typed scalar term graph plus function-boundary block-local load definitions and return operand maps | One invocation-local definition environment shared by all scalar producers. Keep C integer semantics and the arithmetic proof domain. |
| Memory state | Resource bindings and byte prefixes; lifetime history with optional record cells and a content epoch | Enrich the same allocation inventory. Keep byte coverage, typed values and access permissions separately meaningful. |
| Calls and witnesses | Closed worklist facts and parametric graph proofs serve distinct judgments. The proof producer parses a narrow function wire profile. | Keep both judgments and structural graph matching. Generate function certificates from canonical instructions. Remove the duplicate function-specific instruction reconstruction once migrated. |
| Code and trust | At inspection: 1,055 lines of C++ kernel, 287 reader, 285 scalar CFG, 188 function-proof producer, 6,750 Lean ResourceCFG. These counts cover the named files only. | Measure the same files plus new and retired modules at each gate. Record decoder count, duplicated operand checks, witness bytes and verification time. An estimated future LOC reduction is not evidence. Keep Clang/configuration, source correspondence, linking and external allocator assumptions visible. Proof discovery stays outside the trusted checker. |

This is a design gate. The existing provider receipt remains conditional. The separate caller's recorded ownership and independent witness statuses are both `not_run`. The previous frozen run is the comparison baseline for the implementation campaign. [Frozen qualification](../tests/ownership_adoption/scoped/inspection/typed-store-qualification.json)

## R0 implementation and assurance scope

The C++ lowerer now emits an explicit `ReadField` instruction. The dumper, reader and ownership analysis validate the opcode and its operand schema. A projection on destruction, an absent read projection, an unsupported request operand and mutually conflicting block exits cause refusal. Scalar return operands belong to the block terminator. Ordinary closed ownership checking still refuses a nullable shared function entry.

The common Lean program stores `.readField` inside the instruction list and `.ret (.scalar e)` in the terminator. Return decoding resolves the producing instruction in that block. The independent graph comparison therefore includes both the executed instruction and the returned expression. The admitted function profile checks instruction and terminator forms in every block, including detached blocks emitted after C returns. Plain returns can be decoded. A reachable plain return cannot supply scalar-return evidence.

The two historical inspection records for the same provider graph have the same digest beginning `28a01d0461668c2d`. The previous source lowerer emitted a resource read at the decorated location. The decoder ambiguity alone supplies no evidence that either historical graph replaced a destruction. The serialized bytes alone cannot reconstruct an arbitrary old in-memory program. General closed ownership receipts lacked this shared-field side table on the wire.

Arithmetic evaluation sites now remain in the ordered Lean instruction list. The arithmetic checker derives its block-and-term obligations from that list. Ownership projection preserves the store for a scalar evaluation. The existing arithmetic theorem still concerns its admitted typed expression profile. No call result or stored value can yet be derived from an invocation-wide scalar environment.

## Invocation execution and operand binding

The scalar-only wire entry is `scalar_function int W`, with W equal to 16, 32 or 64. Its initial resource inventory and definition environment are empty. The shared-entry provider retains its parametric preconditions. An invocation's block and instruction ordinals identify static definitions. Lean numbers instructions in block order for the existing CInt expression evaluator. This mapping includes non-producing instructions. The decoder resolves each wire use to an actual producer and rejects forward or unknown sites. Admission currently supports signed int constants and shared field loads as serialized producers.

Each feasible edge carries the executed definitions on that path. An ordinary scalar records its value, source, instruction, producing block, visit and invocation. Returning a predecessor's definition reports the producer's occurrence. A definite use at a join must succeed on each feasible predecessor. A field stamp explains a copy's origin. Any future dereference has to check current lifetime, contents and permission independently. New block visits clear definitions of that block before executing its instructions. The closed executable profile requires forward edges and caps the unrolled number of block visits at 8192. Unsupported profiles and search-budget exhaustion give a separate refusal from a reached invalid operation.

`destroy_sized_value owner allocator block index` consumes the executed scalar from the designated site. The common transition checks exact equality with the live allocation's captured literal extent, lossless representability in target size_t, allocator compatibility and write authority before retiring it. The native worklist includes available scalar definitions in state equality. Lean's closed invocation decision explores every feasible continuation through the existing CFG transitions. Its soundness theorem yields a CheckedPath with a clean resource store at every return. Native execution and independent replay have separate entry points. The existing arithmetic finite-prefix theorem retains its original admission policy.

The three assignments in the separate caller need three evaluated RHS uses, including a distinct replacement value for member zero. The initial null call and the four later calls need five producer sites. Repeated numerical values occupy separate definitions. The present environment can retain those values through resource release. Executing a C typed store still requires allocation-layout evidence and a checked store operation. Producing a caller definition from a callee still requires verified call transfer and linking. No caller receipt follows from this gate. The R0 lexical parser differences outside canonical encodings remain open.

### R4 universal continuation rule

The first R4 change factors the existing bounded invocation checker over a
continuation predicate taking the actual outgoing frame and executed return
together. Closed-function qualification specializes it to the existing clean
frame condition. Proof-based composition can instead use a verified provider
and discharge the continuation for every frame/result pair in its postcondition.
The existential return witness remains available as a progress result.

The regression uses a provider with two feasible nullable-allocation outcomes
and a caller retaining an unrelated owner. Cleanup that succeeds on the
allocation-success path but leaks on failure is refused. Replacement cases
also distinguish preserving failure from consuming failure. This rule covers
finite checked executions. Exhausted fuel, failed evaluation and missing
successors cannot discharge a continuation. A serialized call instruction,
result binding in an ordinary caller graph and cross-unit import still require
separate qualification.

### Same-program calls in R4

A scalar invocation module has one root and zero or more local definitions. A
`local_entry block formal...` declaration starts a contiguous provider body.
Ordinary edges stay in their own function and move forward. Each function
returns the module's target signed C int. The R4 spelling implies an initial scalar parameter. R5 also admits explicit ordered signatures with scalar and permission parameters.
`argument_int @site` defines a copy of scalar parameter zero. An explicit ordinal selects another scalar formal.
`call_local entry definingBlock definingInstruction actual... @site` selects
a definition in this module and consumes an executed caller definition.
Resource formals designate owner or loan **places**. Binding is injective and
kind preserving. Operations in a provider can address only bound places and
the module's immutable allocator and extent declarations. An owner place may
be an output destination. Permission to release, read or write follows from
the operation on the current state. A C pointer passed by value cannot serve
as an implicit by-reference output place.

The native worklist keys a suspended call by caller site, saved definitions,
actual value and formal bindings along with the entire resource state. The
provider starts with an empty scalar environment. Each reached return restores
the caller definitions, adds a definition at that call site and continues from
the next instruction with that outcome's resource state. Lean instantiates
places in the provider and checks its ordinary CFG with `checkContinuations`.
The theorem `local_call_covers_provider` gives a `CheckedPath` for the
instantiated provider whose return condition is the remaining caller
instructions applied to that exact output and result. Both paths use the
common resource and typed-memory instructions. All allocations draw from the
whole executing state. The Lean history's fresh counter crosses call and return.

This admission covers a single frame of direct calls from an acyclic root.
Nested provider dispatch, recursion and potentially non-returning loops receive
an unsupported result. Reaching a missing scalar return or an invalid access
rejects the graph. Every feasible edge in an admitted graph must pass. Proof
discovery bounds the expanded continuation tree before execution. Separate
native states may coalesce only with equal resources, values and continuation.
Typed-cell access combined with resize stays excluded.

The configured C experiment binds internal, directly called `int (int)`
definitions in the selected translation unit. Its independent validator
checks scalar automatic declarations, literals, copies, argument origin,
returned definition, call order and provider bodies. The entry and exit of a
conditional resource-place provider currently have graph-level qualification.
The source experiment consumes copied integers across a release. External
allocator premises and the interference boundary are the same as for R3.
An altered, safe graph can pass both graph checkers and still fail comparison
with the selected C source. The historical Keel provider judgment remains
parametric. Cross-unit typed-cell imports and the separate caller stay closed.

### Executed scalar conditions

In the closed signed-int call profile, `not_equal_int` reads two executed
definition sites and defines the C comparison result. `branch_value` selects
one of two forward successors using a definition in the current invocation.
The store-only projection includes both targets. The invocation transition
requires the actual value. Missing definitions fail execution. Short-circuit
returns place each later operand in a distinct false continuation.

The source validator compares evaluation traces for both allocation outcomes
and both truth assignments at each reached comparison, including assignments
infeasible under the verified provider. It checks which call, comparison and
return each operand belongs to. The controlled arm64 link audit matches an
unambiguous source line to its caller-object relocation and the final linked
call destination. This relies on configured Clang line information, the object
tools, the selected linker and the existing declaration compatibility checker.
It excludes ambiguous same-line calls in this profile.

The optional signed-int return postcondition applies to every feasible caller
exit in addition to the vacant ownership frame. Provider return values still
come from execution. The invocation budget bounds callee work and the number
of return continuations separately. A value test or presence test selects at
most one edge per state, while allocation failure and success both contribute.
