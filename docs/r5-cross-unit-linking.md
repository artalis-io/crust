# Cross-unit linking evidence

The first R5 experiment builds the unchanged separate caller and generic
inspection provider as distinct C11 objects. On the recorded arm64 Darwin
configuration, the link map identifies the input object contributing each
function. Disassembly of the linked caller shows five direct calls to the
address contributed by the provider. The experiment also links two temporary
provider substitutions. It never executes the substituted programs.

| Provider object input | Direct calls to linked symbol | Object bytes relative to the original |
|---|---:|---|
| Original provider definition | 5 | Identical |
| Load the other member | 5 | Different |
| Change the provider's struct tag throughout its definition | 5 | Identical |

The third row is decisive for a proof importer. The caller still declares the
original tagged type. Changing the provider tag leaves both the member offset
and the generated code unchanged on this target. Even an exact digest of the
linked object therefore leaves declaration compatibility unestablished.

A callable import needs a checked binding from the actual call declaration
to the provider declaration, a provider certificate for that definition and
configured compilation, and evidence that the final call reaches the code
produced from it. These are separate checks. Compatible tags in distinct
translation units also require checking the applicable member declarations
and representations when both definitions are complete. An opaque declaration
alone cannot authorize importing private initialized cells into a caller.
The experiment confers no cross-unit permission or caller judgment.

The reproducible harness and recorded observations are in
[link_identity.py](../tests/contracts/shared_field/link_identity.py) and
[r5-link-observation.json](../tests/contracts/shared_field/r5-link-observation.json).

## Configured declaration and linked-provider preflight

The source audit admits an external C prototype returning plain int, with one
pointer to a const named file-scope struct and optional plain int parameters.
Both units must supply complete, ordinary flat records with named int
members. The comparison uses Clang's canonical types, the tag and the ordered
member names and types. It separately compares the target triple, ABI, data
layout, calling convention, integer width and alignment, record size and
alignment, and member offsets and widths. The configured layout dump and AST
cross-check the emitted field descriptor. Each AST's IDs are interpreted only
in that AST. Incomplete interfaces, multiple function redeclarations, other
scalar types, unions, variadics, attributes and non-C conventions are outside
this sufficient profile. This restriction also excludes some compatible C
interfaces.

The linked-provider preflight takes source inputs and a declaration-bound
definition contract. It recreates the provider CFG, validates its source
correspondence and replays its parametric proof. It compiles both objects from
the configured VFS snapshot and links them under a controlled arm64 Mach-O
driver invocation. The link map identifies the objects contributing the caller
and provider. For the restricted single direct return-call source shape the
disassembly checks the corresponding branch destination. Compiler code
generation, linker, SDK, disassembler and configured source audit are trusted.
The check concerns the produced executable image. Runtime interposition,
dynamic selection, archives, LTO, binary rewriting and hostile toolchains are
outside its scope.

## Resource binding and caller replay

The optional source-level caller profile admits one direct resource-only
import between allocation and release. A declared signed-int member of the
owned record receives a checked typed store before the call. The call site
borrows the actual owner, passes the shared place and ends the loan when the
call returns. The copied scalar remains available after release. Allocation
failure returns before the call. The binary check resolves the allocator and
release stubs through the Mach-O indirect symbol table and resolves the call
to the freshly compiled provider object.

Common calls take ordered scalar definitions and resource places. Formals
distinguish a signed integer, a storage place, and a required shared,
nullable-shared or exclusive permission. General storage places also serve
as destinations in previously qualified allocation wrappers. Permission
formals check the current binding at entry, even when the callee ignores
the parameter. The explicit null binding satisfies a nullable formal. An
empty slot fails the check. Legacy R4 call syntax decodes to the same ordered
argument representation.

The linker relocates instructions into the caller's declaration environment.
The verified provider's abstract member load becomes the existing checked
typed load at the corresponding projection. The initialized cell stays in the
original allocation history. This profile preserves member order for C record
compatibility. The fixture deliberately assigns distinct **record** ordinals
in the two CFGs. Source correspondence binds both record and member
declarations in their own translation units. Lean checks the supplied
projection against the decoded provider and caller layout, the complete
relocated body, both branch successors and the defining instruction of each
return. Blocks with no possible incoming edge may have a plain dead exit.
R4 executes the result against the caller's actual store and checks every
feasible continuation. The older slot-renaming theorem is restricted to a
single program.

Only the combined source, link, provider and caller checks can produce a
cross-unit receipt. Raw Lean replay has the configured declaration mapping
as an external premise. The proof does not establish C type compatibility,
binary-to-source refinement or exclusion of unmodeled interference.

Reproduce the declaration checks with
`python3 tests/contracts/shared_field/interface_cases.py CLANG AUDIT_PLUGIN`.
Passing a qualified Lean executable as the third argument also runs the
two-object link and independent provider replay on arm64 macOS.

Run the linked lifecycle and its corruption cases with
`python3 tests/contracts/shared_field/linked_lifecycle.py --clang CLANG --plugin AUDIT_PLUGIN --kernel CRUST_IR --lean LEAN --modules MODULES`.
The original two-object preflight without a kernel still reports
`cross_unit_import="closed"`. The unchanged five-call caller requires a wider
caller lowering and link-site correspondence profile.
