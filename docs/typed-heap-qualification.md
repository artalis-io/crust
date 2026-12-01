# Typed heap and scalar calls

## Current judgment

The separate caller is source-audited. Its three assignments have independently
compared ABI layouts. There is no accepted caller CFG or caller witness.

The configured audit binds the selected functions independently of the layout
report. For ordinary named file-scope records the additional layout check uses
a second Clang record-layout dump of the frozen translation unit. It compares
the target object size, alignment and ordinal's bit offset. A separate target
probe measures integer alignment with an array bounded by `_Alignof(int)`.
This check establishes a *required* alignment; the allocator must establish
the alignment actually supplied. Both observations trust the configured
compiler's ABI. Ambiguous tags cannot supply a checked layout.

## Executed returns

In the common Lean model, `CheckedPath.branches` takes the whole nonempty
successor list and requires a subproof for every member. A successful allocation
path therefore cannot discharge the proof for its failure sibling.
`CheckedPath.return_witness` extracts a reachable evaluated return from a
complete finite proof. `verified_shared_call_returns` instantiates this result
with the actual argument binding and the provider certificate. The return
includes the callee's executed origin and outgoing frame. This existence
theorem does not itself assign a scalar to a caller instruction.

## Outstanding obligations

* Bind allocator-provided base alignment and extent to a fresh allocation.
  Bind a compatible aggregate declaration to that lifetime through a justified
  typed access. An address or a pointer cast cannot establish those facts.
* Execute the converted RHS in the current scalar store and update the
  checked destination interval. Preserve a sibling only after establishing its
  disjoint interval in the same live object. Generic writes and replacement
  currently forget typed observations.
* Authorize a typed read using the live cell and the actual shared loan.
  The existing opaque-access rule deliberately refuses byte-backed storage.
* Link record declarations across translation units. Two ordinary structures
  can have identical widths and offsets while exchanging same-typed member
  names. Numeric graph-local record ordinals cannot establish C type
  compatibility across that boundary.
* Preserve caller-local scalar snapshots across blocks and after resource
  destruction. The current block definition frame starts empty on each visit.
  Each repeated call needs its own dynamic definition identity. The caller's
  final short-circuit comparisons must consume the corresponding definitions.

The provider's conditional judgment and the G3.5 arithmetic theorem retain
their existing admission profiles. There is no whole-caller arithmetic or
memory-safety claim.

One tempting change would attach an initialized value to the current
`read_field` operand table and let `observeInstruction` accept it on byte
storage. That would contradict `observed_store`: every observed instruction
must project to a successful common `apply` step, and the underlying opaque
`access` rejects that backing. Likewise, `observed_history` equates the output
history with `afterEffect`, which receives neither a value frame nor an
evaluated store operand. A typed access needs an operand-bearing **common
transition**, with erasure from that transition to the resource projection.
Granting authority solely in witness replay would break those two existing
correspondence properties.

### Operand-dependent history in the common Lean transition

For the fixed-program integer record profile, `executeInstruction` evaluates
definitions and calls `resourceTransition`. Its ownership projection still
equals `apply`. A successful `storeMember` consumes an available RHS,
converts it using `CInt.convert`, and installs the updated record in the
current allocation. The history induction for freshness, uniqueness and
retirement uses the fact that installing a record preserves the lifetime name
of each live allocation and preserves the fresh-name supply.
`observed_legacy_history` retains exact opcode-only equality for every
instruction other than the operand-bearing store.

The model takes the complete flat signed-integer record layout and the
allocator family's guaranteed alignment as fixed premises in one program.
A direct owner may write. A shared loan may read a previously stored cell.
The full ordered offset list must fit the record, meet the alignment
requirements and contain no overlapping intervals. Replacement success
starts a fresh record with no initialized typed cells. A loaded scalar
remains in the invocation's definition environment after release.

These premises still require production binding. In particular, a layout
ordinal and an allocator slot are scoped to one program. Importing cells
between programs with identically numbered declarations could change a
member offset or upgrade allocator alignment. At the projection-repair gate, the wire checker excluded these instructions.
The closed source binding below qualifies the subsequent decoder extension.

### Closed source binding

A configured definition can request the `scalar_function` contract with an
empty parameter list. The qualified source subset has a single fresh record
allocation, direct integer members, plain automatic scalar copies, a nullable
owner test, constant integer RHSs or previously executed copies, standard
release and an integer return. Nonidentity assignment conversions currently
receive a refusal unless the converted operand is already supported. The
ordinary statement lowerer emits each store at the assignment and brackets
each member read with a shared loan. Record evidence stays in this invocation.
Cross-unit typed-cell transport and calls to verified scalar providers remain
outside this profile.

The closed graph declares one complete flat struct with signed int fields in
declaration order. `integer_record` gives the declaration index, complete
extent, record and int alignments, and member offsets in eight-bit bytes.
`allocator_alignment` supplies the family's guaranteed alignment in bytes.
Both memory instructions carry the backing slot, record index, member ordinal,
int width and bit offset. A store also names the defining block and instruction
of its RHS. A load defines its value at its own instruction site.
Wire acceptance is conditional on the supplied layout and allocator premise.

The configured C receipt validates the full layout against a separate target
layout dump, the int width against target macros, int alignment against an
independent alignment probe, and the request against the sizeof operand.
Standard malloc supplies at least int alignment for this full-record request.
This remains an explicit linked-library assumption. Both outcomes undergo
source/CFG event comparison for callee identity, release base, member
declaration, execution site, scalar-definition order, branch and return.
The validator currently qualifies a single allocation using the lowerer's
closed-function slot convention. Source correspondence still depends on Clang.
