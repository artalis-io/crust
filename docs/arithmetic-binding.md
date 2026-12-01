# Arithmetic obligation consumers

The inventory below describes the baseline graph format still used by legacy roles. Mutable and consuming version-two providers now carry typed scalar definitions and both branch destinations. Their replacement and pruning judgments are documented under [Target-typed CFG replay](#target-typed-cfg-replay).

| Consumer | Required proposition and scope | Evidence available to graph replay |
|---|---|---|
| Lower.expr, arithmetic_operands, ByteLower.expr | Correct rank, promotions, intermediate casts and operator. Each mathematical intermediate requiring an exact result fits its own C type. Unsigned conversion may take a residue. | Closed expression and box checkers replay supplied terms. Ownership graph does not define the scalar instructions. |
| Lower.condition, short-circuit evaluation and forks | Taken comparison under the current converted operands and predecessor state. Pruning requires impossibility of the other successor. | Ownership graph has nondeterministic edges or an already-pruned edge. Python checks omitted-successor proof coverage. Original predicate and both typed operands are absent from that terminator. |
| Lower entry parameters, package metadata and replacement status | Machine limits, incoming inventory relationship and result-branch refinement apply to this invocation and place. | Initial resource store reconstructible. Source-derived scalar parameter boxes and status ranges are separate. |
| Lower.size, extent, alloc_call, replacement | Native sizeof, element width, representable byte product and positive replacement request for the correct allocation. | Sized creation and replacement carry a slot. Strict extent replay resolves it after preceding effects at each reachable block. An opaque symbol requires more evidence. Unsized creation carries no byte operand. |
| Lower.exported and extent_set | Stored count and element width describe the current owned allocation on each successful export. Scalar and callback postconditions hold for this object. | Equality of captured extent tokens and initialized-prefix postconditions replay. General count-to-byte derivation and scalar postconditions are checked in lowering. |
| Lower byte writes, initialized_client getter/read | Correct exclusive backing, representable byte value and index, initialized-prefix containment for this object. | Checked window and write grow the prefix in the formal store. Public getter/index correspondence and literal conversion remain separate. |
| ByteLower replacement, prefix preservation, view publication and indexing | Positive byte size, updated metadata, preserved prefix bounded by old prefix and new size, proper scaling and offset. | Formal replacement, generation and window permissions replay where expressed. Acquired inventory and some prefix computations originate outside the graph. |
| Kernel and ResourceCFG bindView, access, initialize, resume | Bound offset and length in target width, actual backing, initialized extent and nonconflicting ranges in the current store. | Independent execution uses subtraction for containment and checks permissions separately. |
| Sized release or restoration via resource package | Matching live base, allocator and extent identity at the consuming operation. | Equality of captured tokens where required. General arithmetic equality and pointer-distance calculations cannot be recovered from token identity. |

The separate package checker in src/package/package.cpp compares declared release sizes by token identity. Its equality check supplies no numeric representability proof. The historical production drivers use separate semantics and are outside this consumer inventory.

## Strict extent judgment

Lean's `admit-extents GRAPH WITNESS` requires ordinary ownership replay first. For each witnessed state, it reads the block's own terminator. Sized creation supplies its literal symbol directly. Replacement resolves the requested extent operand against the store after that block's instructions. Both require a positive byte count representable in the declared target size width. The checker reads no list of arithmetic obligations from the analyzer. The reachability theorem extends this check from the witness to every reachable entry state. Unrelated positive literals and evidence established after a consuming operation cannot discharge the obligation.

Ordinary replay reports this additional judgment under `sized_creation_and_replacement_positive_in_target_width`. A graph without these two kinds of terminator reports `no-sized-operation`. The field makes no assertion about C expressions absent from the graph.

## Previous graph format

Consider a replacement by symbolic slot 6. Changing its source definition from widening a 16-bit residue to widening a 32-bit residue can leave the entire ownership instruction unchanged. No checker whose sole statement is that instruction can distinguish the two definitions. Hashing the producer's proof list only authenticates what the producer emitted.

Full binding requires typed scalar definitions referenced directly by consumers, branch predicates with both destinations, entry assumptions attached to parameter or field declarations, and transfers establishing the successor scalar environment. A checker can then synthesize an obligation from an instruction and its predecessors and use the proposed proof only as a derivation. For current opaque graphs the symbolic claim remains conditional.

## Previous local evidence

Strict extent replay on the previous production receipts establishes the constructor-to-borrow allocation sizes in both constructor and linked client, and the acquired HTSlib client's replacement sizes. The json-c mutator has replacement instructions at blocks 26, 31, 44 and 49 using extent slots 6, 8, 10 and 6. Its graph supplies neither their integer definitions nor a target size width. The ownership judgment still succeeds. The independent extent judgment reports unestablished. The json-c constructor uses unsized creation in this graph.

The six focused graphs exercise a literal at the requested operand, a missing literal, a positive literal attached to a different symbol, reading a metadata cell after writing it, reading the previous value of that cell, and a constructor with an initialized child. The Lean proof `reachable_extent_bound` covers every reachable store under the graph's transition relation. `positiveExtent_value` identifies the exact key, byte value and target width establishing a successful lookup. For a graph with pre-pruned control flow the reachability statement is conditional on that pruning.

Baseline reproduction matched all 304 frozen input hashes. The 98-test baseline and its formal differential suite passed. The candidate passed the same 98 CTest cases and the consumer-free build passed 47 cases plus isolated witness replay. The stricter extent regressions ran separately with Lean 4.19.0. These are local results.

## Target-typed CFG replay

The version-two contract frontend emits scalar definitions for mutable providers and consuming providers. Other roles retain their previous graph format. The common CFG carries the inputs to replay. The native kernel can discover ownership states before arithmetic validation. Its ownership-only mode labels the result conditional. The Lean checker reads the graph, independently reconstructs path constraints and then checks ownership witnesses against the validated successors.

| Record | Interpretation |
|---|---|
| `scalar_target` | Native compilation profile, including integer widths by rank, signed representation policy, size type and pointer byte width. The source driver cross-checks the target against a separate native probe. |
| `scalar_term` | Immutable, topologically ordered, target-typed expression. Leaves identify a parameter, entry field, declared entry invariant or literal. Cast and arithmetic nodes identify their input terms. A term number refers to a value expression. |
| `scalar_field`, `scalar_extent` | Element width of a contracted extent field and the expression denoted by an extent symbol. Ownership stores still track writes to mutable metadata using `extent_set`. |
| `scalar_eval` | Requires the typed expression to evaluate at this block, including intermediates, even when its result is subsequently discarded. |
| `scalar_branch` | Comparison, operand identities, both original successor numbers and proposed reachability mask. A masked successor requires a contradiction from the inherited premises and the original predicate. An excluded continuation has an explicit unreachable terminator. |
| Typed `try_replace` | Identifies the child, destination, allocator, element count, exact byte-request expression and nullable successors. Replay requires positive count, equality of requested bytes to element count times the child relation's element width, and representability in the declared size type. |

The checker starts at block zero with the target and package entry facts. It re-evaluates each reachable scalar expression under that path's premises, including both alternatives for disequality. It refuses unverifiable pruning, reachable unlowered continuations, unsupported numeric loops and exhausted exploration bounds. Typed nullable creation with a symbolic byte request remains unsupported. The checker uses existing integer evaluation and bounded affine contradiction code. There is no separate per-site arithmetic proof file.

### Actual provider

| Block | Upstream source line | Count slot | Byte term |
|---:|---:|---:|---:|
| 26 | 99 | 6 | 23 |
| 31 | 99 | 8 | 24 |
| 44 | 121 | 10 | 26 |
| 49 | 121 | 6 | 23 |

Independent replay on these four operations gives `extent-bound`; the mutator report records 9 branch sites, 30 evaluation sites and 4 replacements. The destructor records 1 branch, 1 evaluation and 0 replacements. Counts describe graph sites. Each visit uses its own path context. Machine-readable receipts retain separate ownership, extent and arithmetic scope fields.

On this target the mutator graph grew from 2,390 to 4,144 bytes; its native ownership witness remained 2,111 bytes. Median replay including Lean process startup on the same precompiled module was 0.428 seconds for the previous opaque graph and 0.411 seconds for the typed graph (three samples each during local qualification). The measurements establish scale only. The native graph-record implementation occupies 247 lines across its source and header. The Lean GraphArithmetic namespace occupies 313 lines, excluding the format adapter. Both use the same serialized expression DAG. The additional trusted implementation surface includes parsing, path exploration and binding arithmetic consumers to the formal integer/inequality operations. The underlying integer and contradiction lemmas do not establish end-to-end soundness of this orchestration.

### Scope of correspondence and remaining consumers

* Immutable terms represent substituted source values. Checking that a C local or field read actually denotes the emitted version, particularly after reassignment, still depends on lowering. Source operand checks partially ground 16 occurrences in the mutator and one in the destructor. Evaluation coverage at distinct source sites does not establish evaluation order and multiplicity on every source path.
* A separate bounded continuation check covers each emitted replacement under its original branch arm. Deleting a call and its evidence changes the graph's statement. Detection requires comparison with fixed source. Other source effects and edges still lack complete translation validation.
* The source driver validates the entry invariant and target against the overlay and compilation probe. A standalone mathematical judgment takes the supplied profile and contract as premises. External allocator behavior and ABI consistency remain assumptions.
* Legacy unsized creation exports no checked positive byte request. Legacy literal-sized creation, initialized windows, views and acquired-resource replacement retain their previous judgments. Package linkage, conversion of source indices to byte offsets, and general symbolic sizes for creation, initialization, view disjointness and sized release do not have universal end-to-end binding. Historical production arithmetic certificates keep their original engine and trust labels.

### Qualification

The prior sanitized baseline passed 98/98. The new sanitized candidate passed 101/101, and the physically consumer-free build passed 47/47. The local native profile used LLVM 22.1.8. The final Lean 4.19.0 checker source SHA-256 is `f995723a6270a21790985393bd0d9e106bb3e90906601ce89486003918be822a`. All three final source receipts record that hash.

Independent review exercised 33 malformed graph variants; replay refused all 33, including eight with freshly generated native ownership witnesses. A repeated-destination edge exposed a draft pruning bypass and is retained as a regression. The source checks additionally refused seven operand/operation corruptions, four individual replacement omissions and four profile or entry-contract substitutions. The native/Lean arithmetic campaign exercised 3,101 typed traces, seven altered affine derivations and eleven altered interval derivations. The existing constructor-to-borrow and acquired-resource client retained their positive extent judgments. These results qualify the local working tree.

The subsequent [consumer inventory and scoped soundness results](arithmetic-consumers.md) supersede the earlier constructor and whole-CFG limitations where the new profiles apply. The earlier qualification above remains a record of that candidate.
