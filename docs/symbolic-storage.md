# G4 resource metadata and initialized storage

A version 4 constructor can export a size_t field independently of its owned byte field and capacity. The optional `initialized_through` property on an owned byte field names a scalar field of the same record. Its postcondition is that the current value of that scalar does not exceed this child's initialized byte prefix. An optional `equals` on the scalar adds a separate equality obligation. Omitting `equals` permits distinct successful paths to return different scalar values. Both forms require the field to be initialized on every successful path. The byte allocation's extent, its initialized prefix, and the scalar value are checked separately. Neither zero-valued metadata nor a capacity update establishes a byte write. [Contract and constructor](../tests/contracts/metadata/provider.c) · [Overlay](../tests/contracts/metadata/effects.json)

The subsequent symbolic constructor profile captures non-singleton allocation requests and checks remaining-byte postconditions. [Numerical operand inventory](symbolic-resource-operands.md)

## CFG obligations

| Declaration | Evaluation point and required fact |
|---|---|
| `metadata_result field key` | On package export the current scalar field contains the declared target-width literal key. |
| `initialized_through owner field` | At the same export the current scalar resolves to a value at most the actual initialized prefix of this live owned child. |
| `view_index view field` | At view creation the offset equals the current value of the named scalar. The descriptor captures that offset. A later scalar change does not move the view. Bounds, initialized reads, and loan conflicts retain their own checks. |
| `resize_size pc field` | At the named conditional allocation, the current field must resolve to the positive target-sized request. Both result edges inherit the G3.6 policy. Failure creates no evidence of initialization. |

The supported profile resolves a field to an exact value on the path where it is consumed. The CFG still carries a concrete byte interval or request key, together with a checked binding to its source. Unresolved intervals, algebraic relations between independently unknown input fields and runtime-variable view lengths remain open. No multi-interval initialization domain was introduced. A single write can extend the prefix when it touches it or lies inside it. A write beyond a gap is conservatively refused. Resizing preserves at most the old initialized prefix truncated to the new allocation extent.

## C sequencing and correspondence

For the supported form `p->bytes[p->length++] = literal`, the subscript uses the old `size_t` field value. The byte write and metadata increment affect distinct storage under exclusive access. The restricted operands have no other side effects and the resulting field update is visible before the following full expression. The checker requires the increment to fit even though unsigned C arithmetic permits wrap. A subsequent terminator store requires a fresh view at the updated index. A native AST pass and a separate reaching-value check associate the emitted index and update with their source operands. Binding an external allocator's result to fresh storage and its declared failure policy remains trusted. Full C-to-CFG refinement is open.

Public clients can use an established fixed initialized prefix without inspecting the private record. General pre/post expressions over open mutable packages and public getters deriving a runtime-length slice from an abstract invariant remain outside this profile.

## Production boundary

The current closed HTSlib 1.21 probe admits the plain `char *` owner in `kstring_t` and stops at the nested assignment in `ks_initialize`. For `kputc`, further obligations include transfer through `ks_initialize` and `ks_resize`, checked interpretation of the growth computation and the conversion of the actual character argument. The previously acquired HTSlib resource and the empty-inventory restricted C constructor have different entry assumptions. [Production probe](../tests/g3/hts/construction/probe_closed.py)

Whole-CFG symbolic arithmetic theorem coverage has its G3.5 scope. Graph-local numerical equality cannot establish lifetime freshness or initialized storage. Independent checking of these declarations validates the supplied graph. Its source origin and completeness remain separate obligations.

The later [resource operand inventory](symbolic-resource-operands.md) records non-singleton constructor coverage.

## Exact-value profile assurance boundary

* The G3.5 theorem still covers the admitted typed symbolic arithmetic profile. In the G4 exact-value resource profile, Lean independently checks the metadata source of a reached allocation request, the old index captured by a view, the change in initialized prefix, and the relational result at successful package close. The shipped provider's linked graphs include operations outside the stronger whole-CFG arithmetic judgment.
* The source subset admits pure literal byte values and direct `size_t` field operands. It establishes the representability of the increment and the operand conversions admitted on that target. Unsequenced or unresolved effects are refused. General element-width scaling, non-singleton symbolic allocation requests and unknown runtime view lengths remain open.
* Construction from an empty inventory, both replacement outcomes, and destruction are covered by the restricted lifecycle. General mutable-method pre/post relations across externally supplied packages remain open. No parser or container invariant is built into the kernel.
* Independent review reproduced a scalar-field operation on a vacant root that the native checker had accepted. Both native and Lean now reject it. A separate review found disagreement on a graph with 129 request bindings. The parser bound is 128 declarations of each new kind and applies to unreachable blocks as well.

## Earlier exact-value profile qualification

On arm64 macOS with Clang 22.1.8 and Lean 4.19, the sanitizer build passed 105 tests and a physically consumer-free build passed 50. The metadata source suite exercised 17 judgments and detected nine deliberate operand or lifetime changes. The common CFG initialization suite compared 39 graphs, accepted 11 genuine witnesses and rejected 11 corrupted graphs or witnesses. The conditional allocation suite compared 29 decisions, passed seven complete replays and rejected 11 altered witnesses.

The frozen curl 8.11.1 experiment accepted the restricted metadata-bearing caller under the consuming-failure contract and rejected both incorrect cleanup variants. The actual wrapper passed four native outcome combinations, and dynbuf passed eight native scenarios. The wrapper body remains a trusted external implementation in the static caller receipt. The actual dynbuf caller remains unsupported. HTSlib passed eight native scenarios. The closed-entry source probe remains unsupported.

Final Lean source SHA-256: `3b6d094782b99fcf03d54c9a91cd0bced9ecbb8b8fba15672afda2219a82d160`. The five earlier general-engine lifecycle receipts were replayed against this model. Their 15 per-function graph hashes, witness-fact hashes, ownership statuses, allocation-request statuses and whole-CFG arithmetic statuses matched the G3.6 local baseline. No hosted qualification was run for these working-tree changes.
