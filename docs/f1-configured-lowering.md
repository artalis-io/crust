# Configured C lowering and parameter effects

The configured consumption route now requests a graph from the Clang admission plugin. It uses the same CompilerInstance, ASTContext, declarations, SourceManager, target and redirect-only VFS as the native operand audit. The plugin hands the selected FunctionDecl to the C++ statement and direct-call visitor shared with the annotation frontend. Python submits the resulting graph to the ownership kernel and then to the independent Lean checker. The JSON AST observer still checks source operands; it uses the same Clang invocation. Witness acceptance applies to the graph and its entry assumptions.

## Binding and scope

The existing overlay accepts a parameter ordinal, a list of consumed ordinals, or a parameter object with separate consume and shared lists. A row selects a function by name and linkage. The binder resolves an explicit semantic declaration, checks its redeclaration chain, and binds distinct ParmVarDecls at the specified positions. The checked body and assumed external effects remain distinct. The configured path rejects a callee outside the bound effects. An assumed leaf with ordinary arguments has a narrow contract: those arguments carry no implicit resource effects and the call cannot retain them. Actual expressions for these arguments must be ordinary parameters of matching type. A read of a named shared argument requires a live loan. Consumed arguments must resolve to tracked allocation bases of exactly matching type.

The entry profile requires live, distinct, unborrowed default-family bases without owned children for consumed arguments. Each shared argument requires a distinct live readable permission through return. Other pointer inputs must be valid and independent of the consumed storage. These are caller obligations. No admission of arbitrary callers, pointer conversions, dereference, alignment, mutable borrows, nullable owner input or alias analysis follows from this contract. Ordinary void pointers, pointers to unqualified integer storage and opaque structure pointers can carry base ownership. A shared formal opens a private CFG frame, borrows it and closes that frame at every return. Closing the synthetic frame does not free the caller's backing allocation.

The controlled mixed fixture compares inline and external signatures, ordinals, trust inventories, branches, graphs and Lean verdicts. The straight-line correspondence check separately matches source parameter IDs, discarded ordinary values, callee and actual bindings, effect order and the expected resource instructions. Graphs outside that comparison retain the native/JSON operand audit only. Neither observer proves completeness of general C lowering.

## Production judgment

Keel revision `10fad338355998829987d9dd51244799fd4ef087`, `src/allocator_default_stdlib.c`, function `stdlib_free`, is accepted with trust on the recorded Clang 22.1.8 native C11 profile. Entry imports ownership for formal 1. The source discards context and size and calls the external library function on formal 1. The CFG destroys the imported owner and exits. Neither discarded argument participates in a deallocation-size or allocator-instance check. The allocation must be compatible with the assumed library free operation. The valid C call free(NULL) is outside the non-null owner entry profile. The public allocator dispatch table, callers and other implementations retain their separate obligations.

To reproduce, use the pinned checkout and recorded include roots:
```sh
crust-contracts --source "$KEEL/src/allocator_default_stdlib.c" --admit-function stdlib_free \
  --contracts tests/ownership_adoption/keel/stdlib_free.json --lean "$LEAN" \
  -I "$KEEL/include" -I "$KEEL/src" --system "$SDK/usr/include"
```

The other selected Keel allocator wrapper returns new or replacement ownership, which the standalone consume/borrow binding does not express. Hull's mark is a scalar observation, rewind updates an arena high-water mark, and memdup conditionally copies input storage. Rewind needs a dependency on an allocation's position relative to the retained mark. The existing whole-region reset would expire surviving members; adding that behavior is deferred.

## Configuration and review

The external route compares whole-TU preprocessing output from the frozen namespace with and without CRUST_ANALYSIS. A change to declaration, executable or annotation tokens refuses verification. Comparing preprocessing does not construct another ownership AST. This is intentionally conservative for sources containing annotations. The restricted legacy route can compare written inline declaration effects with the erased overlay on its guarded header namespace. Its wider configured replacement remains open.

Independent review found an erased inline annotation consuming formal 0 while the external overlay consumed formal 1. Before the fix the externally described graph passed Lean. The candidate refuses this case and a header macro that changes the executed body under analysis. Regression testing also exposed a refusal of existing complete-structure release calls. Restoring their previous signature admission preserved the older borrowing cases.

## Architectural cost

There are still two TU admission implementations. This route now takes one configured AST for both admission and ownership lowering. Inline release and configured release use one C++ statement/call visitor; the Python package and acquired-view lowering paths remain. The standalone parameter-effects representation and four legacy package schema versions coexist. No fifth schema, ownership opcode or Lean rule was added. Across the extracted frontend, admission plugin, configured driver, translation module and new correspondence checker, physical source lines rose from 2,134 to 2,456. The plugin now builds the existing kernel serialization code for its graph emitter. The trusted frontend surface has grown. The concrete migration is that a configured production release now reaches the existing consumption lowerer in the audit invocation. This removes the need to reconstruct that source through the restricted LibTooling driver. Neither original admission implementation could be deleted, and the total source size grew. Complete frontend consolidation is still open.

## Frozen funnel

The candidate manifest is `a0c775eafbcb701b506b2c9ff04f894ad123d3a60528b224bfc3276ff812fc98`. All 29 cohort members retained their original primary attempts and source pins. The new overlay adds a second, explicitly scoped attempt for stdlib_free.

| Cohort | Configured body audited | Selected function reached ownership | Independent whole-function witness | Whole-function judgment |
|---|---:|---:|---:|---:|
| Original production set | 15/17 | 3/17 | 3/17 | 3/17 |
| Earlier holdout | 5/6 | 1/6 | 1/6 | 1/6 |
| Independent holdout | 6/6 | 0/6 | 0/6 | 0/6 |

The separate HTSlib acquired-client judgment remains conditional. Keel's new result adds one verified provider contract and one assumed external release effect, with zero upstream edits. Its arithmetic status makes no source arithmetic claim. Three miniz functions remain above the configured JSON AST budget. No consumption contract was invented for functions requiring other effects. [Complete per-function funnel](../tests/ownership_adoption/f1_holdout/configured-lowering.json) · [Keel receipt](../tests/ownership_adoption/keel/stdlib_free.receipt.json)

Local qualification passed 82/82 sanitizer-tree tests and 61/61 fresh, physically consumer-free build tests. The mixed inline/overlay provider graphs replayed in Lean. The independent adversarial suite produced one verified provider, three rejected ownership violations and fourteen unsupported cases. Deleting the allocation and destruction together, or substituting a different destruction slot, failed the straight-line source comparison. The shared formal model and kernel source bytes matched the previous freeze. No hosted run was used to qualify this candidate.
