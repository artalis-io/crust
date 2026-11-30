# Opaque package semantics

Package.lean models a single package with two allocations, two alternative owner slots and one shared loan slot. A builder carries the concrete allocation base identities, immutable allocator origins, captured sizes, alignment requirements, installed callback binding and implementation identity. Sizes are constants or immutable symbolic values. A successful construction switches to the hidden representation as the entire successor state. The public client retains an owner and a shared-loan bit. Alignment remains a construction assumption for C allocations; it is preserved in the ghost payload through every live move and borrow.

The destructor is modeled by its ordered release effects on the hidden representation. A certificate checks distinct bases, the recovery layout identity, the installed target and discharge of the entire child-before-parent allocation list. The binding stays stable because the modeled public interface contains no mutation, copying, retained alias, reallocation or callback-replacement action. The model assumes stable allocator instances, live disjoint storage of the declared extent and alignment, and complete effect extraction from the actual factory, callback and client. It has no model of allocation failure before construction, memory bytes, concurrent access, nonlocal exits or other callbacks. The construction differential suite for M7 separately exercises partial allocation.

| Checked result | Formal scope |
|---|---|
| discharge_exact | An effect list which fully discharges live allocations contains exactly their base, allocator and size obligations in order. |
| seal_conserves, construction_transfers_all | Successful abstraction preserves both complete allocation records and establishes the checked destructor invariant. |
| owner_unique, borrow_excludes_consume | The public owner is unique by representation. A live shared loan prevents destruction. |
| step_refines, client_composition | For a valid implementation and any client action sequence, hidden-state execution agrees with the public transition result, including rejection. |
| live_preserves_allocations, live_after_client, discharged_after_client | A live client result preserves both underlying allocations exactly, and a consumed client result leaves no modeled allocation. |
| successful_consume, rejects_replacement | Consuming a valid unborrowed package discharges exactly the certified releases. A target mismatch invalidates construction. |
| public_pack, representation_independence | Any two valid representations of this abstract interface yield identical public observations for any modeled client program. |

ImplementationStep reuses clientStep for public permission checks and separately checks concrete dispatch and destructor discharge. The refinement theorem establishes that hiding an admitted private payload preserves client behavior in this shared abstract semantics. The theorem does not prove an independently implemented C++ permission check correct. C layout validation, VLA evaluation in adjusted parameters, AST traversal completeness, checked linkage and conversion of C operations to release effects require separate evidence.

## Reproduce

From the repository root:

```sh
lean formal/lean/Package.lean
python3 tests/differential/package.py lean build/src/package/package_trace --depth 5
python3 tests/differential/package_seal.py lean build/src/package/package_seal_trace
```

Lean 4.19.0 checked the theorem scripts. Exhaustive traces of the nine client operations through depth five yielded 66,430 traces, 287 valid complete prefixes and 66,143 stop-on-error prefixes. All per-instruction observations agreed across the Lean representation, an independently allocated Python object graph and the C++ client. The five reached canonical states distinguish the two possible live owners, with and without a loan, and the consumed state. Comparison renames a fresh live package by its unique current owner slot and maps its loan back to that slot. This test starts with one successful acquisition. It checks each trace prefix up to its first rejection. It does not execute the production frontend or invoke a C callback.

A separate finite product of 512 concrete witness tests varied base aliasing, installed target, effect count and order, both allocator origins, symbolic child extent and parent constant extent. The one valid combination and all 511 invalid combinations agreed in Lean, C++ and the test oracle. These tests compare modeled release records, not byte-level execution, allocation alignment or capture of a C size variable's latest assignment.
