# G3.5 qualification

This record covers the initial arithmetic consolidation. The subsequent CFG proof gate has a separate [theorem and qualification record](arithmetic-simulation.md).

The baseline is the local G3 constructor-to-borrow tree. Its 295 recorded inputs matched before the build. Its clean native suite passed 95/95 with ASan and UBSan. This includes the opt-in historical qualification drivers. Historical receipts are excluded from general arithmetic coverage.

## Reproduction on the qualified host

The target is native Darwin arm64, Clang/LLVM 22.1.8, 8-bit bytes, standard integer widths 8/16/32/64/64 and 64-bit size_t. Use Lean 4.19.0. Set LLVM, LEAN, KEEL and HULL to the local dependency paths. Keel and Hull are read-only inputs for the historical comparison.

```sh
cmake -S . -B build-local -DCMAKE_PREFIX_PATH="$LLVM" \
  -DCMAKE_C_COMPILER="$LLVM/bin/clang" -DCMAKE_CXX_COMPILER="$LLVM/bin/clang++" \
  -DCRUST_SANITIZE=ON -DCRUST_EXTERNAL_CONTRACT_TESTS=ON \
  -DCRUST_PRODUCTION_QUALIFICATION=ON -DCRUST_KEEL_SOURCE="$KEEL" -DCRUST_HULL_SOURCE="$HULL"
cmake --build build-local --parallel 6
ctest --test-dir build-local --parallel 4 --output-on-failure
python3 tests/generality/separation.py --llvm "$LLVM" --lean "$LEAN"
python3 tests/differential/c_integer_arithmetic.py --lean "$LEAN" --cc "$LLVM/bin/clang"
python3 tests/differential/resource_views.py --lean "$LEAN" --kernel build-local/src/kernel/crust-ir
python3 ci/general_boundary.py
```

The general engine also builds with production qualification disabled. The separation experiment physically omits consumer-specific code. The optional Lean replay on a real application can be reproduced with:

```sh
build-local/src/contracts/crust-contracts --source tests/g1/json-c-0.18/arraylist.c \
  --client tests/g2/client.c --contracts tests/g2/contracts.json \
  -I tests/g1/json-c-0.18 --system "$(xcrun --show-sdk-path)/usr/include" --lean "$LEAN"
```

## Independent adversarial findings

A direct mixed-type comparison in the proof API could establish a false relation if invoked before the C conversions. The regression exercises both refusal at the raw API and the correct relation after promotion and conversion. The review found no accepted C program using this path. The source suite includes 17 executable guard expressions, nine with witnessed invalid exits, and seven additional unsafe or unsupported providers. The differential checked 393,216 defined C11 evaluations over every pair of unsigned byte inputs plus ten type boundary sets. The Lean differential separately checked 3,101 typed traces, accepting 3,062 and refusing 39. Three linear contradictions passed independent replay and seven corrupted derivations failed.

At the frontend boundary four wrong intermediate types, two altered operands/operators and one changed allocation extent failed with the source preserved. The two traversals share Clang. A valid witness of the supplied graph cannot prove a missing C operation was accounted for. The native annotation-erasure campaign passed 20 source checks and six C11 compile/link/run configurations.

For symbolic intervals, an independent enumeration checked 2,025 judgments over ordered boxes with endpoints in [−2, 2]. The checker accepted 675 valid upper bounds and rejected 675 false inequalities and 675 corrupted endpoints. The separate interval serialization suite accepts six valid derivations and rejects eleven altered ones. Five additional mutations omit or misbind the proof of a pruned CFG edge. All five are rejected, including deleting both the producer's declared obligation and its proof while keeping the graph.

## Candidate result

All 98 tests passed in the clean sanitized build (363.30 s). The physically consumer-free build passed 47/47, followed by isolated constructor/client, initialized-byte, arithmetic and package-witness replay. The full formal regression suite passed. In the view campaign, 82 CFG decisions agreed, 25 accepted witnesses replayed and 272 corrupted proofs were rejected. The qualification input manifest covers 304 files and has SHA-256 `7e88999b1248142846aef7e9a8af8651ee331db04bed683a14e6d36eeb5c6e92`. Qualification is local.

| General-engine lifecycle | Verdict | Closed computations replayed | Affine contradictions replayed | Symbolic interval derivations replayed |
|---|---|---:|---:|---:|
| json-c constructor, mutation, destructor and opaque client | verified_with_trust | 28 | 13 | 20 |
| HTSlib acquired-resource borrowing client | verified_with_trust | 19 | 6 | 0 |
| Empty-inventory constructor, initialized read and destruction | verified_with_trust | 3 | 0 | 0 |

For json-c, the frontend cross-checked 185 integer expression result types across the four roles and matched obligations for four pruned scalar edges. Its receipt inventories nullable allocation, positive-size replacement and same-family release. The HTSlib receipt retains its entry assumptions. All three final receipts match the local verifier-source and Lean-model hashes.

The principal open arithmetic assurance obligation is to bind all the supplied C-machine side conditions to the exact typed operand and path at each use. Interval derivations for mathematical intermediates can rely on separate representability proofs. The independent checker does not yet reconstruct their entire dependency graph. Pruned-edge coverage is checked separately. Neither the independent native frontend traversal nor these Lean theorems establish complete C-to-CFG refinement. G4 remains gated on that obligation binding.
