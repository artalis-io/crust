# L0 executable doubling gate

The production target is the static function `comp_tlsq_grow_cap` in the unchanged alignment checkout at `ee63966dcffc2f9392d22fb4d2d8f1f1cf8a3278`. The [registered property](loop-formal-design.md) requires `need <= SIZE_MAX / 2`. For every finite normal return, the result must cover need. Every intermediate doubling must be free of wrap. There is no termination guarantee.

## Scope of the decision

The [native](../../ci/evidence/l0-executable-2026-12-22/comp_tlsq_grow_cap.native.json) and [reference](../../ci/evidence/l0-executable-2026-12-22/comp_tlsq_grow_cap.reference.json) receipts match on the selected definition, translation unit digest, all dependencies, preprocessing digest, contract, graph, premise and result. This is one production scalar function, independent of the 52 registered response functions. No ownership transition or lifecycle has been verified.

The bound remains a caller obligation. In the pinned unit, comp_tlsq_reserve checks add and comp_tlsq_len against SIZE_MAX / 4. Inferring the bound for keep + add on the pinned-buffer branch would also require proving that the head and in-flight region fit within the length before subtracting them. This verification makes no call-site claim.

[The contract](../../tests/contracts/l0/grow.l0) and [wire](../../ci/evidence/l0-executable-2026-12-22/grow.ir) deliberately admit one canonical specialization. The selected name is passed separately. The source must have two unsigned-long size_t arguments, a conditional unsigned initializer selecting cur or the int literal 16384, an unsigned less-than test, exactly one multiplication assignment by the promoted int constant 2 and a return of the current local. The graph records the parameter positions, slot identities, cut, invariant, branch destinations, result definition, frame and projection. Unknown syntax and alternate encodings are refused. There are no independent early-return statements in the closed doubling fragment. The immediate exit when the guard is false is covered, and any extra return is refused. The historical two-return example stays a formal test only.

## Acceptance chain

* [The native route](../../src/frontend/native_route.cpp) uses the configured compiler identity, frozen filesystem, production and analysis token comparison and separate AST parses. [The bounded lowerer, native correspondence and cut decision](../../src/frontend/l0.cpp) check declaration identity, conversions, addresses of the control transfers in the graph, and both outcomes. The standalone command `crust check-l0 FILE` checks only the packet and cannot issue a source verdict. The source command `crust verify-l0` requires all phases, including when a candidate graph is supplied.
* [The Python reference](../../src/contracts/l0.py) independently audits a frozen configured translation, reconstructs the complete typed tree and cut, and submits the packet as data to a fresh Lean process using the validated compiled model. The replay uses the existing model cache and identity checks. It does not generate proof text from the packet.
* [The executable Lean gate](../../formal/lean/L0Accept.lean) checks exact encoding and production arithmetic over the real path contexts. The canonical specialization discharges the general admission and isolation requirements by proof. The native decision uses the kernel's existing bounded substitution and elimination routines via its row interface. It checks establishment, the two refinements, multiplication bound, projected head rows, retained frame and exit. It makes no monotonicity assumption. Neither decision accepts user-supplied proof conditions.
* The entry environment already covers either result of the conditional initialization. The new source relation allows modulo-2⁶⁴ multiplication. The theorem `advance` proves that wrap cannot occur under the input bound and the guard. `nowrap` covers arbitrary reachable finite prefixes. `refineSource` embeds every finite source return in the proved double loop. `sound` links executable acceptance to concrete and symbolic execution, matching values, arbitrary iteration counts, frame and postcondition. The carried value comes from the current extent binding at each cut. No reusable slot is overwritten. No unrolling or fuel increase is used.
* [The earlier proof chain](l0-general-linkage.md) is integrated in the top-level L0 modules under formal/lean, with imports namespaced by filename. The [audit](../../tests/contracts/l0/audit.py) compares 42 + 53 + 28 historical theorem statements and dependencies verbatim, including zero, one and three back edges and the uncut refusal. The [six new statements](../../ci/evidence/l0-executable-2026-12-22/statements.txt) use at most propext and Quot.sound. The formal theorem starts at the audited scalar semantics. It relies on source correspondence for the C-to-semantics boundary. Neither Clang nor the C++ implementation is proved correct in Lean.

## Reproduction

[The focused runner](../../tests/contracts/l0/qualification.py) performs both production routes, model audits, standalone cut controls and source corruptions. The final [focused results](../../ci/evidence/l0-executable-2026-12-22/qualification.json) have 36 passing checks. The canonical language rejects unsupported variants before symbolic search. The earlier failed-establishment, failed-preservation, stale-fact, missing-bound and incorrect early-result theorems remain audited. A negative packet test demonstrates refusal, not general verification of arbitrary invariants.

Use the absolute toolchain paths from the configured build. The release script pins L0Accept in addition to the pre-existing roots and runs this gate as platform/l0-doubling. The independent platform/scalar-fields check runs synthetic controls. The original conditional trial is preserved separately.

```sh
python3 tests/contracts/l0/qualification.py \
  --crust "$BUILD/src/frontend/crust" --audit "$BUILD/src/admission/libcrust-admission-audit.so" \
  --clang "$LLVM/bin/clang" --lean "$LEAN" --keel "$KEEL_ALIGNMENT" \
  --system "$SDKROOT/usr/include" --results "$RESULTS"
```

The product kernel, ResourceCFG, DirectRecord, legacy model compilation procedure, normal exploration limits, Keel pins and registered properties are unchanged. No general loop, scalar call summary, resource loop, lifecycle or dispatch semantics were added.
