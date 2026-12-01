# Nullable inspection qualification

The unmodified Keel definition in the sealed 100-function cohort binds a nullable shared parameter at ordinal 0 and a direct signed C int member at ordinal 2, bit offset 96. A null pointer returns zero. On the other branch the graph reads that field and returns instruction 0 of block 3. The declaration, evaluation and both reachable branch traces were compared with the configured C AST. The output in [outcomes.json](outcomes.json) is a qualification attempt. It carries no ownership certificate.

The overlay requests definition evidence. Its entry premise on a non-null argument is a live shared permission to the correct backing object with the selected int field initialized to a valid value. The caller must establish the premise for the duration of the call. A qualified const pointer alone supplies none of those facts. The sequential model excludes a conflicting modeled writer while the loan is active. External aliases, threads, signal handlers and device writes require separate interference guarantees.

## Replay boundary

The Lean scalar-read rule takes a store containing a loan and its backing owner plus an initialized-field environment keyed by backing identity. The configured graph identifies its source loan and local projection. Its single loan slot does not identify a caller-owned backing slot. In the common witness format, an ordinary entry begins empty, the coherent-store predicate assigns the null binding to owner slots, and ordinary exits carry no scalar value provenance. A read check on a fabricated owner or an arbitrary concrete field value would leave the caller premise unproved.

The missing compositional operation is a checked binding from the actual caller argument and its backing object to the formal permission and initialized place, preserved through the return. The common path checker needs to admit both entry alternatives under this binding and validate the returned definition under each path. The native witness reader currently refuses the emitted graph at the entry declaration; the independent Lean parser reports unsupported. No replay or ownership result follows from source comparison. The repeated-reader test in FieldCases.lean composes existing formal operations on a concrete caller store. Separate C caller verification remains open.

The source validator checks parameter and field declarations, null-test direction, load multiplicity along each reachable alternative and return-definition identity. Record identifier 0 is scoped to the sole parameter record in this lowering. Source-local AST identifiers are compared within one frontend invocation. Layout and integer width use the configured Clang target. Full C-to-CFG refinement and independent cross-module declaration linking remain open.

## Reproduction

Run evaluate.py with the configured crust-contracts executable, Lean executable and macOS SDK root. It uses each translation unit's recorded native-survey flags, including flags that the driver refuses. The non-Keel functions are comparable inspection probes, outside the sealed 100-function denominator. No source was adapted. To reproduce the body-admission comparison, run ../keel100/measure.py with the same driver, compiler, Keel checkout and SDK **root**. Combine the one explicit inspection-overlay attempt separately. The baseline measurement script intentionally measures body admission without overlays. [Cohort comparison](cohort-comparison.json)

## Local assurance checks

The negative correspondence suite changes the parameter operand, branch destinations, nominal record, same-typed member, null constant and return-definition site. It deletes the load and substitutes a constant for its returned value. One test changes the graph and its declaration summary together and compares them against the unchanged source and public contract. These are translation-validation tests. The inspection graph has no accepted witness to corrupt.

FieldCases.lean independently exercises null storage, equal-valued sibling fields, missing initialization, missing permission, incorrect backing and record, two active readers, ending one loan and continued exclusion of mutation, then ending the second loan and permitting mutation. The generic ResourceCFG regression independently explored 96 graphs, replayed two witness examples, rejected 11 altered graphs or witnesses and refused two ill-typed programs. The inspected Keel function is outside those two positive witness examples.

The subsequent [function-boundary attempt](function-boundary-attempt.json) reran this cohort and all four probes after qualifying the parametric Lean entry and framed CFG proof interface. It also records the separate C caller. The [function-boundary specification and review](../../../../docs/function-boundaries.md) explains the remaining initialization-history and scalar-return obligations.

The [lifetime-sensitive provider replay](lifetime-probes.json) records the verified Keel provider and all four unchanged cross-project probes. The [frozen cohort comparison](lifetime-cohort.json) records the identical admission outcomes for the original 100 functions and the single inspection overlay attempted. The separate caller's typed initialization obligation remains open. See the [evidence-validity and historical receipt audit](../../../../docs/allocation-lifetimes.md).
