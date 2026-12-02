# F3 assurance boundaries

The release baseline on origin/main is 6bf8570. The final candidate manifest is e181cbf270d73b5ffe3a9b67bee4dc1b4c28ec4b8009b4a521255fb30b333b46. The development selections and prior receipts retain their original contents.

## Independent obligations

| Evidence | Claim and boundary |
|---|---|
| Configured source compatibility | Clang binds the actual parameter and record member. Independent AST traversal checks the member declaration, target-width evidence, conversion, branch arms and return definition. Both implementations trust the configured compiler. |
| General typed provider | ResourceCFG decodes the projection's signedness, rank and width. A generated candidate theorem must match both that graph and the required declaration-specific theorem. The field value is universal over represented inputs, including values larger than a signed machine integer. Only encoded source literals have the narrower wire limit. |
| Nullable shared receiver | A nonnull caller must supply a live initialized member, active shared permission, and absence of unmodeled interference. A mutable pointer declaration can be inspected with shared permission. Its type confers no write authority. |
| Consume and preserve | The configured lowerer models supplied owning bases and private frames for designated shared inputs. The checker validates their slot assignment, the actual release ordinal, loan end and frame teardown. This conditional provider judgment does not prove that an arbitrary application caller supplies those resources. |
| External consumption | Actual configured call declarations determine the reported assumptions. The supplied effect and declaration identify the callee, formal ordinal and linkage. Dropping an assumed callee from the producer inventory is a verification failure. Its external implementation remains trusted. |
| Mutable receiver and child cleanup | F3 issues no standalone provider receipt for a writable field postcondition or child-only destruction. Unknown clauses are refused during contract normalization. Such refusals provide no evidence that a hypothetical implementation violates ownership. Existing closed typed-memory and package guarantees retain their historical scope. |
| Cross-unit caller | The independent R5/R6 linking profile checks the verified provider's exact compatible signed-int interface. Standalone wider returns are not imported by numerical width or layout equality. |
| Arithmetic | No extension to the finite-prefix arithmetic theorem or to the admitted whole-CFG arithmetic judgment. |

## Adversarial evidence

The typed-provider suite substitutes signedness, rank at unchanged width, target width, null return and member identity against the original C definition. It separately asks Lean to apply a proof of the signed graph to the unsigned declaration and checks rejection. UINT32_MAX exercises the unsigned source fallback bound. The mixed-parameter test changes the consumed operand, loan slot kind and loan discharge while keeping the source fixed. It also removes a required callee from the reported trust inventory.

The previous differential suites still exercise mismatched allocator identity, missing initialization, stale lifetimes, write conflicts with outstanding shared loans, and incorrect caller-frame preservation. These qualify the existing execution profiles. They do not qualify a new mutable-method or owned-child-cleanup source rule.

## Reproduction

Use the frozen Clang 22.1.8 native arm64 macOS configuration and Lean 4.19.0. Build with CRUST_SANITIZE, CRUST_EXTERNAL_CONTRACT_TESTS and CRUST_PRODUCTION_QUALIFICATION enabled. Run CTest, the consumer-removal build, the CI Lean and differential commands, and tests/contracts/function_effects/qualification.py with the candidate's configured driver, audit plugin, kernel-backed driver, compiler and Lean module directory. The production probes use tests/ownership_adoption/r7/measure.py with each original selection file and its SHA-256 seal. Each JSON row contains source identity, target options, per-stage status, elapsed time, proposed declarations, trust premises and the receipt where available.

Two preliminary candidate directories were superseded during review. Their results are excluded from final counts. Their benchmark launchers were stopped before evaluating the new holdout. The final experiment changes only overlays and source inputs and writes results outside the immutable verifier tree.

Across the complete declarative frontend the numbered schema count is four before and after F3. Versions 1, 2 and 4 enter the package parser; version 3 selects the acquired-byte-view implementation. The standalone array form is an additional unnumbered interface. It retains four legacy effect tags. The new clause form uses the same configured statement and call lowerer. It does not merge or remove any of those historical producers. Composable consume contracts require complete straight-line source correspondence; historical statuses with only an operand audit must keep that narrower label.

The final candidate passed 89/89 sanitizer CTests, 65/65 consumer-free CTests, 14 Lean model builds, 22 differential suites and 44 local-call cases. The R3 source memory fixtures, R4 source call fixture, R5 linked caller and R6 complete caller passed. The Keel provider retained independent replay. All six admitted canonical result types passed the supplementary source matrix. All 605 manifest entries were rechecked. The machine-readable summary and per-function receipts are in tests/ownership_adoption/f3/results/.
