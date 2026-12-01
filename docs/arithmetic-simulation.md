# Concrete arithmetic on the supplied CFG

The G3.5 proof concerns the arithmetic projection of a target-typed graph. It gives a universal statement about the numerical inputs allowed by that graph. A C-level claim additionally requires correspondence between the source and graph, the production ABI, and implementations honoring external contracts.

## Execution and abstraction

A graph term has a result type (rank, signedness and width) and references earlier value definitions. An entry valuation assigns integers to parameter and entry-field atoms by ordinal. An invariant literal denotes its explicitly declared entry value. Importing such a literal at an API boundary requires a provider postcondition or an explicit assumption. Field atoms denote the value **at entry**. Subsequent loads require a reaching definition in the admitted source-to-graph translation.

`concreteExpr` follows operand edges and applies the target's `CInt` operations. It can fail. A narrowing unsigned conversion computes a residue. The checked arithmetic profile requires representability for additions, products and shifts used as exact mathematical results. An intermediate failure propagates even if a later conversion would yield a representable number. The Lean evaluator covers the declared two's-complement target profile and post-promotion operations. Clang lowering still supplies the promotions and evaluation schedule.

A symbolic path represents a concrete entry valuation when every inequality holds under that valuation. `AdmittedInputs` specifies the primitive entry assumptions: atom declarations, machine type bounds, and a field count scaled by its declared element width fitting the target. It does not impose the results of subsequent operations. A constructor also carries a resource store, a table of allocation sizes and a table of stored scalar fields. `SnapshotRep` relates term IDs in those tables to actual integers via successful concrete evaluation, with the same resource bindings and lookup order. A resource binding identifies its owner and allocator separately from its extent.

The executing checker constructs a row with an erased proof of its meaning. A child certificate records the child's term ID and type. Each symbolic arithmetic step proves its row against the existing machine primitive. Constant casts use the machine conversion rule. A nonconstant value-preserving cast requires a proof of target representability. Bounds used by an operation must follow from its current path's inequalities. The C++ evaluator and wire format are unchanged. The Lean implementation now builds proof-carrying cache entries and checks input representability explicitly. The bounded proof search may refuse a graph when it exhausts its budget. The regression results establish preservation for the exercised graphs; equivalence of acceptance for every historical input has not been proved.

## Proof dependencies

| Conclusion | Dependencies and scope |
|---|---|
| Entry inequalities hold | `initialConstraints_hold` maps primitive machine and package entry bounds to the executable initial context. `parsed_zero_admitted` constructs a satisfying numerical environment for every parsed arithmetic graph. |
| Every accepted term evaluates successfully to its row value | `expr_sound` uses certified subterms, exact machine operations, representability and `entails_sound`. The hypotheses give checker acceptance and satisfaction of path premises. |
| Concrete branch outcomes survive pruning | `concrete_branch_covered` evaluates both typed operands and the original comparison, ignoring the proposed mask. The inverse-comparison and split proofs include both halves of a disequality. |
| Constructor stores and exports agree | `recordEffect_simulates`, `recordEffects_simulates`, `concreteDests_simulates` and `seal_simulates` cover ordered effects, allocation failure and success, moves, lookup after reassignment, and declared export relations. |
| Numerical preconditions hold at an accepted step | `step_numerical` extracts defined evaluations, recorded extent operands, contract-specific nullable request sizes and exact replacement byte/count relationships from the checker. |
| Concrete resource destinations survive arithmetic projection | `resource_successor_target` covers every successful nondeterministic resource outcome, including both replacement arms. |
| Mutable package restoration | `parsed_initial_tokens`, `replacement_concrete_counts`, `setExtent_concrete` and `verified_mutable_exports` connect the concrete numeric entry, actual store transitions and every declared relation at successful synchronized return. |
| Finite-prefix arithmetic safety | `verified_finite_prefixes` combines initial-state validity, one-step simulation and the checked path tree. Its conclusion includes existence of the current concrete step; reaching a state does not presuppose that its next evaluation succeeds. |

## Reading the result

The concrete arithmetic machine evaluates scalar branches against the **original** successor pair. Constructors replay resource bindings and store actual field and byte counts. For mutation and destruction, the arithmetic machine explores both original outcomes of non-scalar resource tests. Real resource outcomes form a subset. This supports a numerical safety claim for the overapproximation. The ownership witness separately checks permission, resource token movement, allocator compatibility and package closure. The mutable package proof then pairs arithmetic transitions with the concrete ownership store. `OriginalEdge.scalar` computes a destination using only the two typed operands and original comparison. `original_prefix_covered` proves that this destination survives the mask and belongs to both executions. `original_prefix_safe` derives endpoint progress using the checked resource witness. A supplied in-memory program with a valid-looking replacement edge to a different block fails graph admission. Initial token values follow from parsing the entry relations and from admitted machine inputs. Replacement success retires the old key and installs the checked count in the replacement; failure retains the old child. Moves carry the interpreted key and extent assignments capture its concrete value. `original_mutable_export` proves that at a successful mutable return, each declared child and its metadata resolve to the same defined integer. This covers the modeled count/extent invariant. Payload bytes and external heap execution remain outside the result.

The proof is by induction over finite execution prefixes. It assumes neither termination nor a concrete branch choice supplied by the symbolic checker. Each predecessor must cover every represented concrete outcome. Distinct incoming paths retain distinct premises. Symbolic replay refuses a repeated program counter on one path. A cyclic graph can qualify only if no explored feasible path revisits a block. Arbitrary inductive symbolic loop invariants are outside this profile.

A machine receipt obtains the checker-acceptance premise from numeric graph parsing (`parsed_numeric_verified`). The gate additionally checks whole-graph eligibility and the ownership witness.

The literal allocation/view profile retains its own `literal_reachable_obligations` theorem over the modeled resource store. Individual request replay and public client ownership acceptance can also succeed outside both whole-graph profiles. The general theorem for symbolic arithmetic gives no new verdict for such a role.

## Reproduction and review

The formal CI job checks the independent model with Lean 4.19.0. The entry-environment regression compares symbolic and concrete requests, and checks return counts and actual exported field and allocation sizes. It reads the actual json-c constructor, mutator and destructor graphs. It exercises a representable zero-size child allocation, out-of-range entry counts, the four replacement sites and a mutated constructor postcondition. It compares explicit numerical witnesses. The universal claim comes from the proofs above.

Complete C lowering, scheduling of side effects, matching source fields to immutable value versions, ABI/profile correspondence and implementation of external contracts remain outside this theorem. The producer's C++ verdict and historical specialized certificates are separate evidence.

## Local proof-gate evidence

The qualified shared model SHA-256 is `30282c2c231363769fd280e3bfa65356b04fd406d465832279e17feb1255cecf`. The inputs are from the unpublished worktree on Darwin arm64, LLVM 22.1.8 and Lean 4.19.0. The dependency audit of the expression, finite-prefix, original-edge, package export, parser and nonvacuity theorems reports only Lean's standard `propext`, `Classical.choice` and `Quot.sound`.

| json-c graph | Independently checked numerical result | Graph / ownership witness bytes | Median replay time |
|---|---|---:|---:|
| Constructor | Two nullable byte requests, defined evaluated expressions and numerical package export | 1,518 / 274 | 0.312 s |
| Mutator | Four replacements, defined evaluated expressions and child/metadata equality at package return | 4,144 / 2,111 | 0.389 s |
| Destructor | Defined evaluation and concrete branch coverage under the package entry contract | 595 / 133 | 0.304 s |

Timings include Lean process startup with the compiled module, three local samples per role under concurrent qualification. No wire data or per-operation arithmetic witness was added. The shared Lean file grew from 2,494 to 4,547 lines. Its additional code includes the executable arithmetic projection, proof-carrying row construction, parser invariants, store preservation, simulation and proofs. This comparison measures formalization cost, not a verifier speedup.

The production ownership receipts retain `verified_with_trust`. For json-c, the allocator primitives must supply fresh aligned storage, implement the declared zero-size policy and compatible release, and preserve the original allocation on failed positive-size replacement. On successful replacement the primitive must end the old lifetime, provide a fresh base in the same allocator family and preserve the retained prefix. The contract also requires synchronous normal returns and absence of concurrent interference. The opaque json-c client falls outside whole-graph arithmetic admission. The HTSlib acquired-resource example retains its assumed exclusive initialized record and distinct live child. The empty-inventory initialized constructor/client and first-member fixture also retain their individual judgments. Their receipts acquire no symbolic finite-prefix theorem.

Across the 12 roles in the four reissued receipts, the source digests, graph digests, witness digests, ownership verdicts, arithmetic admission statuses and external trust inventories agree with the preceding local qualification. Independent review checked that construction and replacement failure remain reachable outcomes, that scalar branches consult their original operands, and that endpoint progress is a conclusion. The three in-memory projection substitutions use real, in-range destinations and all fail the new consistency check.

The clean sanitizer build passed 102/102 tests, and the same native binaries passed a second 102/102 run. The consumer-free build, made from a temporary tree without the production directories, passed 47/47. All 23 whole-judgment cases matched; 33 graph-binding corruptions were refused. Seventeen production entry environments matched the specified outcomes under concrete and symbolic execution, including explicit constructor cleanup and successful export checks. Six altered obligations exercised positive-size policy, package metadata, branch cycles and undefined intermediate evaluation. Deleting a complete source operation together with its graph obligations can still yield a safe graph of a different program. This mutation requires translation validation.

Local evidence qualifies the identified working-tree model. Hosted CI has not qualified this revision.
