# Declaration-bound consumption and standalone lowering

A verified C function can now take a live owning argument and discharge it through an explicitly contracted external operation. Both contract spellings use the annotated frontend's existing statement visitor, branch builder, resource slots, direct-call lowering and exit checker. No constructor or dummy client is required.

## Public subset

The external overlay is an array of declarations. Each row specifies `function`, `linkage` (internal or external), `effect` (consume or return_shared), zero-based `parameter` and `evidence` (definition or assumed). Initially the external binding accepts a single parameter at position zero. It requires a unique declaration, matching storage linkage, a prototype, and an unqualified pointer to a structure. A checked consuming entry currently requires an opaque incomplete structure. Assumed consumption must bind a declaration without a body. Checked effects must bind a definition. These restrictions avoid inferring that an aggregate has no undisclosed owned children. A declared external leaf's effects and caller's incoming obligations remain separate assumptions.

Inline consuming definitions use `CR_VERIFIED` and `CR_OWN` on the formal; the external consuming primitive can use `CR_TRUST_DESTROY`. The external binder attaches the corresponding analysis attributes to the resolved Clang declarations. The shared semantic record carries the actual FunctionDecl, ParmVarDecl, permission effect and evidence kind. Lowering a consuming call checks the actual callee, evaluates the admitted argument binding, and emits destroy on its slot. Only the default allocator family is admitted by this standalone entry contract. An incoming owner cannot be a subobject, a borrowed pointer, an aliased owning permission or an allocation with outstanding child or loan obligations.

The CFG entry prologue instantiates each caller-supplied owner using the existing abstract alloc operation. It executes before body instructions. Each prologue slot is distinct and tied to the parameter ordinal. It does not assert that the function calls an allocator. Lean validates discharge on the supplied graph. The mapping from source entry assumptions to this prologue remains frontend correspondence. No general frame theorem for arbitrary external state is claimed. Shared-return checking uses the same declaration/parameter/evidence record; it still has a direct-return body rule and a narrower evidence scope than consumption.

## Reproduction

From the repository root, with the paths to the built programs and Lean 4.19:

```sh
crust dump-ir --contracts tests/frontend/standalone/contracts.json tests/frontend/standalone/release.c
python3 tests/frontend/standalone/qualify.py /path/to/crust --lean /path/to/lean --kernel /path/to/crust-ir
```

The regression compares entry obligations, trust inventory and normalized graphs. It also checks the *same* annotated source with the analysis macros active and with production erasure plus the external overlay; those graphs must match including locations. The branching two-owner case checks different destruction orders and rejects duplicate destruction on one path. Removing the release or substituting another declaration also fails. Production-mode overlays omit the analysis definition. The existing lexical restriction on user conditionals, `CRUST_ANALYSIS` and unqualified headers remains in force. This test establishes agreement for the fixture; it is not a general executable-equivalence validator for configured TUs.

## Remaining frontend boundaries

The general configured admission path and the LibTooling ownership lowerer still construct different ASTs. Accepting a configured audit as authorization to run lowering over a separately reconstructed, less restricted AST would leave an unjustified correspondence step. A subsequent integration should run the shared lowerer inside the audited compiler instance, or bind an immutable serialized AST to both checks. The permanent package schemas still represent creation, replacement, allocator instances, numeric conditions and package postconditions separately. They do not yet all normalize to FunctionContract.

Keel's stdlib release wrapper ignores a context and size and frees the second parameter, a void pointer. Its allocation wrapper takes a size and returns nullable storage. The standalone contract cannot bind either ABI. Keel's allocator-dispatch wrapper also requires a function-table target and a context relationship. Hull's mark returns a scalar conditional on a possibly-null arena, rewind modifies a checked high-water mark, and memdup allocates and conditionally copies bytes. Modeling rewind as whole-arena destruction or reset would misdescribe surviving allocations. Existing source-audit receipts for these functions must remain distinct from ownership or independent graph judgments.

## Frozen comparison

Candidate `dc0dd569b95b935e04e28f189cc398db6a85b0eb5f08eb2fe8bfba91026a494f` retained all prior function verdicts, trusted and proposed contracts, CFG digests and proof statuses in the three fixed cohorts. The configured audit again reached 15/17, 5/6 and 6/6. The three original json-c definitions retained their restricted whole-function judgments; both holdouts had zero. The new synthetic release judgment is additional evidence for lowering and is excluded from production coverage. A named allocator-instance release of a default-family incoming owner was independently exercised as a C++ rejection (CR006). [Per-function results](../tests/ownership_adoption/f1_holdout/standalone-release-replay.json)
