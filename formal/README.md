# Formal models

CRust's independent checker and its reference models are written in
[Lean 4.19.0](https://github.com/leanprover/lean4/releases/tag/v4.19.0).
A bounded external-retirement protocol is specified in TLA+.

The native C++ kernel (`src/kernel/`) is the primary verifier. The models here
serve two purposes:

- They are the semantics the kernel's judgments are checked against.
- Through `ResourceCFG.lean`, they provide the independent checker that the
  contract pipeline (`crust-contracts --lean`) runs on each judgment.

Lean checks the graphs, witnesses and certificates it is given. It never
compiles or executes C, and no theorem here states that Clang, CRust's C-to-IR
lowering or a production compiler is correct.

## Architecture

```text
Ownership.lean ──imported by──> ResourceCFG.lean ──compiled once per model identity──> .olean
                                     │                 (src/contracts/lean_model.py)
                                     │
             crust-ir graph + kernel witness ──> lean --run: decisions, batch, invocation, ...
             generated provider certificate  ──> lean -DwarningAsError=true: elaborated proof
```

`ResourceCFG.lean` imports `Ownership.lean` and is the shared model. It is
compiled once per exact identity: sources, toolchain and configuration. Every
check then imports that compiled model in a fresh Lean process (see
[lean-model-cache.md](../docs/lean-model-cache.md)). The other files are
self-contained reference models, checked by `lean File.lean` and, where noted,
compared with the C++ implementations by differential suites under
`tests/differential/`.

## Models

| File | Scope | Representative results |
|---|---|---|
| [ResourceCFG.lean](lean/ResourceCFG.lean) ([notes](lean/RESOURCE_CFG.md)) | The canonical `crust-ir` CFG: owners, loans, allocator families and instances, nullable creation, aggregate packages, mutation with `try_replace`, extent relations, bounded views, typed scalar evaluation and target integer arithmetic, invocation replay, modular provider proofs and composed callers | `reach_in_witness`, `no_stuck_block`, `exit_inventory`, `verified_finite_prefixes`, `original_prefix_safe`, `GraphProof.sound`, `CheckedPath.progress`, `checkedBlocks_cover`, `replacement_paths`, `failure_preserves_storage`, `success_retires_old`, `replacement_at_reused_address`, `close_restores_extents`, `drop_discharges`, `initialized_read`, `concrete_slice_read_byte`, `sizedRelease_uses_executed_operand`, `releaseSized_uses_captured_instance` |
| [Ownership.lean](lean/Ownership.lean) | The original straight-line ownership model: stores, moves, loans, destruction and a region generation | `unique_owner`, `move_identity`, `destruction_exclusion`, `run_sound`, `accepted_execution`, `reset_invalidates` |
| [Construction.lean](lean/Construction.lean) | One allocation with one ownership-bearing field: installation, extraction, shallow and deep destruction | installation preserves the allocation list; matched deep destruction releases the child first |
| [Interface.lean](lean/Interface.lean) | First-member projection of a tree, and destructor dispatch | projection preserves the tree; a borrow excludes dispatch |
| [Package.lean](lean/Package.lean), [PackageWitness.lean](lean/PackageWitness.lean) ([notes](lean/PACKAGE.md)) | Symbolic package lifecycles and replay of package witnesses | `accepted_discharges` |
| [Mutation.lean](lean/Mutation.lean) ([notes](lean/MUTATION.md)), [View.lean](lean/View.lean), [Range.lean](lean/Range.lean) ([notes](lean/RANGE.md)) | Reference models for mutation, borrowed views, and range exclusivity with scoped subviews | Mutation and Range are compared with C++ trace generators (`tests/differential/mutation.py`, `range.py`); View is checked standalone |
| [Temporal.lean](lean/Temporal.lean) ([notes](lean/TEMPORAL.md)) | Temporal views that expire across invalidating transitions | compared with a concrete interpreter (`tests/differential/temporal.py`) |
| [ParserCFG.lean](lean/ParserCFG.lean), [InputComposition.lean](lean/InputComposition.lean), [SearchPrefix.lean](lean/SearchPrefix.lean), [MultipartLedger.lean](lean/MultipartLedger.lean) | Bounded models from earlier production milestones: parser witnesses, input composition, search prefixes and the multipart ledger | witness replay and bounded properties for those milestones |

Several capabilities exist only in the native kernel. Region (arena) slots
and first-member interface instructions are not in the `ResourceCFG` replay
profile. `reset_invalidates` in `Ownership.lean` proves only the isolated
generation property.

## Checking the models

```sh
cd formal/lean
lean Ownership.lean          # likewise Construction, Interface, Package, Mutation, View, Range, ...
```

`ResourceCFG.lean` is checked by compiling it, which the model cache does once
per identity (`python3 src/contracts/lean_model.py --lean LEAN path`). The
canonical inventory ([ci/qualification.py](../ci/qualification.py)) runs every
formal module and the differential suites.

## Trust and open obligations

The Lean kernel, Lean's standard library, and the explicit assumptions of each
external contract enter the trusted base. Open obligations include:

- a simulation proof relating the native kernel's finite canonical names and
  worklist to the Lean semantics;
- source refinement: every permitted Clang AST elaboration and trust boundary
  accounted for in the IR;
- region and inter-region relationships;
- asynchronous and concurrent effects.

The [guarantee ledger](../docs/guarantees.md) records, per guarantee, what is
formally established.

**The graph decoder is trusted.** `parseProgram`, `decodeFunctionGraph` and
`decodeProviderGraph` turn `crust-ir` text into a `Program`. The theorems are
stated over the decoded `Program`; none states that decoding is faithful to the
text. The decoder is a fold of `decodeLine` over the rows, with one small helper
per line kind, followed by whole-program validation (`finishProgram`'s
`finish*` predicates). Numeric operands of a line are decoded together with one
`mapM natural`.

This structure was adopted (2026-12) only to cut compilation time. Lean's
compiler cost grows steeply with the number of chained failure points in one
`do` block: the previous single-block decoder dominated the model build. The
change was qualified differentially rather than proved:

- **Unchanged proofs and semantics:** every theorem statement is unchanged.
  Only the decoder's own definitions differ, compared declaration by
  declaration up to bound-variable names and shared match helpers.
- **Identical decoded structures:**
  [`tests/formal/decoder_differential.py`](../tests/formal/decoder_differential.py)
  compares the full decoded `Option Program` of a frozen reference model with
  the candidate on a corpus and on deterministically generated malformed
  variants. The reproduction procedure is
  [docs/decoder-differential.md](../docs/decoder-differential.md).

That is differential evidence over those inputs, not a proof of decoder
equivalence.

## External retirement

Run TLC 1.7.4 from formal/tla with `java -cp /path/to/tla2tools.jar tlc2.TLC -workers 1 -config correct.cfg Retirement.tla`. Repeat for broken.cfg and witness.cfg. The jar used had SHA-256 `936a262061c914694dfd669a543be24573c45d5aa0ff20a8b96b23d01e050e88`.

One operation holds at most one external capability. Submission creates it, and only a physical retirement event relinquishes it. Logical completion can occur before or after retirement. Cancellation permits later completion. Reclaim requires completion and relinquishment. The environment may delay retirement forever. Safety requires that a freed resource has no remaining external capability. The model assumes accurate retirement reporting and excludes duplicate operations, capability copying, address reuse and callback handoff.

| Configuration | TLC outcome |
|---|---|
| correct | Exit 0. Eight distinct states, twelve generated, depth five. |
| broken | Exit 12. Submit, complete, reclaim reaches a freed resource with a live external capability. |
| witness | Exit 12 as expected. TLC reaches a freed resource after retirement, refuting NeverFreed. |

The TLC run checks this bounded protocol. Applying it to a backend requires evidence that each mapped retirement event implies the last possible external access.

Construction.lean is a separate reference specification for one allocation containing one ownership-bearing field. Run `lean Construction.lean` under formal/lean. The installation theorem preserves the full ordered allocation list while clearing the local owning place. Four additional checked equations cover preservation of identity during extraction, rejection of shallow destruction with an installed child, the exact child-before-parent effect of matched deep destruction, and rejection with an incompatible child allocator. The equations do not model outstanding loans, an entire execution, the Clang lowering, or C pointer provenance.

Interface.lean models one tree, a validated embedded layout and a destructor identifier. Four theorems cover preservation of the tree on projection, exclusion of a second projection, exclusion of dispatch through a borrow, and consumption of the entire tree on successful dispatch. The model assumes the layout and destructor binding are correct, a tree with unique live allocations, and an accurate destructor effect. Its atomic transition does not verify a callback implementation or prove that a C pointer designates its enclosing allocation.
