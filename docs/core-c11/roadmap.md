# Capability map and roadmap

## Current strategy: production first (2026-12)

The verifier is frozen as a baseline. Work proceeds from production
components to general capabilities, not the other way round:

1. **Verify a complete sequential production lifecycle.** The selected first
   target is Keel's `src/protocols/http/http_body_reader_buffer.c`:
   construction, failed and successful allocation, growth, failure-preserving
   resize, copying, length and capacity updates, destruction, and complete
   caller discharge. Direct invocation of its providers is acceptable for the
   first qualification. Indirect vtable dispatch is an explicit limitation.
   [Assessment](../production/http-body-reader-buffer.md)
2. **Measure adoption.** Record source adaptation, annotation and contract
   burden, verification time, semantic coverage, external trust and native
   performance against an unmodified baseline.
3. **Extend the profile only as production requires.** Each improvement must
   be general, apply to at least one independent component or project, and
   prefer exposing already-qualified semantics through the source pipeline
   over new formal primitives.
4. **Repeat** with an independent Hull or bitnet.c component.
5. **Research directions, not commitments:**
   - stronger source-to-IR assurance;
   - richer region, view and aggregate semantics;
   - temporal ownership and external retirement;
   - broader production qualification.

Configured admission and unsupported-source refusals never count as
verification. Production evidence is reported in three separate classes:
production function receipts, production-interface callers, and complete
production lifecycles. See [qualification](../qualification.md).

The sections below record the earlier capability map and development order.
They remain the technical reference for the capabilities involved.

# Earlier capability map and development order

## What the present verifier establishes

| Mechanism and implementation anchor | Current assurance | Next decision |
|---|---|---|
| Typed scalar CFG and independent replay, src/kernel/scalar_cfg.cpp and formal/lean/ResourceCFG.lean (`verified_finite_prefixes`, `original_prefix_safe`) | Theorems about their admitted graphs, machine profile and stated premises. General C-to-CFG refinement and arbitrary nonlinear products remain open. | Preserve the theorem and serialized operands. Use checked multiply or checked stride helpers when the requisite relation cannot be established. |
| Ownership, allocator, region, owner and view slots in src/kernel/kernel.hpp; shared lowering in src/frontend/lowering.hpp | Restricted C sources reach the general CFG. Checked consumption of a non-null default-family base has an independently replayed Keel receipt. | Retain resource identity and allocator instance as distinct facts. Prove the designated argument and actual provider at each call. |
| Configured translation and audit, src/admission/translation.py and audit.cpp; annotated frontend in src/frontend/ | Configured parsing and operand-level audit are broader than whole-function lowering. Source configuration, AST identity and selected effects are trust-sensitive. | Share the configured semantic TU with lowering. Retain independent comparisons of complete edge and effect inventories. |
| Package schema, src/contracts/schema.py, lower.py and abi.py | Declarative restricted packages can establish constructor, cleanup and replacement paths. Multiple source/ABI profiles restrict the available CFG semantics. | Canonical declaration-bound pre/post effects, with evidence selection orthogonal. Remove mandatory constructor/getter/mutator grouping. |
| Borrowed imports, symbolic views, initialized clients in src/contracts/borrow_import.py, view_source.py and initialized_client.py | Subsets of initialization and borrowed-result reasoning and restricted symbolic arithmetic exist. The complete G4 public mutable-call transition remains deferred. | Bind captures to the old store, actual live child and provider postcondition. Prove loan discharge, preserving/consuming failure and fresh borrowed access after mutation. |
| Historical production drivers, src/production/; standalone source corroboration, src/contracts/standalone_correspondence.py | Historical local/conditional Keel and Hull results use separate machinery. Independent CFG replay does not detect every omitted C operation. | Retain labeled receipts and negative fixtures. Migrate by demonstrating equivalent public judgments under the general engine. |
| Retained external loans, ordered arena rewind, interthread publication and physical device retirement | Missing general composition needed by the complete production lifecycles. | Exclude unsupported operations from stronger judgments. Cite a separately audited contract only for the precise effects it covers. |

## Development order after assessment review

1. **Finish F1 first.** One configured declaration identity must connect operand audit, target types, source effects, contract and CFG. Lower ordinary evaluation, storage projections, branches and cleanup edges through the same mechanisms. Require checks against omitted calls, implicit effects, changed flags, wrong operands and reordered side effects. Keep analysis/production equivalence and annotation erasure as release gates.
2. **Close the public sequential lifecycle.** Test G4's outstanding mutable-call transition with live-loan rejection, retired identity after success, both failure policies, restored metadata and a fresh client read. Use multiple ordinary source shapes with the same contract. Replay every admitted operation independently before claiming a whole graph.
3. **Support the smallest shared spatial operations.** Checked byte scaling, nonoverlapping copies, disjoint workspaces and initialized-prefix restoration benefit network buffers, routing data and inference orchestration. Use declaration contracts with actual typed operands. Reach for additional arithmetic semantics only after a measured failure that checked operations cannot express.
4. **Support ordered regions and sealed dispatch.** Prove mark provenance, suffix invalidation and non-resurrection; prove a function-pointer table's target set and stability. Distinguish callback invocation from permission to retain a pointer. Qualify against both request-scoped and scratch-workspace lifecycles.
5. **Establish external retirement before advertising subsystem safety.** Introduce a single outstanding-access record covering resource lifetime, range, access mode, domain and retirement witness. Include success, partial submission, failed synchronization, late completion and shutdown. Test IO completion, VM-worker interaction and device execution independently. A trusted submit wrapper alone is insufficient.
6. **Add interference proofs selectively.** Start with reviewed synchronization and join/queue publication contracts. Require explicit memory-order justification before expanding to lock-free internals. Keep accelerator numerical accuracy, arbitrary C compatibility and general shader verification outside this ownership roadmap.

Retire legacy schema compatibility requirements for new submissions once an equivalent general path has regression evidence. Archive old frontends for receipt reproducibility until dependencies can be removed. Do not remove historical formal results or give them general-engine status. Freeze the complete frontend, contract grammar, kernel and checker for each measured adoption campaign. Preserve the prior corpora and use the independent design holdout as an additional check; after disclosure select another blinded set before tuning.

**Decision gate.** Resume F1 implementation only after review of the proposed language and measurement limits. Resume G4 after configured lowering, declaration binding and independent correspondence have a stable qualification path. Keep G5 paused until sequential mutable composition and retirement requirements have been independently reviewed.
