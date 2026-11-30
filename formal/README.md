# Model checks and refinement obligations

From formal/lean, run `lean Ownership.lean` with Lean 4.19.0. The model assigns resource identities by appending to a store. Destruction leaves the index reserved. Owner slots and loan slots have separate namespaces. Execution starts from an empty store, and verification requires all resources discharged at normal return. The model checks straight-line programs. It uses exact concrete state as its analysis domain.

| Checked Lean theorem | Scope |
|---|---|
| unique_owner | Two owning permissions for the same live resource name the same slot, by construction of the resource record. |
| move_identity | A move with its preconditions met updates the existing resource at its current index. |
| destruction_exclusion | Destroying an owner whose resource has a live loan fails. |
| run_sound | Each successful run has a sequence of successful steps under the modeled transition relation. |
| accepted_execution | Acceptance yields an execution from the empty store to a final store with no live resources. |
| reset_invalidates | Advancing an unbounded generation invalidates every snapshot valid just before reset. |

The Lean kernel checked these statements and both executable examples. The region lemma applies to one region in isolation. Inter-region relationships, resource generation reuse, contracts, control flow and C evaluation are open proof obligations. The execution judgment uses the same step function as the straight-line interpreter. A simulation proof must still relate fresh identities to the C++ verifier's finite canonical names, prove preservation of consistent stores and handle CFG disjunction and worklist convergence. Source refinement separately requires every permitted AST elaboration and trust boundary to account for all C effects. The Lean kernel, Lean's standard library and the explicit assumptions of any external contract enter the respective trust bases.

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
