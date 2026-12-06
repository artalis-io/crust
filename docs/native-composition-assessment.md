# Native provider composition: architectural assessment (read-only)

Status: **read-only assessment (2026-12-06) against baseline `2823944`.
Nothing implemented.**

**Objective.** Ordinary CRust users verify their C code without Lean or Python.
Lean remains the formal reference and soundness framework. Python remains
development and qualification infrastructure.

**Answer.**

- **Native composition itself is bounded.** The native kernel explores exact
  states with no merging, so a faithful transport is possible. It needs:
  - exit-state capture;
  - a supplied-start entry point;
  - a C++ transport;
  - an exit/entry declaration check.

  That is comparable in size to the factory route, and it adds no resource
  semantics.
- **Native composition does not meet the objective on its own.** Every route
  that composition depends on (allocator instances, the factory, the
  consumed-record provider) is reachable today only through `crust-contracts`.
  That is a Python program, and Lean replay is mandatory on these routes. The
  dominant work is a native configured-route driver with native independent
  source correspondence. Composition is the smaller part.

## 1. Does the native verifier expose actual successful producer exit states?

**No, but exposing them is cheap and exact.**

- **Exploration.** `analyze` (`src/kernel/kernel.cpp:1834–2270`) is a
  breadth-first worklist over exact states. Deduplication uses
  `State::operator<` (lines 69–91). There are no joins, widening or canonical
  renaming, and the cap is 8,192 states.
- **The export step.** The analogue of Lean's `checkExport` is the
  `Op::ExportRecord` step (lines 925–975). It checks root liveness and
  provenance, extent, alignment, descriptor designation, child installation,
  the relation, and that the extent is positive.
- **Where the state is lost.** The same step then erases the record and child
  (lines 967–973). The post-export state never enters `seen`, because return
  blocks have no successors.
- **Fix.** Copying `current` before the export step yields every exit state
  with its identities, evidence and cells intact, as Lean's
  `composition_outcomes` requires. Nothing is merged away.

## 2. Can the native consumer verifier start from a supplied state?

**No: entry is hard-wired.**

- `analyze` seeds its worklist from `entryState(p)` and `entryStates(p)`
  (lines 589–641, 1846–1853). This is the analogue of Lean's `entryStarts`:
  - record: incarnation 0, its allocator tag, key extent, descriptor cell;
  - nullable child: a null variant.
- **Needed:** an `analyze` overload that takes `std::vector<State>`. `State`
  and `AllocationRecord` sit in an anonymous namespace, so the transport must
  live in `kernel.cpp` or they must be exposed.

## 3. What a C++ transport requires

It is a direct counterpart of Lean's `transportExit`
(`formal/lean/ResourceCFG.lean`, `section Composition`).

| Lean component | Native counterpart |
|---|---|
| `slotMap`: record, instance, key symbol, child; other producer symbols to `c.slots.length + k` | Extend the consumer's slot space for transported symbols and tokens. `State` vectors are sized from `Program::slots`, so this needs a composed program view with extra symbol slots. The program-text rule refusing tokens outside a factory (line 1303) applies to text, not to `State::ranges`. |
| `transportOwner`, `transportStore` | Remap `bindings`, `extents` and `prefixes`. The record and child are carried as they are (allocator tag, key, initialized prefix). Every other consumer slot is empty. |
| `transportCells`: cells re-indexed by offset onto consumer members; unmodeled `fn` cells not carried | Re-key `AllocationRecord::{cells, pointers, descriptors, symbols, functions}` by member ordinal through matching offsets. Rename descriptor storage and symbol slots. |
| `transportEvidence`, `transportChildEvidence` | Copy allocator (renamed), extent bytes, alignment and token. Child evidence is present exactly when it was present in the producer. |
| `transportHistory`: `installed`, `related`, name supply | Remap incarnations (record and child), `installed` (receiver incarnation, record, member) and `related` (record incarnation, member). Copy `nextIncarnation`. |
| `childLinked`, `onlyExported`, instance `.empty`, distinct slots | The same refusals: no other live allocation or binding, no loans, the child installed and related through the consumer's projection and extent offsets. |
| `exitMatchesEntry`, `consumerProfile` | A native declaration check: same record size and alignment, divisible alignment, every consumer-modelled member at the same offset and kind. An operation allow-list in which anything new is refused. No native counterpart exists today. |

**Composed checker.** Explore the producer with exit capture. For each
successful exit, require a transport, run `analyze` from the transported
state, and require it to accept. A rejected input or failed construction ends
in NULL with everything vacant, and never reaches the consumer.

**Estimate.** 500–700 lines of C++ in `kernel.cpp` and `reader.cpp`, plus a
`crust-ir` composition command. For comparison, the factory route was +475
lines.

## 4. Can the native state preserve the Lean transport properties?

**Yes, with two representation decisions to make explicit.**

| Property (`transport_obligations`, `transport_preserves`) | Native |
|---|---|
| Obligations: only the record and child are non-vacant, with distinct slots | `bindings` plus `allocations`: directly representable |
| Identities and name supply | `incarnation`, `nextIncarnation`. Native has no incoming/created distinction, but Lean uses identities only through equality, so an injective renumbering preserves them. |
| Evidence not strengthened | `AllocationRecord` allocator, bytes, alignment and token: copied, never synthesised |
| `installed` and `related` re-indexed | `installed` and `related` keyed by incarnation and member ordinal |
| No loans or views | `bindings` |
| `.bytes` kept as `.bytes` | Allocator-tag binding plus `prefixes` |
| Designation | The `designations` map |
| Token ranges | `State::ranges` |

**Decision 1: the transported token-sized child.**

- The native consumer's own entry child is represented as `entryExtent = true`
  with extent 0: unknown, released only through the relation.
- A transported child must keep its actual captured extent: a literal, or a
  token key with its range. That is what makes the Lean control "consumer
  needs extent evidence, one exit lacks it" reject.
- Normalising the transported child to `entryExtent` would discard real
  evidence. Synthesising evidence would strengthen it.

**Decision 2: `contentEpoch`.** Native has none, but the admitted consumer
profile reads no field contents that depend on it.

## 5. Composition without new resource semantics

Composition is capture, remapping, and runs of the existing `analyze`. No
transition, effect or terminator changes.

**Boundary.** The consumer profile stays exactly Lean's `consumerProfile`:
shared borrow and finish, descriptor load, scalar definitions, sized and member
releases, `present`, edges, plain return. A native allow-list refuses anything
else.

**What changes.** The native kernel gains a two-program judgment. It is not a
proof: Lean's `composition_outcomes` remains the soundness result, and the
native implementation is qualified against it differentially (§8), just as the
kernel is qualified against Lean for single programs.

## 6. Python on the production path, and the native counterparts needed

**On the production path.** `crust-contracts` is a Python launcher
(`src/contracts/launcher.in`, `python3 -I`) running `check.py`. On the
configured routes it imports and requires:

| Module | Role on the configured route | Native counterpart today |
|---|---|---|
| `admission/translation.py` (677 lines) | Pinned Clang invocation, translation-unit snapshot, layout probes, token digest | The native `crust` links Clang in-process (frontend) |
| `allocator_correspondence.py` (1,176) | Independent graph-to-AST bijection of events. Layout rows. Alignment premise equal to the declared acquisition contract. Entry and exit declarations. | Partial: `lowering.hpp` resolves containers, first member and alignment (lines 335–447). **No independent graph-to-AST check** exists natively. |
| `record_members.py` (172) | Configured layouts from the AST plus probe compilations | `bindIntegerLayout` (`lowering.hpp`) |
| `entry_premises.py` (127) | Lowering's E1–E7 trust keys equal the contract-derived keys; renders the receipt text | Lowering emits the keys but does not check them against the contract |
| `function_effects.py` (87) | Normalises `permissions`/`effects` into contract rows | `lowering.hpp` parses the normalised form |
| `witness.py`, `lean_model.py` | Lean replay and the model cache; mandatory on configured routes | — |

**Test only.** `composition_correspondence.py` is used only by the composition
tests and the Keel assessment. Composition has no user command today.

**Independence requirement.** The Python correspondence is deliberately a
second implementation, independent of the C++ lowering. A native counterpart
should keep that property: a separate C++ checker over the Clang AST, not a
reuse of `lowering.hpp`. Sharing the in-process Clang AST is a reduction of
independence to record explicitly. The checks to port, in order of necessity,
are:

1. the alignment premise against the declared acquisition contract;
2. entry/exit declarations and member ordinals;
3. the E1–E7 receipt keys;
4. composition binding (same configured translation unit, same declaration);
5. the event bijection.

## 7. Does an ordinary verification command need Python or Lean today?

- **`crust check`, `dump-ir`, `coverage`, `contracts`:** native only (Clang
  in-process, kernel linked). No Python or Lean
  (`src/frontend/CMakeLists.txt:13`; README: "native judgment without Lean
  replay"). However, configured lowering (`lower.configured`) is set only by
  the audit plugin (`src/admission/audit.cpp:484, 505`). The native `crust`
  therefore cannot reach the allocator-instance, factory, consumed-record or
  composition routes.
- **`crust-contracts`:** Python always.
  - Configured `--admit-function --contracts` routes require Lean
    (`check.py:338`, "configured lowering requires Lean replay"), except the
    relational-child caller route.
  - In two-unit mode Lean is optional, except for `return_rooms` and typed
    byte fields.
- **Production receipts.** Every production-function receipt so far, including
  `buf_destroy`, comes from the Python + Lean route.

**Pre-existing defect (not fixed; reported only).** `ModelIdentityError` is a
`RuntimeError` (`lean_model.py:70`) and is not in `check.py`'s exception list
(line 596). A model-cache failure would therefore exit with status 1, the code
for `rejected`, instead of `unsupported`.

## 8. Lean composition and fixtures as differential references

- **Verdicts.** Lean `compose-run` gives accepted, rejected or unsupported
  over the 19 hand-written pairs in `composition_graphs.py`. The native
  command must agree on every pair. The same holds for:
  - the source pairs in `composition.py` (pool, arena, cross-unit refusals,
    coordinated corruption);
  - the Keel conditional pair.
- **Generated pairs.** Reuse the deterministic mutation engine of
  `tests/formal/decoder_differential.py` on producer/consumer pairs, mutating
  either side, and compare native and Lean verdicts per pair.
  - Mutations must target the transport conditions (§3): an extra live
    allocation, loans, `cap` overwritten, designation substitution, offsets,
    alignment, a token-sized versus literal child, multiple exits.
  - Verdict classes must map one to one. Native `unsupported` corresponds to
    Lean's runner `unsupported`.
- **Per-exit.** Native composition reports which exit failed. Lean's runner
  reports only the overall verdict, so per-exit agreement would need a Lean
  runner command that prints transported states or per-exit verdicts. That
  changes the runner in `ResourceCFG.lean`, not any theorem, and is outside
  the current authorization. Without it, the differential compares verdicts
  per pair, with single-exit producers isolating exits where needed.
- **Engine agreement.** As for single programs, a native/Lean disagreement in
  either direction is a qualification failure.

## Scope, dependencies, complexity

| Phase | Scope | Depends on | Size | Qualification |
|---|---|---|---|---|
| N1. Native composition core | Exit capture, supplied-start `analyze`, transport, declaration check, profile allow-list, a `crust-ir` composition command | — | Medium: 500–700 lines of C++ | §8 differential against Lean; existing kernel suites unchanged |
| N2. Native configured-route driver | The native `crust` runs configured lowering in-process for allocator-instance, factory and consumed-record contracts, and emits receipts | `lowering.hpp` is already shared; translation-unit snapshot and pinned configuration (replacing `translation.py`) | Large | Every existing configured receipt reproduced, with identical graphs and verdicts |
| N3. Native independent correspondence | A separate C++ checker for the §6 checks; composition binding to one translation unit and declaration | N2 | Large (the Python is about 1,700 lines) | Differential against the Python correspondence on all fixtures and adversarial mutations |
| N4. Evidence policy | What a native-only verdict is called, and whether it counts as production evidence without Lean replay | N1–N3 | Policy decision | — |

**Decisions needed before any implementation.**

- **Evidence classification for a native-only verdict (N4).** Today's receipts
  are kernel plus Lean plus Python correspondence.
- **Whether native correspondence may share the in-process Clang AST** with the
  lowering, which reduces independence.
- **Whether per-exit differential qualification justifies a Lean runner
  addition** (not a theorem change).

**Not changed by any phase.** The Lean model and theorems; the supported
consumer profile; `buf_on_data`, D2, callback dispatch and cross-unit
composition (none started).
