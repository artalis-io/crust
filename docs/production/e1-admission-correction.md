# E1 admission correction (for review; not committed)

An exception to the E1 freeze, scoped by the "E1 Admission Correction Before M1" directive. It is separate from M1:
no M1 code is in this change.

## 1. The defect and the correction

**The defect.** In `dispatchAdmitted`, the E1 child-state agreement conjunct
`(S.consumes || childNullIn p f.store == childNullAt p f.history)` followed
`(S.inputs.zip args).all fun x => argumentOk … &&`. A `fun` body extends as far to the right as possible, so the
conjunct was part of the per-argument predicate, checked once per provider input and **not at all for a provider
without inputs**. `buf_on_error` and `buf_on_complete` have no inputs.

**The native kernel's check (24)** has always been unconditional. It is unchanged.

**The correction** (`formal/lean/ResourceCFG.lean`):
- The argument check is now `(S.inputs.zip args).all (fun x => argumentOk …)`, and the agreement is a separate
  conjunct, whatever the number of inputs.
- **Proof change:** `dispatchAdmitted_layout` reaches the layout conjunct by projection, and its projection depth
  grows by one.
- **Statements:** no theorem statement changed.

**Not changed:** any other admission condition, the native code, or the summaries.

## 2. Impact

| Question | Answer | Evidence |
|---|---|---|
| **An executable admission discrepancy?** | **Yes.** Lean admitted, and native refused, a dispatch of a zero-input provider in a state whose store has the child null while its lifetime is live, when every other condition held | The direct control on the uncorrected model: `inputs=0 … agree=false inconsistent=true`. With one input it was already refused |
| **A reachable inconsistent state?** | **Yes, one form, never at an admitted dispatch.** An exclusive caller with a nullable child may release the child through its member, leaving the store vacant and the lifetime retired, before nulling the member | Graph cases "released, not nulled". At a dispatch in that state, `receiverReady` (`borrowChildCurrent`; native check 3) refuses a vacant binding, before the agreement is consulted, in both routes and with zero, one or two inputs |
| **The form the defect let through** (store null, lifetime live) **reachable?** | **No.** `setNull` requires a vacant slot (native "null assignment requires a vacant owner slot" `CR002`, Lean `setNull` guards `vacant`); a release retires the lifetime and leaves the slot vacant; dispatch and resize successors keep store and history in step from an agreeing state | Probes P1 and P2 (null over a live child: refused at the instruction, both routes) |
| **A false acceptance affecting a verified provider or a production receipt?** | **None found** | The production callers (`on_body`, `conn_body_error`, `conn_body_complete`) are borrowed callers that never release the child, so they cannot reach the inconsistent state. Their three receipts regenerated under the corrected model are identical in every semantic field (§4) |

**Do the existing proofs establish child-state consistency independently?** No. The only reachable-state invariant,
`CellsOk` (U2), concerns which members hold symbols; nothing relates the child's store binding to its lifetime. No
proof used the agreement conjunct either, so the closed L3/E1 chain is unaffected by its presence or absence. The
argument that the conjunct is redundant on reachable admitted states is structural (the operation profile of
admitted callers, `entryComposes`) and empirical (the probes). It is not a theorem. The agreement is enforced at
admission in both routes, which is what this correction ensures.

## 3. Permanent controls (`tests/contracts/dispatch/graphs.py`)

**Graph level, native against Lean** (verdicts, and every return state where admitted):

| Provider inputs | Consistent live | Consistent live and null | Released and nulled | Released, not nulled (reachable inconsistent) | Null state of a live-child provider |
|---|---|---|---|---|---|
| 0 (`buf_on_complete`) | accepted | accepted, 2 states | accepted | rejected | — |
| 1 (completion with one `size` input) | accepted | accepted, 2 states | accepted | rejected | — |
| 2 (`buf_on_data`) | accepted, 6 states | — | — | rejected | rejected (E5) |

**Direct admission level (evaluated in Lean)** for the unreachable form: each caller's actual live entry state, with
the child's store binding set to null and its lifetime kept.
- With zero inputs and with one: the receiver is ready, the provider's child premise is met, the agreement fails,
  and the dispatch is refused.
- Classification: **an admission-level control for an unreachable state.**
- There is no native counterpart: the kernel's admission internals are not exposed to its unit tests. Check (24)
  is unconditional by inspection.

## 4. Focused qualification

Sources and binaries were frozen; their SHA-256 was recorded before and checked after (0 changed). The compiled model
was byte-identical to its sources. The 60 s replay limit was retained. Wall clock: 49 min.

| Check | Result |
|---|---|
| Dispatch graphs, native against Lean, including the 13 new E1 admission controls | 45/45 |
| Non-vacuity (kernel witnesses and evaluated evidence) | holds |
| Axiom audit, all 580 audited theorems | identical to the pre-correction audit; all 571 pre-milestone sets unchanged |
| Production `on_body` (both routes) | 25/25 |
| Production `conn_body_error` (S4) | 31/31 |
| Production `conn_body_complete` (S2) | 34/34 |
| Dispatch-source synthetic suite (E2, S2 cases) | 65/65 and 18/18 correspondence controls |

**Historical receipt comparison**, against the committed receipts:
- **`conn_body_error` and `conn_body_complete`:** identical in every semantic field: status, caller and kernel graphs,
  premises, ensures, bindings, Lean verdict, controls and checks.
- **`on_body`:** identical except the provider unit's absolute path in its binding. The committed receipt was made
  from the former `/private/tmp/crust-keel-ee63966` checkout; this run used the pinned clone in the job directory.
  The unit's content digest and every binding check are identical, so this is a location difference, not a semantic
  one.

**Evidence:** the original records are in `ci/evidence/e1-admission-correction-2026-12-15/`.

## 5. Baseline closure

- **No further semantic defect** was found. The affected receipts remain valid. As directed, no separate complete
  release is run: the combined M1 release covers the corrected baseline.
- **After approval,** the correction is committed on its own as the corrected baseline, before M1 increment 1.
- **M1's drafts have been reworked against it** (scratch, compiled against the corrected model):
  - `applicationAdmitted` carries the agreement as its own conjunct;
  - `dispatchAdmitted_iff`, `dispatchAdmitted_eq`, `application_summary_sound` and the re-proof of
    `dispatch_summary_sound` check.
