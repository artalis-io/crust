# Completion and error dispatch: results for review (E1, E2, S4, S2; S1 stopped)

This implements the authorized parts of [l3-completion-proposal.md](l3-completion-proposal.md) (revision 2,
`5f5c929`) against Keel `ee63966`.

| Site | Outcome |
|---|---|
| S4 `conn_body_error` | Verified by both routes under explicit premises |
| S2 `conn_body_complete` | Verified by both routes under explicit premises |
| S1 `kl_http_request_body_complete` | Stopped at the directive's condition (§5) |

**Not in this change:**
- S3, S5, frame enter and leave contracts, HTTP/2, lifecycle and route-handler semantics;
- general relational summaries, heap or alias analysis, container-of reasoning, general inlining;
- any promotion of F7 or C1–C3.

Nothing is committed or pushed.

## 1. E1: entry-conditioned summaries

**The problem.** A provider summary used to mix the outcome classes of every entry state. A caller whose child is
live was offered the null entry's class (buf_on_complete: null from a null entry). Its caller then had to discharge
that alternative.

**The change:**

- **Classes record their entry state.** Each class carries `entryNull`: whether the provider's child was null at the
  entry its normal return came from.
  - Lean: `OutcomeClass.entryNull`.
  - Native: `OutcomeClass::entryNull`.
- **The summary covers every entry.** It is derived from every entry seed:
  - Lean: `summaryOf` over `entryStarts`.
  - Native: `summaryOf`, which runs `analyze` per `entryStates`.
- **Classes are filtered by the caller's state.** At a dispatch the caller applies `withEntry S b`, the classes
  whose `entryNull` equals the caller's child state. It is computed from the store (`childNullIn`) for successors
  and from the history (`childNullAt`) for the class index.
- **Admission.** A new admission conjunct requires the two readings to agree:
  - Lean: `dispatchAdmitted`;
  - native: check (24), `CR008`.
- **Consuming summaries are not filtered.** A destroy leaves no child state to condition on, so `withEntry` is the
  identity for them.

**Mechanically established:**

- `withEntry_complete` (ResourceCFG.lean:15372) proves the filter keeps every applicable normal return. Every
  normal return of the provider from an entry whose child state is `b` is covered by a class in `withEntry S b`,
  with its value, child outcome and unchanged members. No applicability premise is added.
- `mem_withEntry`, `dispatchRelations_withEntry`, `claimsOk_withEntry` and `splitCount_withEntry` show that the
  chain, the bridges, the frame, the ranges and the prefix guarantees are unchanged by the filter.
- `dispatch_summary_sound` and the decoded and closed composites take the entry equality
  `childNullIn P q.store = childNullIn p F.store` as a hypothesis, and the admission conjunct discharges it. These
  are the eight intended L3 statement changes.
- **When the caller's state is uncertain** (a nullable premised child), each of its alternatives is filtered by its
  own state, so every alternative is kept. The graph case "E1: a caller premising a nullable child dispatches
  completion from both of its child states" checks this: two states, one class kept for each.

**Witnesses and controls:**

- Kernel-checked witnesses `w_entry_live`, `w_entry_null` and `w_entry_keeps` (L3Witness.lean) cover the live and
  the null state.
- The non-vacuity evidence filters returns by entry state and checks applicability with `withEntry`.
- Graph suite: 31/31, native against Lean on complete return states.

## 2. E2: member-disjoint accesses through access-path objects

**Contract additions** (normalized by both `function_effects` and `native_route`):
- **Embedded step.** A path step may go through one embedded struct member: `{"member": "body_reader", "within":
  ["req"]}` is `c->req.body_reader`. One nesting level, because both configured layout oracles admit only
  one-dot `offsetof` designators.
- **Declared accesses.**
  - `accesses: [{"level", "member", ["within"], "access": "write" | "read"}]`.
  - `level` must be below the path's length.
  - The member must be a non-bit-field, unqualified integer member of a struct that is neither a union nor packed.
    A read may also be of an enum type.
- **Value formals.** `values: [ordinal]`, `int` formals after the inputs, used only as a declared write's value.

**What is checked** (lowering, the native checker and the Python checker, each independently):

- **The written place.** A write `X->…member = v` is admitted only when:
  - `X` is the path object at the declared level, so its identity comes from the path, never from the expression's
    spelling;
  - `v` is an integer literal (possibly negated) or a value formal;
  - the written member's configured byte range `[offset, offset+size)` is disjoint from the same object's path
    member.
- **Where the layout comes from.** The lowering and the native checker take it from Clang's record layout
  (`getFieldOffset`, `getTypeSize`). The Python checker takes it from separate probe compilations
  (`__builtin_offsetof`, `sizeof`).
- **No operation is emitted.** The model has no such storage, so no fact can depend on a written member.
- **Refused:** writes through other pointers or casts, escaping addresses, compound writes, undeclared writes, the
  path member itself, bit-fields, unions, packed records, and other uses of a value formal.
- **Footprints are reported.** Both routes report them in `borrowed_record.member_writes`, and the harnesses
  require them to agree.

**New premise rows** (trusted, rendered identically by both routes):

- **W*k* write=*m*, one per declared write.** The object at level *k* is writable at *m* during the call. Its bytes
  lie outside R, R's child and every other object the path reaches. Only the disjointness within the same object
  is checked; separation across objects cannot be established without alias analysis, so it is premised.
- **I1 wording.** I1 now reads "no intervening write *to that storage*" whenever writes are declared. Historical I1
  text is unchanged where no write is declared.

**Ensures.** "Declared member writes: …", naming the written members and stating that no value of them is claimed.

**Formal results** (ResourceCFG.lean, namespace `MemberWrites`):

- `load_store_disjoint`: over a byte-addressed store, a write disjoint by `disjointRanges`, the checkers' own test,
  leaves the path member's load unchanged.
- `load_storeAll_disjoint`: the same for a sequence of writes.
- `load_store_overlap`: an overlapping write can change the load, so the test is necessary.
- `w_e2_s4` (L3Witness.lean): S4's actual footprints, `[4264,+4)` and `[4268,+4)` against `req.body_reader` at
  `[2712,+8)`, preserve the path member.
- `w_e2_overlap`: the adversarial witness.
- Axioms: `propext` and `Quot.sound`, or none.

## 3. S2 capabilities: declared reads, one imported call, unmodelled conditions

- **Declared reads** (`"access": "read"`). Each value is unconstrained and may appear only in an unmodelled
  condition: never stored, returned, written or passed. Readability is already premised by P0 and the P steps.
- **Imported calls.**
  - `imports: [{"function", "argument": level}]`: an `int f(T *)` or `int f(const T *)` declared in the unit, called
    with exactly the path object at that level.
  - Premise row **C*k* import=*f*:** "a trusted imported contract, not verified: preserves every tracked object, its
    lifetime, permission and loans, the access path's storage and the interface bindings, writes nothing the caller
    observes, returns an unconstrained int, used only in a condition."
- **Unmodelled conditions.**
  - **What is admitted:** an `if` condition built only from declared reads, their comparisons with integer constants
    or enumerators, imported calls, `!`, `&&` and `||`. Every operand is side-effect free, the import by its
    premise.
  - **How it lowers:** to a two-successor unguarded block, the model's existing `Term.edges`, which the kernel, the
    reader and Lean already interpret as either successor. **No new executable semantics.**
  - **How the checkers pair it:** each pairs the source condition with the graph's two-target `edges` as one path
    choice (`choose`).
- **Ensures.** "Unmodelled conditions: every condition over … is taken either way (both successors are verified)."

## 4. The B1 fix (found by the S4 baseline)

- **The defect.** A borrowed provider with a premised interface but no scalars or size inputs (buf_on_error,
  buf_on_complete) was refused as a source-qualified dispatch target. The lowering allocates the facts slot for
  every premised interface (L3c), but both checkers accepted it only for path arithmetic.
- **The fix.** Both checkers now accept it for any premised interface.
- **Regression coverage.** The S4 and S2 harnesses verify both providers in their own units through both routes.

## 5. S4 `conn_body_error` (http_connection.c:553–557)

Receipt: `tests/ownership_adoption/keel/dispatch/ee63966dcffc/conn_body_error.receipt.json`, produced by
`tests/ownership_adoption/keel_body_error.py` (qualification check `platform/production-keel-body-error`).

**Contract:**
- path `c->req.body_reader` (nullable);
- writes `body_cut` and `body_error_status`, value formal `status`;
- provider `buf_on_error` (slot 2), shared loan.

**Results (31/31 checks):**
- Both routes: `native_verified` and `verified_with_trust`, Lean accepted.
- The same caller graph and kernel graph (`f5626208…`).
- The same nine-check cross-unit binding, premises, footprints and ensures.

**Premises:** P0–P2, I1, N1, T1, E1–E7, E11, E12, plus two W0 rows (new).

**Footprints:** `body_cut` `[4264,+4)` and `body_error_status` `[4268,+4)`, against `req.body_reader` `[2712,+8)`.

**Controls, all refused by both routes with the same reason:**
- an undeclared write;
- a missing value formal;
- a write on another level;
- the path member declared as a write;
- the embedded member undeclared;
- a pin for another function;
- a contract substitution;
- a receipt substitution.

## 6. S2 `conn_body_complete` (http_connection.c:597–611)

Receipt: `…/conn_body_complete.receipt.json`, produced by `tests/ownership_adoption/keel_body_complete.py`
(qualification check `platform/production-keel-body-complete`).

**Contract:**
- the S4 path;
- reads `stream.read_paused` and `state`;
- write `body_complete_owed`;
- import `kl_http_conn_resumed_this_iteration` (argument level 0);
- provider `buf_on_complete` (slot 1);
- int result.

**Results (34/34 checks):**
- Both routes verified, Lean accepted.
- The same caller graph, kernel graph (`fda80966…`), binding, premises and ensures.
- Six feasible source paths on each side.
- The graph holds the null test, one two-target `edges` (the owed alternative returns 0), then the dispatch and
  `return 1`.

**The imported contract is recorded in the receipt** (`imported_contracts`) and as premise row C0. Its
implementation (http_server_core.c:685–688) is **not verified**.

**Controls, refused by both routes:**
- an undeclared read;
- the import undeclared;
- an import with another signature;
- a read declared as a write;
- the write undeclared;
- a pin for another function;
- contract and receipt substitutions.

## 7. S1 `kl_http_request_body_complete`: stopped (§5)

- **The stop condition.** Consuming S2's contract at the direct call `conn_body_complete(c)` needs new semantics
  (**M1**):
  - no term or admission applies a verified function's contract at a direct call, since `Term.dispatch` and its
    soundness are stated over the interface;
  - no mechanism discharges a callee's premises at a call site.
- **Also needed, outside the authorized scope:**
  - **M2:** a nullable intermediate path level (`if (!c)` on `req->_server_ctx`);
  - **M3:** two access paths to the reader in one function (`req->body_reader` in the null branch), which relate
    only through container-of reasoning, which is excluded.
- **Not built:** the authorized accessor expansion (**M4**), because without M1–M3 it would be unqualified code
  with no verified use.
- **Evidence.** The current pipeline refuses the unmodified function at its first statement under both possible
  path contracts.

| Capability | Kind | Rough size |
|---|---|---|
| M1 direct-call application | new term or admission, soundness proof, premise discharge in both checkers | large (comparable to L3b + L3c) |
| M2 nullable intermediate level | lowering, checkers, model entry alternatives | medium |
| M3 two paths or two entry records | model change (container-of is excluded) | large |
| M4 accessor expansion | frontend; both checkers bind the accessor body | small |

## 8. Deferred calls (§6)

None is implemented, and S3 and S5 stay deferred. Each was read from the pinned clean clone.

| | Reads | Writes outside `c` | Escape | Pairing / lifecycle | Cheapest route |
|---|---|---|---|---|---|
| `kl_http_conn_frame_enter` (http_conn_internal.h:428) | thread-local, `c->frame_anchor->frame_top` | thread-local `kl_http_frame_innermost`, anchor's `frame_top`; `c->dispatch_depth++` | `c` into both | opens the driving-frame authority | footprint contract (new premise class: escaping global write) |
| `kl_http_conn_frame_leave` (:437) | the returned frame | the same storage, restored; `dispatch_depth--` | — | LIFO pairing with enter | footprint plus pairing obligation (no form today) |
| `kl_http_conn_body_done` (:381) | `request_body_complete`, `req.chunked`, `req.content_length` | — | — | — | declared reads plus an unmodelled condition (S2's capability), or a read-only import; no new premise |
| `conn_end_keepalive` (http_connection.c:486) | `res.headers_sent`, `res.send_offset` | none outside `c`: `req.keep_alive`, `res.keep_alive` | — | the reuse decision | E2 writes, but a direct call of a static function (S1's M1) |
| `kl_http_conn_carry_mark` (http_server_core.c:640) | `c->carry_due`, server via `kl_http_server_of_conn` | `s->carry_due_count++` (shared server object) | — | schedules the carry pass | an import with an untracked-write footprint (new premise class) |

**S5** needs all five. Frame enter and leave are what distinguish it: `on_error` runs with the driving-frame
authority, and a faithful contract would have to say what the provider may do with it. That is route-handler and
lifecycle semantics, so deferral stands.

## 9. Qualification record

**Focused qualification** at each site boundary. Every run is on frozen sources: source and binary SHA-256 recorded
before and after, 0 changes, and the compiled Lean model byte-identical to its sources.

| Run | Production | Synthetic dispatch-source | Correspondence controls | Dispatch graphs | Non-vacuity | Wall clock |
|---|---|---|---|---|---|---|
| S4 | 31/31 | 52/52 | 16/16 | 31/31 | holds | 28 min |
| S2 (S4 rerun as regression) | 34/34, S4 31/31 | 65/65 | 18/18 | 31/31 | holds | 34 min |

**Runs that do not count**, recorded separately:
- the first S4 two-route run: the Lean model was edited during it, and the driver refused the stale model;
- the first S4 synthetic run: stopped for the same reason;
- one S4 focused run: the traces of the two checkers differed in check order;
- the first S2 focused run: a harness bug in counting footprints, and a shell quoting error that skipped both
  production harnesses.

**Trace-order fix.** The order differences were:
- Python always recorded the value-formal check;
- native recorded two checks per embedded member;
- native lacked the per-access layout check.

None changed a verdict. Trace identity on an E2 caller and an S2 caller (and its corruption) is now a permanent
check.

**Axiom audit** of the final model:
- 580 theorems audited; all 577 audited at E1 and all 571 audited before the milestone keep their axiom sets.
- New: `load_store_disjoint` and `load_storeAll_disjoint` (`propext`, `Quot.sound`) and `load_store_overlap` (none).
- No `sorryAx`. No new `Classical.choice`: the historical theorems that use it are unchanged.
- Kernel witnesses `w_entry_*` (`propext`), `w_e2_s4` (`propext`, `Quot.sound`) and `w_e2_overlap` (none).

**Release-tier regression** over the combined milestone: 114/114 passed, with fingerprints unchanged (§11).

## 10. Metrics (directive §8)

**How to read it:**
- Wall clock is from milestone start, on a machine heavily loaded by other workloads (load 10–185), so it bounds
  effort from above.
- Lines are changed lines (added plus removed) in the named component.

| | E1 | E2 | S2 capabilities | Total |
|---|---|---|---|---|
| Wall clock | 3.1 h | 0.5 h to S4 on both routes | 0.15 h to S2 on both routes | |
| Lowering | — | 174 | 119 | 293 |
| Native correspondence | — | 273 (incl. premise rows) | 100 | 373 |
| Python correspondence | — | 171 | 90 | 261 |
| Normalizers and premise text (both routes) | — | ~110 | ~90 | ~200 |
| Kernel (native) | 32 | — | — | 32 |
| Lean model and proofs | 201 | 54 (`MemberWrites`) | 0 | 255 |
| Witnesses and non-vacuity | ~60 | 18 | 0 | ~78 |
| Tests and harnesses (new) | 26 (graph cases) | 12 fixtures, header, S4 harness | 10 fixtures, S2 harness | 877 lines new |

**Per site (marginal):**

| Site | Reused unchanged | New annotations and contracts | New executable semantics | New proofs | New trusted premises | Qualification effort | Verification runtime |
|---|---|---|---|---|---|---|---|
| S4 (implementation measured only together with E2) | L3a–L3d, closed chain, buf_on_error's L1 receipt | 1 contract row: path, 2 writes, 1 value formal | none in kernel or Lean (E2 emits no operation) | `w_e2_s4` | 2 × W0 | 1 harness (8 controls); focused run 28 min | native 1.5 s, reference ~15 s |
| S2 | all of S4's, plus E1 and E2 | 1 contract row: path, 2 reads, 1 write, 1 import | none (existing `edges`) | none | 1 × W0, 1 × C0 (imported contract) | 1 harness (8 controls); focused run 34 min | native 1.2 s, reference ~15 s |
| S1 | — | — | needs M1–M3 | — | — | stopped | — |

**One-time and marginal costs:**
- **One-time:** E1 (3.1 h; the summary representation, the admission conjunct, eight restated theorems, witnesses),
  E2 (the embedded step, writes and footprints in three implementations, plus the `MemberWrites` lemma), the S2
  capabilities, the B1 fix and the trace-order alignment.
- **Marginal per site, once these exist:** one contract row and one harness with production controls. Neither site
  needed new kernel or Lean semantics.
- **What was measured.** Implementation effort and qualification effort are separate measurements:
  - **E2 + S4 implementation: 0.5 h combined.** This is not S4's marginal adoption cost. Most of it built E2 (the
    embedded step, writes, footprints in three implementations, the `MemberWrites` lemma). S4's own share (one
    contract row, one harness) was not timed separately.
  - **S2 implementation: 0.15 h**, including its new capabilities (reads, the import, unmodelled conditions).
  - **Qualification: 1.1 h at the S4 boundary and 1.1 h at the S2 boundary**, including the invalidated runs.
    Focused runs take 28 and 34 min.
- **Against the proposal's 0.5 × `on_body` estimate.** No pure marginal per-site cost was measured. The next site
  that needs no new capability will be the first clean marginal measurement.

**Not promoted:** F7 (only two more sites, each under explicit premises) and C1–C3 (no lifecycle evidence was
produced).

## 11. Release-tier regression

One complete immutable release-tier run over the combined milestone (`ci/release-pinned.sh`, macOS arm64), using
Lean 4.19.0 and LLVM 22.1.8, with the 60 s replay limit retained.

- **Snapshot.** The working tree, including this milestone's untracked files, on base `5f5c929`; manifest SHA-256
  `22acdd6e…`. The working tree's state was recorded before the run and was identical after it.
- **Pins.** Keel `10fad33`, keel-alignment `ee63966`, bitnet `ab9e8e8` and otto `ad177d2`. Each was cloned afresh
  and found clean, at its pin and with the pinned tree, both before and after.
- **Result.**
  - Build rc 0. Release rc 0.
  - **114 passed, 0 failed, 0 blocked**: the 112 previous checks, plus `platform/production-keel-body-error`
    and `platform/production-keel-body-complete`.
- **Immutability.** The artifact and source fingerprints were unchanged after qualification (`artifacts-final` rc 0,
  `source-final` rc 0), and the snapshot manifest re-check passed (`manifest-final` rc 0).
- **Wall clock.** 13,103 s (3.6 h).
- **Where the artifacts are.** They were kept in the job's scratch directory (`release-milestone/results`:
  `report.json`, `qualification.log`, `manifest.sha256`, `steps.txt`), which is not durable. Rerun the script to
  regenerate them.

## 12. E2 closure review (milestone acceptance §1)

**The question.** A declared member write emits no operation in the resource graph. Could omitting it preserve an
unjustified fact? No executable soundness gap was found.

**Written members do not participate in retained symbolic facts.**
- Facts and symbols concern only the receiver R's modeled members and its child.
- A write's object is a path object at a level below the path's length, never R. Both normalizers enforce
  `level < len(steps)`, and the write's object identity comes from the path itself (`pathLevel` /
  `path_level`), never from the expression's spelling.
- The lowering emits no load of a path object's integer member. The only path-object loads are path-member
  pointer loads, and those members are disjoint from every write.
- Separation from R, R's child and every other object the path reaches is premise W0.

**Subsequent reads cannot reuse stale pre-write values.**
- No path-object integer member is ever loaded as a modeled value.
- S2's declared reads lower to no operation: their values are unconstrained and appear only in an unmodelled
  condition, which is taken both ways.
- So no value of a written member, from before or after the write, is available for a fact to depend on.

**Every omitted write is covered by both correspondence checkers.**
- Each checker admits a write only as a declared write: a declared member of the declared-level path object, with
  a literal or a value formal as the value.
- Each independently counts every assignment to a path object among the admitted path uses. Any undeclared
  assignment to a path object breaks that count ("access path used other than by its admitted reads").
- The closure probe (`ci/evidence/l3-completion-2026-12-15/closure/`) gives both checkers the accepted graph of the
  E2 caller with 14 source variants, line numbers preserved. The Python checker runs without the lowering.
  - The two legal sources are accepted with identical traces.
  - Each of the 12 illegal variants is refused by both checkers with the same reason and an identical trace:
    undeclared member, write through a pointer, write through an alias, nested in a condition, nested in a value,
    the path member, a non-literal value, compound, increment, comma, inside a dispatch argument, and an
    undeclared write after the dispatch.

**Intermediate access-path objects remain valid.**
- Writes do not free, move or retype any object.
- Each level's path member is disjoint from the writes at that level (checked) and premised stable (the P rows).
- Objects at other levels are other objects, covered by W0's separation.

**Configured footprints are disjoint from the protected path storage.**
- The disjointness is checked in all three implementations from the configured layout: Clang's record layout in
  the lowering and the native checker, separate `offsetof`/`sizeof` probes in the Python checker.
- Both routes report the footprints and the harnesses require them to agree.
- Unions, packed records and bit-fields are refused.
- The Lean lemma `load_storeAll_disjoint` shows the test preserves the path member's bytes, and
  `load_store_overlap` shows the test is necessary.

**W0 covers writability and separation from R and its child.** Its text: "the object … designates is writable at
member *m* during the call, and that member's bytes lie outside R, R's owned child and every other object the path
reaches; a trusted caller premise, not established here."

**Accepted as premises:**
- **W0** is accepted as an explicit trusted premise.
- **C0** (`kl_http_conn_resumed_this_iteration`, read-only) is accepted as authorized. Its implementation is not
  verified.

## 13. Evidence archive

`ci/evidence/l3-completion-2026-12-15/` holds the original records, copied from the runs and not regenerated:
- **the release run (114/114):** the report, the qualification log, per-check results, the snapshot manifest,
  fingerprints, toolchain identities, external pins and integrity, and step results;
- **both counted focused runs**;
- **every failed or invalidated run that left records**;
- **the closure probe**;
- **the axiom audits.**

Compiled binaries are not archived. The working tree's executable and test files are byte-identical to the
release snapshot's manifest; only this document changed afterwards, and the archive is new.

## 14. After acceptance: check 115

- **Registration.** The closure probe of §12 is registered as `platform/e2-correspondence` and runs both checkers
  independently. The release inventory is 115.
- **Qualification.** It was qualified separately: 14/14 standalone, and 1 passed through the runner, with a
  negative control. The complete release-tier evidence remains 114/114 (§11), and no complete release was repeated
  for this registration.
- **Records:** `ci/evidence/l3-completion-2026-12-15/check-115/`.
- **Freeze.** E1 and E2 semantics are frozen.

