# Composable contracts after B2

Review proposal only. The [qualified B2 tree](https://github.com/artalis-io/crust/commit/45f91e53bd61647a3eeff80c4bc773b37a91a16d) and Keel ee63966dcffc2f9392d22fb4d2d8f1f1cf8a3278 are the baselines. No new proof or verification attempt is claimed here.

## Production ledger and equivalence

| Population | Recorded result | Interpretation |
|---|---:|---|
| HTTP original | 0/52 | Includes the original H6 failure property |
| WebSocket original submissions | 0/33 | Unchanged historical exercise |
| WebSocket with B2 encodings | 3/33 | Track A under original access obligations, zero incremental B and zero partial |
| H13, H33, H50 | 3/3 conditional | E13 remains open |
| H6 corrected property | 1/1 conditional | Resource loop, no rollback claim |

The [three equivalence records](b2-equivalence.json) join [04a19e5](../../tests/ownership_adoption/websocket-server/README.md) to the [paired release receipts](../../ci/evidence/components-2026-12-25/release/components). Each records source and property identities, ordered premise correspondence, graph, contract and both receipt hashes. The comparison is to the intended specification. An unsuccessful legacy submission established no postcondition to compare. The protocol freezes 98ca598 for the historical experiment. This later measurement changes verifier and encoding only.

| Row | Selected field and configured result | Zero arm | Nonzero arm | Frame |
|---|---|---:|---|---|
| W2 ws_max_message | max_message_size, unsigned 64 | 1048576 | original value | unchanged configuration |
| W3 ws_max_frame | max_frame_size, unsigned 64 | 65536 | original value | unchanged configuration |
| W4 ws_close_timeout | close_timeout_ms, signed 32 | 5000 | original value including negatives | unchanged configuration |

For each row the registered sentence reconstructed from the contract field, fallback and frame matches the scheduled property digest. Both routes bind the same contract bytes and graph to the registered unit. The domain includes every representable field value. The condition reads the member unconditionally. Therefore the original allowed-evidence rule 1 requires a readable object on every invocation. Parameter zero carries shared access, lifetime covers the complete non-null object, alignment follows the configured layout, stability excludes interfering writes between reads, compatible permissions permit the loan and the named initialized cell supplies a valid typed read. These six items instantiate the original access rules without excluding any tested arm. No claim concerns initialization of other cells. No additional B class is scheduled or used. No caller discharge is proved.

In [Components.integrated](../../formal/lean/Components.lean), instantiate the present cell with v. Zero gives the representable default and nonzero returns v. The two cases exhaust the domain. Both finish the loan with the original permission store. Source correspondence limits effects to reads, so the complete configuration retains its identity and contents. The runtime guards and physical source binding remain separate from this Lean statement. This equivalence review combines checked identities and a manual domain argument.

## Architecture and cost

One permission row carries a named root, mode, empty ownership projection, access guards, optional typed field, read set, result relation and frame. The native and reference normalizers check compatibility separately. One native lowerer and one proof family serve all three readers. Each additional matching reader costs one contract, binding and review of its field, layout, fallback and premises, plus paired qualification. Zero function-specific implementation changes or lemmas were required. The three release pairs used about 20 seconds in total. Individual engineering time was not recorded. The [B2 report](composable-contracts.md) contains timings and controls.

Total code grew. Legacy entry parsing, scalar signature checks, receipt production and provider argument mapping still have overlapping implementations. Consolidate ordinal/type validation and diagnostic vocabulary within each route first, guarded by historical acceptance, refusal and exact receipt comparisons. Later adapt legacy rows to component views while retaining their wire formats. Keep independent source reconstruction, proof replay and provider provenance checks independent. A common unchecked translator would lose a corruption control.

## Population review

The [85-row matrix](contract-capabilities-b2.csv) preserves the old source columns and verbatim properties. The contract, diagnostic and type review columns describe historical submissions. The last four columns give the furthest common B2 stage, proposed role work, forwarding shortlist and remaining property obligation. Empty shortlist cells carry no estimate. Source identities and all 85 property strings were checked against both registers. Stages come from the [B2 replay](../../ci/evidence/components-2026-12-25/B2/measurement.json), using HTTP signature as the existing inferred layout count and the best paired WS track. These are mutually exclusive stopping points.

| Population | Before form | Form only | Through receiver | Through layout | Full A |
|---|---:|---:|---:|---:|---:|
| HTTP |16|0|19|17|0|
| WS |18|8|0|4|3|

No other function reached resource checking. The expression, control, memory, call and property columns record independent source demands. Some operations already have a translation in another context. A demand alone does not establish a second executable rejection.

* B3 role review covers 17 signatures. Four stop before form (H10, W27, W30, W32), five at form (W7, W10–13), five at receiver (H14–17, H40), three already through layout (H37, W8, W18). Thus at most 14 in this shortlist could newly reach signature and only four could newly acquire a form. Receiver, effect and layout checks can still refuse them. Forecast zero full recoveries from binding alone. H10 needs an exclusive scalar store proof, H14 needs retention rights, H40 needs callback order and W27 needs a nested pointer read and comparison.
* B4 reviews six wrappers, five overlapping B3. The union is 18. Four already have a form, two lack one. No independent signature credit is attributed to forwarding. W24 is the first plausible full recovery with a checked read-only provider and bounded path support. W7 and W11–13 provide four more call-boundary candidates conditional on provider evidence. W32 needs literal-region and void-call support and is deferred. Base forecast zero additional HTTP and zero to one WS verification. The four further candidates are dependencies to investigate, not projected passes.
* Excluded examples illustrate the boundary. W26 needs a nested guard, embedded string length and a mutating close provider. H46/H48 construct a local vector whose storage and lifetime must survive the call. H37 combines two queries and guarded subtraction. H6 retains a contradicted original postcondition. A direct syntactic call alone cannot recover any of these.

## Proposed B3 gate

Extend only the bounded projection. Preserve loan1 and legacy decoders unchanged. Use a distinct version with a total ordinal-indexed vector of configured parameter types, roles, dependent count ordinals and optional receiver. Permit one borrowed root at any ordinal, exact i32, size and configured unsigned 64 inputs, pass-through pointers and unused parameters. A byte pointer may be paired to a size ordinal for guarded forwarding only. Preserve nominal C types, pointer depth, qualifiers, rank and width even where machine representations coincide. Opaque pointers permit identity transport only. No implied dereference, retention, no-alias or null exclusion. A role describing an output alone grants no write.

Reject gaps, duplicate bindings, unsafe casts, wrong count types, conflicting permission uses, volatile or atomic loads, varargs, unbound parameters, extra effects and noncanonical graphs. Use declaration identity through both parses. A nullable receiver starts with a null alternative carrying no loan and a live alternative carrying only checked permissions. Preserve a live receiver with an absent member as a distinct case. Guard evaluation follows C short circuit, with initialized reads and region obligations only on paths that use them. A zero length may accompany a null pointer. Restrict expressions to pure null, zero and typed literal comparisons with checked promotions and conversions. No invented initialized fields.

Proposed Lean extensions beside Components.Graph, valid, wire, decode and run are Role, Binding, bindArgs, validRoles and guardEval. Require proofs that every accepted vector is total and type preserving, actual identities and region lengths agree, an unused argument grants no rights, and each concrete evaluation reaches a covered guard arm with exactly its permitted reads. Prove the old subcase by reduction to enter, noEscalation, leave, selected and integrated. A nested loan requires an additional source-bound proof of live path, initialized pointer value, layout, alignment, authorized reborrow and frame restoration. Stop if that requires a new trusted premise. No general nested memory model.

## Proposed B4 gate

Allow pure guards followed by either a literal return without a call or exactly one statically resolved tail call with identity result forwarding. Require an acyclic qualified provider binding. Bind declaration, linkage, configured definition, dependencies, contract, graph, receipt, model, target and actual arguments. Check substitutions by ordinal, including literal opcode and pointer identity. Each provider premise must be proved on that arm, inherited within the row's permitted domain with provenance, or refused. Unresolved assumptions are never silently consumed. Check the caller frame outside the callee footprint and discharge all reborrows. No propagation of stale field facts across mutation.

The proposed Forward graph contains guard, arm, target pin, ordered actuals, typed result link and frame. Define instantiate, compatibleFrame and forwardRun. Prove that accepted rejection paths emit zero requests, keep the frame and return the specified literal. For every applicable concrete normal provider outcome on the call arm, prove coverage by a successor with exactly one request, equal converted arguments, identical typed return and unchanged state outside justified effects. Use a one-event observation local to the wrapper. A provider returning either of two integers cannot justify replacing its actual return by an independent choice from that set. Bind a fresh immutable result witness to that invocation. Do not equate return-code agreement with a storage guarantee.

ResourceCFG.summaryOf requires entryRecord and integerRecord. Its entry keys track child state. nullableSummaryOf adds null-root outcomes. Neither directly summarizes a childless typed selection. Reuse summary_covers, withEntry_complete, application_summary_sound, call_decoded_sound and call_closed_sound only where their hypotheses hold. For nullable targets use callNullable_null_frame, callNullable_null_history and callNullable_closed_sound. For childless providers derive a separate bounded relation from Components.integrated, preserving the actual input cell and result. Prove a decoder-to-application theorem covering both alternatives and all applicable finite normal returns. No old theorem signature needs to change. Retain all depth limits. Never synthesize a descriptor or child to fit the older summary.

## Executable boundaries for review

| Boundary | Native | Reference and formal |
|---|---|---|
| Role admission | Extend normalize in src/frontend/native_route.cpp and the Contract in components.hpp. Validate the complete row before selecting any graph. | Extend src/contracts/function_effects.py normalize and check.py selection independently, including already normalized rows. Reject duplicate or extraneous roles on both routes. |
| Lowering and binding | Extend components.cpp lower and separately corresponds. Reconstruct the configured function, parameter declarations, field paths, casts, branch order, direct callee, actuals and return use from source. Reuse lowering.hpp DirectCallee identity checks. | Extend src/contracts/components.py correspondence, verify and replay with independent AST and layout reconstruction. Check both guard outcomes, skipped reads, invocation multiplicity and offsets. Tie provider profile and token provenance to this translation. |
| Provider pin and premises | Use native_route.cpp classifyCalleePremises with an explicit ordinal and path substitution record and a fresh target lookup. | Reuse dispatch_binding.py bind and classify_callee_premises for admitted legacy rows. Add explicit disposition evidence per new role. Reject any unknown class, arm mismatch or substituted pin. |
| Graph acceptance | Keep kernel.cpp checkLoanGraph unchanged for loan1. Add a bounded decoder and application checker alongside it. Use argumentsAdmitted and dispatchStep only for a valid legacy summary. The former currently handles size and byte_source with extent, separation and non-interference checks. | Add parallel versioned definitions beside Components.lean. Connect both decoders to the proposed proofs. Preserve existing ResourceCFG frameTargets, directTargets and nullableTargets and the compiled-reference path. |

Controls must include unused arguments in different positions, repeated typed inputs, swapped pointer/count, null and empty arms, guard order, negative returns, signedness and truncation, skipped or duplicate calls, changed opcode, stale provider receipt, inherited premise on a null arm, widened write set, output alias, lost result correlation, coordinated source and graph edits, and an unqualified cycle. Require decoded positive witnesses for both receiver alternatives and two different signatures and providers. Run native and reference controls, previous theorem and receipt checks, frozen replays and a release before scoring. Stop on any need for new trust, general pointer traversal or new ownership transitions.

## Production sequence and forecast

The proposed cohort consists of five guarded direct requests in [the pinned unit](https://github.com/artalis-io/keel/blob/ee63966dcffc2f9392d22fb4d2d8f1f1cf8a3278/src/protocols/websocket/http_server_ws.c). Retain the [exact registered wording](../../tests/ownership_adoption/websocket-server/properties.md) and [scheduled premise classes](../../tests/ownership_adoption/websocket-server/schedule.json). The roadmap numbers B3 and B4 do not grant any of the similarly named benchmark premises.

1. W24, lines 730–733. One const connection argument, absent ws or disabled drain returns zero, otherwise exactly one query on the embedded drain with its result unchanged. First qualify kl_drain_pending in src/drain.c independently. Its null arm returns zero and live arm maps buf_len > 0 to 1 or 0. This needs a bounded Boolean comparison result beyond B2's selection and a borrowed path through ws to the embedded drain. Check configured layout and lifetime at each edge. No additional B premises allowed.
2. W7, lines 103–107. Const server record plus an output pointer. Preserve both null exits, untouched output on rejection, exact pointer forwarding and arbitrary delegated result. kl_http_conn_peer_cred in src/protocols/http/http_server.c itself checks the connection provider and calls kl_peer_cred_fd. No opaque assumption of initialization, success or output isolation. Require independently justified output effects before full credit.
3. W11–13, lines 222–239. Mutable server record plus data and count. Reject null receiver, null nonempty data and closing state. Ping also rejects above 125. Preserve null empty data. Require the precise text, binary or ping opcode and one request with unchanged data, length and returned value. W10 can mutate the receiver and reach W9 at line 184. W9 can request a pong through W10 at line 145. The acyclic direct rule cannot close this cycle. Do not equate an observed call with verified W10 behavior or assume recursion harmless. Score a boundary-only result separately if provider effects remain open. No payload assumption on an arm that never reads it.

The three provider definitions have no qualifying receipt identified in the reviewed test inventory. Check provenance first. Use W7 and the send trio as refusal controls when provider closure is unavailable. W32 remains a second-position receiver test for design only. Do not build a special case to obtain a pass.

| Sequential work | Engineering days estimated |
|---|---:|
| B3 bindings, guard proof, paired frontend and controls | 5–8 |
| B4 result linkage, provenance, premise substitution and paired qualification | 7–12 |
| W24 bounded path and predicate proof plus adoption | 3–5 |
| W7 and W11–13 readiness checks, both frozen reruns and reporting | 2–3 |

Total 17–28 engineering days for this scope, excluding provider redesign, any recursive proof and machine time. Budget a half day to one day per new wrapper for contract preparation and diagnosis once compatible provider receipts exist. This is a planning estimate. The previous local release took about 5.1 machine hours. Review after B3 and after the first two independent provider bindings before expanding adoption. Preserve the Keel pin, compiler profile, receipt compatibility, byte mismatch refusal and qualification limits. Automatic byte-identical reproduction remains open.

## Publication record

Four verified GPG signatures under F0F8DBD206844EC1 cover 7f18786 (kernel and model), 7e3d838 (both contract and frontend routes), 25c5e8c (qualification) and 45f91e5 (measurements and evidence). The branch advanced from 3b8f701 by fast-forward. All 20 implementation and 252 evidence hashes matched the published objects. [Linux run 51752114500](https://github.com/artalis-io/crust/actions/runs/51752114500) passed static, kernel, frontend, standalone and formal. The platform/childless-loans production check runs only on Darwin. The [130/130 local qualification](../../ci/evidence/components-2026-12-25/release/report.json) supplies its paired production evidence.
