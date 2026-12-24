# Proposed second generality exercise — WebSocket server

**Review required before attempt 1.** This is a draft registration. No CRust admission probe, lowering, harness, contract trial or verification run has been made on this population for this exercise. Preparation used only source review, repository history and Clang syntax, dependency and AST inspection. The [registration](registration.json) fixes the reviewed properties and all 33 definitions in source order. The [review table](properties.md) is a readable rendering. Freeze the reviewed documents and hashes before execution. Any later correction gets a separate dated track.

## Sampling and independence

Select the WebSocket server implementation in its entirety. It is a coherent protocol subsystem with one source unit, one state object, real acquisition, growth, buffered output and cleanup, plus pure helpers, record mutations and callbacks. The original population was HTTP response construction. Server framing and reassembly add different control flow and storage obligations. This is independence of target selection, not statistical independence. Both units use Keel, its allocator and some shared HTTP and drain interfaces.

At CRust 98ca598 the tracked tree contained no exact match for http_server_ws.c or any of the 33 function names as whole words. Earlier scoped cohorts already referenced datagram_core.c, pipe_stream.c and websocket_client.c. This search establishes no known prior CRust attempts on these definitions. It cannot rule out private experiments elsewhere. Selection did not depend on CRust verdicts.

Use Keel ee63966dcffc2f9392d22fb4d2d8f1f1cf8a3278 on the registered arm64 macOS configuration, Clang 22.1.8, C11, allocation alignment 8. Count every top-level FunctionDecl in the main file with its own CompoundStmt under this configuration. Exclude declarations without bodies, header definitions and inactive preprocessor branches. Include static helpers, stubs, wrappers, the fallback handler, all callback-dependent code and every hard case. A forward declaration does not count twice. No filtering by supported signatures, function size, runtime reachability or property type. Definition hashes span the first declaration token through the closing brace. Body hashes include both braces. Lines are inclusive. The registration also records the 44 non-system header hashes, including the configured allocation header. Preserve actual SDK and compiler identities, flags and full dependency receipts on each future run.

Recheck identities only with `python3 check_population.py /path/to/clean/configured/keel /path/to/clang`. This reads source and invokes Clang only. No harnesses or production tests are part of this check. A configuration mismatch blocks the experiment.

| Primary property | Count | Examples |
| --- | ---: | --- |
| R — resource or buffer ownership | 6 | Enable and flush drain, upgrade, grow, reassemble, cleanup |
| O — record operation | 6 | Configuration, credentials, delivery, pending query, ping scheduling, route installation |
| S — scalar result | 6 | Defaults, timeout, progress and pending predicates |
| B — byte processing or bounded buffer | 7 | Unmask, framing, close, tokenization and receive |
| I — call and control flow | 8 | Send wrappers, writer, hook installation and fallback |

## Property rules

Each row requires all its stated effects on all finite normal returns and safety of the local reads, writes, arithmetic and lifetime operations required for those effects. Use configured C promotions and unsigned modular semantics. Check access bounds, initialization, lifetime and permissions before each operation. Reject signed overflow. Do not silently add a no-wrap requirement where unsigned arithmetic is intended. Termination, socket delivery, whole-protocol correctness and callback internals are outside scope. A property about a request specifies call count, arguments and ordering at the call boundary. An effect on storage or ownership requires evidence of the effect even when delegated. No hidden callee postconditions.

The review column gives the source basis or remaining proof obligation. It supplies no trusted fact. In particular:

* Grow performs at most one resize and writes the new pointer and capacity only after success. This failure property differs from the original HTTP growth loop. Unsigned doubling happens before the final limit check. Do not register unconditional wrap freedom.
* A handshake can write its response before allocation. Rejecting invalid headers does not establish full key validity. A return of CLOSED after leftover processing does not prove that no object was installed.
* A zero return from a queued send does not establish peer receipt. The auto-ping result counts a send attempt. A negative timeout can pass through the scalar helper. The progress sum can wrap.
* Receive and cleanup retain the hard obligations. Control payload bounds require parser evidence, and drain disposal and callbacks require real effect and lifetime evidence. Record missing support as a blocker. Do not assume it or implement new lifecycle or dispatch semantics.

These distinctions exclude stronger desired claims from scoring. If another property proves inconsistent with source, preserve the original entry and record the precise path or witness separately. Do not repair it during the exercise.

## Allowed evidence

Use exactly the frozen executable baseline 98ca598c5811f1749af62ce868cde967c8d180dc, its model, flags and existing route limits. Use external contracts, non-mutating companion annotations, already qualified provider bindings and read-only harnesses that call the unmodified definitions. A wrapper alone earns no target credit. No changes to Keel, includes, macros, verifier, operation subsets, graph, acceptance, exploration limits or correspondence checkers. No pre-normalized bypasses.

Allow only existing expressible classes for the following facts where applicable. Log each row with its origin, owner, scope, conditional arm and evidence or remaining caller obligation.

1. Configured type and layout, valid lifetime, alignment, initialized reads, writable or exclusive borrowed state, stable descriptor identity, separation and non-interference. Apply them only on accessed arms. Keep every explicitly tested null, empty, failure, closing and would-block arm.
2. Actual caller-owned array extents and initialized slices, the entry lengths and requested extents, valid pointer differences, stable read-only input and no harmful overlap. Use only bounds inherent in the API, a cited established entry invariant or an explicit row restriction. The four-byte mask and the unmask bound are examples. No premise may remove a difficult branch.
3. Existing allocator-instance contracts including NULL/zero acquisition where applicable, sized release and explicit external R5. No allocator origin for an ordinary root. Never derive contents from initialization or lifetime from a numerical address.
4. Qualified source-bound providers with compatible contracts, existing modeled library operations and justified configured platform facts. An external return code may remain arbitrary where only forwarding is required. No fabricated parser summaries, route insertion, callback purity, socket delivery, reentrancy protection or success assumptions. Do not add E13 assertions for arbitrary fields. Preserve undischarged caller obligations as conditional.

## Attempt protocol and budgets

After approval, lock the registration and verifier identities and attempt 1 through 33 once in declaration order. Start each row from its registered property. Record the initial contract, both commands, raw outputs and elapsed time before editing. Permit one revision only for a documented contract, annotation, provider-binding or harness error. Preserve both attempts. No trial selection, alternate properties, capability work or out-of-order provider attempts. Dependencies unavailable at the row's turn remain blockers.

* Limit active engineering to 25 minutes for preparation and initial diagnosis plus 10 minutes for the single revision per row. Budget 19 h 15 min maximum active time across 33 rows plus 60 minutes for shared setup. No borrowing between rows. Account for all additional reporting time separately.
* Limit each attempt to one native and one reference invocation. Retain the frozen 3,600 s native and 7,200 s reference outer ceilings and every tighter internal limit, including 60 s checks where defined. At most 132 route invocations, 198 summed machine wall hours. No retries for timeouts. Never raise limits.
* Log UTC start/end, monotonic wall seconds, user/system CPU and peak RSS for each invocation, tool and model identities, host load, exit code, stage, first diagnostic and matching source location. Separate preparation, annotations, harness, diagnosis, revision, review, waiting and shared build costs. Measure changed lines and premise counts by class, reused versus newly written bindings and receipt hashes. Preserve failed attempts. Report totals, median and p90 per attempted function and per full success when defined.

## Scoring and stop rules

Keep the denominator 33 even if blocked. Record form, receiver when applicable, signature, layout when applicable, lowering, resource verification and full-property verification independently on both routes. Record N/A explicitly. A shared gate requires both applicable routes. Diagnostic disagreement is separate from verdict disagreement. No success from one route alone, a vacuous entry set, successful parsing or graph production.

| Code | Decision |
| --- | --- |
| V-R | Complete registered property with meaningful lifetime, ownership or content-transition proof |
| V-S | Complete nontrivial scalar, byte, control or record property without such a resource transition |
| V-T | Complete trivial or forwarding result, reported separately |
| P | A strict subset proved. State exactly what is missing. No full-property credit |
| X-cap | Unsupported form, admission, lowering or verification capability |
| X-dep | Missing qualified callee, binding or premise evidence |
| X-proof | Both routes run but the intended obligation is unproved |
| X-source | Source contradicts the registered property. Preserve evidence and keep the original |
| X-budget / X-env | Budget exhausted or infrastructure blocked |
| HOLD | Suspected verifier defect or irreconcilable verdict, graph, premise or receipt disagreement |
| N | Not attempted when the exercise stops |

Mark each V or P independently as conditional or discharged. Report V-R separately from V-S and V-T. Publish per-category funnels, raw denominator, distribution of first blockers, partial guarantees, burden and engineering costs. No pooling with the first benchmark or corrected and conditional trials.

Stop the row on full verification, an unrecoverable unsupported operation, missing evidence, contradicted property, time limit or exhausted revision. Stop the entire experiment on drift, a genuine or suspected verifier defect, missing integrity evidence, exhausted overall budget or completion. Freeze the reproducer, hashes and both receipts for independent defect review. No fixes or resumed attempts without review.
