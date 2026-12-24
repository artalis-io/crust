# Proposed second generality exercise — WebSocket server

**Registered 24 December 2026.** The [unchanged population](registration.json) and [property review](properties.md) retain their original identities. The old attempt field is a stable source-order row number. Use the [balanced schedule](schedule.json) for execution. This protocol supersedes the [review draft](reviewed/README.md). No WebSocket verifier attempt preceded registration.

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

## Two tracks

A uses the stated property, its original domain and only applicable original evidence above. Do not silently add receiver or buffer invariants. B retains the identical property and all input arms. Only these additional caller obligations are allowed. Each applies to an existing live object, never to the null arm.

* B1 — The caller lends exclusive mutation access to a complete naturally aligned server record for this invocation, with its identity retained. Shared readers can instead borrow with no interfering writes.
* B2 — The allocator descriptor and its operations and context remain live, valid and unchanged for the loan.
* B3 — The message buffer may be absent. A present buffer is the unique live child of that descriptor at its recorded requested capacity. No additional child, hidden ownership or allocation of the receiver is inferred.
* B4 — The message length and capacity are initialized, length does not exceed capacity, and the logical prefix is initialized. No byte equality is assumed.
* B5 — On an arm that actually reads a nonempty supplied payload, its count-sized region remains readable and initialized during the call.
* B6 — On those same arms the source is disjoint from the full receiver and current owned child.
* B7 — No interfering writer changes that source during the loan.

The schedule limits these additions to specific source rows. B1–B4 apply together as the ordinary message-buffer representation invariant of the server handle in websocket_server_internal.h. B5–B7 are separate obligations of the payload supplier. Original entry facts are never charged again. No additional assumption may supply a result, guarantee callee behavior, remove failure, eliminate reallocation, exclude required null or alias behavior, assume a guard outcome or make the property vacuous. Preserve zero-length and invalid-input arms. A contract describing only a restricted subdomain is a diagnostic probe and cannot establish either full track. Mark unavailable conditions as unexpressed. No invented provider summaries or E13 extensions.

Use normal configured native and reference verification on the complete unmodified unit. Encode the strongest honest available contract and compare any receipt against the full external property, including clauses the contract language cannot express. A permission-only probe is not a functional specification. Where a caller premise has no admissible encoding, record that limitation. Never replace a genuinely missing owned member by a dummy field. The fixed L0 and L1 specializations require their exact source shape. No substitution of another function or manually supplied graph.

## Attempt protocol and budgets

Run in schedule order, cycling R, O, S, B, I until a category empties and then skipping exhausted categories. Preserve source order within each category. No result-based reordering. Log A first. A distinct B contract consumes the sole revision. If unchanged, evaluate the same evidence for both tracks, count its cost once and do not claim a separate run. A revision may instead correct a documented annotation, harness or binding error. No third contract. Preserve all unsuccessful commands, inputs, outputs, reasons and timings.

* Use three eight-hour working days as a hard cap of 24 active engineering hours, including preparation, harness work, diagnosis, revisions, review and reporting. Use at most 45 active minutes per function across both tracks, starting with its first preparation. Neither limit overrides the other. Stop at the first limit, preserving unattempted rows. Stop a row when no admissible revision can change its blocker. No time borrowing.
* Record UTC intervals, monotonic route wall time, process CPU, peak RSS, exit status, host load, identifiers, diagnosed stage, attempts and source locations. Measure automated contract generation and classification separately from human or agent labor. Charge shared preparation and diagnosis once in the engineering ledger and explicitly label allocations to rows as estimates. Exclude machine waits, never fabricate individual observed labor times.
* At most 132 route invocations, 198 summed machine hours. Native and reference outer ceilings remain 3600 and 7200 seconds respectively with all tighter internal limits unchanged. No timeout retries. Preserve compiler, pin, artifact and dependency identities.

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

Mark each V or P independently as conditional or discharged. Report V-R separately from V-S and V-T. Count each property once in A-first order, breaking out incremental B-only successes and the A-or-B union. Publish per-category funnels, raw denominator, distribution of first blockers, partial guarantees, burden and engineering costs. No pooling with the first benchmark or corrected and conditional trials.

Stop the row on full verification, an unrecoverable unsupported operation, missing evidence, contradicted property, time limit or exhausted revision. Stop the entire experiment on drift, a genuine or suspected verifier defect, missing integrity evidence, exhausted overall budget or completion. Freeze the reproducer, hashes and both receipts for independent defect review. No fixes or resumed attempts without review.
