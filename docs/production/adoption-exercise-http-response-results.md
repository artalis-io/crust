# Generality exercise results: Keel http_response.c (52 functions)

Registration `2219098`, executed on 2026-12-20 against the frozen verifier `e573b58`. Machine-readable results are in
`tests/ownership_adoption/generality/results.json`. Every attempt's contracts, both routes' complete outputs and the
timeline are in `tests/ownership_adoption/generality/attempts/`. The durable archive, with its manifest, is
`~/.local/share/crust/evidence/generality-http-response-2026-12-20/`.

## 1. Outcome

## **0 / 52 verified**

**0 of 52 registered functions verified. All 52 were attempted, and all 52 are X-cap. Every refusal is an *admission* refusal: no function reached lowering, ownership analysis or Lean replay, so no resource verification failed. The result measures admission reach, not the soundness or completeness of the resource semantics.**

| Basis | V-R | V-T | V-C | X-cap | X-contract | X-defect | N-A |
|---|---|---|---|---|---|---|---|
| Registered population (52) | 0 | 0 | 0 | 52 | 0 | 0 | 0 |
| Attempted population (52) | 0 | 0 | 0 | 52 | 0 | 0 | — |
| R, resource lifecycle (6) | 0 | 0 | 0 | 6 | 0 | 0 | 0 |
| S, record state (22) | 0 | 0 | 0 | 22 | 0 | 0 | 0 |
| P, pure helpers (8) | 0 | 0 | 0 | 8 | 0 | 0 | 0 |
| I, transport (16) | 0 | 0 | 0 | 16 | 0 | 0 | 0 |

- **No partial results.** No weaker property was verified for any function.
- **No verifier defect.** Every refusal was fail-closed. Each record-form function's one revision named a deliberately false `first_member` (a member not at offset 0). An acceptance there would have been unsound. **All 36 revisions were refused by both routes.**
- **The routes agree on the refusal reason for 51 of 52 functions.** For `chunk_framed_len` they refuse at different stages:
  - the native route rejects the contract form first, before parsing the unit (`no allocator-instance, factory or consumed-record provider contract ... (outside the native configured route)`);
  - the reference route parses the unit first and rejects at admission (`CR851: adjusted or variably modified parameter`, the adjusted `char hdr[24]` parameter).

  Both refuse. The difference is the order of the two routes' checks, not a disagreement on admissibility. The same admission gate later blocks `stream_try_writev` and `stream_admit` in both routes, because `chunk_framed_len` is a callee in their unit.
- **Stopping rule reached: population complete.** The run used about 10 minutes of engineering and orchestration wall-clock and 3.7 minutes of machine time, far inside the 24-hour engineering budget.

Classification note: these refusals are X-cap, not X-contract. Each registered property is a property the verifier family is designed to state (ownership, record writes, bounds). What blocks it is a missing admission or contract form for this code's shape.

## 2. Why: the refusal distribution

Every function stops at one of two first gates, both before any ownership analysis:

| First gate | Functions | R | S | P | I |
|---|---|---|---|---|---|
| **B1: record shape.** The borrowed or consumed-record entry form requires the receiver formal to be a pointer to the container's embedded first member at offset 0 (the container-of projection, as in `KlHttpBufReader.base`). `KlHttpResponse *` is the container itself, with no embedded interface struct. Verbatim: `unsupported borrowed-receiver entry contract` | **36** | 5 | 21 | 1 | 9 |
| **B5: no standalone form, or native route scope.** The native route admits only record providers, factories and allocator-instance callers (`... outside the native configured route`). The reference route's other forms (the closed scalar form: an int return with only allocator-descriptor formals; the exclusive method: `static`, (handle, int)) do not fit pure helpers with scalar or buffer formals, transport functions, an external setter, or caller-storage initialization (`CR851: contract declaration binding failed`) | **16** | 1 | 1 | 7 | 7 |

**Gates behind B1, reconciled.** Of the 36 record-form (B1) functions, **35** used their one revision as the deliberately false `first_member` diagnostic, and those 35 revisions establish the next gate below (9 + 13 + 7 + 3 + 3 = 35). The 36th, `hdr_append` (attempt 1), used its revision on the exclusive-method form instead, before the diagnostic procedure was adopted at attempt 6. So no gate behind B1 was established for `hdr_append`; the last row records what its revision did show. 35 + 1 = 36.

Gates behind B1, established by each function's revision. The false `first_member` gets past the field-distinctness check, so the binder reports the next gate:

| Next gate | Functions | Examples |
|---|---|---|
| B1 again: `consumed receiver is not the container's first member` | 9 | `free`, `reset`, `send`, `send_driven`, `end_stream`, `stream_abort`, `stream_fail`, `stream_progress`, `res_head_app_close` |
| B3: provider signature: formals beyond `size`/`byte_source`, or a return other than int/void (`provider signature differs from its contract`) | 13 | `file`, `json`, `error`, `build_iovec`, `enable_drain`, `begin_stream`, `stream_capacity`/`pending` (size_t), `res_provider` (pointer), callbacks/`void *ctx` |
| B2: `const`-qualified receiver (`consumed receiver is not an unqualified record pointer`) | 7 | `stream_begun`, `stream_open`, `stream_can_begin`, `res_has_wire`, `res_connection_header`, `res_close_notice`, `stream_room_for` |
| B4: `byte_source` use outside the admitted forms (null test, `strlen`) | 3 | `header`, `body_borrow`, `body_copy` |
| B6: admission: an adjusted array parameter (`char hdr[24]`, reached through `chunk_framed_len`), or an array bound not an explicit literal | 3 | `stream_writev`, `stream_try_writev`, `stream_admit` |
| The exclusive-method form for `hdr_append` (`CR851`; native out of scope) | 1 | `hdr_append` |

**Deeper blockers.** These were identified by reading the source, not established by the verifier:
- more than one owned child (`hdr_buf`, `body_owned`, the drain);
- file-descriptor resources (`reset`, `free`, `file`);
- transport callees: socket provider, TLS `write` through a function pointer, drain, completion seam;
- callbacks and sink operations through function pointers;
- output buffers written through `char *` formals;
- struct returns.

## 3. Potential recoveries (overlapping; none implemented)

No single capability recovers a function by itself. The table counts functions that would get past the gate the verifier established. It does not count functions that would verify.

| Missing capability | Functions past its gate | Also needed before verification |
|---|---|---|
| **C1: a direct-container borrowed-record entry** (a receiver that is the record itself, with no embedded first member) | 36 (all of B1) | for 9 of them no further verifier-established gate (see below), but source-evident blockers for all 9; for the rest C2–C5 |
| **C2: a `const` receiver as a shared loan** | 7 | C1 |
| **C3: wider provider signatures** (int, uint64, callback and `void *` formals; size_t, pointer and enum returns) | 13 | C1 |
| **C4: `byte_source` null tests and `strlen` bounds** | 3 | C1, C3 for some |
| **C5: admission of adjusted array parameters and macro-constant array bounds** | 3 | C1 |
| **C6: a native standalone form for pure functions** (scalar formals, output buffers, struct returns) | 7 P plus `status` | output-buffer bounds |
| **C7: transport contracts** (socket provider, TLS, drain, completion seam) | 7 I as first gate; most of the 9 I in B1 at depth | C1, C3, function-pointer calls |
| **C8: more than one owned child, and descriptor resources** | R: `reset`, `free`, `body_copy` (at depth) | C1 |

**The highest-leverage item is C1.** `hdr_append` has the same source shape as the already verified `buf_on_data` (append with `kl_realloc` growth into an owned buffer bounded by a capacity field). It fails at its first gate because its record is passed directly rather than through an embedded interface struct.

**The 16 functions with no further verifier-established gate.** Every B1 function's next gate is in the table above. For 9 of them that gate is B1 again (`consumed receiver is not the container's first member`), which is C1 itself. For 7 it is B2 (the `const` receiver), which is C2. The binder stopped at those gates, so **no later gate was established for these 9 + 7 = 16**. Saying they have no further *established* gate is a statement about what the frozen verifier reached. It is not a claim that C1 and C2 would admit or verify them. From the source, 13 of the 16 have known further blockers:

| Function | Source-evident further blockers |
|---|---|
| `reset`, `free` | several owned children (`hdr_buf`, `body_owned`, the drain); file-descriptor close (`kl_plat_file_close`); `kl_drain_free`; a whole-record `memset` (C8, C7) |
| `send`, `send_driven`, `end_stream` | transport and completion-seam callees (C7) |
| `stream_abort`, `stream_fail`, `stream_progress` | calls through sink and callback function pointers |
| `res_has_wire` | external call `kl_handle_valid` |
| `res_connection_header` | a loop over `hdr_buf` with an external `kl_ascii_strncasecmp` |
| `res_close_notice`, `res_head_app_close` | `res_connection_header` as an unverified callee |
| `stream_room_for` | unverified callees `stream_capacity` and `stream_pending` (size_t returns, C3) |

Only `kl_http_response_stream_begun`, `kl_http_response_stream_open` and `kl_http_response_stream_can_begin` have no further blocker evident from the source. They read members only; the latter two also test the receiver for null. Their registered properties are **trivial** (V-T class). So C1 and C2 would at best yield trivial verification first. Meaningful resource verification on this population needs C1 plus at least the capabilities `hdr_append` exercises (see the direct-container proposal).

## 4. Adoption economics

| Measure | Value |
|---|---|
| Functions attempted / verified | 52 / 0 |
| Contracts written | 52 preparation and 36 revision contracts (normalized size: median 920 bytes, mostly the reused allocator primitive rows) |
| Reused provider contracts | 0 (no callee reached application) |
| Trusted premises | 0 new, 0 reused (no judgment was reached) |
| Native verification runtime | 41.0 s total over 88 runs (median 1.0 s per function) |
| Reference runtime | 182.9 s total (median 4.0 s per function); Lean was never reached |
| Engineering effort | setup (schema study, runner, the frozen build) before the first attempt; then about 10 minutes of wall-clock for all 52 attempts. Diagnosis was dominated by attempts 1–3 and 6 (reading the binder and correspondence code). After that each refusal was recognized immediately |
| Qualification machine time | none: no successful receipt to qualify |

**Effort caveat:** these minutes are an automated agent's, and they are not comparable to human engineering hours. The meaningful figure is that refusal was cheap and immediate: every function was classified within seconds of a run.

## 5. Interpretation and recommended priorities

- **What this measures.** CRust's verified production surface so far was built around one pattern: records reached through an embedded interface at offset 0, plus allocator primitives. A neighbouring Keel subsystem written in the ordinary "struct passed by pointer" style is entirely outside it. Generality on unselected code is currently **zero for this subsystem**, and the cause is concentrated in admission and contract forms, not in the resource semantics.
- **Limits.** This result is for one subsystem, one configuration and one verifier revision. It is not representative of all C11 programs. It does show that results on the earlier, targeted population do not transfer to untargeted code.
- **Recommended order** (each a separate, reviewed increment; none started):
  1. **C1 + C2: direct-container borrowed records, with `const` as a shared loan.** This is the dominant gate (36 functions); see `direct-container-proposal.md`. By itself it is expected to yield trivial verification only (see 3). Re-run this registered population, unchanged, as the measure.
  2. **C3: wider provider signatures,** together with C4 and C5 (small admission items).
  3. **C8: multiple owned children,** which is needed for the R category's `reset`, `free` and `body_copy`.
  4. **C6 and C7: pure-function and transport contracts.** These are larger and mostly yield trivial or trust-heavy results. They should wait until the record path shows meaningful resource verification on this population.
- **Measurement rule for any future increment:** re-run the same 52 registered functions with the same properties, and report movement past each gate separately from verification.
