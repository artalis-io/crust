# Generality assessment: registered production adoption exercise (design for review)

Status: **registered** (approved 2026-12-20). This methodology is fixed for the whole experiment; the machine-readable
registration is `tests/ownership_adoption/generality/registration.json` (each function's identity, source span, body
digest, category, registered property and attempt position). No attempt preceded this registration.

## 1. Purpose and restrictions

**Purpose.** To measure how much existing production C the frozen CRust verifies without new semantics:
- adoption coverage over a population registered beforehand;
- marginal engineering effort and annotation burden;
- trust burden, refusal distribution and runtime.

**Frozen for the whole exercise.** Increment D and all executable resource semantics are frozen. The exercise must not modify any of the following:
- native resource-transition semantics;
- Lean executable resource semantics;
- arithmetic reasoning;
- admission rules;
- source-lowering capabilities;
- correspondence-checker capabilities;
- production C code.

**Permitted:** ordinary contracts (the existing contract schema), annotations, qualified provider bindings and verification harnesses.

**Trust and defects:**
- No opaque trusted premise may be added to raise the success rate. A premise is admissible only of an existing class (section 5), stated explicitly, and justified per function.
- Unsupported functions stay refused and are classified.
- If a genuine verifier defect is found, the exercise **stops**, and the defect is reported separately, not fixed in the experiment.

## 2. Subsystem and selection rationale

**The population: Keel `src/protocols/http/http_response.c`, all of it, every function definition in the translation unit (52).**

**Why this subsystem:**
- **Different, untargeted code.** It is a production subsystem different from the one CRust was developed against. The buffered body reader, the parser dispatch and the connection's body paths were targeted. The response side never was. No function in this unit was chosen, or adapted, to fit CRust.
- **A genuinely mixed population:**
  - pure formatting helpers;
  - record setters and getters;
  - meaningful resource management: an allocator-grown header buffer (`hdr_append` via `kl_realloc`), an owned body copy, a drain buffer, a file descriptor, and init, reset and free;
  - transport-heavy streaming code: writev, TLS, drain coalescing and completion-driven sends.

  So it contains straightforward functions and hard ones, in production proportions.
- **One translation unit, one configuration,** at the existing qualified pin. No re-pin is mixed in: the Keel 4.0 rename stays separate.
- **No selection bias.** The whole unit is registered. 52 is slightly above the 30–50 guideline; registering every function, rather than choosing among them, is how bias is excluded.

**What is not in the population:** functions defined in other units (`kl_drain_*`, the socket and TLS layers, the allocator). These are referenced only as callees: they are bound by qualified provider contracts where they exist, or stated as explicit imported contracts (a trusted class, counted), or else the caller is refused.

## 3. Registration (pinned)

| Item | Value |
|---|---|
| Keel revision | `ee63966dcffc2f9392d22fb4d2d8f1f1cf8a3278` (the existing qualified pin) |
| Unit | `src/protocols/http/http_response.c`, sha256 `d021ac2bdabe47b551ca20745ca0cae61fb04fcb9a6b886422a8064f55b1dad7`, 1,341 lines |
| Public header | `include/keel/http_response.h`, sha256 `913a0c6d61a300554d36ada6cca61846256e3fbb917eb4f8cc72b0a2a5ca718d`; `include/keel/drain.h`, sha256 `89f76bb85e9aa3677223a97a81b1aa2ace80f4b789f7749390bfd6cef6817617` |
| Configured target | macOS arm64 (Apple clang target `arm64-apple-macosx`), Keel's configured allocation header (sha256 `1dfa4738…`, `make alloc-alignment`), the include set of the production harnesses |
| Verifier | CRust at `e573b58` (frozen; the experiment binary built from `git archive e573b58`, `crust` sha256 prefix `e7f220ac1260fdaa`), both routes: native (`crust verify`) and reference (`crust-contracts` with Lean replay, 60 s limit, compiled reference) |

## 4. The registered population, properties and attempt order (52 functions)

Categories: **R** resource lifecycle (6), **S** record state (22), **P** pure helpers (8), **I** transport (16); 32
external, 20 static. Each function's property below is its exact registered verification target. It is never
weakened to obtain a success: a weaker property that does verify is recorded separately as a **partial** result
(section 7). Each function's source-span body digest is in the registration file.

| Attempt | Line | Linkage | Function | Cat. | Registered property |
|---|---|---|---|---|---|
| 1 | 175 | internal | `hdr_append` | R | On every return, `res->hdr_buf` is the unique live allocation of `res->alloc` with extent `res->hdr_cap` (the old allocation released by `kl_realloc` exactly when replaced, never leaked, never freed twice); `res->hdr_len <= res->hdr_cap`; on success `len` bytes copied within the extent; on failure (-1) the original allocation, `hdr_len` and `hdr_cap` are preserved. |
| 2 | 278 | external | `kl_http_response_status` | S | Writes only `res->status`; no ownership change. |
| 3 | 46 | internal | `status_line_for` | P | Total and memory-safe for every `int code`: the returned pointer designates a static string whose length is the returned `len` (the table index `code - 100` is in bounds when `200 <= code <= 599`). |
| 4 | 399 | internal | `seam_writev` | I | The iovec array is read within `[0,iovcnt)` and each segment within `[0,len)`; transport by the socket provider calls as declared contracts; no ownership change. |
| 5 | 195 | external | `kl_http_response_init` | R | On success (0), `res->hdr_buf` is a fresh live allocation of `alloc` with extent `res->hdr_cap = KL_HDR_INIT_CAP`, `hdr_len = 0`, no owned body, no drain, `file_fd = -1`; on failure (-1) `res` owns no allocation; no allocation is acquired before the allocator check. |
| 6 | 289 | external | `kl_http_response_header` | S | On success the header bytes are appended through `hdr_append`'s contract (ownership as hdr_append's); on any failure `res->hdr_len` is restored to its entry value; `name`/`value` read within their `strlen` bounds; no other field written. |
| 7 | 119 | internal | `format_uint` | P | For every `size_t n`, writes exactly the returned count (1..20) of bytes to `p[0..count)`, given `p` has at least 20 writable bytes; no access to `tmp` outside `[0,21)`. |
| 8 | 420 | internal | `try_writev` | I | As seam_writev; the TLS `write` callback invoked on at most one segment; no ownership change. |
| 9 | 209 | external | `kl_http_response_reset` | R | Given a response owning `hdr_buf` (extent `hdr_cap`), optionally `body_owned` (extent `body_owned_size`), an enabled drain and a file descriptor: on return the body copy is released with its exact size, the drain released, the file closed, `hdr_buf` and `hdr_cap` retained (same allocation, still owned), `hdr_len = 0`, no other allocation owned; no leak, no double release. |
| 10 | 309 | external | `kl_http_response_stream_begun` | S | Reads `body_mode` and `headers_sent` only; no write. |
| 11 | 142 | internal | `res_file_size_ok` | P | Reads `res->file_size` and the global bound only; no write; result in {0,1}. |
| 12 | 444 | internal | `stream_writev_sent` | I | The iovec array is advanced only within `[0,iovcnt)` (each adjusted segment within its original extent); `*sent` (if non-null) equals the bytes reported written; bounded retry by `KL_WRITE_SPIN_MAX`; no ownership change. |
| 13 | 244 | external | `kl_http_response_free` | R | Given the same entry ownership as reset: on return every allocation the response owned (`hdr_buf`, `body_owned`, the drain) is released exactly once with its recorded size, the file closed, and the record owns nothing (`hdr_buf == NULL`, `body_owned == NULL`, `drain_enabled == 0`). |
| 14 | 313 | external | `kl_http_response_body_borrow` | S | Writes only `body_mode`, `body`, `body_len`; `body` borrows the caller's bytes (no ownership acquired; any owned body copy is not released or leaked by this call). |
| 15 | 147 | internal | `format_content_length` | P | Given `buf` with at least 38 writable bytes, writes exactly the returned count (18..38) of bytes to `buf[0..count)`, for every `size_t n`. |
| 16 | 500 | internal | `stream_writev_all` | I | As stream_writev_sent with `sent == NULL`. |
| 17 | 321 | external | `kl_http_response_body_copy` | R | On every return `res` owns at most one body allocation, recorded as (`body_owned`, `body_owned_size`); a previous body copy is released exactly once with its size before replacement; on success with `len > 0` the new allocation has extent `len` with `len` initialized bytes and `body == body_owned`; on allocation failure no body allocation is owned; no leak, no double free. |
| 18 | 350 | external | `kl_http_response_file` | S | Writes only `body_mode`, `file_fd`, `file_size`, `file_offset`; the previous `file_fd` is overwritten (registered as part of the property: this call does not close it). |
| 19 | 156 | internal | `format_chunk_hdr` | P | Given `buf` with at least 18 writable bytes, writes exactly the returned count (3..18) of bytes, for every `size_t n`; no access to `tmp` outside `[0,16)`. |
| 20 | 574 | external | `kl_http_response_build_iovec` | I | Given `cap >= 7` and `cl_buf` with 48 bytes: writes at most 7 iovec entries; every entry designates either a static string, `hdr_buf[0..hdr_len)`, `cl_buf[0..cl_len)` or the body `[0..body_len)` (borrowed, not transferred); ownership unchanged. |
| 21 | 871 | external | `kl_http_response_enable_drain` | R | On success (0) the drain is initialized with `alloc` (validated), owning no buffer yet, with `drain_enabled = 1`; on failure (-1) no field is changed and nothing is acquired. |
| 22 | 358 | external | `kl_http_response_json` | S | Composition of status, header and body_borrow by their contracts: on the stream-begun path nothing changes; ownership of `hdr_buf` as `kl_http_response_header`'s. |
| 23 | 283 | internal | `contains_crlf` | P | Given `s` readable on `[0,len)`, reads only `s[0..len)`; result in {0,1}; no write. |
| 24 | 635 | external | `kl_http_response_send` | I | Ownership of the response's buffers unchanged across the send (delegated to send_driven's contract). |
| 25 | 367 | external | `kl_http_response_error` | S | As json, with `message` read within `strlen` and borrowed. |
| 26 | 910 | internal | `chunk_framed_len` | P | Given `hdr` with 24 writable bytes: writes only `hdr[0..18)`; the result is 0 or `hl + len + 2` without overflow. |
| 27 | 642 | external | `kl_http_response_send_driven` | I | Ownership of `hdr_buf`, `body_owned` and the file descriptor unchanged by any send outcome; `send_offset` and `file_offset` advance by at most the bytes reported written; on completion the record's transport state as Keel documents. |
| 28 | 378 | internal | `res_provider` | S | Reads `res->ctx` and, when non-null, `ctx->sockets` only; no write. |
| 29 | 919 | internal | `stream_room_for` | P | Reads the response record only (through its two callees' contracts); no write; result in {0,1}; `cap - framed` evaluated only when `framed <= cap`. |
| 30 | 844 | internal | `response_drain_writer` | I | `ctx` is the response; writes `data[0..len)` through TLS, the completion seam or the socket provider (declared contracts); ownership unchanged. |
| 31 | 392 | internal | `res_has_wire` | S | Reads `tls` and `conn_fd` only; no write. |
| 32 | 986 | internal | `drain_writev_coalesced` | I | The stack buffer is written within `[0,KL_STREAM_WRITE_BUF_SIZE)`; each segment read within its extent; `kl_drain_write` as its contract. |
| 33 | 515 | internal | `res_connection_header` | S | Reads `hdr_buf[0..hdr_len)` only, given `hdr_len <= hdr_cap` and `hdr_buf` live with extent `hdr_cap`; no write. |
| 34 | 1014 | external | `kl_http_response_stream_writev` | I | The response's drain or sink receives exactly the framed bytes of the admitted segments; ownership of the response's buffers unchanged; stream-state fields as Keel documents. |
| 35 | 546 | internal | `res_close_notice` | S | Reads the record only (through res_connection_header's contract); no write. |
| 36 | 1081 | external | `kl_http_response_stream_write` | I | As stream_writev for one segment. |
| 37 | 563 | internal | `res_head_app_close` | S | Writes at most `keep_alive` and `close_notice`; reads `hdr_buf` within `hdr_len` (as res_connection_header). |
| 38 | 1086 | external | `kl_http_response_stream_try_writev` | I | As stream_writev, non-blocking: on WOULD_BLOCK nothing is written and `stream_writable_armed` is set. |
| 39 | 885 | external | `kl_http_response_stream_open` | S | Reads `body_mode`, `headers_sent`, `stream_ended` only (null-safe); no write. |
| 40 | 1151 | external | `kl_http_response_stream_try_write` | I | As try_writev for one segment. |
| 41 | 891 | external | `kl_http_response_stream_capacity` | S | Reads the record only (null-safe); no write. |
| 42 | 1157 | external | `kl_http_response_stream_admit` | I | Decides admission from the record and its two callees' contracts; writes at most `stream_writable_armed` and `stream_error`. |
| 43 | 901 | external | `kl_http_response_stream_pending` | S | Reads the record; the sink's `pending` callback, `kl_drain_buffered` and `kl_http_comp_stream_queued` as their contracts; saturating addition; no write. |
| 44 | 1190 | external | `kl_http_response_begin_stream` | I | Begins the stream only when `kl_http_response_stream_can_begin`; the head is sent with ownership of `hdr_buf` unchanged; `out_write`/`out_ctx` written only on success. |
| 45 | 925 | external | `kl_http_response_stream_on_writable` | S | Writes only `stream_writable_fn`, `stream_writable_ctx`, `stream_writable_armed` (null-safe). |
| 46 | 1271 | external | `kl_http_response_end_stream` | I | Ends the stream at most once (`stream_ended`); the terminal chunk written through the drain or sink; ownership of the response's buffers unchanged. |
| 47 | 933 | external | `kl_http_response_stream_on_close` | S | Writes only `stream_close_fn`, `stream_close_ctx`, and only when the stream is open on a sink. |
| 48 | 941 | external | `kl_http_response_stream_closed` | S | Clears `stream_close_fn`/`ctx`, `stream_writable_armed`/`fn` before invoking the saved close callback at most once. |
| 49 | 952 | external | `kl_http_response_stream_abort` | S | Invokes the sink's `abort` at most once; on its success sets `stream_error`, `stream_ended`, clears `stream_writable_armed`; on refusal changes nothing. |
| 50 | 963 | external | `kl_http_response_stream_fail` | S | Idempotent on `stream_error`; invokes the sink's `fail` at most once; sets `stream_error` and clears `stream_writable_armed` only on the admitted path. |
| 51 | 975 | external | `kl_http_response_stream_progress` | S | Invokes the writable callback at most once and only after disarming `stream_writable_armed`; no other write. |
| 52 | 1186 | external | `kl_http_response_stream_can_begin` | S | Reads `headers_sent`, `stream_ended`, `body_mode` only (null-safe); no write. |

## 5. Contracts and premises allowed

**Contracts** use the existing schema only:
- consumed and borrowed records;
- entry scalars and relations;
- interfaces and dispatch;
- access paths, member accesses and imports;
- direct calls, nullable direct calls and entry conditions;
- provider inputs and byte sources;
- exported records.

**Trusted premises** may come only from the existing classes:
- the record and entry premises E1–E12;
- the path P rows;
- member-write W rows;
- imported read-only C rows;
- entry conditions Q;
- identity, non-interference and temporal authority (I1, N1, T1);
- the provider-input premises of M5.

Each premise instance is listed per function with its class, its provenance (own contract, propagated from a callee, or allocator primitive), and whether it is new or reused.

**An imported contract for an out-of-unit callee** (`kl_drain_*`, `kl_plat_file_close`, `kl_realloc`, socket and TLS calls) is a trusted premise of an existing class. It is admissible only where the schema expresses it: an allocator primitive (`allocator_acquire` / `allocator_release` as in the committed contracts), a read-only query, or a provider whose qualified receipt exists. Otherwise the caller is refused. A callee is never made opaque to manufacture a success.

**Frozen.** Nothing in the verifier changes during the experiment:
- native resource-transition semantics;
- Lean executable semantics;
- arithmetic reasoning;
- admission rules;
- source lowering;
- the independent correspondence checkers;
- the compiled-reference infrastructure.

Production C code and the Keel pin are also unchanged. The verifier binary is built from `e573b58` and its digest is recorded.

## 6. Procedure, order and budget

1. **Order.** Attempts follow the registered order above: round-robin across R, S, P and I in source order within each category, skipping exhausted categories. Effort is therefore distributed across all four categories, and no category can consume the budget alone. A caller is attempted at its own position. It uses whatever qualified callee receipts exist by then. If an unverified same-unit callee blocks it, that blocker is recorded and the order is not changed.
2. **Per function:**
   - (a) *preparation*: write the contract rows and the harness entry;
   - (b) run both routes;
   - (c) on refusal, *diagnosis*;
   - (d) at most **one contract revision**, within the schema and never by adding a premise to cross a refusal, then run both routes again;
   - (e) classify.
3. **Time box: 45 engineering minutes per function**, covering preparation, diagnosis and revision. When it expires, the function is classified with its last result.
4. **Budget: three working days, 24 engineering hours** in total. Machine time is recorded separately and does not consume the engineering budget. The wall-clock ceiling is 72 hours from the first attempt. The budget is not extended without review.
5. **Stopping rules.**
   - **Budget exhausted:** the remaining functions are **N-A**, never refused.
   - **Population complete.**
   - **A genuine verifier defect** (unsound acceptance, a crash, or disagreement between the two routes not explained by a refusal) stops the exercise. It is reported separately and not fixed.
   - No rule stops early on success or failure streaks.
6. **Evidence.** Every attempt's contract, both routes' complete outputs and the timestamps are preserved, successful or not, under `tests/ownership_adoption/generality/attempts/` and in the durable archive.

## 7. Outcome classification (exactly one per registered function; no double counting)

| Class | Meaning |
|---|---|
| **V-R** | The registered property is verified by both routes, and it is a meaningful resource property: ownership, allocation and release, buffer or descriptor lifetime, or record invariants over owned storage |
| **V-T** | The registered property is verified by both routes, but it is trivial: no resource effect (pure, or scalar and record reads and writes only) |
| **V-C** | The registered property is verified by both routes as a conditional combination of alternatives (increment D). It is additionally marked **meaningful** or **trivial** by the same criterion as V-R and V-T |
| **X-cap** | Refused: a missing verifier capability |
| **X-contract** | Refused: the registered property, or a contract the frozen schema accepts for it, cannot be expressed |
| **X-defect** | A genuine verifier defect (the exercise stops) |
| **N-A** | Not attempted within the budget |

- **Partial results.** When the registered property is not verified but a strictly weaker property is verified by both routes (for example memory safety without the ownership postcondition), the function keeps its refusal class, and the partial result is recorded separately with its exact weaker property. It is never counted as V-R, V-T or V-C.
- **Refusals.** Each refusal records:
  - the **first blocking** capability or contract condition, with the verbatim refusal reason from each route;
  - any **additional blockers** established within the time box;
  - the capability that would recover the function. Overlapping recoveries are reported, so one function can appear under several capabilities.

## 8. Measurements (per function)

- the registered property, and the outcome class;
- the partial result, if any;
- contract and annotation size: rows and normalized bytes;
- reused provider contracts (callee receipts applied by contract);
- trusted premises: class, provenance, and whether new or reused;
- engineering minutes for preparation, diagnosis and revision, recorded separately;
- native verification runtime, reference verification runtime (including Lean replay), and total qualification machine time;
- the exact refusal reasons, where applicable.

## 9. Reporting

- **Two bases:** results over the entire registered population (52), and over the attempted population.
- **Each category independently** (R, S, P, I), as well as overall counts per class.
- **No merged guarantees:** V-R, V-T and V-C are never merged into one coverage percentage. Meaningful resource verification (V-R plus meaningful V-C) is reported separately from trivial verification (V-T plus trivial V-C).
- **Refusals:** recurring causes are quantified, along with overlapping potential recoveries per missing capability.
- **Effort and trust:**
  - engineering effort (median and total, per class and per category), reported separately from machine time;
  - the trust burden, as premises per verified function, by class.
- **Limits:** the results describe this subsystem under this configuration and verifier. They are not representative of all C11 programs.
- Unsuccessful attempts and their evidence are preserved.

## 10. What the exercise does not do

- No Keel re-pin.
- No verifier change, including no fix during the run.
- No promotion of buffer-reader obligations (14 of 19 unchanged; F1 and F7 partial; C1–C3 open; 0 lifecycles).
- No lifecycle claim for the response object beyond the per-function properties above.
