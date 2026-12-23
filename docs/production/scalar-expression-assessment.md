# Scalar conditions and predicate returns after C9

**Design for review only.** Reuse the provider comparison for a small, pure predicate grammar. A return can branch to literal 1 and 0. No symbolic result engine is needed for C Boolean expressions. This alone is expected to lower **zero additional registered functions**. The most useful follow-up for this population is a separate decision on reading initialized signed flags and enum tags.

## Measurement boundary

I inspected the [registration](../../tests/ownership_adoption/generality/registration.json), preparation contracts, [both routes' refusals](../../ci/evidence/c9-review-2026-12-21/bench-c9.json) and Clang 22.1.8 AST of Keel `ee63966dcffc2f9392d22fb4d2d8f1f1cf8a3278`, `src/protocols/http/http_response.c`. The translation unit and generated allocation header match the registered SHA-256 digests. Source lines below refer to that unit. On the registered arm64 macOS target, int and unsigned int are 32-bit, size_t is unsigned long (64-bit), pointers are 64-bit, and KlSocketHandle is signed intptr_t. The AST converts both KlHttpBodyMode and the int enumerator KL_HTTP_BODY_STREAM (3) to **unsigned int** for equality and inequality. Resolve these again from the configured target on every route.

Of the 52 registered functions, 36 pass form and receiver, 17 pass signature and layout, and zero lower, resource-verify or satisfy their registered property. The 16 below exclude hdr_append (line 175, L1). Its corrected property stays on the separate track.

### Nine condition refusals

The prefix `kl_http_response_` is omitted from public names. Fields refer to the current response. All logical and comparison results here have type int.

| Line and function | First condition and evaluation | Remaining obligations |
|---|---|---|
| 209 reset | `file_fd >= 0`, signed int against int zero | File close, body pointer test and exact-size release, drain and whole-record reset. |
| 244 free | Same signed comparison. A negative sentinel must stay negative. | File release and stores, multiple resources, drain, child release. |
| 635 send | `kl_http_comp_owns_output(res) && !(body_mode == STREAM && drain_enabled)`. Direct int call first, enum comparison then int truth only as needed. | Call effects, receiver escape to callees and forwarded int result of send_driven. |
| 642 send_driven | `!res_has_wire(res)`, int call after conversion to pointer-to-const. | Mode disjunction, I/O, arrays, loops, offsets and transport effects. |
| 563 res_head_app_close | `headers_sent || send_offset > 0`. Signed int truth, then unsigned size comparison with zero converted to size_t. | The next test is a call result bitwise AND int mask RES_CONN_CLOSE (2), not logical AND. Two flag writes follow. |
| 1271 end_stream | `stream_error`, signed int truth. | Sink pointer, enum, indirect end call, drain and termination state writes. |
| 952 stream_abort | `!res || !stream_sink || !stream_sink->abort || body_mode != STREAM || !headers_sent`. Each dereference depends on prior tests. | Function-pointer test, nested sink, indirect int call and writes. |
| 963 stream_fail | `!res || body_mode != STREAM`. Null guard precedes enum load. | Idempotence, later flags, conditional indirect fail and writes. |
| 975 stream_progress | `!res || !stream_writable_armed || !stream_writable_fn`. Pointer, signed int and function-pointer truth respectively. | Mode, two size-returning calls, disarm before callback and indirect invocation. |

### Five computed returns

| Line and function | Actual expression | What the property needs |
|---|---|---|
| 309 stream_begun | `body_mode == STREAM && headers_sent` | Read just the enum and flag. The last operand can be -1 or 2, so returning it verbatim is wrong. |
| 392 res_has_wire | `tls || kl_handle_valid(conn_fd)` | A data pointer test and, only on null, an inline helper comparing the signed handle against converted -1. Zero is a valid handle. |
| 546 res_close_notice | `close_notice && !keep_alive && !res_connection_header(res)` | Two int flags and a conditional helper that scans header bytes and returns a bit mask. |
| 885 stream_open | `res && body_mode == STREAM && headers_sent && !stream_ended` | Null-safe read of three fields. A direct loan assumes a designated object and cannot prove the null case. |
| 1186 stream_can_begin | `res && !headers_sent && !stream_ended && body_mode != STREAM` | Same null obligation with the enum read last. Reordering it changes the accessed fields on short paths. |

None is a bare comparison of two currently admitted operands. The preparation contracts name hdr_len and hdr_cap as scalar inputs. They give no license to load arbitrary int flags, the C9 enum, tls or a callback. A const-qualified receiver does not establish initialization.

### Initializers and declarations

* **919 stream_room_for** starts with `size_t cap = kl_http_response_stream_capacity(res)`. This is a call result, not a missing literal conversion. The `framed > cap` comparison and checked `cap - framed` fit the existing size_t operations. The subtraction is reached only on the false edge. The final `pending(res) <= cap - framed` has unsequenced comparison operands. Capacity reads a nested drain and pending may call a sink, read a drain and query completion state. Neither may be assumed pure. Review their summaries and non-interference before any call lowering.
* **515 res_connection_header** begins with `static const char name[] = "connection:"`, a 12-byte static array including NUL. The automatic-declaration diagnostic does not mean the object is automatic. Next, `const size_t n = sizeof(name) - 1` is 11 after converting 1 to size_t. The scan requires nested loops, guarded indexing, byte reads, char promotions, pointer arithmetic, case-insensitive comparisons and mask updates. Folding the constant alone cannot establish the registered read bound.

## Proposed first increment

Limit admission to record-provider int returns and conditions over pure, already supported size_t comparisons. Build a single condition tree for comparisons, logical negation, conjunction and disjunction. Permit scalar truth only for supported size_t operands by comparing to typed zero. Preserve existing literal-return and existing if paths byte-for-byte.

1. In [lowering.hpp](../../src/frontend/lowering.hpp), reuse `providerArithmetic`, `providerConstant`, `providerValue`, `providerBranch` and `branchOn`. Extend the return site in `scalarExit` before the provider literal refusal. Share forward-block planning with the IfStmt code near line 4566. Replace conjunction-only counting for new trees with a plan ordered by actual evaluation. Allocate one continuation per short-circuit node and two terminal blocks for a predicate return. Keep legacy block numbers and source lines on old shapes.
2. Emit the existing `compare_branch` with its exact operator, ordered operands, source location and successor PCs. For `!p` swap successors. For `p && q` evaluate q only on true, for `p || q` only on false. The true terminal is `return_int 1`, false is `return_int 0`. Never transform an arbitrary `return x` to Boolean. Comparison operands can be evaluated left to right only after excluding observable order dependence. Do not speculatively hoist loads or checked operations.
3. Keep the existing shared loan, `load_value`, loan end, `value_set`, checked `value_add/sub/mul/div` restrictions and facts slots. In [ResourceCFG](../../formal/lean/ResourceCFG.lean), `providerCompare`, `compareTargets`, `compareRows`, `checkOutcomes` and `borrowedExit` already cover those operations. No extra inference on a disequality edge. Preserve DirectRecord allowlists. A return literal on each path does not by itself prove a receipt about the result or a read set.
4. Check the original and converted types at each operand. Accept only the existing exact unsigned width and value-preserving nonnegative literals fitting that width. Reject signed-to-unsigned variables, narrowing, negative literals, explicit casts outside the grammar, enums, bitfields, pointer truth, volatile or atomic loads, assignments, increments, comma expressions, calls and implicit side effects. C integer promotions precede usual arithmetic conversions. A signed int predicate cannot be represented as unsigned size_t merely because both have zero. Verify the whole syntax even on untaken branches, then execute only the selected reads. Reject excessive branching under the unchanged limits.
5. The [Python checker](../../src/contracts/allocator_correspondence.py) must reconstruct the source tree independently in `condition`, `pvalue` and the provider `ReturnStmt` visitor (around 1431–1519 and 1984). Compare against graph events at 2204, 2261 and 2524. The [native checker](../../src/correspondence/correspondence.cpp) must do its own typed traversal at 2512–2600 and 3179, matching graph decoding at 3686, 3770 and 4040. Both must validate declaration and member identity, configured widths, original casts, exact load/loan sequence, operation order, choice consumption, short paths, targets and literal polarity. Reject missing or extra branches, stale loads, exchanged leaves and coordinated changes. No trust in a frontend-supplied predicate label or a shared pre-normalized answer.
6. Qualify equal/unequal and extremal operands, nested negation and mixed short circuits, and a guarded subtraction that fails if hoisted. Mutate operator, cast, source field, target, read order, result literal and skipped RHS independently and together. Recheck all historical receipts, raw-row bypasses, both correspondence routes and rebasing before a frozen rerun. No new trusted premise, graph opcode or resource transition is proposed.

## Decision and estimates

| Reviewed scope | Additional lowerings among 52 | Additional registered verifications | Working days |
|---|---:|---:|---:|
| Shared size_t predicate lowering, both checkers and focused controls | 0 | 0 | 3–5 |
| Separate design for initialized int flags and enum equality, read-set guarantees and nullable direct receivers | 0 during design | 0 during design | 2–3 |
| Conditional implementation of that second scope after proof and contract review | Up to 3 stream readers | 0 guaranteed, up to 3 if original read and null obligations are proved | Re-estimate after design |

Only stream_begun is a candidate without nullable direct entry. All three require actual initialized flag/tag reads, agreement on enum representation, and a way to discharge their registered read sets. A new initialization assumption or stronger caller contract needs its own review. Do not silently add either to the frozen properties. Prioritize that design alongside the common branch work if the objective is the first production verification. Keep helper effects, dispatch, lifecycle, general scalar results and loop execution outside this increment.
