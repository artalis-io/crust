# E13 discharge assessment

**Decision — retain E13.** The current direct-record and scalar machinery cannot discharge the live-arm premise compositionally. Stopped at the initialization and lifetime boundary. No setter, constructor, reset, callback or lifecycle semantics were added.

## Evidence required at the call

The [read-only inventory](../../ci/evidence/e13-review-2026-12-22/inventory.json) is bound to the registered alignment revision and includes source digests. Run [inspect.py](../../ci/evidence/e13-review-2026-12-22/inspect.py) with a Keel repository containing that revision. The script reads Git objects. Its direct spellings are an index for inspection, not an alias analysis.

For the very same designated live object at the call, establish valid initialized unsigned 32-bit enum storage for body_mode at byte 48, signed int storage for headers_sent at 44 and, for open and can_begin, stream_ended at 116. The initialized cells must be readable under the shared loan and protected against interference across the invocation. No enumerator or Boolean restriction is required. The conditional contracts demand the full indicated set even where short-circuiting skips a read. For open and can_begin a null receiver takes a separate arm with no record obligations. A non-null pointer, a const type, the presence of the members and a read-only function body do not prove any of those entry facts.

## Source findings

| Pinned source | Observation | Remaining proof |
|---|---|---|
| http_response.c 195–207 | init zeroes the complete object before validating the allocator and allocating hdr_buf. The configured scalar representations admit zero. | Establish live writable storage and footprint, typed initialization from the byte fill, and preservation across allocator calls. Failed initialization cannot establish the registered live child. |
| http_response.c 209–242 | reset releases other resources, saves bindings and header storage, zeroes the object, and restores selected members. All three predicate fields remain zero. | Prove the validity of the pre-reset reads, the release effects, the retained child relation, and initialization after reset. Invalidate old scalar values. |
| http_response.c 244–274 | free clears the object and sets stream_ended to 1. | The resulting sealed state can have initialized scalar bits with no live hdr_buf. The trial's existing E5 still requires a live child. Successful E13 discharge alone would not cover that state. |
| http_response.c 315–368, 673–741, 1197–1265, 1274–1339 | Body setters assign tags. Send and end paths set flags. Begin checks can_begin before setting STREAM. An error after setting the tag can leave headers_sent unchanged. | A setter can preserve initialization without preserving values. It cannot retroactively justify the preceding reader or initialize every field on every path. Model disjoint stores and invalidate overlapping bytes. |
| http_connection.c 517–529, 1668–1672, 2391 and http2_server.c 80–103, 743–746, 1385 | Request initialization, slot reuse, release and callback notification occur at different points. | Relate the reader to the current request and live response across every intervening call and alias. |
| http_compress.c 237–268, 281, 300 | The compression stream retains the response pointer for later writes and end. | A prior successful begin gives no continuing permission after reset, cancellation or release. |

The source contains 14 direct call sites, six for begun, five for open and three for can_begin. The public header at http_response.h 176–188 and streaming.md 199–214 explicitly place the end of the producer's access window on cancellation or completion and response end. An address can be reused for a different request. Those API rules describe caller obligations. No source-bound verification currently transports them across the callback or reuse boundary.

## Why composition stops

The [accepted entry-cell proof](../../ci/evidence/scalar-fields-2026-12-22/Fields.lean) rules out obtaining a concrete initialized integer cell from the current entry root. E8 only supplies the declared size_t symbols. E13 supplies a separate view for the invocation. The field graph checks both possible outcomes, so it cannot produce an initialization certificate for a following call. DirectRecord permits neither the whole-record initializer nor general call effects. Existing byte-prefix evidence concerns the owned allocation and does not establish typed scalar validity in the containing record.

Discharge would require source-bound typed initialization and invalidation across fills and stores, summaries carrying those facts on every applicable return, and proof that the same live object and permission survive intervening calls and reuse. This exceeds the approved read-only investigation. No caller premise was removed. The three conditional readers remain outside the frozen verification count.
