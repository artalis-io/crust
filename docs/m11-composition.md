# Multipart input composition

The production profile checks the complete definitions of `mp_input_reserve` and `mp_on_data` under their entry contracts. It replays the M10 component checks on the same frozen translation unit. A changed call argument, guard, branch destination, size, assignment or effect outside the admitted operations rejects the composition. This profile admits the particular typed control-flow forms in the pinned Keel source. The reusable rules concern a nullable owned byte slot, an initialized window within that slot, checked room, append, and deferred consumption.

Let the window record the current allocation identity, byte capacity C, physical offset O, initialized live length L, and deferred prefix length D. The input predicate is O + L ≤ C and D ≤ L. The null state has C = O = L = D = 0 and a null cursor. In the allocated state the cursor equals the current base plus O and the live bytes occupy [O,O+L). All fields read by the source must be initialized. Four other nullable child owners and their extents, the parent, its allocator, and the installed destructor are framed throughout the input path. The method receives the original embedded interface, exclusive access, no outstanding views and a synchronous independent source of N readable bytes. This last obligation includes stability during a potentially allocating or compacting helper call.

| Predecessor → successor | Entry, branch and loans | Obligation discharged |
|---|---|---|
| Constructor suffix → first input | M10 final length-guard cut, initialized boundary/options and valid allocator. The successful branch publishes an empty nullable inventory. | Replay checks all six empty window roles, distinct owner slots, first-member publication and actual identity of installed data method. Input-span validity and exclusivity are supplied per call. |
| Input → terminal or empty return | ERROR, DONE or N = 0. No active loans. | All owned slots, cursor, lengths and deferred count survive. |
| Input → total-limit error | N exceeds SIZE_MAX minus total, or guarded representable total + N exceeds a positive limit. | Only the error scalars change. The guarded sum is representable on the continuation. |
| Reserve → terminal error or fast success | Guard L + N before the logical limit and verify O ≤ C before subtracting. | Error leaves the window intact. Fast success establishes O + L + N ≤ C even when O is positive. |
| Reserve → compaction | First fast check failed. O > 0. The heuristic may select compaction or leave the window in place. | Nullable inventory forces a live backing. Source and destination fit in C. Compaction preserves the ordered L bytes and moves their logical origin to zero. |
| Compaction → return or growth | Apply the proved normal or early-return exit for the actual selected block. An early return promises L + N ≤ C. | Returned window is ready for the append. A fallthrough may still have room. Growth accepts this case. |
| Original or compacted window → growth | Pass allocator, addresses of distinct base and capacity fields, physical used extent O + L, N and logical limit. | O + L ≤ C ≤ SIZE_MAX. Prefix preservation includes the entire live suffix even when O > 0. Failure preserves the allocation and extent at **growth entry**, including earlier compaction. |
| Growth success → cursor rebind | At initial fast failure N is positive. Growth success gives O + L + N ≤ new extent. | The new base is live. The old cursor is overwritten before any access, including when the underlying address is reused. |
| Reserve success → append → repeated input | Previous guard gives representable total + N. The reserve-success room bound covers both pointer formation and the copy. | Fortified memcpy initializes exactly the destination append interval. Both count increments fit size_t. D remains ≤ new L. Other owned slots and protocol scalars are framed. |
| Append or error → deferred consumption or destruction | Previously exported views ended. Deferred helper accepts D ≤ L. Destruction may receive any of the 32 nullable inventories. | New window satisfies the deferred helper’s bounds. Unrelated slots retain their allocator and extent. The existing release judgment accepts the resulting ownership inventory. |
| Deferred consumption → PART_DATA local cut | Consumption produces a bounded suffix. Parser search and predecessor branches must establish the selected match, delimiter and event conditions. | The BODY search rule below discharges match provenance and distance under its declared bounds. Parser state, initialized spans and output-place independence remain entry obligations. |

The heuristic `O + L + N > limit` can perform a wrapping unsigned addition. Its truth value solely selects between two safe paths after O > 0. The arithmetic rule checks both decisions without deriving a range fact from its value. The profiling-counter increment can also wrap. The growth helper independently guards its physical request and may return failure after a successful compaction. Neither case justifies rollback of the logical clock or restoration of a loan.

The verifier checks fourteen affine implications. It checks feasibility of each admitted family before using a universal implication. Six Lean theorems independently establish properties of the window predicate, fast room, compacted room, successful growth, append and nonnull positive copies. They do not prove the Python AST admission, binding substitutions, helper interpretation, allocation identity, copied byte contents or the C semantics of memmove. Those obligations remain in the implementation and primitive trust boundary.

The production source tests cover twelve incorrect control, field, callback, discriminant and arithmetic substitutions. They also accept a compaction with its early return removed. This changes a real predecessor so a subsequent growth call may take its unchanged-allocation path.

```sh
python3 -B src/production/compose_input.py \
  --source ../keel/src/protocols/http/http_body_reader_multipart.c \
  --clang /opt/homebrew/opt/llvm/bin/clang \
  --audit build-m11/src/production/libcrust-production-audit.so \
  -I ../keel/include -I ../keel/src --headers ../keel/src \
  --system /Library/Developer/CommandLineTools/SDKs/MacOSX.sdk/usr/include
```

Remaining predecessors include the constructor header search, metadata-string parsing and replacement, possible allocation failures in header accumulation, the global input-length bound, and callers discharging prior output loans. The source result covers the input methods and the stated edges. It gives no whole-parser or asynchronous-retirement judgment.

## BODY matched-search predecessor

The search receipt checks every statement of `mp_memmem` and `mp_find` and connects their actual result binding to the positive matched PART_DATA block. It verifies the switch selector, state enumerator, empty-input early return, input cursor and length, inline delimiter array and length, same-array subtraction, positive prefix guard, and the M10 output updates. The counter guard checker establishes the addition for a positive configured part limit. An unlimited configuration needs independent evidence that the part-counter addition is representable.

On each comparison, the positive needle satisfies N ≤ H and the loop guard gives I ≤ H − N. Consequently I + N ≤ H and I < H ≤ SIZE_MAX. Increment fits and strictly decreases the natural variant SIZE_MAX − I. A successful search returns the original haystack pointer plus I. The wrapper accepts H ≤ PTRDIFF_MAX for the subtraction of a nonnull result from the corresponding haystack. The pinned driver’s pointer-difference width, maximum, signed type and the Clang subtraction expression type are checked. Its profiling addition may wrap. The trusted comparison primitive synchronously reads the admitted ranges. The argument does not depend on the contents returned by a successful comparison.

For this BODY predecessor the outstanding boundary facts are an initialized stable input window, an initialized nonempty delimiter fitting its inline array, a representable haystack length, valid output places and closure of any earlier loan. A positive configured maximum input length no larger than PTRDIFF_MAX could discharge the length bound for a caller once all predecessor writes to input length have been covered. The unbounded configuration does not supply it. The parser’s header search and construction prefix still require their own correspondence judgments.

Four Lean arithmetic lemmas establish comparison containment, a representable increment and decreasing variant, representable match offsets, and bounded part-counter addition. Same-object provenance comes from the checked source bindings and the explicit span predicate. The local correspondence rule and the trusted memcmp contract remain outside those lemmas. Run `search_prefix.py` using the same arguments as `compose_input.py`.
