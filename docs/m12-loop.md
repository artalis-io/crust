# Multipart loop induction

The production rule checks the complete structured body of `kl_http_multipart_next`, the header reserve wrapper, completion/error callbacks, error helpers and constructor publication writes. Its premises are [the typed control skeleton](../src/production/loop12.ir) and the independently rerun input, search, metadata and destruction judgments on the same frozen translation unit. Source changes outside this finite grammar fail admission. The rule matches every nested statement and branch of the pull loop, both operands of every store, local and field declaration identity, native casts, enumerator values and imported targets. The Python rules assigning verification conditions to the admitted C structure and the Clang frontend remain trusted implementation components.

## Invariant

At a public boundary let B denote parts begun, P the emitted bytes of this part, H the initialized header prefix, L the initialized unconsumed input, D its deferred published prefix and T total delivered. The inductive arithmetic clause is

```text
0 ≤ D ≤ L ≤ T ≤ SIZE_MAX
B + P + H + (L - D) ≤ T
```

All sums in the specification are mathematical. The corresponding C additions carry separate representability checks. The stronger ledger pays for part count, header accumulation and publication from bytes actually delivered. It permits a zero part-size limit. In HEADERS, B is strictly less than a positive configured part-count limit. In all states the published interface has the original base and destructor, unique allocator-compatible children, live capacity extents, an initialized bounded delimiter, initialized nonoverlapping header and input spans and initialized string lengths. A null string has length zero. A nonnull string owns exactly length + 1 bytes.

A data result with a supplied pointer lends the input prefix. A part-begin result with supplied metadata exposes shared views into the current strings. No transition can assume those leases have ended solely from state, byte count or address equality. Admission requires their discharge before parser mutation, advancement or destruction. Failure transitions may install some new metadata and discard old values. They retain a valid destruction predicate. All these statements are about defined normal transitions under the contracts. They do not model general MIME semantic correctness or storage retention by foreign code.

## Plan of the proof

| Source edge | Verification condition |
|---|---|
| Publish factory result | Whole-object zeroing establishes the zero ledger and empty slots. The checked final boundary length guard and inline writes give an initialized delimiter of length boundary length + 4. The actual field bindings establish PREAMBLE and the config defaults. |
| Deliver bytes | A guarded positive append increments L and T together while preserving D. A failed, empty or terminal append preserves their values. All configured input and total caps remain upper bounds whenever positive. |
| Enter the loop | Apply D and clear it. The loop head has D = 0. Terminal checks and ordinary error exits retain or close the package. |
| PREAMBLE and AFTER_BOUNDARY | The needle excludes the first two delimiter bytes and has positive length. Search proves that a nonnull match and its needle fit. Keeping the last needle length minus one bytes discards a bounded prefix. Two-byte lookahead requires L ≥ 2. Successful new-part transition checks max_parts and resets H and P. |
| HEADERS split match | For k = 3, 2, 1, short circuiting establishes H ≥ k and window ≥ 4 − k before comparing. The four-byte static term is fully initialized, both compared prefixes fit, and decrement reaches zero without wrapping. |
| HEADERS unsplit match | The scan window is the smaller of L and remaining header room. A found terminator has offset + 4 ≤ window. A miss takes exactly window. Every continuation requires 1 ≤ take ≤ window. |
| Header reserve, copy and consume | The actual wrapper passes the header base slot, capacity slot, initialized length, allocator and header limit into the checked grow helper. Failure can retain the old allocation. Success gives room even on same-address replacement. The fortified copy from input into the disjoint header prefix is bounded. Increasing H and subtracting the same bytes from L preserves credit. |
| Finish headers | Metadata parsing requires a stable initialized header window of representable length and returns a closed inventory for every failure or success. Success trades at least one initialized header byte for one increment of B, resets H and exposes initialized pointer/length pairs. A positive part-count cap, or sufficiently small positive total cap, proves that this signed increment fits. |
| BODY | A matched prefix or retained-tail prefix yields 0 < n ≤ L. At the loop head D = 0, so P + n ≤ T ≤ SIZE_MAX even with unlimited part size. Both actual branches increase P and set D to the same n. The next consume reduces L by D. A zero-offset delimiter match consumes its bounded delimiter instead. |
| Error, completion, destruction | Scalar-only state callbacks preserve the inventory. No path assumes error implies empty storage. Existing destruction applies to each of the 32 nullable-field masks after outstanding loans end. |

The semantic-effect projection feeds the independent Lean CFG witness checker. A separate [Lean ledger](../formal/lean/MultipartLedger.lean) proves initial validity, preservation by each abstract transition and by arbitrary finite histories, zero-part-limit addition safety, signed-count safety from bounded total, and representable input/header lengths from bounded total. Neither formal result proves C-to-rule refinement.

## Concrete configuration boundary

The checker can substitute all five configuration fields using `--limits` on the parser command. The safety judgment requires either a positive total cap at most PTRDIFF_MAX, or separate positive input and effective header caps at most PTRDIFF_MAX. Signed `parts_begun` additionally requires positive `max_parts` or a positive total cap at most INT_MAX. Zero `max_headers_size` selects Keel's checked 8192-byte default. A positive per-part byte limit alone supplies neither condition. These are sufficient conditions; more restrictive input histories may also be safe.

Two independent blockers survive for the all-unlimited profile. Clang's native size_t represents larger lengths than its signed ptrdiff_t can represent. Keel forms a same-array pointer difference after a match. Without an extent, execution-history or allocator bound there, representability does not follow. Even if every individual window is tiny, repeated admissible small parts can exhaust the signed counter while the wider total byte count still fits. Incrementing INT_MAX is undefined in C. The first unmatched precondition for a particular request depends on its history. The tests exercise each rejected configuration independently.

Hull's production wrapper supplies a measurable substitution. For NULL route options, zero whole-body-test mode and stable globals, its actual default routine produces a 16,384-byte header cap, a 1,048,576-byte input cap, a positive 1,000-part cap, and zero part-size limit. The wrapper passes the same automatic configuration to the inner factory. The proof checks the weakest possible total cap and works for any initialized global body limit. Dynamic nonnull route options and test-only whole-body feeding require separate substitutions.
