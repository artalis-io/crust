# Hull multipart chunk consumer and independent review

## Actual lifecycle

Hull at `7a2f9e9ab7c2756e3d50443c830ed36aba6d0161` uses Keel through the submodule at `bedc7c63b9cb8f41ef56271981c33661e6aff804`. Its multipart C implementation and public header are byte-identical to the qualified sibling checkout at `290950755af94e1b242147fcb42ac2c5d08716fe`. The consumer qualification parses the **vendored provider** in the same frozen include namespace as the actual Hull translation unit, rechecks its explicit return classification and output handoffs, and compares the consumer and provider API layouts and event values.

| Actual operation | Evidence and condition |
|---|---|
| Obtain reader | Hull `src/hull/cap/body.c:173` constructs the inner reader, destroys it on wrapper allocation failure, and installs it as an owned child on success. `mod_request.c:725` extracts a pointer to that child. The wrapper retains ownership. This row was traced manually. |
| Pull | Lua `src/hull/runtime/lua/mod_request.c:533`, in `mp_chunks_drive`, passes the addresses of three distinct automatic objects in parameter order. The consumer checks the result from this very call. Producer/consumer discriminator values and the external function ABI agree. |
| Consume | The PART_DATA branch tests the actual data binding and its own returned length, calls `lua_pushlstring(L,data,data_len)` on the positive path and returns the independent Lua value. The empty path continues to the next pull. Checked for the local span under the copy contract. |
| Suspend | NEED_DATA passes the same iterator, the checked continuation binding and zero context to `mp_park_and_yield`. No pointer to either output binding or their contents is passed. The consumer certificate checks this lifetime boundary. |
| Resume | `mp_park_and_yield` checks stream state, registers a single-shot callback, requests further input and calls `lua_yieldk`. The wrapper feeds input into the inner reader **before** firing the callback. Completion, error and cancellation also fire a parked callback. `mp_park_resume` chooses cancel or resume, then destroys the continuation. `mp_chunks_continue` gates re-entry on `hl_lua_async_k_ok` and calls the driver again. The complete four-statement continuation definition is checked for this dispatch property. Parking internals and wrapper callbacks were source-traced. The proof still needs request-life, GC roots, reentry and cancellation contracts to establish that the next invocation can access the iterator and freshly obtain a parser loan. |
| Finish | PART_END/DONE retire chunk progress. ERROR returns a Lua error. `mp_wrap_destroy` cancels a remaining park, consumes the inner reader and frees the wrapper. Request cleanup owns the final destruction. The consumer judgment does not prove exactly-once wrapper destruction or async retirement. |

Lua's vendored `lapi.c:595` calls `luaS_newlstr` before the explicit GC check. Short strings may be interned and long strings are copied. The certificate assumes the primitive completes all input reads without an intervening reader mutation, including any custom allocator effects, and retains no parser pointer. Ordinary Lua allocation can fail nonlocally. No successful output is required on an abandoned call. The parser source judgment still has local arithmetic, provenance and state preconditions at each handoff. Cross-TU ABI agreement and exclusive automatic output slots discharge only part of this boundary.

Keel's `examples/body_readers.c:109` adds PART_DATA length to a counter without accessing the borrowed bytes or yielding. Hull's Lua runtime exercises the production access and suspension paths. The sibling QuickJS implementation also calls an independent-buffer constructor on the PART_DATA arm. This assessment makes no static claim about the QuickJS consumer. No lifetime violation was found in the reviewed Lua slice under its stated preconditions.

## Review evidence

The consumer checker compares declaration identity, type and imported linkage for both the iterator API and synchronous copy primitive. It compares the local park and continuation functions against their actual declaration chains. It checks address-of operands, the switch binding, the event enum declaration and numeric map, and every use of the three output cells throughout the consumer. The native traversal checks expression bindings and ordered switch/case child edges independently of the JSON tree walk. The interpretation of copy and suspension effects remains part of the trusted checker and primitive contracts.

Eighteen semantic mutations of the admitted tree rejected, including an aliased output, wrong branch, shadowed tag, foreign copy symbol or continuation, incompatible producer/consumer discriminator value, retaining a pointer in the park context, parking before the copy, reversing the resume guard, and resuming into another driver. A zero context alone cannot establish that a continuation holds no reader alias. The receiver lifetime and resume protocol appear explicitly as open obligations.

The M10 review found that the local positive handoff assumes same-allocation, representable search distance. Compaction can move initialized bytes in-place; growth can reuse the same numerical address while invalidating the old lifetime. No M10 local judgment discharged these obligations for an entire iteration. The M11 temporal interpreter uses fresh, unbounded publication epochs independent of the storage generation within one parser. A copied pointer/length pair inherits the token. The review examined repeated publication, logical advancement, independent byte copies and possible data delivery at suspension. A summary containing delivery cannot justify preservation, even on a single-threaded loop. Effect summaries for arbitrary external code still require validation.

Review of the new reserve composition identified two obligations missing from its initial argument. A compaction block that falls through can already have room, so the composed proof must admit a no-op growth call. Checking tag names alone can confuse a shadow or overlapping discriminator with the selected parser state. The revised proof covers the no-op case, binds enum tags to their declaration and checks distinct values. The source span must also remain live and disjoint from allocator state throughout growth. The local consumer underwent the same shadow-tag, target-identity and cross-TU enum audit. No additional false acceptance was observed within the reviewed subset. Full parser typestate, receiver identity on resume and teardown with parked continuations remain outside this judgment.

The final search review checked the empty-needle return, same-array pointer difference, and the last loop increment at native size limits. The matched BODY case requires initialized scalar metadata, a bounded initialized window and delimiter, and an exclusive live package. Three additional real-source mutations inverted the match test, admitted a zero-length publication, and introduced an alternate control entry. All 16 search provenance/control mutants rejected. Both positive-limit counter guards discharged the addition bound and all 14 typed counter corruptions rejected. The zero-limit counter and the `PTRDIFF_MAX` input bound still require predecessor evidence. For non-data returns the output reset argument depends on exclusive external cells, normal C execution and the classified helper results. These local obligations do not establish search bounds on every parser iteration.

## Reproduce

```sh
python3 tests/production/consumer11_cases.py --hull ../hull \
  --clang /opt/homebrew/opt/llvm/bin/clang \
  --audit build-m11/src/production/libcrust-production-audit.so \
  --system /Library/Developer/CommandLineTools/SDKs/MacOSX.sdk/usr/include
```

The same arguments to `src/production/consumer11.py` emit the machine-readable judgment, provider conclusions and configuration/dependency digests. Results qualify the specified C11 translation configuration. [Consumer checker](../src/production/consumer11.py) [Mutation tests](../tests/production/consumer11_cases.py)

The final search corpus adds a seventeenth source mutation for a potentially replacing reserve between discovery and use. An additional unchanged-source fault redirects the serialized loop bound. Both rejected.
