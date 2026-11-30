# Multipart ownership qualification

Keel's multipart reader uses the same public first-member interface as its buffer reader. Its private ownership obligations comprise two independently growing buffers and three optional strings. Reading the actual implementation exposed two relationships absent from the single-buffer contract: an allocated string's byte extent is its logical length plus one, and the public stream can temporarily expose a borrow into an interior offset of the input buffer.

## Established conditional judgment

`src/production/multipart.py` verifies the unmodified `mp_destroy` and its calls into the unmodified static `mp_free_str` against the explicit precondition in `src/production/multipart.json`. The generic interpreter accepts at most eight nullable direct ownership slots, each associated with a captured size field and a constant nonnegative bias. The only mutable helper arguments it admits are addresses of distinct declared pointer and size fields, with the corresponding checked helper body. A concrete projection must correspond to the declared first member. Member accesses resolve through Clang's declarations. Every live resource must be released exactly once with the captured allocator and extent before the parent is released.

The Keel-specific declaration names live in the overlay. On entry, each of the five child slots is known initialized to either null or a unique live allocation. For a live string the precondition requires its length plus one to be representable in native size_t. The three strings use this biased extent, while the header and input buffers use their stored capacities. The release proof enumerates all 32 presence masks and retains symbolic extents. Each mask checks that the helper nulls its string slot and resets its length, and that the entire live inventory is empty at exit. The judgment assumes exclusive access, absence of escaped loans, valid parent provenance and stable allocator behavior. The complete inventory, helper and checked masks appear in the JSON report.

For example, run alongside the configured production build:

```sh
python3 -B src/production/multipart.py \
  --clang /opt/homebrew/opt/llvm/bin/clang \
  --audit build-m9/src/production/libcrust-production-audit.so \
  --source ../keel/src/protocols/http/http_body_reader_multipart.c \
  --overlay src/production/multipart.json \
  -I ../keel/src -I ../keel/include \
  --system /Library/Developer/CommandLineTools/SDKs/MacOSX.sdk/usr/include
```

## Remaining production obligations

| Code | Ownership relevance | Open obligation |
|---|---|---|
| `kl_http_body_reader_multipart` | Parent allocation follows header and boundary parsing. It clears the allocation, installs callbacks, copies configuration, and returns its base. | Verify the lookup/borrow contracts, parsing and config copy; establish that the selected C target's zero-byte representation establishes the required nullable fields. |
| `mp_grow_buf`, `mp_input_reserve`, `mp_hdr_reserve` | Both buffers can start null and grow independently. Input compaction can mutate bytes and metadata before a later resize fails. | Handle a control-flow loop and address-of-field updates. Rebind `input` to the current generation after replacement and validate compaction arithmetic. |
| `mp_strdup`, disposition/header parsing | Each owned string may be replaced independently, and parsing may return an error with some fields populated. | Establish the string extent and terminator at creation, and the closed inventory on every parse failure. |
| `kl_http_multipart_next` and `mp_apply_consume` | A returned part-data slice can point inside the live input buffer. Deferred consumption changes the offset at the following call. | Give the slice a loan tied to a particular generation. Specify which public operations end or conflict with the loan. |
| Error, done and partial parse states | The destructor admits every subset of nullable fields, so its proof is independent of parser-state names. | Show that every reachable protocol state establishes the destructor predicate and that callers respect outstanding slices. |

This is a targeted static judgment for destruction. Executing the factory, parser or stream methods has no whole-lifecycle verification verdict for the multipart reader. The helper checker and field interpreter share Clang and Python with the production checker. The Lean one-slot mutation theorems and its differential counts do not cover this multi-slot destructor interpreter.
