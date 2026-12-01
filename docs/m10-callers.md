# HTTP production reader integration

The unmodified static function `on_body` in Keel's `src/protocols/http/http1_parser_llhttp.c` is a production caller of the public body-reader interface. Keel's llhttp parser constructor installs this function in `settings.on_body`. It is distinct from multipart's public `kl_http_multipart_next`, which returns event slices via output pointers.

## Checked boundary

For the qualifying configuration, CRust checks the entire `on_body` definition against the buffer reader's verified positive-limit public contract. It evaluates the actual callback's conditional paths. If the request has no body reader it returns zero without dispatch. Otherwise it calls the checked exclusive method once, using the same reader as both callback target and receiver, the original borrowed input base, and the original native count. A negative result returns -1. Normal success returns zero. The reader remains owned by its enclosing request. There is no intervening retain, reentry, asynchronous work or destruction in the admitted definition.

The provider, actual allocator wrappers and receiver ABI are checked in the same frozen admission invocation. The checker verifies the private callback binding assigned on construction, method exits and post-mutation destructor witnesses. The public result interface and its transitive field types agree in both TUs. The caller never invokes the factory and can see a complete request record where the provider sees a forward declaration. Checking the callback requires the result ABI; the separately checked factory and allocator use their full input ABI checks.

The callback entry judgment requires a live llhttp parser context whose opaque payload and current request have the expected types and lifetimes. A nonnull receiver must be the exclusive closed product of the checked implementation with positive configured limit. The input pointer must denote a readable span of its count, disjoint from the package and allocator for this invocation. These are explicit upstream obligations. The count is forwarded unchanged. For positive limits, the checked callee proves its guard rejects oversized input before growing or copying. A zero-limit reader would require a caller-maintained, representable append bound; this llhttp callback has no cumulative-length guard. No judgment is made for arbitrary route-selected implementations.

## Dependency map

| Path | Ownership/data-flow dependency | Outstanding obligation |
|---|---|---|
| HTTP/1 route handoff in `http_connection.c` | Route factory result → required vtable entries → `c->req.body_reader` | Bind the route's factory and configuration to a proved result type. Presence of all vtable entries alone cannot establish their effects. Model the owner installed in the request and cleanup on early write or handler failure. |
| `llhttp_parse` → llhttp → `on_body` | `lp->current_req = req`; underlying parser receives a read-buffer span and calls the selected entry | Prove parser payload provenance and the llhttp contract for synchronous, disjoint bounded components of input; byte-count arithmetic in the enclosing connection remains open. |
| `on_body` → `buf_on_data` | Null guard, target and receiver equality, unchanged input pointer/count, negative-result handling | Verified under the entry obligations above. Neither allocation nor destruction occurs in this caller. |
| HTTP/1 chunked decoder | A loop selects `min(len - i, chunk_remaining)` and passes `data + i`. It then updates three counters. | Establish `i <= len`, accumulation bounds for `total_body`, and a valid subview on every iteration. Thread a factory-specific contract and disjoint backing through the loop. |
| HTTP/1 cleanup | `conn_cleanup_body_reader` consumes and clears the stored reader, then releases the copied head, when present. | Establish unique request ownership, mutually consistent copied-head pointer/size, and absence of outstanding handler or parser loans on every entry. Notification/error and draining paths can share that state. |
| HTTP/2 `h2_cb_on_data` | Stream lookup → optional lazy construction → `stream->body_reader` and `stream->req.body_reader` → bounded counter → method/refusal | Establish a live matching stream slot, one owning field and its alias, checked route identity, and `body_received <= max` before subtraction. A zero max carries no cumulative bound. Refusal calls notifications and may retire the stream. |
| HTTP/2 retirement | `h2_stream_destroy` guards the selected slot then consumes the reader and releases other fields. | Establish outstanding I/O and handler loan retirement, stream identity across slot reuse, and absence of a subsequent request alias use. |

The forwarding subset admits automatic local projections, nullable dispatch and signed comparison of the callback result with zero. The regression corpus exercises altered receiver control flow, changed offset or count, lost error propagation, duplicate dispatch, global and field retention, pointer encoding in the return, destruction, reentry and an unknown call. A separate negative link test selects the representable-append contract and rejects the caller's missing historical byte bound.

The static certificate covers the synchronous forwarding row. The native qualification separately drives the actual llhttp parser and its installed callback with a real buffer reader. It exercises no-reader input, successful consumption, and configured-limit rejection; it destroys each allocated reader and parser. This native harness supplies its own entry values. Neither its transaction setup nor the package replayer proves the production router, llhttp internals or whole-connection retirement.

## Reproduce

With the nominated Keel checkout, LLVM 22.1.8 and the qualified Darwin SDK:

```sh
build-m10/src/production/crust-production \
  --provider ../keel/src/protocols/http/http_body_reader_buffer.c src/production/keel.json \
  --allocator-source ../keel/src/allocator.c \
  --method src/production/keel-mutation.json positive-limit \
  --client ../keel/src/protocols/http/http1_parser_llhttp.c on_body \
  --forwarder src/production/caller-llhttp.json \
  -I ../keel/include -I ../keel/vendor/llhttp --headers ../keel/src \
  --system /Library/Developer/CommandLineTools/SDKs/MacOSX.sdk/usr/include
```
