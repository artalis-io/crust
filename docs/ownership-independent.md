# Independent application experiment — curl dynbuf

**Static verdict: unsupported.** curl 8.11.1 exposes a pointer into replaceable storage through `Curl_dyn_ptr`. A failed append can free this storage. Its caller therefore has to finish using the view before the call even on a path that later observes allocation failure. [Upstream implementation](https://github.com/curl/curl/blob/curl-8_11_1/lib/dynbuf.c)

The fixture uses the tool-side LP64 C11 configuration. The caller acquires a heap-allocated record with one owned byte allocation, capacity 32 and 30 initialized data bytes plus a terminator. It reads through the getter, appends ten bytes, reads through a fresh getter on success, cleans up the child and frees the record. The separate caller uses only the declared interface. The observation harness establishes the starting state by executing the unmodified initialization and append functions. Static qualification starts from the inventory declared in the overlay. Construction remains unproved.

| Experiment | Observed result |
|---|---|
| Separate translation units | Unsupported at the external `curlx_dyn_free` declaration, 2.199 s |
| Upstream bodies visible in the client translation unit | Unsupported at the SDK's `__builtin_object_size`, 2.578 s |
| Native ASan/UBSan | Four combinations of forced resize outcome and address policy in the observation harness, and four in the separate caller, passed |

On successful growth the observation harness checks the result with both retained and distinct backing addresses. On allocation failure the old allocation is released, the buffer pointer is null and both lengths are zero. The failure cases have identical pointer policy effects because no replacement occurs. Address reuse is simulated in the allocator shim and establishes no C-level proof of lifetime invalidation. The native run never dereferences a stale pointer.

The frozen verifier received no code changes for curl. The overlay supplies raw allocation effects and a starting ownership inventory. Neither the append function nor its destructor was assumed correct. Compositional support would require provider linking, a postcondition for failure that permits removing a nullable child, and validation of the copy, initialization and target-width arithmetic in the growth implementation. No static lifetime, bounds or stale-use judgment for curl follows from this experiment.

## Reproduction on LP64 macOS

Use the [curl 8.11.1 archive](https://curl.se/download/curl-8.11.1.tar.xz), SHA-256 `c7ca7db48b0909743eaef34250da02c19bc61d4f1dcedd6603f109409536ab56`. With a configured consumer-free verifier build, run:

```sh
python3 tests/ownership_adoption/curl/qualify.py --build build-ownership-final \
  --curl /path/to/curl-8.11.1 --clang /opt/homebrew/opt/llvm/bin/clang \
  --system /Library/Developer/CommandLineTools/SDKs/MacOSX.sdk/usr/include
```

The runner validates the two upstream implementation/header digests, records the overlay and profile digests, and checks that the verifier executable, kernel, admission checker and Python contract modules retain their hashes through the experiment. It emits the measured times and refusal reasons as JSON. Environment-specific SDK and build dependencies remain in the trusted toolchain.

## Historical multipart migration assessment

These two entries are source and contract-language inspections. The frozen general CLI was exercised on curl only. A pointer-return overlay would describe a different ABI from the multipart event-returning function and cannot support an honest ordinary-lowering experiment.

| Consumer and revision | Observed operations | First missing general contract |
|---|---|---|
| Keel `kl_http_multipart_next`, `10fad338355998829987d9dd51244799fd4ef087`, `src/protocols/http/http_body_reader_multipart.c:499` | Returns an enum. It clears nullable `const char **data` and `size_t *data_len` outputs. Two PART_DATA exits write the input pointer plus either a matched distance or a computed safe prefix and set deferred consumption. The next invocation applies that consumption. | A return-discriminated pair of output writes with a dynamic initialized length, tied to the input allocation. The v3 source profile requires offset zero and a positive integer literal length on a returned view. Further obligations include output disjointness and expiration on compaction, append/replacement or destruction. |
| Hull `mp_chunks_drive`, `7a2f9e9ab7c2756e3d50443c830ed36aba6d0161`, `src/hull/runtime/lua/mod_request.c:507` | Obtains the pointer/length pair through separate local output slots. On PART_DATA it passes them to `lua_pushlstring` and returns one Lua result. On NEED_DATA it parks, and the continuation checks `hl_lua_async_k_ok` before invoking the driver again. | In addition to Keel's output effect, the client needs a copy-to-VM contract that discharges its temporary input loan; suspension requires separate effects for retained iterator state, reentry and cancellation. The separate branch inspecting `hl_lua_async_k_ok` does not itself establish iterator retirement. |

Neither source file had local modifications at inspection. No historical certificate was relabeled, and neither function received a general-engine verdict.
