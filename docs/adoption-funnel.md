# Where the original seventeen functions stop

Three definitions reached the ownership engine, independent whole-CFG arithmetic checking and a whole-function verdict. Ten of the thirteen refusals occurred in the source-text preprocessing gate of the annotation frontend. Relaxing the ownership calculus cannot change any of those ten first refusals. Eight of the ten definitions already clear the general contract frontend’s separate Clang operand audit. That audit does not construct an ownership CFG. The two miniz inputs exceed that frontend’s 96 MiB JSON AST budget. [Individual observations and source locations](../tests/ownership_adoption/corpus/funnel.json)

## Measurement and scope

The denominator is the original, unchanged set of 17 preselected production definitions. The original freeze is `1de856cfe66139353e0cac5435093ee318252dacb4aa091f34bb916031876fde`. A separate native measurement compiled each distinct pinned primary TU to an object on the recorded Clang 22.1.8 arm64 macOS C11 profile. A filtered AST pass confirmed each function has a definition in that profile, including static inline and implementation-macro cases. The native measurement establishes translation and code-generation success for the TUs; it establishes neither linking nor functional correctness. The rest of the table uses the frozen runner’s positive receipts and its first machine refusal, interpreted against the driver order. Counts refer to stages achieved cumulatively. A refused operation is excluded from that stage’s successful count.

| Stage | Selected definition | Including named-client/acquisition attempts |
|---|---:|---:|
| Native compilation | 17/17 (100%) | 17/17 (100%) |
| Header and preprocessing admission | 7/17 (41.2%) | 7/17 (41.2%) |
| Declaration and ABI admission | 4/17 (23.5%) | 5/17 (29.4%) |
| Applicable contract admitted | 4/17 (23.5%) | 5/17 (29.4%) |
| Completed typed CFG | 3/17 (17.6%) | 4/17 (23.5%) |
| Supported source-correspondence checks | 3/17 (17.6%) | 4/17 (23.5%) |
| Ownership analysis | 3/17 (17.6%) | 4/17 (23.5%) |
| Arithmetic assessment returned | 3/17 (17.6%) | 4/17 (23.5%) |
| Independent witness accepted | 3/17 (17.6%) | 4/17 (23.5%) |
| Whole selected definition verified under its contract | 3/17 (17.6%) | 3/17 (17.6%) |

The second column counts only a CFG belonging to the selected definition. Four declarations have an ownership interface checked against the real C definitions: the three json-c functions and the internal-linkage HTSlib getter. For that getter, the proof-producing graph belongs to the acquired client. The third column includes that graph. It also counts the successfully admitted ABI and conditional allocator overlay of the separate acquisition wrapper that tries to call `kputc`. Lowering stops inside the initializer before the first append. The wrapper’s ABI does not establish a general contract for `kputc`.

“Arithmetic assessment returned” includes the explicit `unsupported` whole-CFG arithmetic judgment for the acquired HTSlib client. The count of **accepted independent whole-CFG arithmetic judgments is 3/17 in either column**. Source-correspondence checks cover selected operands and edges; none of these receipts proves full C-to-graph refinement. Header admission in this table means the verifier admitted the preprocessed source sufficiently to attempt declaration, reachable-call or body analysis. For curl, preliminary parsing succeeded but the separate native operand audit was never reached. In the non-v3 driver the JSON schema is parsed before the AST is built. The cumulative “applicable contract” stage requires a usable ABI-bound contract. Merely deserializing JSON would inflate the count for the refused Keel overlay. Eight successful secondary operand audits are independent probes. They contribute zero to the primary funnel.

## Seventeen results

A means new semantic capability, B means lowering to an established category of CFG operation, C means declarative contract support, D means removing an incidental admission restriction while retaining semantic checks, and E means integration or toolchain correction. The action column addresses the *first* obstruction. Further requirements are source observations and may need a different category. “Unsupported” describes a defined verdict on a compiling TU. Thirteen such outcomes do not establish thirteen correct programs.

| Function | Primary result or obstruction | First action | Additional source obligation or scope |
|---|---|---|---|
| json-c `array_list_new2` | Verified with trust | — | Two nullable allocations, checked size scaling, zero logical length, child failure releases parent. |
| json-c `array_list_shrink` | Verified with trust | — | Checked shrink and growth-helper paths apply to the empty-list invariant. The preserving replacement contract covers failure. |
| json-c `array_list_free` | Verified with trust | — | The declared zero length excludes callback invocation. Destruction with populated elements needs verified callback effects. |
| HTSlib `ks_str` | Conditional acquired-client verification; standalone symbolic contract unavailable | C | Direct owned-field return draws its extent and initialized prefix from an assumed entry inventory. |
| HTSlib `kputc` | Missing lowering of an assignment used as a value in `ks_initialize` | B | Closed wrapper stops before `kputc`. The real body also needs growth, postincrement index, terminator initialization, and target character conversions. |
| curl `Curl_get_line` | Missing lowering for a compiler builtin during reference closure | B | Treating all referenced functions alike prevents ABI admission. External input/strlen/append effects and a loop over initialized stack spans still require evidence. |
| Keel `kl_http_body_reader_buffer` | Declaration/ABI restriction on a typedef naming an anonymous struct | B | The attempted overlay omits actual allocator instance, full representation and callback-bearing embedded interface. Tag resolution alone cannot verify it. |
| Keel `kl_realloc` | Preprocessing directive admission | D | Dispatches directly through the allocator’s stored function and context. A verified dispatch or explicit provider contract must cover old/new sizes and both outcomes. |
| Keel `buf_on_data` | Preprocessing directive admission | D | Needs enclosing recovery, arithmetic under the zero-limit configuration, live input range, resize, initialized span copy, and logical-length update. |
| Keel `buf_destroy` | Preprocessing directive admission | D | Actual synchronous child-before-parent release needs matching sized-instance effects and base recovery. |
| Hull `hl_arena_rewind` | Sibling-header naming restriction | D | Guarded size-field update needs basic lowering. Stateful suffix-view invalidation and provenance of a mark are separate obligations if included in the guarantee. |
| Hull `lua_get_buffer` | Preprocessor/extension admission | D | Success binds output data and length to one selected Lua value. Closed-state, backing lifetime and output aliasing matter; failure gives no borrowed result. |
| Hull `mp_park_and_yield` | Preprocessor/extension admission | D | Conditional ownership of the continuation crosses a reentrant callback and suspension. This is a genuine external-retirement boundary. |
| stb_image `stbi_load_from_memory` | Preprocessor/extension admission | D | Its stack decoder context borrows input while decoded pixels have independent ownership. Helper effects include scalar outputs. |
| stb_image `stbi_image_free` | Preprocessor/extension admission | D | Default macro configuration releases a raw allocation. The release operation already exists. The record/lifecycle schema prevents an ordinary scalar-owner contract. |
| miniz `mz_zip_reader_extract_to_heap` | Preprocessor/extension admission | D | Secondary contract frontend hit AST budget. Optional size output, conditional cleanup, nullable owner and allocator callbacks need linked effects. |
| miniz `mz_zip_reader_end` | Preprocessor/extension admission | D | Secondary contract frontend hit AST budget. The helper dispatches cleanup by mode and nullable state, releases children and may close a file. |

The raw-text refusal often precedes the function by hundreds of lines. Keel’s allocator TU uses an angle-bracket public include. Hull’s rewind TU includes `hull/utils/alloc.h`, a path outside the allowed sibling basename grammar. The first banned sequence in the stb and miniz primary files is a line continuation at lines 549 and 924. The `lua_get_buffer` TU includes a sibling header containing the ordinary string literal `"__hull_lua"`; the scanner rejects double underscores even inside literals. The multipart Lua TU contains a continued macro definition after the selected function. These facts identify admission-policy choices independently of uncertainty about the body’s semantics.

D requires maintaining the actual preprocessing configuration, declaration identity and validation of reachable effects. Eight successes in a *separate* AST reader suggest reuse of an admission mechanism. They do not justify skipping executable header semantics. Similarly, `__builtin_object_size` is an intrinsic with target and argument-evaluation semantics. Supplying an ordinary trusted function contract to get past the closure check would be unsound for unsupported forms.

## Cost, trust and regression comparison

The original 17 functions required zero upstream edits. Ten temporary annotation designations covered the primary annotation route. The three json-c definitions shared one overlay with four function entries and three external primitives, and one 33.083-second measured invocation. The HTSlib acquired receipt required two external primitive contracts, an exclusive heap record with independent live child, length 1, capacity 8 and at least one initialized byte. Its 13.452-second invocation yielded a conditional client judgment. The closed HTSlib probe tried two overlays in a combined 7.640 seconds. Keel and curl tried approximate overlays and received no proof. Across distinct timed invocations the frozen baseline recorded 74.446 seconds of verifier time. The ten separate AST diagnostics and this additional native compilation are outside that total. The per-row contract objects, trust inventories, timings and witness sizes are retained in the [original receipt](../tests/ownership_adoption/corpus/local.json).

The baseline has 3/17 full restricted judgments, 1/17 conditional client judgments, 13/17 unsupported and 0/17 demonstrated violations. A future increase at native/header/ABI stages is a frontend gain. Only a new checked definition under equivalent obligations and an equal or smaller trust surface raises comparable verification coverage. New assumptions require their own comparison even if the status string is unchanged.

## Regeneration

Use the pinned sources and toolchain described in the [corpus instructions](../tests/ownership_adoption/corpus/README.md).

```sh
python3 -B tests/ownership_adoption/corpus/funnel.py \
  --keel ../keel --hull ../hull --curl /path/to/curl-8.11.1 \
  --clang /opt/homebrew/opt/llvm/bin/clang \
  --system /Library/Developer/CommandLineTools/SDKs/MacOSX.sdk/usr/include \
  --output /tmp/crust-funnel.json
```

The function-level cutoff classifications are reviewed interpretations of this exact baseline, separate from measured timings or independent verification events. Reassess them whenever verdicts, diagnostics, driver order or proof modes change.

## Candidate replay

The complete general engine was frozen again under manifest `cb72c659997f851a727fb0b05f4cc9ab2f8eb8692e459afd843533cdc6e6e060`. The 17 preselected source hashes, zero upstream edits and ten temporary designations were preserved. All 17 primary verdicts, diagnostics, proposed and assumed contracts, proof scopes, graph digests where emitted, arithmetic classifications and secondary AST observations matched the prior baseline. Both cumulative funnels above therefore also describe this candidate. Another clean native compilation confirmed all 17 definitions. The fifteen distinct recorded invocations summed to 28.120 seconds, versus 74.446 seconds on the first run. Host load, cache state and the scheduling of other qualification jobs were uncontrolled, so these one-shot measurements support no speedup estimate. [Candidate receipt](../tests/ownership_adoption/corpus/funnel-candidate.json) · [Per-function comparison](../tests/ownership_adoption/corpus/funnel-comparison.json)
