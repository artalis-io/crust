# Frozen production comparison

Each column has 20 preselected functions. A proposed overlay measures annotation effort. Only a checked binding and verified implementation establish that the effect applies. Counts are conservative where an intermediate stage has no success receipt.

| Stage | R7 baseline | R7 development corpus | Independent holdout |
|---|---:|---:|---:|
| Native compilation | 20 | 20 | 20 |
| Configured source admission | 8 | 19 | 20 |
| Proposed standalone overlay | 8 | 8 | 6 |
| Reported declaration binding | 1 | 3 | 3 |
| Common CFG evidenced | 0 | 3 | 3 |
| Confirmed correspondence | 0 | 3 | 3 |
| Explicit native ownership verdict | 0 | 2 | 1 |
| Source receipt with independent replay | 0 | 3 | 3 |
| Complete caller lifecycle | 0 | 0 | 0 |

## R7 baseline

| Function | Configured | Outcome or first refusal |
|---|---|---|
| kl_datagram_provider_caps | yes | contract declaration binding failed for kl_datagram_provider_caps |
| hl_http_stream_buffered | no | expected an application macro with an optional decimal value |
| bn_model_arch_has_ffn_gate | no | unsupported or conflicting compilation flags |
| ifn_safetensors_count | no | expected an application macro with an optional decimal value |
| kl_http_response_status | yes | Needs scalar argument plus writable receiver field in a standalone public method. |
| hl_pv_reader_init | no | expected an application macro with an optional decimal value |
| read_u16 | no | unsupported or conflicting compilation flags |
| luaZ_init | yes | A receiver initialization contract must cover stored callback and context identities. |
| hl_exec_reply_free | no | expected an application macro with an optional decimal value |
| ifn_foundation_local_default_release | no | expected an application macro with an optional decimal value |
| fw_free_json | yes | unsupported configured lowering: expected tracked owner of exact contract type |
| gguf_strdup | no | unsupported or conflicting compilation flags |
| sh_json_buf_take | yes | Needs conditional move from an owned field to the result and scalar postconditions. |
| ifn_stream_destroy | no | expected an application macro with an optional decimal value |
| stage_release | yes | Needs field ownership, sized release and unconditional post-release reset. |
| hl_async_backend_keel_wrap | no | expected an application macro with an optional decimal value |
| hl_sandbox_kernel_available | no | expected an application macro with an optional decimal value |
| bn_model_load_policy_dense_float_weight_type | no | unsupported or conflicting compilation flags |
| ralph_lp_external_unregister_glpk_oop | yes | A pure scalar result summary would omit provider registration effects. |
| kl_systemd_listen_fd | yes | Needs external process-environment effects and inherited descriptor result in the callee contract. |

Source modifications: 0. Inline annotations: 0. Proposed external declaration rows, including callees: 10. Summed subprocess durations across concurrent workers: 20.9 s.

## R7 development corpus

| Function | Configured | Outcome or first refusal |
|---|---|---|
| kl_datagram_provider_caps | yes | contract declaration binding failed for kl_datagram_provider_caps |
| hl_http_stream_buffered | yes | contract declaration binding failed for hl_http_stream_buffered |
| bn_model_arch_has_ffn_gate | yes | verified_provider |
| ifn_safetensors_count | yes | contract declaration binding failed for ifn_safetensors_count |
| kl_http_response_status | yes | Needs scalar argument plus writable receiver field in a standalone public method. |
| hl_pv_reader_init | yes | Needs multi-field initialization and a receiver field borrowing an external span. |
| read_u16 | yes | Needs actual memcpy and range precondition supplied by reader_ok, plus cursor mutation. |
| luaZ_init | yes | A receiver initialization contract must cover stored callback and context identities. |
| hl_exec_reply_free | yes | A consume-only scalar summary would hide the two owned child obligations. |
| ifn_foundation_local_default_release | yes | verified_with_trust |
| fw_free_json | yes | verified_with_trust |
| gguf_strdup | yes | Needs input string termination, byte-size computation, initialized copy, and nullable return owned by caller. |
| sh_json_buf_take | yes | Needs conditional move from an owned field to the result and scalar postconditions. |
| ifn_stream_destroy | yes | Needs a pointer-to-owning-slot effect, nondestructive busy return and indirect allocator. |
| stage_release | yes | Needs field ownership, sized release and unconditional post-release reset. |
| hl_async_backend_keel_wrap | yes | Needs nullable owner result with a lifetime-dependent borrowed child and initialization fields. |
| hl_sandbox_kernel_available | no | '/*' within block comment [-Werror,-Wcomment] |
| bn_model_load_policy_dense_float_weight_type | yes | unsupported scalar return |
| ralph_lp_external_unregister_glpk_oop | yes | A pure scalar result summary would omit provider registration effects. |
| kl_systemd_listen_fd | yes | Needs external process-environment effects and inherited descriptor result in the callee contract. |

Source modifications: 0. Inline annotations: 0. Proposed external declaration rows, including callees: 10. Summed subprocess durations across concurrent workers: 196.8 s.

## Independent holdout

| Function | Configured | Outcome or first refusal |
|---|---|---|
| kl_datagram_truncated | yes | contract declaration binding failed for kl_datagram_truncated |
| hl_cap_gpu_device_count | yes | contract declaration binding failed for hl_cap_gpu_device_count |
| bn_backend_session_gpu_cached_op_count | yes | verified_provider |
| ifn_tool_calls | yes | contract declaration binding failed for ifn_tool_calls |
| ct_collision_get_count | yes | verified_provider |
| kl_drain_set_max_size | yes | Requires a standalone behavioral contract that establishes the following effect: Write the supplied limit to the live receiver only when nonnull. |
| kv_clear_err | yes | Requires a standalone behavioral contract that establishes the following effect: Initialize byte zero of the error buffer under exclusive access. |
| bn_sampler_reset_recent | yes | Requires a standalone behavioral contract that establishes the following effect: Reset both cursor fields without losing any allocation. |
| ct_lod_init | yes | Requires a standalone behavioral contract that establishes the following effect: Initialize an empty record with no child and zero count and capacity. |
| agg_free | yes | Requires a standalone behavioral contract that establishes the following effect: Release the buffer child while retaining the outer record. |
| wasm_free | yes | verified_with_trust |
| ifn_tool_destroy | yes | Requires a standalone behavioral contract that establishes the following effect: Use the allocator stored in the object to consume the nonnull turn. |
| kl_dgram_slots_free | yes | Requires a standalone behavioral contract that establishes the following effect: Release an owned block through its allocator and reset the record when present. |
| bn_backend_session_clear_gpu_cached_ops | yes | Requires a standalone behavioral contract that establishes the following effect: Reset both cache flags on a nonnull receiver. |
| hl_cap_crypto_key_free | yes | Requires a standalone behavioral contract that establishes the following effect: On nonnull input zero the key before consuming the allocation. |
| sh_arena_free | yes | Requires a standalone behavioral contract that establishes the following effect: Release the backing buffer before the nonnull arena owner. |
| ct_lod_free | yes | Requires a standalone behavioral contract that establishes the following effect: Release the rules array then reinitialize the record with the helper. |
| ifn_infer_free | yes | Requires a standalone behavioral contract that establishes the following effect: On nonnull allocation delegate release to the options callback and matching context. |
| dns_free_self | yes | Requires a standalone behavioral contract that establishes the following effect: Release the resolver using its stored allocator and the exact object extent. |
| luaZ_read | yes | Requires a span-producing refill callback and a buffer-copy postcondition. |

Source modifications: 0. Inline annotations: 0. Proposed external declaration rows, including callees: 7. Summed subprocess durations across concurrent workers: 124.3 s.

## Interpretation

On original R7, configured admission exceeded the proposed 18/20 target. Eight definitions had candidate overlays, three yielded adequately bound and independently replayed contracts, three reached a complete CFG, and three received source receipts. The 12-contract, 10-CFG and 8-receipt targets remain unmet. The scalar delegation refusal originates in the lowerer after contract resolution, although the driver does not issue a successful binding receipt for that row. The stage table counts only reported successes.

The sealed holdout's two provider judgments concern bn_backend_session_gpu_cached_op_count and ct_collision_get_count. The third receipt verifies wasm_free under its external release contract. Each inspector assumes a live shared permission on the non-null path, initialized storage for the exact field and no unmodeled interfering writer. The release assumes an eligible base and the declared callee effect. None of these receipts proves all application callers supply the premises.

Of fourteen holdout rows without overlays, several update an exclusive receiver or clean up owned children, while others require retained callbacks or allocator-instance relationships. Three proposed inspectors failed binding. Keel returns uint64_t, the Inkleberry function returns unsigned, and Hull's signed-int getter takes a non-const receiver where the current binder requires a const-qualified pointee. All twenty compiled natively. The measured refusals supply no evidence of an ownership violation. Prioritize mutable receiver field relationships and typed scalar signatures before broader application adoption.
