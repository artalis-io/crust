# F3 frozen measurement

Three distinct cohorts of twenty definitions were evaluated. The first two were used during development. The last was independently selected and sealed before changing the implementation. All counts concern these exact definitions and configured TUs.

| Cohort | F2 receipts | Native compile | Configured admission | Proposed overlays | Reported bound | CFG | Native ownership reported | Correspondence + Lean | Caller lifecycle |
|---|---:|---:|---:|---:|---:|---:|---:|---:|---:|
| Original R7 | 3 | 20 | 19 | 8 | 6 | 6 | 2 | 6 | 0 |
| F2 holdout, now development | 3 | 20 | 20 | 6 | 6 | 6 | 1 | 6 | 0 |
| Independent F3 holdout | — | 20 | 20 | 6 | 4 | 4 | 0 | 4 | 0 |

The scope of a verified_provider receipt is a parametric function under its entry premises. A verified_with_trust release receipt relies on the contracted callee. Each independent replay is checked against source correspondence. No corpus caller discharged the provider preconditions. Missing overlays record assessed representational boundaries; they are not executed ownership counterexamples.

## Original R7

| Function | Receipt or first blocker | Evidence or required relationship |
|---|---|---|
| kl_datagram_provider_caps | verified_provider | Signedness, rank, width and exact load are bound under shared entry premises. |
| hl_http_stream_buffered | verified_provider | Signedness, rank, width and exact load are bound under shared entry premises. |
| bn_model_arch_has_ffn_gate | verified_provider | Signedness, rank, width and exact load are bound under shared entry premises. |
| ifn_safetensors_count | verified_provider | Signedness, rank, width and exact load are bound under shared entry premises. |
| kl_http_response_status | missing execution semantics | Needs scalar argument plus writable receiver field in a standalone public method. |
| hl_pv_reader_init | missing contract expressiveness | Needs multi-field initialization and a receiver field borrowing an external span. |
| read_u16 | missing execution semantics | Needs actual memcpy and range precondition supplied by reader_ok, plus cursor mutation. |
| luaZ_init | unsupported external effect | A receiver initialization contract must cover stored callback and context identities. |
| hl_exec_reply_free | missing contract expressiveness | A consume-only scalar summary would hide the two owned child obligations. |
| ifn_foundation_local_default_release | verified_with_trust | External consume effect under the declared base and allocator preconditions. |
| fw_free_json | verified_with_trust | External consume effect under the declared base and allocator preconditions. |
| gguf_strdup | missing execution semantics | Needs input string termination, byte-size computation, initialized copy, and nullable return owned by caller. |
| sh_json_buf_take | missing execution semantics | Needs conditional move from an owned field to the result and scalar postconditions. |
| ifn_stream_destroy | unsupported external effect | Needs a pointer-to-owning-slot effect, nondestructive busy return and indirect allocator. |
| stage_release | missing contract expressiveness | Needs field ownership, sized release and unconditional post-release reset. |
| hl_async_backend_keel_wrap | missing contract expressiveness | Needs nullable owner result with a lifetime-dependent borrowed child and initialization fields. |
| hl_sandbox_kernel_available | configured frontend admission | Clang rejected production TU: /private/tmp/crust-r6-qualified/projects/hull/src/hull/sandbox.c:153:25: error: '/*' within block comment [-Werror,-Wcomment] |
| bn_model_load_policy_dense_float_weight_type | missing frontend lowering / external scalar provider import |  unsupported scalar return |
| ralph_lp_external_unregister_glpk_oop | unsupported external effect | A pure scalar result summary would omit provider registration effects. |
| kl_systemd_listen_fd | unsupported external effect | Needs external process-environment effects and inherited descriptor result in the callee contract. |

External declaration rows: 10. Inline annotations: 0. Production source modifications: 0. Sum of per-function subprocess times across concurrent workers: 187.4 seconds.

## F2 holdout, now development

| Function | Receipt or first blocker | Evidence or required relationship |
|---|---|---|
| kl_datagram_truncated | verified_provider | Signedness, rank, width and exact load are bound under shared entry premises. |
| hl_cap_gpu_device_count | verified_provider | Signedness, rank, width and exact load are bound under shared entry premises. |
| bn_backend_session_gpu_cached_op_count | verified_provider | Signedness, rank, width and exact load are bound under shared entry premises. |
| ifn_tool_calls | verified_provider | Signedness, rank, width and exact load are bound under shared entry premises. |
| ct_collision_get_count | verified_provider | Signedness, rank, width and exact load are bound under shared entry premises. |
| kl_drain_set_max_size | missing execution semantics | Requires a standalone behavioral contract that establishes the following effect: Write the supplied limit to the live receiver only when nonnull. |
| kv_clear_err | missing execution semantics | Requires a standalone behavioral contract that establishes the following effect: Initialize byte zero of the error buffer under exclusive access. |
| bn_sampler_reset_recent | missing execution semantics | Requires a standalone behavioral contract that establishes the following effect: Reset both cursor fields without losing any allocation. |
| ct_lod_init | missing contract expressiveness | Requires a standalone behavioral contract that establishes the following effect: Initialize an empty record with no child and zero count and capacity. |
| agg_free | missing contract expressiveness | Requires a standalone behavioral contract that establishes the following effect: Release the buffer child while retaining the outer record. |
| wasm_free | verified_with_trust | External consume effect under the declared base and allocator preconditions. |
| ifn_tool_destroy | unsupported external effect | Requires a standalone behavioral contract that establishes the following effect: Use the allocator stored in the object to consume the nonnull turn. |
| kl_dgram_slots_free | missing contract expressiveness | Requires a standalone behavioral contract that establishes the following effect: Release an owned block through its allocator and reset the record when present. |
| bn_backend_session_clear_gpu_cached_ops | missing execution semantics | Requires a standalone behavioral contract that establishes the following effect: Reset both cache flags on a nonnull receiver. |
| hl_cap_crypto_key_free | unsupported external effect | Requires a standalone behavioral contract that establishes the following effect: On nonnull input zero the key before consuming the allocation. |
| sh_arena_free | missing contract expressiveness | Requires a standalone behavioral contract that establishes the following effect: Release the backing buffer before the nonnull arena owner. |
| ct_lod_free | missing contract expressiveness | Requires a standalone behavioral contract that establishes the following effect: Release the rules array then reinitialize the record with the helper. |
| ifn_infer_free | unsupported external effect | Requires a standalone behavioral contract that establishes the following effect: On nonnull allocation delegate release to the options callback and matching context. |
| dns_free_self | unsupported external effect | Requires a standalone behavioral contract that establishes the following effect: Release the resolver using its stored allocator and the exact object extent. |
| luaZ_read | unsupported external effect | Requires a span-producing refill callback and a buffer-copy postcondition. |

External declaration rows: 7. Inline annotations: 0. Production source modifications: 0. Sum of per-function subprocess times across concurrent workers: 153.1 seconds.

## Independent F3 holdout

| Function | Receipt or first blocker | Evidence or required relationship |
|---|---|---|
| kl_datagram_dropped | verified_provider | Signedness, rank, width and exact load are bound under shared entry premises. |
| bn_moe_cache_gate_bytes | verified_provider | Signedness, rank, width and exact load are bound under shared entry premises. |
| ct_pbf_get_label_count | verified_provider | Signedness, rank, width and exact load are bound under shared entry premises. |
| bn_backend_session_gpu_cached_has_logits | verified_provider | Signedness, rank, width and exact load are bound under shared entry premises. |
| hl_my_writer_reset | standalone effect unavailable | Requires a standalone behavioral contract that establishes the following effect: Write zero length and error to the receiver without freeing storage. |
| kl_dgram_send_set_closing | standalone effect unavailable | Requires a standalone behavioral contract that establishes the following effect: On nonnull input update closing with normalized boolean. |
| ct_label_set_point_offset | standalone effect unavailable | Requires a standalone behavioral contract that establishes the following effect: On nonnull receiver write the nonnegative clamped offset. |
| hl_my_writer_init | standalone effect unavailable | Requires a standalone behavioral contract that establishes the following effect: Establish an empty writer with null buffer and cleared capacity and error. |
| fw_free_snapped_stations | configured binding or lowering |  contract declaration binding failed for fw_free_snapped_stations |
| fw_api_free | configured binding or lowering |  contract declaration binding failed for fw_api_free |
| ct_collision_free | standalone effect unavailable | Requires a standalone behavioral contract that establishes the following effect: Release owned cells before releasing nonnull grid. |
| kl_decompress_stream_free | standalone effect unavailable | Requires a standalone behavioral contract that establishes the following effect: When an installed decompressor exists invoke its destroy operation and clear the child field. |
| ifn_http_free | standalone effect unavailable | Requires a standalone behavioral contract that establishes the following effect: If the allocation exists route destruction through the configured allocator and context. |
| bn_backend_model_bind_gpu | standalone effect unavailable | Requires a standalone behavioral contract that establishes the following effect: When backend exists store the GPU reference and clear disabled flag. |
| hl_exec_buf_free | standalone effect unavailable | Requires a standalone behavioral contract that establishes the following effect: Release the owned payload through the associated allocator with its capacity, then clear descriptor. |
| ifn_keel_port | standalone effect unavailable | Requires a standalone behavioral contract that establishes the following effect: Conditionally query the transport server and convert the result to the returned port type. |
| kl_datagram_send_queued | standalone effect unavailable | Requires a standalone behavioral contract that establishes the following effect: Query send queue only for a live core and propagate its scalar result. |
| ifn_safetensors_data_bytes | standalone effect unavailable | Requires a standalone behavioral contract that establishes the following effect: Under the extent invariant compute file byte count minus base; return zero when absent. |
| ct_label_placer_reset | standalone effect unavailable | Requires a standalone behavioral contract that establishes the following effect: Reset the collision child then clear placement count on a live receiver. |
| luaZ_fill | standalone effect unavailable | Requires a span-producing refill callback and a buffer-copy postcondition. |

External declaration rows: 8. Inline annotations: 0. Production source modifications: 0. Sum of per-function subprocess times across concurrent workers: 94.5 seconds.

## Adoption decision

The original target of ten receipts was missed by four; the independent target of eight was missed by four. All four new holdout receipts are nullable shared integer providers. Both preselected OTTO release wrappers call free directly, but their inputs point to complete record types at their definitions. The current base-pointer binder admits void, integer and incomplete record pointees in this profile. These are source-admission restrictions at contract binding. No ownership violation was demonstrated. The frozen verifier was unchanged after observing them.

The two development cohorts each increased from three to six receipts. The independent result shows reuse of the typed shared-read rule across applications. It supplies no independent production evidence for receiver mutation, child cleanup or complete caller lifecycles. The next architectural decision is whether to authorize a parametric writable receiver and frame theorem. Promoting an exclusive loan to a fresh local owner or treating a pointer field as an owned child would make these figures misleading.
