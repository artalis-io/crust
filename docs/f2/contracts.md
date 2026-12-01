# Contract reach and migration decisions

The original experiment selected twenty definitions and supplied eight candidate standalone overlays. Six of the eight functions admitted by the old frontend had no adequate overlay. Opening the other translation units exposed additional contract gaps. The table records the required observable effect for each original selection. A local operation in the CFG does not by itself establish a public method's entry premises, frame and postcondition.

| Definition | Required relationship and current boundary |
|---|---|
| kl_datagram_provider_caps | Nullable shared input, returning an unsigned member. The scalar arithmetic domain distinguishes signedness, but the replayed inspection graph and entry proof instantiate signed int. |
| hl_http_stream_buffered | Same relationship with a size_t result. The contract, return conversion, field operand and replay must agree on the target type. |
| bn_model_arch_has_ffn_gate | Nullable signed-int inspection fits the existing provider contract. A conditional return required configured branch lowering and independent path correspondence. |
| ifn_safetensors_count | Nullable unsigned metadata inspection has the same typed provider-interface limitation as the first two rows. |
| kl_http_response_status | Receiver write permission and an updated field related to the actual scalar argument. Closed typed stores exist. Exporting the mutation of an incoming receiver needs a compositional public contract and replayed outgoing frame. |
| hl_pv_reader_init | Multiple field writes including a stored reference to an externally owned span. The retained borrow must survive return. |
| read_u16 | A cursor advances after a checked byte copy. Needs the helper's range fact, destination initialization and a postcondition relating old and new cursor. |
| luaZ_init | Initializes function pointer, context, runtime and cursor fields. Erasing stored pointer identities would lose dependencies for later calls. |
| hl_exec_reply_free | Owns multiple children. A grouped destructor can describe some aggregate frees but a standalone one-argument consume cannot prove the nested releases. |
| ifn_foundation_local_default_release | Consume one designated base, frame the other arguments, apply the external deallocator effect. |
| fw_free_json | Same consume relationship after implicit object-pointer conversion. Conversion leaves ownership and allocator provenance unchanged. |
| gguf_strdup | Return a nullable new owner with bytes initialized from a terminated source up to the computed extent. A declaration of allocation alone omits the copy and read bounds. |
| sh_json_buf_take | Move a child to the result conditionally and reestablish the remaining receiver's metadata. A whole-receiver consume would have different effects. |
| ifn_stream_destroy | Pointer to owner slot, nondestructive busy return and indirect allocator call. Each feasible result needs its own resource state. |
| stage_release | Release the owned field through its matching allocator and size, then reset metadata on each return. Field access and standalone sized-release effects must compose. |
| hl_async_backend_keel_wrap | Nullable new owner retaining a borrowed child. Requires a checked lifetime relationship in the returned aggregate. |
| hl_sandbox_kernel_available | Scalar delegation on the measured platform. The configured audit stops first at a diagnostic in an unrelated function. |
| bn_model_load_policy_dense_float_weight_type | Scalar call across a TU boundary. The controlled cross-unit resource-provider profile does not import an arbitrary scalar helper proof. |
| ralph_lp_external_unregister_glpk_oop | Updates external registration. A scalar-only contract would discard a global effect. |
| kl_systemd_listen_fd | Reads process environment and returns an inherited descriptor. A numerical result alone cannot establish handle provenance. |

## Next priorities

1. Share a declaration-bound typed result signature between entry, field load, return and receipt generation. Start with the three unsigned inspector refusals. The present wire and proof scope must be extended consistently before those receipts can be issued.
2. Expose existing exclusive receiver and typed store operations through standalone pre/post field relations. Qualify caller frame preservation on both branch outcomes before attributing any new public-method coverage.
3. Reuse place projections for child moves and multi-child cleanup. Distinguish converting an existing package proof to a standalone effect from adding support for arbitrary ownership graphs.
4. Pin production warning policy separately from language/ABI controls and investigate selected-closure diagnostics. The current warning-as-error refusal loses one production TU. Never suppress a diagnostic indicating an ABI change or hidden execution simply to admit the TU.
5. Keep callback retention, process-environment effects and other external protocols outside verified standalone contracts until precise effects and evidence are available.

No source annotations or production edits were required to make the three development receipts. Declaration overlays and external allocator assumptions still contribute to the cost and scope of those receipts.
