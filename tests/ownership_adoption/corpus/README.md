# Frozen general verifier adoption corpus

The cohort fixes source bytes, functions, intended effects and assessment mode before measuring the candidate. A reviewer selected four holdout functions in two projects without consulting the implementation agents about their identities. Both projects are independently authored and distributed in the pinned Hull checkout. The stb trial uses the upstream implementation macro and default allocator configuration. The miniz trial uses its ordinary host defaults. The provider and client fixtures around previously qualified packages are local experiment inputs. Results for one function or client do not measure library-wide coverage.

| Scope | Selection |
|---|---|
| Baseline production definitions | json-c 0.18 construction, shrink and destruction on the declared restricted list invariant |
| Borrow and construction boundaries | HTSlib 1.21 acquired-string access and closed-entry first append |
| Mutable storage | curl 8.11.1 whole-line accumulation using a dynbuf |
| Production consumers | Keel buffer-reader factory, data handler, destructor and allocator-instance wrapper; Hull arena rewind, data span output and continuation parking |
| Unseen holdouts | stb_image 2.30 memory-input image loader and matching free; miniz heap extraction with size output and archive-reader shutdown |

Run on the pinned arm64 macOS C11 profile with Clang 22.1.8 and Lean 4.19. Supply read-only Keel and Hull checkouts containing the revisions in the cohort, the Hull Keel submodule with its referenced commit, and curl 8.11.1. The harness archives the pinned Git trees into temporary directories and checks each primary file digest. A later unrelated upstream commit cannot alter those snapshots. Source byte pins and existing licenses remain with the originating fixtures and repositories.

```sh
python3 -B tests/ownership_adoption/corpus/run.py \
  --build build --clang /opt/homebrew/opt/llvm/bin/clang \
  --system /Library/Developer/CommandLineTools/SDKs/MacOSX.sdk/usr/include \
  --lean /path/to/lean-4.19/bin/lean --keel ../keel --hull ../hull \
  --curl /path/to/curl-8.11.1 --output /tmp/crust-adoption.json
```

The optional local SHA-checked module cache takes `--lean /path/to/cached-lean --lean-runtime /path/to/lean`. The output binds both module files and the underlying executable. The harness runs an immutable private copy of general C++ and Python source, public annotations, shared Lean sources, frontend and kernel binaries, and the admission plugin. It checks the original and copied manifest before and after the trials. The external compiler and Lean remain toolchain assumptions; the hashes identify the tested implementations. Local baseline build provenance and full C-to-CFG refinement remain separate obligations.

## Interpreting a trial

* The three json-c functions share a linked invocation. Each has its own CFG and ownership witness. Time reported for the invocation is shared across its functions and must not be summed.
* HTSlib's acquired view has a source-checked getter and an independently checked specialized client, with an explicit initial inventory. Its result has a separate category. The closed-entry trial attempts the actual initializer and first append through the existing conditional allocator overlay.
* curl and the Keel package trial invoke the general declarative verifier on real C. Their overlays express the closest available resource package; a refusal establishes a limitation on that attempted encoding. An accepted incomplete encoding requires manual review.
* Each annotation trial first parses the full pinned C11 source with production headers. Clang identifies the designated definition. A temporary copy inserts one verification designation. The general frontend attempts this whole function. For additional diagnostic resolution, the general contract frontend's real AST/operand admission pass independently examines the selected original definition. Passing syntax or operand admission carries no ownership verdict. The corpus introduces no substitute C implementations, trusted destructor or synthesized proof.
* An unsupported row gives the verifier's earliest observed refusal. Downstream requirements inferred from the source include allocator-instance callback dispatch, arena savepoint invalidation, borrowed outputs tied to a Lua value and continuation retirement. These are inspection findings. A rejected safety violation requires an actual ownership counterexample. There is no basis to count an unsupported function as unsafe or proved valid.
* The denominator is all distinct preselected production functions. Adapter/client fixtures and historical specialized certificates are excluded. Holdout and known-target denominators are reported separately. An absent dependency, wrong source revision or failed qualification TU invalidates the run.

## Recorded local result

The [machine-readable run](local.json) binds 60 frozen source and binary inputs and the external tool hashes. It covers 17 distinct functions in seven projects. Three json-c definitions received independently checked ownership and arithmetic judgments under their restricted contracts. One HTSlib getter received conditional coverage in the acquired client's graph. Thirteen functions were unsupported. No row demonstrated a resource violation.

| Population | Distinct functions | Verified whole functions under trust | Conditional call sites | Unsupported |
|---|---:|---:|---:|---:|
| Previously used projects | 13 | 3 | 1 | 9 |
| Unseen projects | 4 | 0 | 0 | 4 |
| All projects | 17 | 3 | 1 | 13 |

Keel had zero accepted functions out of four and Hull zero out of three. The attribute frontend refused production preprocessing on ten attempted designations. Eight of those ten definitions cleared the separate general contract frontend's AST and operand admission. For both miniz functions the translation unit exceeded that frontend's 96 MiB serialized AST budget. These staged results leave their function bodies unproved. HTSlib's closed acquisition encountered a nested assignment, curl's trial reached a missing builtin contract, and the general Keel factory overlay encountered incompatible private record representation. All measurements are local.

## Source-level contract gaps

These observations distinguish a contract that the application needs from the first refusal encountered by the tool.

| Actual function | Resource operation and external dependency |
|---|---|
| `kl_realloc` | Dispatch through the caller's allocator instance, with old and new byte counts and allocator-specific failure semantics. The validity of the callback table is a precondition. |
| `kl_http_body_reader_buffer`, `buf_on_data`, `buf_destroy` | Construct two allocations through an instance, transfer their combined obligation through an embedded interface, grow the child, then release child and parent with their own sizes. |
| `hl_arena_rewind` | Change the used offset of the same arena without freeing its backing allocation. Storage above the mark loses logical validity. Capacity containment alone cannot establish mark provenance. |
| `lua_get_buffer` | Success selects one of several backing objects. Pointer and length are returned together through an output slot. Validity depends on the selected Lua value staying live and the underlying object staying open. |
| `mp_park_and_yield` | A successful registration can retain the continuation or invoke its resume callback immediately. Failure destroys the unregistered continuation. Lua may yield; the callback/retirement protocol remains an external obligation. |
| `stbi_load_from_memory` | A borrowed input byte span is independent of the returned owned pixels. Multiple caller-provided integer output locations receive dimensions and channel information. |
| `stbi_image_free` | The default configuration releases the returned allocation base directly. It accepts a scalar `void *` owner; the declarative package provider profile expects a private record. Alternative allocator configurations need their own contract and profile. |
| `mz_zip_reader_extract_to_heap` | The optional output size is set to zero on entry and to the allocation size on success. A callback allocator acquires the raw byte owner. Extraction failure calls the matching free callback before returning null. |
| `mz_zip_reader_end` | Cleanup depends on archive mode, nullable internal state and its stored callbacks. The outer archive record belongs to the caller. |

The corpus records the first machine refusal even when these later semantic requirements are visible on inspection. Each release of this corpus should retain the negative population and the distinction between call-site coverage and verified provider contracts.
