# Independent C adoption trials

Four real definitions from three upstream projects received zero whole-function ownership judgments through the general C frontend. A separate client of libavif's public allocation API passed with two trusted contracts. An attempted json-c reserve proof also exercised the production role-overlay checker. These trials test adoption at the existing tool entry points. They do not measure correctness of the upstream libraries.

## Source selection and procedure

The selection used published source with no identified role in CRust's implementation, tests or M0–M12 certificates. Source files came from json-c 0.18, FFmpeg n8.0.1 and the musl distribution in Emscripten 4.0.1. The script pins SHA-256 for each downloaded source and the json-c header. It makes temporary copies. Each full-file trial adds the bundled annotation include and one `CR_VERIFIED` designation before the existing definition. No ownership annotation or trusted primitive is necessary to reproduce the first rejection. No upstream repository was edited.

The second trial retains the original signature and statements of each function, prepends minimal parse declarations and includes only the selected definition. This distinguishes the preprocessing gate from the signature gate. The artificial environments supply a native size type, prototypes and relevant field types, an inert FFmpeg debug assertion or a reduced directory definition as needed. They do not establish ABI equivalence or justify a production certificate.

| Independent definition | Resource pattern and desired judgment | Observed full-file / isolated result | Missing general mechanism |
|---|---|---|---|
| json-c `array_list_expand_internal` | On successful resizing, transfer the new element storage into `arr->array` and update capacity. Follow the actual zero-size and failure contracts separately. | CR901 / CR900 | Exclusive ordinary receiver, element counts versus bytes, replacement effect and scalar status return |
| json-c `array_list_new2` | Partial construction of list and separately allocated element vector. Callback installation retains the element destructor. The second allocation's failure must release the list. | CR901 / CR900 | Nullable returned concrete owner, contract-typed callback, scalable element ownership and partial construction |
| FFmpeg `av_dict_iterate` | The previous entry must come from the same current array. The returned interior entry expires on an invalidating dictionary operation. | CR901 / CR900 | Borrow with an optional dependent prior borrow, interior return, element extent and target pointer difference |
| musl `closedir` | Consume a directory stream, close its integer descriptor and release the stream even when the close result reports failure. | CR901 / CR900 | Consuming pointer parameter, linear scalar OS handle, independent release and returned status |

[json-c source](https://github.com/json-c/json-c/blob/json-c-0.18/arraylist.c) · [FFmpeg source](https://github.com/FFmpeg/FFmpeg/blob/n8.0.1/libavutil/dict.c) · [musl source in Emscripten](https://github.com/emscripten-core/emscripten/blob/4.0.1/system/lib/libc/musl/src/dirent/closedir.c)

CR901 in all four full-file invocations reports the frontend's lexical extension/preprocessing policy before opening project headers. CR900 in every extracted invocation reports “unsupported verified signature or redeclaration.” Each extracted target has only one declaration. The generic verifier accepts ordinary void results and restricted owning interface exports. Ordinary nonallocator pointer parameters are outside its definition profile. These results establish concrete adoption gaps. They do not establish violations or false-positive semantic diagnostics. None of the four reached ownership transfer analysis, so these cases also provide no estimate of false acceptance for accepted source.

## Existing declarative contracts

The positive control models a client obtaining an opaque `avifImage` and destroying it on the nonnull branch. It uses `CR_VERIFIED`, one `CR_OWN`, one `CR_MOVE`, and exactly two external contracts. Creation either returns null or a fresh unique object, and destruction consumes and discharges that object without retention, reentry or other hidden effects. These assumptions about the library remain trusted. The control client was written for the audit. It supplies evidence for the narrow but reusable mechanism for opaque pointer lifecycles. [libavif 1.1.1 API](https://github.com/AOMediaCodec/libavif/blob/v1.1.1/include/avif/avif.h)

| Client | Expected verdict | Actual verdict |
|---|---|---|
| Correct nullable lifecycle | Accept under the two external contracts | `verified_with_trust` |
| Suppress the final release | Reject live owner at exit | CR004 |
| Release twice | Reject consumed binding | CR001 |

There were zero observed misclassifications in these three controls. Two negative examples provide limited evidence. Assigning a trust contract to any entire target would evade the experiment.

## Production role-overlay trial

The production growth driver was tried on the complete unmodified json-c source and public header in a native LP64 configuration. The fixture supplies the five config-header macros needed for this compilation profile. The frozen production Clang frontend parsed 98 dependencies. The audited route rejected the attributed native SDK declaration of `realloc` with CR851. In an isolated diagnostic trial, a renamed external primitive bypassed the compiler's builtin declaration treatment. The checked definition still failed with `incompatible reserve helper`.

The overlay binds the helper and resize target by their actual names. Its mandatory allocator name has no source counterpart, so the trial uses an explicit placeholder, `libc`. json-c receives a list pointer and an element count. The profile requires six parameters including a domain pointer, a byte-buffer address, an extent address, used length, additional length and limit. Its resize ABI requires four arguments including old size and the explicit domain. The json-c primitive receives a base and byte count. No choice of role names can establish that ABI. The body can compute a zero request when both the old size and requested maximum are zero. Importing the positive-size replacement postcondition would also require callers to exclude this case or a separately established target-specific zero-size contract. The trial did not analyze reachability from public callers. Likewise, the package profile's enclosing interface projection and per-object destructor slot do not occur in json-c's constructor: its callback is an element destructor. Binding it to the enclosing destructor role would change the contract. [Reserve contract](../src/production/growth.md) · [Package profile](../src/production/verify.py)

## Reproduction

The audit used the native arm64 Clang 22.1.8 ASan/UBSan CRust build, with one new process per judgment. The JSON Lines output records elapsed wall milliseconds including process startup and refusal paths. A representative run took roughly 0.23–0.25 seconds per general-CLI invocation and 1.5–1.7 seconds per production frontend or overlay invocation. These are elapsed times on these fixtures, not normalized throughput. To rerun, download the three source files and json-c header from the following tagged URLs, then run the script.

```sh
mkdir -p build-audit-sources
curl -fLsS https://raw.githubusercontent.com/json-c/json-c/json-c-0.18/arraylist.c -o build-audit-sources/arraylist.c
curl -fLsS https://raw.githubusercontent.com/json-c/json-c/json-c-0.18/arraylist.h -o build-audit-sources/arraylist.h
curl -fLsS https://raw.githubusercontent.com/FFmpeg/FFmpeg/n8.0.1/libavutil/dict.c -o build-audit-sources/dict.c
curl -fLsS https://raw.githubusercontent.com/emscripten-core/emscripten/4.0.1/system/lib/libc/musl/src/dirent/closedir.c -o build-audit-sources/closedir.c

python3 tests/generality/independent.py build-m12/src/frontend/crust \
  --json-c build-audit-sources/arraylist.c --ffmpeg build-audit-sources/dict.c \
  --musl build-audit-sources/closedir.c --growth /opt/homebrew/opt/llvm/bin/clang \
  build-m12/src/production/libcrust-production-audit.so \
  /Library/Developer/CommandLineTools/SDKs/MacOSX.sdk/usr/include
```

The general-CLI trials also run without the optional `--growth` argument. [Experiment driver](../tests/generality/independent.py)
