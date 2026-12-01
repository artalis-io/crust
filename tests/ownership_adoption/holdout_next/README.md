# Additional function-level holdout

An independent reviewer selected these six definitions before the implementation agent saw their identities or results. The source manifest commitment is `f37f242032cae4a65c86c6b8abb9efc782f315a97dc14098fd8658a69f0dea92`. Both this cohort and the original 17 were retained in full. These six functions are new to the corpus, while their four projects already occur in the original corpus. Results measure the designated whole-function entry point on this selection; six failures there would not establish that all six functions require new ownership semantics.

Each row below describes the source at the pinned revision. The native harness produces a C11 object from the full production translation unit. Clang independently identifies the selected definition in that unit, which also handles internal and header-defined functions that might be eliminated from an optimized object. The sole source overlay on the primary verification trial is a verification designation. The checker receives zero additional trusted declarations, and the trial does not modify upstream sources. When admission stops before body checking, a second measurement runs the general declarative frontend's actual Clang and operand audit on the original definition. This supplies a separate diagnostic and never contributes a witness or an ownership judgment.

| Source function | Obligations observed on inspection after initial admission |
|---|---|
| Keel `stdlib_malloc` | Drops the context argument and returns the direct result of standard allocation. Raw owner result, byte-request operand and allocator policy are needed. Keel's caller may pass zero; a positive-only contract would narrow that API. |
| Keel `stdlib_free` | Drops the context and size arguments and calls `free(ptr)`. Active base ownership or a null input and an explicit libc release contract suffice for the resource behavior. The caller-supplied size is unused. |
| Hull `hl_arena_mark` | Returns zero for null arena, otherwise reads the unsigned `used` field. A short-lived shared receiver plus initialized scalar field access suffice. A returned scalar does not itself constitute an escaping arena loan. |
| Hull `hl_arena_memdup` | Checks nullable inputs, calls an arena allocator, and conditionally copies `n` bytes before returning the region dependency. Readable input, writable destination, disjointness and zero-length policy need contracts. |
| stb_image `stbi_info_from_memory` | Builds a local context over an external input span, dispatches format probes and passes dimension/channel output pointers. The selected function does not return an owner. Entry span validity, output aliasing and helper effects matter. |
| miniz `mz_free` | Calls a single allocator macro on its input. The default configuration resolves it to libc release. Other macro configurations need separate provenance. The file also defines many unrelated archive functions and stresses the frontend’s whole-TU resource budget. |

## Reproduce

Use the options in the original corpus's [build and source instructions](../corpus/README.md). With this directory as the working directory, run the following command and provide absolute paths for the source checkouts and binaries.

```sh
python3 -B run.py --keel /path/to/keel --hull /path/to/hull \
  --build /path/to/crust/build --clang /path/to/clang \
  --system /path/to/sdk/usr/include --lean /path/to/lean \
  --output /tmp/holdout.json
```

The optional `--expected-engine` pins the engine identity; an alternate Lean launcher additionally requires `--lean-runtime`. The harness uses the original corpus's immutable verifier snapshot, tool hashing, pinned archives and accounting. Wall times represent local measurements rather than a benchmark. Ordinary compilation of the selected unit and a function-targeted AST audit have separate result fields. Native compilation does not prove memory safety or execution behavior.

## Local comparison

All six selected translation units compiled to native objects on both runs. Whole-function verification stopped at header or preprocessing admission for 6/6 in both. The independent contract frontend audited source operands for 5/6. The miniz translation unit exceeded its AST budget. No function reached ownership analysis, arithmetic analysis or independent witness checking. Each trial used one designation, zero additional trusted contracts and zero upstream edits. Zero demonstrated violations were observed. These results have their own denominator and do not change the original 17-function baseline.

| Function | Baseline verification time (ms) | Candidate verification time (ms) | Candidate secondary operand audit |
|---|---:|---:|---|
| `stdlib_malloc` | 798 | 808 | 2 events |
| `stdlib_free` | 247 | 222 | 1 events |
| `hl_arena_mark` | 249 | 208 | 2 events |
| `hl_arena_memdup` | 215 | 220 | 12 events |
| `stbi_info_from_memory` | 213 | 221 | 5 events |
| `mz_free` | 213 | 220 | AST exceeds admission budget |

Baseline verifier manifest `1de856cfe66139353e0cac5435093ee318252dacb4aa091f34bb916031876fde`, candidate `cb72c659997f851a727fb0b05f4cc9ab2f8eb8692e459afd843533cdc6e6e060`. The [original-engine measurement](baseline.json) and [candidate measurement](local.json) retain the per-stage evidence. The later harness additionally records its own file hashes.
