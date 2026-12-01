# Independent review

## Verdict

A sequential C11 ownership profile is a useful first verification target for all five repositories. An end-to-end memory safety claim for any of the five needs evidence about boundaries that can keep memory accessible after the initiating function returns. A "trusted submit" contract that simply returns an integer cannot establish when it is safe to reclaim the submitted bytes. These examples were selected independently of the syntax census and existing frozen adoption judgments.

| Project and source | Counterexample to an overly strong rule | Required qualification |
|---|---|---|
| Keel, `src/event_iocp.c:1283–1300` | `CancelIoEx` sets cancellation in motion while the operation's life/operation-kind pair may still be in the registry. The retirement predicate returns PENDING until the entry disappears. | Windows drain and identity matching are proof dependencies. A Darwin host's ready-event trace cannot be generalized to this backend. `src/event_iouring.c:841–849` explicitly uses a terminal CQE retirement contract on another backend. |
| Hull, `src/hull/cap/smtp_async.c:103–128,175–193` | A cancelled continuation drops its activation pointer but leaves an orphan registered while the worker may hold its context. The done callback or post-pool sweep reaps it. | Track VM activation, worker context, last callback use and runtime reference separately. A wrapper cannot return the context owner's permission at the cancellation call. |
| bitnet.c, `src/gpu_cuda.cu:11138–11188` | Host-to-device upload can return immediately after `cudaMemcpyAsync`. The reverse transfer explicitly synchronizes the stream on its successful async branch. Both guard an access using `offset + size` in size_t. | The two directions have different return guarantees. Establish a no-wrap premise, or use checked subtraction, before deriving containment. A wrapped runtime guard alone would leave out-of-bounds inputs in the purported accepted range. Caller constraints and CUDA error behavior need separate investigation before diagnosing an application defect. |
| Inkleberry, `src/infer_request.c:462–478`, `src/engine_runtime.c:32–35,76–107` | The request's atomic seal linearizes cancel/completion; the session lease is retained during reset. Reset can report an error and poison the session. Device reset work contains asynchronous memory operations and a sync. | Keep control-state linearization, session exclusivity and backend quiescence as separate obligations. For a failed synchronization operation establish what may still be live before permitting reuse. |
| OTTO, `shared/src/sh_worker_pool.c:36–47,105–140,148–169`; `shared/src/sh_pal_posix.c:170–174` | Creation can start fewer workers than requested. Stop signals the queue; join visits the slots for successfully created workers. The caller ignores the status of `sh_thread_join` and marks a slot joined. The stop field is declared volatile and is read and written in different threads. | A join-success contract requires success or an independently proved handle/protocol premise. Volatile alone supplies no C11 interthread happens-before relation. Do not assign a concurrency proof or a trusted quiescence guarantee to this wrapper. `shared/include/sh_worker_pool.h:121` places stop and join obligations on callers of free. |

## Counting and evidence

An independent walk of each pinned HEAD tree, counting all tracked regular paths by suffix without descending Gitlinks, gives the following controls. These totals include tests and in-tree vendors. Use the first-party production inclusion manifest for the coverage denominator. Workspace build products and nested checkouts can make a filesystem traversal produce substantially different totals.

| Project | All tracked .c paths | Important blind spot |
|---|---:|---|
| Keel | 401 | 87 under integrations, including tests and production platform-specific code. |
| Hull | 841 | 191 directly under the vendor tree before descending Gitlinks. `vendor/keel` and `vendor/wamr` are Gitlinks. Generated asset inputs appear through first-party `src/hull/build_assets.c:18`. |
| bitnet.c | 257 | Also 1 CUDA, 1 Objective-C, 75 Metal and 51 WGSL paths. The arena header attributes its lineage to OTTO at `include/sh_arena.h:2`. Cross-project file counts can count multiple maintained copies of the same design. |
| Inkleberry | 373 | 269 .c paths under vendor. `src/cuda_abi.h:1` is generated from a schema even though it lives under src. There are also 15 .cu paths across all directories. |
| OTTO | 462 | Production and tests are nested inside several products. The top-level directory name alone cannot classify them. There is a vendor Keel Gitlink. |

Use `git -C PROJECT ls-tree -r --name-only HEAD` to reproduce the tracked path controls. A host TU that parses under one configuration provides no measurement for an inactive Windows, CUDA or embedded branch. A shader body cannot count as a portable C definition. An occurrence under a macro invocation, a source operator token and a definition containing the feature are different units. Per-feature counts overlap. A union member access establishes no conclusion about which member was last written.

I checked the research AST observer on a fresh isolated C11 TU with an aggregate designated twice, an assignment through a volatile pointer, pointer compound addition, and a macro expanding two identical calls. The visitor saw both designators. It emitted two identical direct-call records at the single expansion location. With site-based de-duplication, the resulting count is one *source expansion site* even though the preprocessed expression evaluates two calls. The original visitor emitted the pointer compound addition as an assignment only and the volatile store as an assignment only. The revised census separately identifies these pointer and volatile cases. The macro multiplicity limitation remains. The macro callback runs before the AST's current function is known; any function attribution must be reconstructed from source ranges or reported unavailable.

## Rewrite and trust challenges

- Splitting an index post-increment into an index capture, use and increment requires object identity, a nonvolatile destination, noninterference with all other evaluated operands and equivalent evaluation on each branch. A macro can evaluate its argument twice; counting one call site does not justify moving the increment into the call.
- Blanket "failure preserves state" is incompatible with Hull's hex encoder. When the destination exists and has positive capacity, it writes its first byte before checking the source and capacity. This is observable on failure (`src/hull/utils/hex.c:15–23`). A branch contract can export this one initialized byte without inventing success.
- A zeroed object representation is not generally a portable proof of a null pointer, and cleared bytes cannot discharge a live owner. OTTO's `shared/src/sh_api.c:13–30` releases an owned body in the cleanup helper but the setter starts by clearing the enclosing record. The setter needs a vacant/released-entry precondition or a separately proved replacement protocol. For pointer fields, a target permitting the relevant all-bits-zero representations must be part of any proof relying on such a reset. Whole-record memset should not receive a generic "all fields valid" effect.
- A proof over packed weights must bind the byte range to the actual block format, including any tail or padding. Caller-oblivious element-count multiplications can overstate initialized data or understate a vectorized read. Require bounds for the whole permitted access including lookahead. Treat valid numeric model output as a separate property.
- Refusing to promise a count for future verified bodies can be more informative than a guessed percentage. Report a structural ceiling from measured functions, the known fully replayed lower bound and the fraction never parsed in the configuration. Feature counts alone cannot determine whether a caller satisfies a precondition or a destructor discharges every child on each path.

## Independent holdout

Five pinned production definitions exercise conditional output initialization, failure effects, machine arithmetic, modular helpers and nullable child ownership. The selection predates inspection of census totals or acceptance rates. Each includes its own design-entry conditions; no verifier was run on these definitions. The manifest contains source ranges, whole-file and excerpt SHA-256 digests, the exact native test driver and the proposed obligations. The OTTO case targets the aggregate extension. A Core implementation lacking a required proof capability must report it as unsupported. These are positive reference obligations for the design, with separate negative variations suggested below. [Holdout manifest](holdout.json)

Five out of five extracted programs compiled with Clang 22.1.8 on arm64 macOS in strict C11 mode and passed their boundary examples. This exercises the extracted whole definitions with minimal standard declarations, not the original complete TUs, callers or independent ownership witnesses. Run:

```sh
python3 docs/core-c11/replay-holdout.py --workspace /path/to/parent/of/projects --cc /path/to/clang
```

Future negative versions should move Keel's output store above an error return; consume Hull's failure byte as if a complete output span had been written; remove bitnet.c's first multiply check; use Inkleberry's total after a failed checked addition; and alias OTTO's two owned children. Rerun against the original unrelated-library corpus too. The new corpus intentionally exercises the proposed subset and cannot by itself measure ecosystem adoption.

## Survey-output checks

I regrouped the five `*-commands.json.gz` files by successful primary source and independently joined them to `definition` records in `*-sites.tsv.gz` for the native survey. The check counted successful primary paths with no matching definition in that same primary file. Some of these are legitimately data-only modules. Others are platform paths whose executable branch was disabled. The figures therefore bound what the AST pass actually observed.

| Project | Successful surveyed primary TUs | Successful primaries with no function definition in that file | Example |
|---|---:|---:|---|
| Keel | 96 | 2 | `integrations/platform/uefi/errno_uefi.c` |
| Hull | 356 | 60 | `src/hull/cap/db_duckdb.c` |
| bitnet.c | 153 | 10 | `src/gpu_wgpu.c` |
| Inkleberry | 35 | 1 | `src/host_win.c` |
| OTTO | 236 | 5 | `shared/src/sh_pal_windows.c` |
| Combined | 876 | 78 | Some files contain active functions only under a different profile. |

The five manifests had no cross-project byte-identical production .c files in this snapshot. This does not make related ports independent experiments. Keep the prior heterogeneous 29-function cohort fixed beside the five new positive cases. A timeout, inactive conditional body, missing SDK or survey compile failure contributes no evidence for or against ownership safety.

Independent v2 cross-target cross-check: all three successful MinGW primary TUs (one Keel, two OTTO) contain observed definitions. Five of 41 successful bitnet.c x86 AVX2 primary TUs lack a definition in the primary file, including AVX512-only sources. These alternate builds cover selected code and must remain outside the native-survey total.

I checked the 30 resource-pattern records against the observed working trees. Every cited path exists and each recorded line falls within its file. The checked Keel stdlib release source matches the receipt's SHA-256, cc136f77e87b27ef6250d74591eaf32c25b7c338d5679da4b1a635a0443febd4. This verifies source-byte identity for that one file. Its externally compatible non-null owner precondition still excludes the null-input case.

Final coverage reconciliation from the underlying compressed source and site inventories reproduced 1,840 included files, 647,919 physical lines and 14,187 native-survey definitions across the five working trees. Every function identifier with an observation had an observed definition, and no observed native-survey definition fell in an excluded path. The projected layer pools screen bodies locally. Call-chain obligations and undefined behavior can disqualify even a leaf-shaped candidate. The specification's configuration-equivalence check must bind compiler options as well as tokens: otherwise an option changing plain-char signedness could alter semantics without changing preprocessed text.
