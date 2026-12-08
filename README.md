# CRust

**A formally grounded ownership and resource verifier for C11.**

CRust checks Rust-inspired ownership and borrowing disciplines in a restricted,
explicitly defined profile of C11. Verified source stays ordinary C. The
annotations expand to nothing or to trivial `_Generic` selections, existing
compilers still produce the machine code, and verification adds no runtime
component. A native verifier checks every path of a function. In the
contract pipeline, run with `--lean`, the same judgment is also replayed
independently in the Lean theorem prover. The trusted external contracts a
judgment relies on are listed beside it.

```c
CR_VERIFIED void consume_packet(int inspect) {
    CR_OWN struct Packet *first = packet_new();
    CR_OWN struct Packet *last = CR_MOVE(first);
    if (inspect)
        packet_inspect(last);
    packet_drop(CR_MOVE(last));
}
```

Add `packet_inspect(first);` after the last line and CRust rejects the
function. Remove `packet_drop` and it rejects it again:

```text
CR001  first has no live permission on this path
CR004  last remains live at return
```

CRust is a research preview. It verifies restricted programs and, so far, a narrow
slice of real production code. It does not make arbitrary C memory-safe, and
it is not Rust. The sections below say exactly what a judgment means.

## Why

C is still the language of choice for much of the software everything else
runs on. It is portable, has a predictable execution model, needs almost no
runtime, reaches hardware directly, has mature compilers everywhere, and keeps
stable ABIs. It also runs on freestanding, embedded and unusual targets that
few other languages reach.

What C does not do is enforce who owns a resource, how long a borrowed pointer
remains valid, or which allocator must release a block. These obligations live
in documentation, naming conventions and reviewers' heads. Testing,
sanitizers, fuzzing, bug-finding static analysis and hardened runtimes
catch many violations. They do not establish that a function discharges its
ownership obligations on every path.

Rust showed how much is gained when ownership and lifetimes become explicit
and mechanically checked. CRust asks a narrower question: can a substantial
part of that discipline be checked for carefully restricted C programs while
keeping C, its compilers and its ABIs? This is not an argument against Rust.
It is an attempt to bring one of Rust's most valuable ideas to code that will
remain in C.

## Foundations

CRust combines established ideas rather than inventing a new type theory.

- **Affine resource discipline.** Each live resource has exactly one owner.
  Ownership moves rather than copies. Every acquired obligation is
  discharged, or explicitly exported, on every normal return.
- **Shared and exclusive borrowing.** Following Rust's model, as separated
  in its MIR borrow checker and refined by NLL and Polonius, any number of
  shared loans may read, and one exclusive loan may write. An owner cannot
  release or move a resource while loans to it are live. CRust implements
  this discipline for its profile, not Rust's type system.
- **Resource identity, independent of addresses.** A reused address, a
  replaced allocation or a reset region is a new lifetime. Numeric equality
  never revives authority.
- **Allocation provenance.** A block remembers the allocator *instance* that
  produced it, its captured extent and its base. Release must present the
  same instance, base and size.
- **Typed memory and initialization.** Stores and loads go through typed,
  aligned, initialized places, and the integer arithmetic that sizes and
  indexes them is checked under the target's integer model.
- **Modular contracts.** Functions are summarized by declaration-bound
  pre- and postconditions over resources, so callers are checked against a
  provider's contract rather than its body.
- **An explicit operational semantics.** The checked object is a canonical,
  resource-aware control-flow graph with a formal semantics, written in
  [Lean 4](formal/lean/ResourceCFG.lean).
- **Independently checked evidence.** The native verifier emits witnesses
  and certificates. A separate Lean checker replays them against the formal
  model, and Lean's kernel checks the model's theorems.

The [design notes](docs/design.md) relate this to Rust's MIR borrow checker,
NLL and Polonius, Cyclone's regions, Checked C, Clang's ownership attributes
and lifetime analysis, separation logic and RustBelt. CRust takes ideas from
each of them. It is none of them.

## Design principles

**C remains the production language.** Annotations are C macros from
[`include/crust.h`](include/crust.h). Outside analysis mode they expand to
nothing (`CR_OWN`, `CR_BORROW`, ...) or to `_Generic` selections:
`CR_MOVE(x)` yields `x`, and `CR_END(x)` yields `(void)0` without
evaluating `x`. The annotated source compiles as plain C11 with
`-std=c11 -pedantic-errors`. Your production compiler, flags and ABI are
unchanged.

**Verification is separate from execution.** CRust adds no garbage
collector, reference counting, dynamic borrow checking or ownership
metadata at run time. This is an architectural property of the erasure.
CRust does not claim measured performance parity for every program. After
erasure, the compiler sees semantically identical expressions.

**Restrict the language instead of pretending to verify everything.** CRust
admits a deliberately small profile of C11 and grows it only where real
programs need it. Anything outside the profile is refused with an explicit
`unsupported` verdict, never assumed safe. The
[proposed Core C11 profile](docs/core-c11/specification.md) gives the
rationale for each restriction.

**General semantics, not pattern recognition.** The verifier reasons over
general resource abstractions: owners, loans, allocator instances, extents,
typed places and contracts. It does not recognize particular projects,
function names or record layouts. Production code motivates general
capabilities; it does not get encoded into the verifier.
[`ci/general_boundary.py`](ci/general_boundary.py) checks this mechanically
for the general pipeline. Older specialized production engines remain under
`src/production/`, outside that boundary, to reproduce historical receipts.

**Explicit trust.** Trusted external functions and allocator contracts are
listed with every judgment, and the contract pipeline's receipts also record
the configuration and digests they depend on. A judgment that holds under
listed contracts is reported as such (`verified_with_trust`). The toolchain,
target ABI and lowering are trusted for every judgment; the
[verification boundary](docs/design.md) documents that trusted base.

**Independent checking.** The native verifier is not the sole authority.
Judgments from the contract pipeline can be replayed by a separate Lean
checker against the exact formal model identified in the receipt. Replay is
optional on some routes and mandatory for configured lowering. Each receipt's
`independent_witness_checking` field records whether it ran. The annotation
checker's native kernel is cross-checked against the same Lean model by
differential suites over generated programs.

## Goals and non-goals

**Goals:**
- Check ownership, moves, shared and exclusive borrowing, and resource
  lifetimes statically, on every path of the admitted profile.
- Detect invalid use, double release, leaks at return, and release through
  the wrong allocator instance, base or size.
- Reason about allocation extents, typed stores and initialized storage, and
  check the arithmetic that sizes and indexes them.
- Verify aggregate ownership, such as owned fields and delegated cleanup,
  across function boundaries with composable contracts.
- Check verification evidence independently against a formal model.
- Support incremental adoption in existing C systems at practical
  verification speed, with production toolchains, ABIs and runtime cost
  unchanged.

**Long-term directions.** These are motivated by real code but not
qualified today: arenas with checked reset and rewind, borrowed storage views
across calls, operating-system and network resources, callback retention,
asynchronous resource retirement, and device or accelerator buffers. They are
described in the [roadmap](docs/core-c11/roadmap.md) and
[trust-boundary inventory](docs/core-c11/trust-boundaries.md) as design
proposals, not capabilities.

**Non-goals:**
- A replacement compiler, a new production language, a Rust compiler or
  Rust's full type system.
- A verifier for unrestricted ISO C, or a drop-in memory-safety guarantee
  for arbitrary legacy projects.
- A runtime ownership system or garbage collector.
- A replacement for sanitizers, fuzzing, testing or process isolation. These
  remain complementary.
- A general theorem prover for functional correctness, or a general solution
  to concurrency, data races or temporal safety.
- A certification system that removes all trusted components.

Narrow scope is a deliberate engineering choice. A small, fully specified
profile can carry precise guarantees. A large, loosely specified one
produces warnings, not proofs.

## Architecture

```text
 Verification path                                  Production path

 annotated C11 + configuration                      annotated C11
      |                                                  |
 configured Clang admission (pinned LLVM 22.1.8)    annotations erase
      |                                                  |
 declaration and type binding <- declaration-bound  ordinary C11
      |                          contracts (JSON or      |
      |                          annotations)       your compiler, flags, ABI
 canonical resource-aware CFG (textual IR)               |
      |                     \                       native binary
 native ownership kernel     independent source
 (C++, path-sensitive)       correspondence
      |                      (compares the IR with the Clang AST)
 witnesses and certificates
      |
 independent Lean replay against the compiled model
      |
 verdict + trust inventory + receipt
```

- **Configured admission.** The source is parsed by a pinned Clang, under a
  recorded configuration: flags, target, headers and include probes. Hidden
  executable effects, such as cleanup attributes or VLA bounds, are found or
  refused.
- **Declaration binding.** Contracts attach to Clang declarations, not to
  spellings. They come from the public annotations or from a JSON overlay, so
  unannotated code can be checked against declared effects.
- **Canonical IR.** One general CFG represents owners, loans, allocator
  instances, extents, typed scalar values, stores and contracts. Both
  frontends lower into it.
- **Native verification.** The C++ kernel (`crust-ir`) explores every path of
  the CFG and checks every resource transition: ownership, borrows, allocator
  instances and extents. It is the primary verifier.
- **Source correspondence.** For supported routes, a separate checker
  compares the generated IR's events with the Clang AST. For allocator-instance
  callers this is event by event; for standalone bodies it is straight-line
  only. It is independent code but reads the same Clang invocation's AST, and
  it does not prove that the C-to-IR refinement is complete.
- **Independent Lean replay** (with `--lean`, mandatory for configured
  lowering). The kernel's witnesses and the generated provider certificates
  are checked by Lean against
  [`ResourceCFG.lean`](formal/lean/ResourceCFG.lean).
  - Lean acts as an independent second opinion on the kernel's judgment, not
    as the primary verifier.
  - The general model is compiled once per exact model identity: source
    digests, toolchain and configuration. That compiled model is reused, and
    each program and certificate is still checked by a fresh Lean process.
  - Provider certificates are elaborated with warnings as errors, and their
    axiom inventory is checked.
- **Composition.** A verified provider's certificate is applied at each call
  site, so callers are verified against the provider's proven contract.

The diagram shows the contract pipeline (`crust-contracts`). The annotation
checker (`crust check`) shares the lowering, the IR and the native kernel. It
has its own fixed admission profile: a single file with project headers only,
not a recorded build configuration. It reports a native judgment without
Lean replay.

**Lean never compiles or executes your C code.** Its inputs are the IR the
kernel checked, the kernel's witnesses and the generated certificates, and it
replays them against the formal model. "Compiling the model" means compiling
the Lean definitions in [`formal/lean/`](formal/lean/) (`Ownership.lean`,
`ResourceCFG.lean`) into `.olean` files, so that each check can import them
instead of re-elaborating them. Your C is built only by your own compiler, as
in the production path.

Lean checks only the *supplied graph and certificates*. It does not prove that
Clang, the lowering, or your production compiler is correct. Source
correspondence partly covers the lowering, but no full C-to-IR correctness
theorem exists. That boundary is stated below.

## The ownership and resource model

| C programmer's view | CRust abstraction |
|---|---|
| "This pointer owns the buffer" | an owner place holding a live resource |
| assignment that transfers responsibility | `move`: the destination gains it, the source is vacated |
| read-only pointer handed out temporarily | shared loan, ended explicitly or by scope |
| pointer through which you mutate | exclusive loan; excludes all other access |
| `malloc` that may fail | nullable acquisition: owner on success, nothing on failure |
| which allocator, which size | allocator instance plus captured extent, checked at release |
| struct that owns its members | aggregate ownership with a field inventory |
| initialized prefix of a buffer | initialization evidence over a byte range |
| `foo()` frees its argument | a modular contract: consumes this owner |

An **allocator family** is an interface, such as "the Keel allocator". An
**allocator instance** is one concrete allocator object that a descriptor
designates.

A block must be released through the instance that acquired it, with its base
and captured size. Copying a descriptor preserves the designation. Two
descriptor parameters are always treated as distinct instances,
conservatively, even if they alias at run time. Matching callbacks never
establish that two descriptors are the same instance.

This check runs on unmodified C against Keel's real allocator interface:

```c
int cross_context(KlAllocator *a, KlAllocator *b)
{
    void *first = kl_malloc(a, 16);
    if (!first)
        return 1;
    kl_free(b, first, 16);   /* released through a different instance */
    return 0;
}
```

```text
rejected  CR006  release through allocator instance '1' differs from acquiring instance '0'
```

The native kernel and the independent Lean replay both reject it. A native
execution against Keel's dispatch code and a tracking allocator observes the
violation too. The accepted counterpart
([`keel_caller.c`](tests/contracts/allocator_instances/keel_caller.c)) copies
a descriptor and releases through either copy, with both sizes matching.

## What a verdict means

The main verdicts are:

| Verdict | Meaning |
|---|---|
| `verified` | Every path discharges its obligations, and no external contract was needed |
| `verified_with_trust` | Every path discharges its obligations, assuming the listed external contracts |
| `rejected` (`CR0xx`) | The checker found a violation on some path of its abstraction. Because paths are explored conservatively, a rejected path need not be feasible at run time. |
| `unsupported` (`CR900`, `CR851`, ...) | The program uses something outside the admitted profile. It is refused, and no safety judgment is made. |

The contract pipeline also reports route-specific statuses, such as
`verified_provider` and `source_audited`, documented in its receipts.

Every verdict assumes the trusted base: the configuration, the Clang parser,
the target ABI, the lowering and the toolchain. A `verified` or
`verified_with_trust` judgment from the contract pipeline establishes, for
one function, one configuration and the listed contracts:

- the Clang-admitted source lowered to the reported IR, with the supported
  constructs cross-checked against the AST as described above;
- the native kernel accepted every path of that IR;
- if `independent_witness_checking` shows a replay, an independent Lean
  checker accepted the same IR and certificates against the identified formal
  model.

It does **not** establish:

- **Full source refinement.** That every C11 behavior of your function is
  captured by the IR. No implementation-correspondence theorem has been
  proven.
- **Trusted boundaries.** The behavior of external functions, allocators and
  callbacks. These are assumptions, listed in the trust inventory.
- **Other properties.** Freedom from data races, functional correctness,
  termination, or safety under abnormal exits.
- **Other code.** Safety of anything outside the verified function and its
  contracts.

A native test run that passes is not a verification result, and a verified
graph is not a proof about arbitrary C. The
[guarantee ledger](docs/guarantees.md) records, per guarantee, what is
specified, implemented, tested and formally established. The
[verification boundary](docs/design.md) describes the trusted computing base,
and the [model-cache trust boundary](docs/lean-model-cache.md) does the same
for the compiled formal model.

## Relationship to other tools

- **Rust** builds ownership into the language and compiler, with `unsafe` as
  an explicit escape hatch for operations the borrow checker cannot see. CRust checks a similar discipline as a separate pass over
  a restricted C profile, and leaves compilation alone. It covers far less
  than Rust, and asks far less of existing C code.
- **Clang's ownership attributes and lifetime analysis** and
  **conventional static analyzers** find likely bugs across large codebases,
  with few constraints on the code. CRust instead demands an admitted
  profile and declared contracts, and in return discharges obligations on
  every path, refusing what it cannot model.
- **Sanitizers and fuzzing** observe concrete executions and are
  indispensable for whatever lies outside a verified profile. CRust
  qualifies itself with them: native runs under AddressSanitizer and
  UndefinedBehaviorSanitizer cross-check verdicts.
- **General verification frameworks**, such as deductive verifiers for C or
  interactive proofs, can establish much stronger properties at
  correspondingly higher cost. CRust targets one property class, resource
  ownership, with contracts a C programmer can write.

## Status

CRust is a research preview. The table distinguishes what is qualified from what
is not. "Qualified" means covered by the canonical qualification inventory,
including adversarial fixtures and independent Lean replay, on macOS/APFS and
on Linux/ext4 (x86-64, as an unprivileged user). Apple-only CTest classes are
qualified on macOS only.

| Capability | Status |
|---|---|
| Sequential ownership, moves, shared and exclusive borrowing | qualified on the admitted profile: native judgments, Lean replay in the contract pipeline, kernel and Lean cross-checked by differential suites |
| Typed memory, checked stores, exclusive mutation through a receiver | qualified, restricted shapes |
| Modular contracts, provider certificates, composed callers | qualified under explicit trust |
| Aggregate ownership, owned children, delegated cleanup | qualified, restricted shapes |
| Allocator-instance compatibility, captured extents, sized release | qualified on real Keel and bitnet.c allocator interfaces, for test callers with literal sizes; `sizeof(T)` sizes qualified on a synthetic interface ([details](docs/sizeof-extents.md)) |
| Integer arithmetic for extents and byte windows | qualified for admitted target profiles |
| Independent Lean replay with a reusable compiled model | qualified; cache security on macOS/APFS and Linux/ext4 |
| Region (arena) allocation and reset | native kernel semantics; not in the Lean replay profile |
| Borrowed views across calls, resize/replace through allocator instances, loops in the contract pipeline | restricted or experimental |
| Callback retention, asynchronous retirement, threads, device resources | planned (design proposals only) |
| Unrestricted C: unions, pointer/integer casts, variadics, inline asm, general loops | unsupported (refused) |

**Production coverage is narrow.** The canonical inventory reports three
kinds of production evidence separately:

- **Production function receipts.** Five unmodified release functions from
  Keel, bitnet.c and OTTO (macOS arm64 configurations), including the Keel
  buffer-reader factory under Keel's published allocator alignment contract.
- **Source-bound production compositions.** One: the Keel buffer-reader
  factory to its destructor, under explicit trusted premises. This is not a
  verified call sequence or a lifecycle.
- **Production-interface callers.** The allocator-instance Stages A and B.
- **Complete production lifecycles.** None yet.

In more detail:

- **Allocator interfaces.** The allocator-instance qualification covers
  callers written against the real Keel and bitnet.c allocator interfaces,
  not those libraries' own code.
- **Unmodified production functions.** The general pipeline has Lean-replayed
  receipts for five single release functions from Keel, bitnet.c and OTTO.
  They are checked by the canonical inventory under their recorded macOS
  configuration.
- **Specialized engines.** Earlier milestones verified parts of Keel's buffer
  and multipart readers through specialized engines. Those receipts remain
  recorded, but they are not results of the general pipeline.
- **Complete lifecycles.** The one complete Keel component lifecycle
  attempted with the general pipeline, the compression staging buffer, was
  refused. Its blockers are recorded in
  [allocator-instances.md](docs/allocator-instances.md).

Verifying complete production lifecycles is the current priority.

## Motivating projects

CRust's requirements come from real systems code, surveyed across five
projects (14,187 production definitions), rather than from synthetic
benchmarks:

- **Keel**: a portable event-driven network library.
- **Hull**: an application runtime with embedded VMs and capability
  services.
- **bitnet.c**: a numerical inference engine.
- **Inkleberry**: an inference runtime with accelerator backends.
- **OTTO**: optimization and routing services.

These projects define the resource patterns CRust must eventually support:
allocator-intensive lifecycles, parser state, event registration, I/O
completion, VM roots, file mappings and device buffers. CRust is not part of
their builds, and none of them is verified as a whole. See the
[assessment](docs/core-c11/assessment.md) and
[cross-project requirements](docs/core-c11/cross-project-matrix.md).

## Getting started

Supported verifier hosts:

- macOS on Apple silicon (APFS), with Homebrew LLVM 22.1.8;
- Linux x86-64 (Ubuntu 24.04, on ext4), with the LLVM 22.1.8 release archive.

These describe where the *verifier* runs. The verified C itself is ordinary
C11, built by your own toolchain for your own targets.

Requirements:
- CMake 3.20+, Python 3, and LLVM/Clang **22.1.8** with `clang-cpp` and
  development headers;
- [Lean 4.19.0](https://github.com/leanprover/lean4/releases/tag/v4.19.0)
  for independent checking;
- `setfacl`, on Linux, to run the cache security tests.

```sh
git clone https://github.com/artalis-io/crust.git && cd crust
cmake -S . -B build -DCMAKE_PREFIX_PATH=/opt/homebrew/opt/llvm \
  -DCMAKE_C_COMPILER=/opt/homebrew/opt/llvm/bin/clang \
  -DCMAKE_CXX_COMPILER=/opt/homebrew/opt/llvm/bin/clang++
cmake --build build --parallel
```

On Linux, point `CMAKE_PREFIX_PATH` and the compilers at the extracted LLVM
archive. On macOS, use Homebrew LLVM for C as well as C++: AddressSanitizer
binaries built by Apple's Command Line Tools compiler stall at startup on the
qualified host.

**Check an annotated function and inspect what was checked:**

```sh
build/src/frontend/crust check examples/transfer.c     # verdict + trust inventory (JSON)
build/src/frontend/crust dump-ir examples/transfer.c   # the canonical IR the kernel checked
cc -std=c11 -pedantic-errors -Iinclude -c examples/transfer.c   # the same file as plain C11
```

Abridged output:

```json
{ "function": "consume_packet", "status": "verified_with_trust",
  "trust": [ "packet_drop=crust.trust.destroy void (struct Packet *)",
             "packet_inspect=crust.trust.inspect void (struct Packet *)",
             "packet_new=crust.trust.create struct Packet *(void)" ] }
```

**Verify with independent Lean replay.** This checks an unannotated provider
and client against a declarative contract:

```sh
build/src/contracts/crust-contracts --source tests/contracts/provider.c \
  --client tests/contracts/client.c --contracts tests/contracts/effects.json \
  --lean /path/to/lean-4.19.0/bin/lean
```

The receipt reports `"status": "verified_with_trust"`. It also includes:

- the Lean verdicts in `independent_witness_checking`;
- the source correspondence results;
- the trusted contracts;
- digests of the kernel, contracts and sources.

The first run compiles the Lean formal model, not your C, into a private
cache. This takes
about 6 to 8.5 minutes and 6.5 GB of memory on the macOS qualification host,
and longer under memory pressure. Later runs reuse it: this example then
takes about 5 s end to end.
`CRUST_LEAN_MODEL_CACHE` selects the cache location. The cache refuses
toolchains, caches and scratch directories on paths that other users can
write or whose ACLs grant extra access, and on Linux anything outside ext4,
XFS, Btrfs or tmpfs. See [the cache documentation](docs/lean-model-cache.md).

**Check the formal models directly:**

```sh
lean formal/lean/Ownership.lean
```

**Run the qualification suite.** It uses the qualified build configuration:

```sh
LLVM=/opt/homebrew/opt/llvm
cmake -S . -B build-q -DCMAKE_PREFIX_PATH=$LLVM -DCMAKE_C_COMPILER=$LLVM/bin/clang \
  -DCMAKE_CXX_COMPILER=$LLVM/bin/clang++ -DCRUST_SANITIZE=ON -DCRUST_PRODUCTION_QUALIFICATION=ON
cmake --build build-q --parallel
python3 ci/qualification.py --list              # the canonical check inventory
python3 ci/qualification.py --tier self-contained --lean "$(command -v lean)" --llvm $LLVM \
  --cc $LLVM/bin/clang --cxx $LLVM/bin/clang++ --build build-q --report report.json
```

[`ci/qualification.py`](ci/qualification.py) is the single inventory used by
hosted CI and by frozen release qualification. It reports a check whose
inputs are missing as *blocked*, never as passed. The external tier needs the
pinned public checkouts of Keel and bitnet.c (`--keel`, `--bitnet`), and a
build configured with `-DCRUST_KEEL_SOURCE` for the Keel CTest cases. See
[qualification](docs/qualification.md).

## Performance and reproducibility

- **Compile the model once.** The general formal model is compiled once per
  content-addressed identity (sources, toolchain and configuration) and
  reused.
- **Check each judgment independently.** Every judgment is still checked by
  its own Lean process, with nothing cached between checks. Warm independent
  checking measured about 1.3–2.2 s per graph or provider certificate in the
  qualification benchmarks (Apple silicon, macOS).
- **Cold builds.** Building the model took about 6 to 8.5 minutes and
  6.2–6.5 GB on the macOS qualification host.
- **Evidence.** Receipts record the model identity, toolchain digests and
  artifact digests. Repeated compilations of the model were byte-for-byte
  identical on the macOS qualification host. Cross-platform byte identity is
  not claimed. `src/contracts/lean_model.py reproduce` is the procedure for rechecking a
  receipt on an independent host. So far it has been demonstrated only on the
  same host.
- **Frozen qualifications** are recorded with manifests in
  [qualification](docs/qualification.md); benchmarks are in the
  [model-cache documentation](docs/lean-model-cache.md).

These figures describe the qualified workloads, not a per-function guarantee.

## Roadmap

The priority is verifying real code, not adding formal machinery. In order:

1. Verify complete sequential lifecycles of meaningful production components
   (allocation, mutation, destruction), starting with Keel.
2. Measure adoption honestly: source adaptation, annotation burden, coverage.
3. Extend the profile only where production code repeatedly requires it.
   Examples: runtime sizes, allocator-instance resize, descriptors held in
   fields, loops with invariants.
4. Strengthen source-to-IR assurance.
5. Richer region, view and aggregate semantics.
6. Temporal ownership: callback retention and external retirement.
7. Broader production qualification across the motivating projects.

Items beyond the first three are research directions, not commitments. The
[technical roadmap](docs/core-c11/roadmap.md) records the earlier,
capability-ordered plan behind these directions.

## Documentation

| Topic | Where |
|---|---|
| Annotations and contract overlays | [annotation-reference.md](docs/annotation-reference.md), [include/crust.h](include/crust.h) |
| C source profile | [frontend.md](docs/frontend.md), [core-c11/specification.md](docs/core-c11/specification.md) |
| Architecture and design | [design.md](docs/design.md), [f3/architecture.md](docs/f3/architecture.md) |
| IR semantics | [src/kernel/SEMANTICS.md](src/kernel/SEMANTICS.md) |
| Formal models | [formal/](formal/) ([ResourceCFG.lean](formal/lean/ResourceCFG.lean)) |
| Guarantees and trust | [guarantees.md](docs/guarantees.md), [core-c11/trust-boundaries.md](docs/core-c11/trust-boundaries.md) |
| Allocator instances | [allocator-instances.md](docs/allocator-instances.md) |
| Qualification and CI | [qualification.md](docs/qualification.md), [ci/qualification.py](ci/qualification.py) |
| Compiled-model cache, performance | [lean-model-cache.md](docs/lean-model-cache.md) |
| Examples | [examples/](examples/), [tests/contracts/](tests/contracts/) |
| Project history | [milestones.md](docs/milestones.md) |

## Contributing

Contributions are welcome when they keep CRust's central commitments:

- **General semantics.** No application-specific rules, names or layouts in
  the verifier.
- **Explicit trust.** New assumptions appear in the trust inventory.
- **Independent checking.** New judgments are replayed in Lean, or reported
  as native-only.
- **Adversarial qualification.** Every capability ships with fixtures that
  must be rejected.
- **Production-driven evolution.** The profile grows in response to measured
  needs in real code.

Run the canonical qualification inventory before proposing a change. See
[CONTRIBUTING.md](CONTRIBUTING.md) for the full policies.

## License

[MIT](LICENSE). Copyright (c) 2026 Artalis.
