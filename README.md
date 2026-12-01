# CRust

CRust checks linear ownership and explicit borrowing for a restricted C11 profile. A standalone kernel checks typed control-flow graphs. The Clang frontend admits a smaller source language. This is a research prototype undergoing qualification.

## Build and run

Requires CMake 3.20+, a C++17 compiler, LLVM and Clang development packages 22.1.8 with clang-cpp, and Python 3 for tests. From the repository root on the tested Homebrew host:

```sh
cmake -S . -B build -DCMAKE_PREFIX_PATH=/opt/homebrew/opt/llvm
cmake --build build
ctest --test-dir build --output-on-failure
build/src/frontend/crust check examples/transfer.c
build/src/frontend/crust dump-ir examples/transfer.c
cc -std=c11 -pedantic-errors -Iinclude -c examples/transfer.c
```

The example moves a fresh packet to a second binding and destroys it on both branches. Its JSON result enumerates three trusted calls. Each linked implementation must obey the effect for every argument admitted by the checker. In particular, creation must always succeed with a fresh unique resource. Shared inspection must neither retain the handle nor mutate reachable resource state.

Use `-DCRUST_FRONTEND=OFF` for the Clang-independent kernel. The `crust-ir` executable reads one textual IR program from stdin. Set `-DCRUST_SANITIZE=ON` to instrument project targets. Verify the sequential model and compare generated fixtures with a Lean 4.19.0 installation:

```sh
lean formal/lean/Ownership.lean
python3 tests/differential/compare.py lean build/src/kernel/crust-ir
```

The fixed-profile driver accepts one source file. A restricted arguments-only compilation database can describe that profile. This driver uses the header and call restrictions in its fixed profile. Keel and separate-TU package checking use the production profile described below. Use the reviewed CI manifest to detect lost designations or changes to the trusted calls in the example.

## Evidence

- [Architecture, research and safety obligations](docs/design.md)
- [C source subset](docs/frontend.md) and [compilation database profile](docs/database.md)
- [IR semantics and fixed-point argument](src/kernel/SEMANTICS.md)
- [Keel source assessment](docs/keel.md)
- [Guarantee matrix](docs/guarantees.md)
- [Executable formal models](formal/)

For a full machine-readable inventory, run `build/src/frontend/crust coverage examples/transfer.c`. The `contracts` command reports declarations including unused trusted boundaries. CI compares both declared and used boundaries with the reviewed baseline.

[Milestone results and qualification work](docs/milestones.md) record the current pilot boundary and verification evidence. On the tested macOS host, sanitizer builds use Homebrew LLVM 22.1.8 for both C and C++. The system AppleClang 17 ASan runtime stalled during its own startup before main.

The [compositional ownership pilot](docs/compositional-pilot.md) traces allocation failure and interface destruction in Keel. Its [checked construction example](examples/partial_cleanup.c) and [native Keel test](tests/keel/reader_lifecycle.c) exercise different obligations.

The [M8 production qualification](docs/m8.md) gives the command to statically check Keel's unmodified buffer-reader constructor, allocator wrappers and destructor with a separate opaque client. The JSON certificate enumerates its remaining assumptions.

[M9 streaming qualification](docs/m9.md) covers repeated public calls to the real buffer reader and conditional destruction of Keel's multipart reader.

[M10 production qualification](docs/m10.md) covers borrowed views, a real HTTP/1 forwarding callback and named multipart operations. The [experimental v0.1 readiness assessment](docs/v0.1-readiness.md) includes reproduction, annotation and diagnostic references, trust boundaries and CI policy.

[M11 parser and production consumer qualification](docs/m11.md) covers multipart input composition, temporal outputs, the linked Lua consumer, and independent checking of a package IR witness.

[Bounded multipart lifecycle certificate and reproduction](docs/m12.md)

[Architectural generality audit and consolidation gates](docs/architectural-generality-audit.md)

[G1 consumer-free build, declarative contracts and qualification](docs/g1.md). Specialized production receipts use the optional `CRUST_PRODUCTION_QUALIFICATION` build and retain their original scope.

The [G2 mutable package semantics](docs/g2.md) describe allocation replacement, extent invariants and consuming methods on the shared CFG. The [G2 application experiments](docs/g2-experiments.md) record the supported upstream lifecycle and adoption blockers.

[G3 borrowed views and first-member interfaces](docs/g3.md) covers conditional view lifetimes, scoped byte access and checked public projections.

The [ownership type-system design](docs/ownership-type-system.md), [annotation and contract reference](docs/annotation-reference.md), and [independent adoption results](docs/ownership-independent.md) describe the experimental API and its qualification boundaries.

[Verified initialization from an empty inventory](docs/verified-initialization.md) follows a nullable C constructor through its first public borrowed read.

The [arithmetic audit and proof boundaries](docs/arithmetic.md) describe how the general verifier checks extents and byte windows on its admitted C11 targets.

The [conditional allocation contract](docs/conditional-allocation.md) covers positive-size null-input creation and live-input replacement with preserving or consuming failure.

G4 constructor graphs can capture a runtime allocation request, check byte accesses against that child, and export a relationship between a separate metadata field and its initialized prefix. The opaque runtime-view and resizing lifecycle remains open. [Resource operand inventory](docs/symbolic-resource-operands.md) · [Earlier exact-value profile](docs/symbolic-storage.md)

The [G4 architecture assessment](docs/g4-generality-assessment.md) ranks changes by their measured effect on source admission. The [seventeen-function funnel](docs/adoption-funnel.md) separates whole definitions from client-only proofs.

The public source linker checks conditional shared borrowing against a verified getter definition. The shared CFG separately checks indexed access through a captured non-singleton slice. [Public borrowing contract and proof scope](docs/public-borrow-composition.md)
