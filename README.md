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

The fixed-profile driver accepts one source file. A restricted arguments-only compilation database can describe that profile. General project headers, cross-TU linking, asynchronous calls and production Keel verification remain open. Use the reviewed CI manifest to detect lost designations or changes to the trusted calls in the example.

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
