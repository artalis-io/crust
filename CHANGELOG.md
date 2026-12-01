# Unreleased

Initial research prototype. The fixed C11 profile supports whole-handle ownership, correlated nullable creation, explicit loans, arena children, trusted borrowed returns, and composition of earlier verified internal helpers with scalar parameters. The standalone Clang-independent verifier accepts serialized control-flow graphs. Coverage and contract inventories expose dependencies on trusted code. Production annotation erasure needs no runtime.

The qualification record and remaining milestones are in docs/milestones.md.

The M7 prototype adds sibling project-header admission, allocator-aware nullable creation, staged field ownership, checked first-member interface exports, deep destruction and immutable singleton destructor dispatch. The sanitizer suite includes an optional fault-injection test linked against a local Keel checkout. The real factory remains outside the static verification profile.

M8 adds a separate production-profile verifier for static ownership packages, sized allocator wrappers, separate-TU clients and checked destructor dispatch. It checks Keel's real buffer-reader construction-to-destruction paths under enumerated hook assumptions. See [M8 qualification](docs/m8.md).

M9 verifies exclusive buffer mutation across allocation replacement, checks byte bounds through public interface moves and verifies multipart destruction for arbitrary subsets of its five owned fields. See [qualification and restrictions](docs/m9.md).

M10 adds checked range permissions, production HTTP/1 forwarding, multipart construction and handoff suffixes, window/compaction/growth checks and independent ordered-operand validation. The checked production units and remaining integration gaps are listed in [M10 qualification](docs/m10.md).

M11 checks multipart reserve and append composition, search provenance, output-parameter borrowing, scoped use by a production Lua consumer, and request installation at HTTP/1 dispatch. A Lean witness checker independently checks a small package lifecycle. [Qualification and open obligations](docs/m11.md)

### G1 architectural consolidation

Added a consumer-free default build, declarative partial-construction contracts, typed aggregate return, opaque client linking and independent Lean CFG witness replay. Specialized production qualification remains available through an explicit build option. [Scope and reproduction](docs/g1.md)

### G3 verified initialization

The shared CFG can now derive an initialized byte prefix from sized nullable creation and exclusive writes. A checked constructor exports that prefix to an opaque C client, and the witness checker independently replays the constructor, destruction and linked client graphs. [Supported subset and production boundary](docs/verified-initialization.md)

### G3.5 arithmetic consolidation

The general contract frontend shares target-typed integer evaluation across its construction, mutation and view profiles. Evidence now includes independently replayable closed arithmetic, affine contradictions and byte-window endpoints. The [arithmetic audit](docs/arithmetic.md) records the admitted C11 subset and remaining symbolic correspondence obligations.
