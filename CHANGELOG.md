# Unreleased

Initial research prototype. The fixed C11 profile supports whole-handle ownership, correlated nullable creation, explicit loans, arena children, trusted borrowed returns, and composition of earlier verified internal helpers with scalar parameters. The standalone Clang-independent verifier accepts serialized control-flow graphs. Coverage and contract inventories expose dependencies on trusted code. Production annotation erasure needs no runtime.

The qualification record and remaining milestones are in docs/milestones.md.

The M7 prototype adds sibling project-header admission, allocator-aware nullable creation, staged field ownership, checked first-member interface exports, deep destruction and immutable singleton destructor dispatch. The sanitizer suite includes an optional fault-injection test linked against a local Keel checkout. The real factory remains outside the static verification profile.

M8 adds a separate production-profile verifier for static ownership packages, sized allocator wrappers, separate-TU clients and checked destructor dispatch. It checks Keel's real buffer-reader construction-to-destruction paths under enumerated hook assumptions. See [M8 qualification](docs/m8.md).

M9 verifies exclusive buffer mutation across allocation replacement, checks byte bounds through public interface moves and verifies multipart destruction for arbitrary subsets of its five owned fields. See [qualification and restrictions](docs/m9.md).
