# F2 qualification

The baseline is the accepted R6 closed separate caller on arm64 macOS. It covers the actual five inspection sites, both allocation outcomes, typed assignments, shared permissions, scalar snapshots and final comparisons under controlled compilation and linking. It assumes the ISO allocation-family contract and absence of an unmodeled interfering writer. Its caller receipt does not discharge those assumptions for other callers. The R6 verifier manifest was fa741934d2562d5ab842d0c3217921393f7eeaecb944feaafc529f1a20e038e6.

The F2 verifier manifest is fb82644bb302801cc01036b7ba8bf0b5926895440cde56b58dee597e9bfeca11. Both the common kernel and the complete formal source directory matched the accepted R6 candidate byte for byte. The freeze includes the independent selection, fixtures, application overlays and frontend. Outcome files were written outside the frozen tree. The baseline R7 selection and outcomes retain SHA-256 digests 959a98387e0456f42603c6ea86b41e95b0cc4202dd91f6cf304a29e5d2d47a0f and aa14da6e6dabd2974548d25ff22a874e60c3c68c55b86761ac0ccb6e4ef1b8f0. The independent holdout seal is 046371ac9d1acff20d45b0024f9590732da180d5a04428fa355778ea979f6a46.

## Configuration findings

All twenty original definitions compiled under their recorded native settings. Five Hull definitions encountered the validator's decimal-only application-macro grammar. Four bitnet.c definitions encountered the named CPU option restriction. Three Inkleberry definitions encountered the reserved platform macro restriction. These twelve first refusals described configuration handling. They established nothing about ownership safety. Hull's nonexistent build include directory became visible after the first restriction was removed. Its absence is now recorded and enforced in the frozen file namespace. The remaining Hull sandbox refusal is an unused comment diagnostic promoted to an error by CRust. Its native compilation succeeds.

## Trust and review

The TCB includes the pinned compiler and configured target, dependency snapshot and overlay, declaration binding, and the fidelity of independent source correspondence. Both AST consumers rely on Clang. Lean replays graph semantics; it does not establish a general theorem about Clang, compiler optimization, or executable equivalence. External callees with assumed effects appear in the receipt. An imported or assumed allocator is a distinct trust decision from a verifier-checked body. Native ownership execution is measured separately from a parametric provider proof.

Independent review found two correspondence gaps during development. The final validator checks the source pointee kind and declaration at a conversion and validates the selected conditional return arm. Review also confirmed a conservative discrepancy: a negated resource condition in a ternary can lower but still fail independent correspondence. Direct nullable tests and their signed-int member returns are the narrower qualified case. The review found no end-to-end false acceptance in the changes it examined.

## Reproduction

Run tests/ownership_adoption/r7/measure.py with a frozen candidate directory containing crust, manifest, build and modules. Supply the pinned project checkout root, Clang 22.1.8, the appropriate selection path and its seal above. Each row records actual TU hash, project revision, effective flags, native compilation, first refusal, stage-specific statuses, elapsed time, source edits, overlays and receipts. A stage without an independently observable success remains unestablished. Earlier pipeline refusal cannot detect a resource violation.

## Frozen regression result

All 89 sanitizer CTests and 65 consumer-free CTests passed. All 14 Lean models compiled, all 22 differential suites passed, and the 44 common call cases completed. Two R3 source receipts, the R4 call source fixture, the R5 resource-only link and R6 complete caller replayed. The existing production Keel provider replayed under its entry and interference premises. All 590 manifest entries matched after qualification.

The additional heap-free C fixture produced a zero-argument local call and ordinary result definition and replayed without allocator premises. A separate ternary correspondence test rejected reversed successors, an altered null constant and another same-typed member. The earlier preliminary measurement launch failed to find xcrun because a shell variable shadowed PATH; the completed runs used the sealed selections and configured driver. The first supplementary ternary test used a noncanonical temporary path as a lookup key; resolving that test path allowed the unchanged frozen verifier to be tested. Neither preliminary harness error counts as a corpus result.
