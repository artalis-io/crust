# Proposal: the `native_verified` evidence class and receipt format

Status: **proposal for review (N4). Not active.**

- No receipt is issued as `native_verified`.
- The production inventory's admission rules are unchanged.
- Existing receipts are not reclassified.

Everything below takes effect only if N4 is reviewed and explicitly accepted.

## 1. Classes

| Class | Verdict by | Lean replay | Source correspondence | Status |
|---|---|---|---|---|
| `verified_with_trust` | Python driver, native kernel, and a Lean replay of every invocation | **Per invocation** | Python | Production evidence, under the existing policy |
| `native_checked` | Native route: in-process Clang, shared lowering, independent native correspondence, native kernel | **None** | Native (N3) | Qualification only; never production evidence |
| `native_verified` (proposed) | The native route, as `native_checked`, issued by an **engine build qualified under N4** | **None** | Native (N3) | Proposed |

`native_verified` would not be a stronger form of `verified_with_trust`. It
is a different kind of assurance:

- its soundness rests on the qualification of the native engine build:
  differential agreement with the Python/Lean route on the qualified corpus,
  and standalone qualification;
- it does not rest on a Lean replay of the invocation;
- **a `native_verified` receipt never states or implies that Lean replay
  occurred.**

## 2. Conditions for issuing `native_verified` (proposed)

All must hold for the one invocation. Otherwise the receipt is
`native_checked` or a refusal, never a weaker form of `native_verified`.

1. **A qualified engine build.** The executable's SHA-256 is listed in an
   accepted engine qualification record for this platform, together with:
   - its compiler identity (libclang-cpp digest, LLVM digest or `static`,
     builtin-header digest);
   - its qualification evidence: local release tier, hosted run, standalone
     run.

   The record is a reviewed, signed repository file. The executable is given
   its digest; it does not compute its own trust.
2. **Compiler identity** established at run time and equal to the record.
3. **Independent source correspondence** performed and accepted.
4. **Native kernel verification** accepted. For `compose`, the composition
   source binding and the native composition are also accepted.
5. **The configured route only**:
   - allocator-instance providers;
   - factories;
   - consumed-record providers;
   - same-unit provider composition.

   Anything else is refused as outside the native configured route.

## 3. Receipt format (proposed)

The fields are separated as required. Each states only what was executed.

```json
{
  "status": "native_verified",
  "verdict": {
    "kind": "individual provider verification",
    "function": "pool_factory",
    "effect": "exported_record",
    "ensures": ["..."]
  },
  "engine_qualification": {
    "executable_sha256": "...",
    "record": "qualification/engines/darwin-arm64-<sha>.json",
    "record_sha256": "...",
    "evidence": {"release_tier": "...", "hosted_run": 0, "standalone": "..."}
  },
  "source_correspondence": {
    "performed": "independent native (crust_correspondence), separate parse of the same snapshot",
    "result": {"...": "the correspondence result object"}
  },
  "lean_replay": {"performed": false},
  "trusted_premises": ["the contract's external premises, E1-E7 for consumed records, allocator contracts"],
  "compiler": {"libclang_cpp": {"sha256": "..."}, "libllvm": {"...": "..."}, "builtin_headers_sha256": "...",
               "clang_version": "22.1.8"},
  "configuration": {"profile": "...", "target": "...", "contract_sha256": "...", "normalized_contract_sha256": "..."},
  "source": {"source_sha256": "...", "dependencies": {"...": "..."}, "token_digest": "..."},
  "graph": {"graph_sha256": "...", "ir": "..."}
}
```

- `lean_replay` is always present and states `performed: false`.
- **`verdict.kind` keeps the scope distinctions.** Its values are:
  - `individual provider verification` (`verify`);
  - `source-bound abstract composition` (`compose`: one producer and one
    consumer in one translation unit, composed at every exit).

  A native receipt never claims:
  - **a verified C call sequence:** the composition is abstract, and no
    caller's sequence of calls is verified;
  - **a complete production lifecycle:** construction to destruction across
    the program.
- `trusted_premises` lists the declared external premises verbatim, as
  today. They are trusted, not verified.

## 4. Production inventory and existing receipts

- **Existing receipts are not reclassified:** the 64 receipts, and every
  production receipt, keep their class.
- **Admission:** a `native_verified` receipt would be admitted to the
  production inventory only under a separately accepted rule.
- **Until then:** `native_checked` and `native_verified` receipts are
  qualification artifacts.

## 5. What review should decide

1. Whether `native_verified` is acceptable as production evidence, and for
   which routes.
2. Where the engine qualification record lives, who signs it, and when it
   expires: on any change to the executable, the compiler identity or the
   qualified corpus.
3. Whether a per-invocation Lean replay should remain available alongside,
   with a distinct status: `verified_with_trust`.
