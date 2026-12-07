# The `native_verified` evidence class

Status: **implemented for review; not committed.** Activation follows N4's
acceptance, for the N4-qualified configured native routes only. Earlier
versions of this file were the proposal.

## 1. Classes

| Class | Verdict by | Lean replay | Source correspondence | Status |
|---|---|---|---|---|
| `verified_with_trust` | Python driver, native kernel, and a Lean replay of every invocation | **Per invocation** | Python | Production evidence, under the existing policy |
| `native_verified` | The configured native route: in-process Clang, configured lowering, independent native correspondence, native kernel, and for `compose` the native composition and binding | **None** | Native (N3) | Eligible for production evidence (§4) |

The configured native routes are `crust verify` and `crust compose`, covering:

- allocator-instance providers;
- factories;
- consumed-record providers;
- same-unit provider composition.

`native_checked`, the status used during N2–N4 qualification, is no longer
issued. Existing receipts keep whatever class they were issued with.

`native_verified` is not a stronger form of `verified_with_trust`. Its
soundness rests on the route's qualification:

- differential agreement with the Python/Lean route on the qualified corpus;
- N3's per-obligation correspondence differential;
- N4's standalone qualification on macOS and Linux.

It does not rest on a Lean proof of the invocation, or of the native
implementation. **A `native_verified` receipt never implies that Lean replay
occurred**: `lean_replay` is always `{"performed": false}`.

## 2. When `native_verified` is issued

Each phase is recorded in the receipt's `phases` ledger **only when it has
completed successfully**. The route issues `native_verified` only if every
required phase is recorded:

| Phase | Recorded after |
|---|---|
| `configuration` | options, flags, the profile and contract normalization accepted |
| `compiler_identity` | `libclang-cpp`, LLVM and builtin-header identities equal the build-time record |
| `source_snapshot` | the frozen snapshot and its production-token digest established |
| `admission_and_lowering` | admission and configured lowering of every function |
| `source_correspondence` | the independent native correspondence accepted every function; and, for consumed records, the E1–E7 premises |
| `composition_binding` (`compose` only) | the independent composition binding accepted |
| `kernel` | the native kernel accepted every lowered graph |
| `composition` (`compose` only) | the native composition accepted at every exit |

- **Refusals.** If any phase refuses, fails or is incomplete, the receipt is
  `rejected` or `unsupported`, and `native_verified` is not issued.
- **The gate.** If any required phase is absent from the ledger at the end,
  the result is `unsupported`, with failure `internal`, naming the phase.
- **The ledger** is present in every receipt. The `assurance` statements
  describe only the phases that ran.

## 3. Receipt

A `native_verified` receipt adds the following to the N2–N3 receipt fields
(compiler, profile, contracts and normalized contracts, source and dependency
digests, the production-token digest, the graph and its digest,
`source_correspondence`, `composition_binding`, `trusted_premises`):

```json
{
  "status": "native_verified",
  "phases": {"configuration": "completed", "compiler_identity": "completed", "source_snapshot": "completed",
             "admission_and_lowering": "completed", "source_correspondence": "completed", "kernel": "completed"},
  "assurance": {"source_correspondence": "independent native source correspondence performed (...)",
                "kernel": "native kernel verification performed", "composition": "not applicable",
                "lean_replay": "not performed"},
  "lean_replay": {"performed": false},
  "engine_qualification": {"route": "configured native route, qualified under N4 (standalone, macOS and Linux)",
                           "executable_sha256": "...",
                           "note": "the receipt identifies the executable; its qualification is recorded in the qualification log, not established by this receipt"},
  "verdict": {"kind": "individual provider verification",
              "not_established": ["verified direct C call sequence", "verified indirect dispatch",
                                  "complete production lifecycle"]},
  "evidence_class": "native_verified: ... No per-invocation Lean replay ... trusted premises are explicit ...",
  "trusted_premises": ["..."]
}
```

`verdict.kind` is one of:

- `individual provider verification` (`verify`);
- `source-bound abstract provider composition` (`compose`).

A native receipt never claims what `not_established` lists:

- a verified direct C call sequence;
- verified indirect dispatch;
- a complete production lifecycle.

`trusted_premises` lists the declared external premises verbatim. They are
trusted, not verified.

## 4. Production evidence policy

- **Eligibility, not admission.**
  - A `native_verified` result from a qualified production configuration is
    **eligible** for production evidence.
  - Eligibility does not add it to the production inventory. Admission still
    requires explicit source provenance, contract provenance, scope
    classification and production qualification, as for
    `verified_with_trust`.
- **No retroactive change.** Existing receipts are not reclassified. The
  production-function and lifecycle counts do not change because N4 is
  complete.
- **Scope is kept distinct:**
  - individual production provider verification;
  - source-bound abstract provider composition;
  - verified direct C call sequences;
  - verified indirect dispatch;
  - complete production lifecycles.

  A `native_verified` receipt is one of the first two.
- **Development and release qualification** still require the independent
  Python and Lean reference implementations and their qualification. Neither
  is removed.

## 5. Activation controls

`contracts/native-verified-activation` (`tests/contracts/native_route/activation.py`)
holds the permanent controls. Each of these must not yield `native_verified`:

- compiler identity failure (patched `libclang-cpp` and LLVM records);
- unsupported source constructs;
- failed source correspondence (`no_validity_check`, `validity_voided`);
- semantic rejection;
- failed composition binding;
- infrastructure failure;
- every required phase omitted in turn, for `verify` and `compose`.

Omission uses `crust-fault`, a qualification-only executable built with a hook
that skips recording one phase. The production executable contains no such
hook, and the check verifies that.

Missing and corrupted compiler libraries and builtin headers are controlled in
`platform/standalone-native-route`.
