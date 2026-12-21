# DC1/DC2: direct-container records: implementation results (for review)

Status: implemented, uncommitted, returned for review. The formal basis is `formal/lean/DirectRecord.lean` (`b94d787`, committed and pushed). `ResourceCFG.lean` and the product kernel's semantics are **unchanged**; the only kernel edit is a test-only hook compiled into `crust-ir-fault` alone.

## 1. What changed

| Layer | Change |
|---|---|
| Contract normalizers (reference `function_effects.py`, native `native_route.cpp`) | `entry.designation: "direct"`. A borrowed receiver only. `first_member` is absent. Refused with it: `interface`, `path`, `accesses`, `values`, `imports`, `calls`, `condition`, and any consumed permission |
| Configured binder (`lowering.hpp`, shared by both routes) | E2d: the receiver formal's pointee is exactly the container record. `const T *` is admitted only with a shared loan. The formal is bound as the record itself (no downcast). The out-of-scope clauses are refused again here, for raw rows that bypass the normalizer. **Every release is refused in a direct program**: root release, and child release by member, which the formal gate does not cover |
| Premises (`entry_premises.py`; native `correspondence.cpp`, identical text) | E1d, E2d and E4d replace E1, E2 and E4. E3's "given back" clause names E1d/E4d and claims no allocation of R. The required elements are enforced per premise, plus the `const` elements for DC2 |
| Guarantees (`check.py`, `native_route.cpp`) | "the lent record is given back with its entry identity (no allocation of the record is claimed: its storage provenance is not modeled) …" |
| Correspondence (`allocator_correspondence.py` and `correspondence.cpp`, independent) | direct receiver designation, by type spelling (`T *` / `const T *`); `const` only with a shared loan; every receiver use is the base of an arrow member access; the record bound at entry; the configured layout, the owned child's identity and the descriptor-designated provenance through the existing checks; **a graph allowlist**: a direct graph may contain only the operations and terminators of `DC1Op`/`DC1Term`; a correspondence record naming `designation` and `const_receiver` |
| Fault kernel only (`crust-ir-fault`) | `CRUST_REBASE_ROOT=k` starts the root with allocator k (binding and evidence); `CRUST_REBASE_NORMALIZE` applies the exit check through the rebase back to the entry instance. The product `crust-ir` is unaffected (the hook is compiled only under `CRUST_FAULT_INJECTION`) |
| Embedded designation | unchanged: every existing contract, premise text and record is byte-identical (the focused gate and the release re-establish every embedded receipt) |

## 2. The operation subset, enforced mechanically and independently

1. **Normalizers**, both routes: the out-of-scope clauses.
2. **Binder** (shared): the same clauses again, plus releases. Raw rows reach the binder directly.
3. **Both correspondence checkers**, independently: the graph allowlist and the contract clauses. A graph or contract that the binder would never produce is refused independently of lowering. The mutation controls show this: a path-only header, a release instruction, and an interface clause on a genuine graph are each refused by both checkers with identical traces.

**Other admission routes.** Raw borrowed and consumed rows carrying `designation` are refused by both routes (controls). Exported-record (factory), method and closed-caller rows are validated against exact key sets by the binder, so a `designation` key is refused there too. That is shown by the key-set code, not by a dedicated control.

## 3. Qualification

- **`platform/direct-records`** (`tests/contracts/direct_records/`): **20 cases and 3 corruptions, all qualified.**
  - Positives: an exclusive append (the `buf_on_data` body on a directly passed record), a shared reader, and a `const` shared reader (DC2). Each is verified by both routes with Lean replay accepted, with identical graphs, premises, guarantees and correspondence records. Each receipt claims no allocation of the root. The native normal-versus-rebased comparison gives: canonical accepted, rebased with the raw exit `CR006`, rebased with the normalized exit accepted.
  - Storage: the append run on a direct record in **stack, static, embedded and heap** storage, under ASan and UBSan, with realloc succeeding and failing (injected). The invariants hold in memory, the record's storage is never passed to the allocator, and nothing leaks.
  - Negatives, each refused by both routes with the same, intended reason:

    | Control | Refusal |
    |---|---|
    | const with an exclusive loan | `a const direct receiver admits only a shared loan` |
    | `first_member` with direct | `unsupported direct-record clause` |
    | consumed direct record | `a direct record is a borrowed receiver only` |
    | interface clause | `unsupported direct-record clause` |
    | access path | `unsupported direct-record clause` |
    | another record type | `direct receiver is not a pointer to the container record` |
    | container-of cast | `expected allocation of a complete ordinary integer record` |
    | escaping receiver | `unsupported destination place` |
    | const cast away then written | `unsupported destination place` |
    | write through a shared receiver | `unsupported copy…` |
    | root release | `release is outside the direct-record subset` |
    | child release by member | `release is outside the direct-record subset` |
    | embedded contract on a direct body | `unsupported borrowed-receiver entry contract` |
    | direct contract on an embedded body | `direct receiver is not a pointer…` |
    | misidentified owned child | `a resize base must be the receiver's owned member` |
    | raw borrowed row with designation and a path | `malformed consumed-record contract` |
    | raw consumed row with designation | `unsupported direct-record contract` |

- **`formal/direct-record`** (committed in `b94d787`): 128 theorems, axioms `propext` and `Quot.sound`, the covered subset pinned.
- **Focused gate** (frozen sources, the release runner): 69 passed, 0 failed, 1 blocked (`platform/native-correspondence-interfaces`: this gate invocation supplied no Keel or BitNet checkout; the release ran it), 0 sources changed, 11,118 s.
- **Release:** one complete immutable release-tier run (`ci/release-pinned.sh`: fresh snapshot, pinned clones, 60 s replay limit, compiled reference): **125 passed, 0 failed, 0 blocked** (28,279 s), including `platform/direct-records` and `formal/direct-record`, and every embedded and production receipt. `artifacts-final`, `source-final` and `manifest-final` rc=0. Evidence: `~/.local/share/crust/evidence/dc1-dc2-2026-12-20/`.

## 4. Frozen benchmark `keel-http-response-52`: reruns after DC1 and after DC2

The same 52 functions and the same registered contracts. Record contracts are restated with `"designation": "direct"`; nothing else changes. The DC1 figures come from a measurement build with `const` admission disabled (scratch only). The DC1+DC2 figures come from the implementation.

| Level | e573b58 | DC1 | DC1 + DC2 |
|---|---|---|---|
| contract-form admission | 36 | 36 | 36 |
| receiver admission | 0 | **29** | **36** |
| signature admission | 0 | **10** | **17** |
| lowering | 0 | 0 | 0 |
| resource verification | 0 | 0 | 0 |
| registered property (V-R / V-T / V-C) | 0 | 0 | 0 |
| corrected property (`hdr_append`) | 0 | 0 | 0 |
| partial results | 0 | 0 | 0 |

**The new first gate after DC1/DC2.** All 17 functions past signature admission stop at **`unsupported integer record member`**. The `KlHttpResponse` layout has members the integer-record layout model refuses: an enum (`body_mode`) and function pointers (the stream callbacks). Probes on synthetic records confirm that exactly these two kinds are refused; `const char *`, struct pointers and `unsigned long long` are admitted.

So the predicted trivial verifications (`stream_begun`, `stream_open`, `stream_can_begin`) did **not** materialize. They are blocked by the layout gate, not by DC1/DC2. **Recovery: C9, unmodeled enum and function-pointer members**, as P5 treats nested records. It is not implemented.

**Route agreement.** The two routes give the same status and the same first diagnostic for 37 of 52 functions in both reruns: all **36** record-form functions (the population is unchanged, with no reclassification), plus `kl_http_response_init`. That function is form-level: it uses the allocator-instance caller form, and both routes refuse it at binding with the identical diagnostic. The 15 others are the form-level functions. The native route rejects the contract form before binding (`… outside the native configured route`); the reference route refuses at binding, or, for `chunk_framed_len`, at admission. This is the stage ordering recorded at the e573b58 baseline. Both routes refuse.

The predictions in `direct-container-proposal.md` §9 for receiver admission (29 / 36) and signature admission (≤ 10 / ≤ 17) were met exactly.

## 5. Recommendation

Accept DC1/DC2 as implemented. The next steps are in `loop-formal-design.md`: the L0 gate and implementation, the L1 gate and implementation, then C9. These lead to the first meaningful resource-verification candidate on the benchmark, `hdr_append` against its corrected property.
