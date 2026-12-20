# Frozen production adoption benchmark: keel-http-response-52

| File | Contents |
|---|---|
| `registration.json` | The population (commit `2219098`): all 52 functions of Keel `ee63966` `src/protocols/http/http_response.c`, with identities, source spans, body digests, categories, registered properties and attempt order. **Frozen**: no function, property or classification rule may change. |
| `results.json` | The first run (verifier `e573b58`, 2026-12-20): **0/52 verified, 52 X-cap**. Each function's first gate, revision gate, verbatim refusals, contract size and runtimes. |
| `attempts/` | The complete attempt evidence, unsuccessful attempts included: every contract, both routes' outputs, per-run summaries, the timeline, the classification ledger and the helper scripts. The durable copy and its manifest are under `ci/evidence/generality-2026-12-20/`. |
| `attempt.py` | The runner: one registered function's contract through both routes, against the pinned and unmodified unit. |
| `benchmark.json` | Gate-level history: one entry per verifier revision, never rewritten. |

## Measuring a future increment

Re-run every one of the 52 functions against its **registered** property, unchanged. For each function, record how far it got through the levels below. Report each level's count separately, both per category and in total, and append the result to `benchmark.json` as a new history entry.

| Level | Reached when |
|---|---|
| `form_admission` | the contract form is accepted by both routes' normalizers (not refused as B5) |
| `receiver_admission` | the receiver binds: record shape, offset, qualification (not B1 or B2) |
| `signature_admission` | every formal and the result bind to admitted kinds (not B3 or B4), and the unit is admitted (not B6) |
| `lowering` | both routes produce the function's graph, and the graphs agree |
| `resource_verification` | both routes verify, and Lean accepts, the contract actually given |
| `registered_property` | the verified contract states the function's registered property (V-R, V-T or V-C) |

**Rules for reporting:**
- Passing a gate is never counted as verification. Only `registered_property` counts toward V-R, V-T or V-C.
- A weaker verified contract is a **partial** result and is reported separately.
- The trusted-premise burden is reported for every function that reaches `resource_verification`: premise count by class, and whether each premise is new or reused.
- Historical entries are preserved unchanged. A Keel re-pin would start a different benchmark, not a new entry in this one.

## Errata and corrected properties (the registration is unchanged)

- **`hdr_append` (attempt 1).** The registered failure clause ("on failure (-1) the original allocation, `hdr_len` and `hdr_cap` are preserved") is **false against the pinned source**. A failure in the second or a later iteration of the growth loop returns -1 after an earlier iteration has already replaced `hdr_buf` and doubled `hdr_cap`.
  - The original property and its historical outcome (X-cap) are preserved unchanged.
  - A **corrected, source-supported property** is registered separately in `corrections.json`. It distinguishes four things:
    - logical-content preservation: preserved;
    - allocation preservation: not preserved on failure;
    - capacity change: on failure `hdr_cap` is at least its entry value;
    - transactional rollback: not provided.
  - `hdr_append` is a static, unit-internal function with no published contract, so this is **not** classified as a production defect.
  - Found during the direct-container analysis (`docs/production/direct-container-proposal.md` §6). The other five R properties were rechecked against the source and hold.

## Measurement tracks

Every future run reports these tracks separately, always over the same denominator (52):
1. **Original-property verification:** V-R, V-T and V-C against `registration.json`.
2. **Corrected-property verification:** only for functions listed in `corrections.json`.
3. **Partial results:** a weaker verified contract.
4. **Admission progress:** the gate levels above.

A corrected-property success never counts toward track 1.
