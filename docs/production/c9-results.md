# C9: unmodeled enum and function-pointer members: results (for review)

Accepted for C9 closure. It is a classification extension of P5's existing unmodeled-storage abstraction. It adds no resource transition, trusted premise, cell, graph form or Lean definition. `ResourceCFG.lean` and the kernel are unchanged.

DC1/DC2 was already signed and published on `origin/qualify-allocator-instances`. GitHub verified `c1a5f7a`, `f2e8d85`, `effe429`, `341a1dd` and `3ef26ef`. [Hosted Linux](https://github.com/artalis-io/crust/actions/runs/50745643948) passed at that tip, following [DirectRecord](https://github.com/artalis-io/crust/actions/runs/50632709842). Comparing the tip to the 125/125 snapshot confirms identical verifier and release tests. The measurement script and JSON differ as recorded in the [corrections](../../ci/evidence/dc1-dc2-2026-12-20/README.md). The 37 agreements were 36 record forms plus `kl_http_response_init`, a caller-form refusal.

## 1. Design

- **P5 (existing).** In a consumed or borrowed record provider, nested record and array members stay outside the modeled inventory: no member row, cell, evidence or authority. Only the record's complete configured size and alignment cover their bytes, and no access to them is admitted.
- **C9.** Enum members, and function-pointer members (`R (*)(…)`, including `R (*const)(…)`), are classified the same way. The binder uses Clang types. Both independent correspondence checkers classify the configured spellings separately.

  | Place | Change |
  |---|---|
  | configured binder (`lowering.hpp` `bindIntegerLayout`) | `type->isEnumeralType() \|\| type->isFunctionPointerType()`, under the same `allowUnmodeled` condition as P5 (record providers only) |
  | reference checker (`record_members.py` `unmodeled`) | the desugared spelling begins `enum ` (not a pointer), or matches `(*…)(` |
  | native checker (`correspondence.cpp` `unmodeled`) | the same, independently |

**What is preserved:**
- The complete configured layout: record size and alignment from Clang.
- Every tracked member's identity, size and offset, checked against the source by both checkers. Unmodeled members carry no row.
- Footprint separation: a tracked member's offset moved into an unmodeled member's bytes is refused by both checkers.
- Tracked resource identities, permissions and non-interference premises: unchanged, with no new premise.

**What is refused, by the existing machinery (no new rule was needed):**
- reads, writes and address escapes of an unmodeled member;
- calls through a function-pointer member;
- whole-record operations (`memset` over the record, struct copy);
- naming an unmodeled member as an entry scalar, the extent or the owned child.

Inline nested type declarations inside a record body (for example `enum m { … } x;` declared within the struct) remain refused (`unsupported record representation`), as before.

**No guarantee is inferred about unmodeled storage.** No premise or guarantee names an unmodeled member; the qualification checks every verified receipt for this.

## 2. Qualification

- **`platform/partial-records`** (`tests/contracts/partial_records/`): **12 cases and 5 corruptions qualified in the expanded focused run.** The immutable release snapshot contains the original four corruptions. The fifth control was added separately against the same binaries.
  - **Positives:**
    - a direct append beside unused `PrMode mode`, `void (*on_full)(void *)` and `PrNotify notify` members;
    - the same on the embedded designation (P5's own route);
    - a const shared reader of tracked fields.

    Each is verified by both routes with identical receipts and correspondence records, naming no unmodeled member. The native normal-versus-rebased comparison holds. Concrete runs in stack, static, embedded and heap storage under ASan/UBSan show the unmodeled members untouched.
  - **Negatives**, each refused by both routes with the same reason:

    | Control | Refusal |
    |---|---|
    | enum read | `unsupported scalar condition operands` |
    | enum write | `unsupported destination place` |
    | call through a function-pointer member | `unsupported call effect` |
    | address escape | `unsupported destination place` |
    | whole-record `memset` | `unsupported call effect` |
    | whole-record copy | `unsupported scalar initializer` |
    | unmodeled member as scalar | `entry scalar member differs from its contract` |
    | unmodeled member as extent or owned child | `consumed-record members differ from contract` |

  - **Corruptions**, refused by both independent checkers with identical traces:
    - a tracked offset moved into an unmodeled member's bytes (overlapping footprints);
    - the configured record size changed (incorrect layout);
    - the enum declared a modeled member in the graph's layout row (coordinated graph and layout corruption);
    - the comparison changed from `>` to `>=` with the genuine graph kept (`value member load differs`);
    - both source and graph changed together. The source reverses the loads and the graph moves the cap field into the enum bytes. Both checkers report `configured record layout differs from the source declaration`. An earlier attempt to read the enum directly stopped at binding, so it could not exercise correspondence.
- **Focused gate** (frozen sources): 82 passed, 0 failed, 1 blocked (`platform/native-correspondence-interfaces`: no Keel or BitNet checkout given to that invocation), 0 changed, 14,487 s. It includes `platform/partial-records`, `platform/direct-records`, `platform/standalone-native-route`, every embedded record suite and every production Keel harness.
- **First release: FAILED, 125 passed, 1 failed (`platform/standalone-native-route`), 0 blocked** (25,157 s). Artifact, source and manifest checks rc=0. Every C9-sensitive check passed, including `platform/partial-records` and every embedded and production receipt.
  - **The failure is environmental, diagnosed and reproduced** (`~/.local/share/crust/evidence/c9-2026-12-21/release-FAILED/DIAGNOSIS.md`). In the failed session the macOS per-user temporary-directory lookup returns `/var/tmp/` to a process with a cleared environment. `crust` clears its environment by design, and the standalone sandbox does not allow `/var/tmp`, so every sandboxed invocation fails to create its scratch directory.
  - The same check passed in the C9 gate hours earlier, with the same binaries, and the failure reproduced against both the gate's and the release's builds.
  - The failed run remains in the evidence.
- **Fresh immutable repeat, December 21–22, 2026.** [126 passed, 0 failed, 0 blocked](../../ci/evidence/c9-review-2026-12-21/release/report.json) in 23,363 seconds. The host returned its normal per-user temporary directory again. The standalone sandbox passed unchanged. [All integrity checks](../../ci/evidence/c9-review-2026-12-21/release/steps.txt) succeeded and all four external trees remained clean at their declared pins. The release ran in a fresh clone of `3ef26ef` with C9 and the updated benchmark history, excluding L0. Of 3,424 manifest entries, the only later change is the partial-record test harness. Its original text is archived alongside the report. The focused run also includes the new paired fixture.

The [expanded focused results](../../ci/evidence/c9-review-2026-12-21/partial-records.json) and [fixture hashes](../../ci/evidence/c9-review-2026-12-21/focused.sha256) are separate from the release evidence.

## 3. Frozen benchmark `keel-http-response-52` after C9

| Level | e573b58 | DC1 | DC1+DC2 | DC1+DC2+C9 |
|---|---|---|---|---|
| contract-form admission | 36 | 36 | 36 | 36 |
| receiver admission | 0 | 29 | 36 | 36 |
| signature admission | 0 | 10 | 17 | 17 |
| layout admission | 0 | 0 | 0 | 17 |
| lowering | 0 | 0 | 0 | 0 |
| resource verification | 0 | 0 | 0 | 0 |
| registered property / corrected property / partial | 0 / 0 / 0 | 0 / 0 / 0 | 0 / 0 / 0 | 0 / 0 / 0 |

**C9 clears the layout gate for all 17 functions past signature admission.** They now stop inside body lowering, at existing expression and statement forms:

| Count | First refusal | Functions |
|---|---|---|
| 9 | `unsupported scalar condition operands` | conditions over `int`, enum or pointer members, or external calls: `reset`, `free`, `send`, `send_driven`, `res_head_app_close`, `end_stream`, `stream_abort`, `stream_fail`, `stream_progress` |
| 5 | `record provider returns only integer literals` | a computed predicate returned: `stream_begun`, `res_has_wire`, `res_close_notice`, `stream_open`, `stream_can_begin` |
| 1 | `unsupported executable statement in closed invocation` | `hdr_append`: its growth loop, which is L1 |
| 1 | `unsupported size_t local initializer` | `stream_room_for` |
| 1 | `expected plain initialized automatic declaration` | `res_connection_header` |

Per the directive, no further capability was implemented to rescue benchmark functions. The three stream predicates also inspect an unmodeled enum. Computed returns alone cannot admit them.


The [independent repeat](../../ci/evidence/c9-review-2026-12-21/bench-c9.json) matches every recorded function, admission level, first native diagnostic and route-agreement flag. Both routes returned unsupported for all 52. The registration hash check refused the general release pin before measurement. The repeat used the registered alignment pin `ee63966`. Neither pin changed. The corrected `hdr_append` property remains separate.

| Registered category | Population | Form | Receiver | Signature | Lowered | Resource verified | Registered property |
|---|---:|---:|---:|---:|---:|---:|---:|
| I | 16 | 9 | 9 | 3 | 0 | 0 | 0 |
| P | 8 | 1 | 1 | 1 | 0 | 0 | 0 |
| R | 6 | 5 | 5 | 3 | 0 | 0 | 0 |
| S | 22 | 21 | 21 | 10 | 0 | 0 | 0 |


## Snapshot reconciliation

The release manifest covers 3,424 files. All 28 recorded build artifacts verified again. The only modified manifest entry at closure is the [original harness](../../ci/evidence/c9-review-2026-12-21/release/qualification.py.txt). The separately tested harness and added fixture are pinned in `focused.sha256`. The [failed run](../../ci/evidence/c9-review-2026-12-21/release-FAILED/steps.txt) and its original hashes remain archived. The benchmark history retains its measurement-time label. Layout admission is derived from the 17 body diagnostics and is recorded here separately to preserve the frozen JSON schema.
