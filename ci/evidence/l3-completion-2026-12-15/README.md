# Evidence: completion and error dispatch milestone (E1, E2, S4, S2), 2026-12-15

These are the original records, copied byte-for-byte from the runs. Nothing here was regenerated. Compiled
binaries, build trees and per-run scratch work directories are not archived. The account of the milestone is
[docs/production/l3-completion-results.md](../../../docs/production/l3-completion-results.md).

## `release/`: the complete immutable release-tier run (114/114)

This is the output directory of `ci/release-pinned.sh`, run on macOS arm64 against the working-tree snapshot of
this milestone (base `5f5c929`, with the milestone's changes uncommitted), with
`ROOT=<job scratch>/release-milestone`.

| File | Contents |
|---|---|
| `report.json` | per-check results, 114 passed, 0 failed, 0 blocked |
| `qualification.log` | the full qualification output |
| `results/` | each check's own result files |
| `manifest.sha256` | SHA-256 of every snapshot file (1,251 files) |
| `source-state.txt` | `git rev-parse HEAD` and `git status --porcelain` at snapshot time |
| `worktree-status.before-and-after.txt` | the porcelain status recorded before the run; identical after it |
| `artifacts.before.sha256` | fingerprints of the executables and libraries qualification ran |
| `source-fingerprint.before` | the source working tree fingerprint |
| `steps.txt` | build rc, release rc, `artifacts-final` and `source-final` (fingerprints unchanged after qualification), `manifest-final` |
| `toolchain.txt` | Lean 4.19.0 and LLVM 22.1.8 identities |
| `pins.txt` | the external pins and where each clone came from |
| `external-integrity.txt` | each pin's head, cleanliness and tree before and after |
| `release.json` | the Lean model release record (the 60 s replay limit retained) |
| `release-pinned.sh`, `release-pinned.sha256` | the exact script that ran |
| `configure.log`, `build.log` | configure and build output |

## `focused/`: focused qualification at each site boundary (both counted)

All runs used frozen sources: `sources.sha256` was recorded before and checked after, and `changed.txt` is empty.
`start` and `end` are epoch seconds.

- **`s4/`** (S4 boundary):
  - production 31/31;
  - dispatch-source 52/52 and 16/16 correspondence controls;
  - dispatch graphs 31/31;
  - non-vacuity holds.
- **`s2/`** (S2 boundary):
  - production 34/34, and S4 31/31 rerun as a regression;
  - dispatch-source 65/65 and 18/18 correspondence controls;
  - graphs 31/31;
  - non-vacuity holds.

  The committed receipts are this run's.
- **`graphs-e1.txt`, `nv-e1.txt`:** E1's graph suite and non-vacuity at E1 completion.

## `invalidated/`: failed and invalidated runs (not counted)

- **`s4-two-route-run1/`:** the first S4 run through both routes, 21/31. Two problems:
  - the Lean model source was edited during the run, and the driver refused the stale model ("compiled model
    does not match the model sources");
  - it also exposed a real defect: the Python checker's contract key check did not admit the new keys. That was
    fixed before the counted runs.
- **`e2-dispatch-source-stopped/`:** the first synthetic E2 run, stopped because its sources changed under it.
- **`s4-focused-trace-order/`:** an S4 focused run in which the two correspondence checkers' traces differed in
  check order on the unmutated graph. All 52 cases passed; all 15 correspondence controls failed on trace
  identity (0/15; the E2 trace check was registered later). Fixed (§9 of the results document) and rerun in `focused/s4`.
- **`s2-focused-harness/`:** an S2 focused run with two problems:
  - a harness defect: the footprint count included declared reads, which have no footprint;
  - a shell quoting error, so the two production harnesses received no arguments (rc 2) and did not run.

  Fixed and rerun in `focused/s2`.

**Earlier failures with no retained run records.** The E1 phase had failing intermediate states that were
corrected before any counted run:
- a destruction case where native and Lean diverged, until consuming summaries were exempted from the entry filter;
- a check that read a stale compiled model after a failed compile.

## `closure/`: the E2 closure review's checker-coverage probe

- **What it tests.** Both correspondence checkers get the accepted graph of the synthetic E2 caller
  `member_write.c`, together with source variants that keep line numbers unchanged (`variants/`).
- **How the Python checker runs.** The admission plugin is run without lowering the function, so the checker
  cannot rely on the lowering's refusal.
- **Results** (`probe.json`):
  - the two legal sources are accepted by both checkers with identical traces;
  - each of the 12 illegal variants is refused by both checkers, independently, with the same reason and an
    identical trace.
- **Status.** This is review evidence, not a registered qualification check.

## `audit/`: axiom audits

`#print axioms` output at three points:
- before the milestone (571 theorems);
- at E1 (577);
- final (580).

No axiom set of an earlier theorem changed.

## `check-115/`: the probe as a registered check (after the release run)

After acceptance, the `closure/` probe was registered as `platform/e2-correspondence` (release inventory 115): the
standalone script `tests/contracts/dispatch_source/e2_correspondence.py`, with the 13 variants unchanged in
`tests/contracts/dispatch_source/fixtures/e2_correspondence/` (`duplicate_write_POSITIVE.c` renamed
`duplicate_write.c`).

**It is not part of the 114/114 release run above, which predates it, and no complete release was repeated for it.**

| File | Contents |
|---|---|
| `report.json` | the registered check run through `ci/qualification.py` (1 passed, 0 failed) |
| `results/e2-correspondence.json` | its 14/14 cases |
| `sources.sha256` | the runner, check, fixture and header hashes, unchanged across the run |
| `negative-control.e2-correspondence.json` | a temporary copy expecting `duplicate_write` refused fails (13/14, rc 1), so the check can fail |

## Other

`s1-stop-attempt.md` is the S1 stop report: the current pipeline's refusals and the missing capabilities M1–M4.
