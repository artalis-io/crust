# DC1/DC2 direct-container records: evidence (2026-12-20/21)

The durable archive is `~/.local/share/crust/evidence/dc1-dc2-2026-12-20/`. Its manifest is `durable-archive.sha256`, and the release manifest inside it verifies.

| Entry | Contents |
|---|---|
| `release/` | The complete immutable release-tier run: **125 passed, 0 failed, 0 blocked**, 28,279 s. Artifact, source and manifest checks rc=0 |
| `gate/` | The focused gate: 69 passed, 0 failed, 1 blocked (no Keel/BitNet checkout given to that invocation), 0 changed, 11,118 s |
| `direct-records/` | `platform/direct-records`: 20 cases and 3 corruptions qualified (development run, identical to the release's) |
| `benchmark/` | The `keel-http-response-52` reruns after DC1 (measurement build, `const` admission disabled) and after DC1+DC2 |
| `timeline.txt` | Phase timestamps |

## Corrections made during this increment (preserved, not hidden)

1. **Harness correction (`platform/direct-records`).**
   - **What happened:** the harness's first run supplied the `pool_realloc` contract row to every fixture. Fixtures that do not include `pool_resize.h` cannot bind that row, so several negative controls were refused with the generic `CR851: contract declaration binding failed`, not for their intended reasons.
   - **Correction:** the resize row is supplied only to fixtures that declare it. Every control now refuses for its intended reason.
   - **No implementation change was involved.**
   - **Status at qualification:** both the focused gate and the release ran the corrected harness.
2. **Refusal-diagnostic comparison correction (`tests/ownership_adoption/generality/rerun.py`).**
   - **What happened:** the reruns first compared the two routes' complete refusal texts, which are wrapped differently. That marked every function as disagreeing.
   - **Correction:** route agreement is decided on the status and the first specific diagnostic (`CR8xx: …`). It was recomputed from the stored outputs of both reruns, without re-running anything.
   - **Effect:** the benchmark levels are unaffected, because they were computed from the native diagnostic in both versions.
   - **Status at qualification:** `rerun.py` is measurement tooling, not a qualification check. This correction is the only difference between the committed `rerun.py` and the 125/125 snapshot. `benchmark.json` carries the corrected agreement field.
