# M1.2 and S1 alternatives: evidence (2026-12-18/19)

Key records from the durable archive `~/.local/share/crust/evidence/s1-2026-12-18/`. `durable-archive.sha256` lists
every file of that archive. Both of its internal manifests (`n0-archive.sha256`, `m1.2/release-run2.sha256`) verify.

| Directory | Contents |
|---|---|
| `n0/` | The N0 scratch feasibility gate: `N0.lean`, `N0Witness.lean`, the axiom audit (54 theorems, `propext`/`Quot.sound` only) and the manifest. Scratch feasibility only; not the integrated model and not production verification |
| `formal/` | The final axiom audit: all 609 historical theorems keep their axiom sets; 80 new theorems use `propext`/`Quot.sound` or nothing. Also the historical audit it is compared with |
| `gate1/` | The M1.2 gate through the release runner, on frozen sources: 21/21 passed, 0 changed, 9,957 s |
| `release-run1-FAILED/` | The first complete immutable release: 121 passed, 1 failed (`static/arithmetic-inventory`: the wire directive `call_nullable` was unclassified). A valid run. Corrected by documentation only: one row in `docs/arithmetic-consumers.md` |
| `release-run2-PASSED/` | The second complete immutable release: 122 passed, 0 failed, 0 blocked, 21,834 s. Artifacts, source and manifest unchanged; pins verified before and after |
| `timeline.txt` | Phase timestamps (adoption metrics) |

The increment A–C gates and their superseded runs are in the durable archive (`gateA*`, `gateB*`, `gateC`,
`frozen-a-c/`), as is the S1 development probe (`probe-s1/`). Results and metrics: `docs/production/m1.2-results.md`.
