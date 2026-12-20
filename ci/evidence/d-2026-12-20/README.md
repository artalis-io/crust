# Increment D: S1's combined conditional contract, evidence (2026-12-19/20)

Key records from the durable archive `~/.local/share/crust/evidence/s1-d-2026-12-19/`. `durable-archive.sha256` lists
every file of that archive, and the release manifest inside it (`release.sha256`) verifies.

| Entry | Contents |
|---|---|
| `release/` | The complete immutable release-tier run: 123 passed, 0 failed, 0 blocked, 18,749 s. `artifacts-final`, `source-final` and `manifest-final` rc=0; pins verified before and after |
| `gate/` | The focused gate on frozen sources: 22/22, 0 changed, 13,059 s |
| `harness/` | `platform/production-keel-s1-alternatives` (31/31): the combined receipt from both validators (`s1.combined.native.json` and `s1.combined.reference.json`, byte-identical), and the harness record with every control's refusal |
| `mutation-control.txt` | The moved-pointer correction reverted in a scratch copy: the permanent controls fail (11 checks) |
| `timeline.txt` | Phase timestamps |
