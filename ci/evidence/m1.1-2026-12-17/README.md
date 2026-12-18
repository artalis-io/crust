# M1.1 and compiled Lean reference evidence (2026-12-17/18)

- `frozen-m1.1/`: the frozen M1.1 executable semantics:
  - `m1.1.diff`, against `e1e77f4`;
  - `untracked.tgz`;
  - `manifest.sha256`, which the reconstructed tree reproduces exactly.
- `gate/`: the M1.1 focused gate on the final M1.1 snapshot (passed). Also recorded:
  - `gate-run1-superseded/`;
  - `gate-run2-INVALID-build-purged/`: the macOS `/tmp` cleanup removed the development build mid-run.
- `release-run1-FAILED/`, `release-run2-FAILED/`, `release-run3-FAILED/`: the three complete releases of M1.1 alone,
  each valid and each failed:
  - run 1, 116/118: a genuine input-language mismatch, corrected;
  - runs 2 and 3, 117/118 and 116/118: Lean replay timeouts under load.

  Not counted.
- `performance/`: the read-only Lean replay performance assessment:
  - staged measurements, `sample` profiles and the native build's digests;
  - `diff/differential.json`, the historical 104/104 byte-identical interpreted-versus-compiled comparison.
- `compiled-reference/`:
  - the identity documents and build times for macOS ARM64 and Linux aarch64;
  - the execution-mode differential on both platforms (33/33 each);
  - the Linux container scripts and logs, and the observed Lean archive digest;
  - `infrastructure.diff`: the compiled-reference infrastructure, separately from M1.1, against the reconstructed
    frozen M1.1 tree;
  - `release-setup-test/`.
- `gate-cr/`: the focused gate on the combined snapshot (passed). Also recorded:
  - `gate-cr-run1-superseded/`: before the release-setup correction;
  - `route_mode.NOTE`: a reporting defect in the first combined gate's rc line, corrected.
- `release-cr-run1-SETUP-FAILED/`: the first combined release, which failed in its setup, before any check ran.
- `combined-release/`: the complete immutable release of the combined snapshot, **119/119**.
- `closure-report.draft.md`: the closure report as drafted before qualification. The final text is
  `docs/production/m1.1-closure.md`.

**Raw copies**, outside every temporary directory, in `~/.local/share/crust/evidence/`:

| Archive | SHA-256 |
|---|---|
| `crust-m1.1-raw-2026-12-17.tar.zst` | `9c26d9ee7ff6205b5069e26f14fa8e55e9de4ab93322d3e2610fcabdfac18cc4` |
| `crust-compiled-reference-raw-2026-12-18.tar.zst` | `8fc40e336d86237101e835fe4585d057e398c12db2794ff876c5ade419f0f739` |

The release snapshots predate this README, `docs/production/m1.1-closure.md`, the release sections of
`docs/lean-reference.md` and the inventory paragraph of `docs/qualification.md`. Those are documentation only.
