# M1 evidence (2026-12-16)

The M1 direct modular contract application, proposal revision 3 (`675603a`), was implemented on the corrected E1
baseline (`3a17bd6`). Its results, deviations and runtimes are in `docs/production/m1-results.md`.

- `release/`: the complete immutable release-tier run (`ci/release-pinned.sh`, release Lean 4.19.0, LLVM 22.1.8).
  It passed **117/117** in 16 060 s, with artifacts, sources, manifest and pins unchanged.
- `failed/release-run1/`: an earlier complete run that was valid but **failed, 115/117**. It is not counted:
  - `static/arithmetic-inventory`: the new `call` directive was unclassified. This was fixed by a documentation row.
  - `platform/dispatch-source`: one reference-route Lean replay exceeded the 60 s limit under load. Replayed alone,
    it takes about 33 s on both the pre-M1 and the M1 model (`e2-replay.kernel.ir`).
- `gates/`: the increment gates 1–4 on frozen sources: logs, source hashes, statement and axiom audits.

The release snapshot predates this README, `docs/production/m1-results.md` and the M1 paragraph in
`docs/qualification.md`, which are documentation only.
