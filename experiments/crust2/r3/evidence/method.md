# Replay record

The experimental branch contains the R0/R1 and R2 publications. The R3 files are a local review snapshot.

## Preserved attempts

* [Development run](preliminary/drift.log) reached the final input comparison while additional adversarial controls and diagnostics were being written. The mismatch correctly invalidated that run. Its [outputs](preliminary/complete1/) have no qualification credit.
* [First clean checkpoint](checkpoint/final/summary.json) replayed the fixed implementation and semantic controls successfully. Its [input coverage proof](checkpoint/Paths.lean) used Classical.choice. The final proof avoids it. The original [driver](checkpoint/audit.py) and [log](checkpoint/final.log) are preserved.
* The final replay adds the constructor-to-destructor handoff theorem and tightens the dependency allowlist. It rebuilds all R3 modules, compares the original R2 statement audit byte for byte and checks the published R0/R1 and R2 manifests and CRust 1 release model before and after the run. The two blocked cases are retained in every completed trial.
* Scratch proof development encountered an unavailable Lean tactic, a simplification that left monadic binds, a superseded long reduction, a missing library lemma name and a kernel reduction failure on String.toInt?. The accepted literal comparison converts the checked integer to its decimal spelling. It requires exact spelling equality. No proof step was replaced with a runtime decision.

Reproduce on the original configured Darwin workspace with the pinned LLVM, Lean, Keel checkout and release artifacts. The destination must be new.

```sh
cd experiments/crust2/r3
export CRUST2_RELEASE_MODEL=/private/tmp/growth.2PZi2k/release3/results/results/lean_reference/work/lean-model.fifivwsn
sh test.sh /private/tmp/crust2-r3-new-output
shasum -c manifest.sha256
```

Timings and temporary paths may vary. Presence of the exact archived model remains necessary. The replay does not claim that a rebuild yields identical artifacts.
