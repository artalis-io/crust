# Final archive and historical replay

[Project disposition](DISPOSITION.md) · [R4 inventory](experiments/crust2/transfer/registration/archive.json) · [Provider source identities](experiments/crust2/transfer/provider-gate/provenance.json)

## Trusted anchors

|Role|Signed commit|
|---|---|
|Permanent CRust 1 executable|062251db4b29dd555f057933ce3be1b9dcee2ba7|
|R3 implementation and evidence|709ae1d5d90c9e61573796bb2c791644ccffdf45|
|Immutable R4 freeze|79e1918f40f0a44d25f536360d70ed49ceb1fdb8|
|R4 transfer evidence|434af3753bf3925d9466ef57ff9d2ceb0fb2b562|
|Independent registration|9b559e1e60457eb11e7aa4f8205b0d08c3982476|
|Independent results|2509c4e1e543397e4e1c9eef0b23ef7d363bb3ce|
|Architecture review|d6171612943f8ab6d227d97f74930d88c86ad59b|
|Final provider gate|f0b1d0a48180fac3dd52dd247bc1c23df23b0f84|

Keel alignment pin ee63966dcffc2f9392d22fb4d2d8f1f1cf8a3278. Keep all other release-specific [external pins](ci/evidence/growth-2026-12-27/release/pins.txt) distinct. The Darwin experimental certificates and 77.66-second transfer qualification were local. [Linux regression 52288871231](https://github.com/artalis-io/crust/actions/runs/52288871231) passed five jobs at 434af37 with two Apple-only groups blocked.

## Integrity without running a verifier

Use the signed closure checkout and independently trusted signing key. Run from the repository root with the original machine inputs available. Check each command's exit status. Missing bytes or a mismatch invalidate replay.

```sh
set -eu
git verify-commit HEAD
for rev in 062251d 709ae1d 79e1918 434af37 9b559e1 2509c4e d617161 f0b1d0a; do
  git verify-commit "$rev"
done
c=ci/evidence/growth-2026-12-27
b=experiments/crust2
shasum -a 256 -c "$c/implementation.sha256" "$c/archive.sha256"
for dir in "$b" "$b/r2" "$b/r3" "$b/r4/results" "$b/transfer/results"; do
  (cd "$dir" && shasum -a 256 -c manifest.sha256)
done
(cd "$b/transfer/review" && shasum -a 256 -c review.sha256)
(cd "$b/transfer/provider-gate" && shasum -a 256 -c gate.sha256)
sh "$b/transfer/results/check.sh"
a="$HOME/.local/share/crust/archives/062251db4b29dd555f057933ce3be1b9dcee2ba7"
root="$PWD"
(cd "$a/build" && shasum -a 256 -c "$root/$c/release/artifacts.before.sha256")
(cd "$a/results" && shasum -a 256 -c "$root/$c/release/raw.sha256")
```

Closure checks covered 16 CRust 1 implementation files and 174 archive entries. R0/R1, R2, R3, R4 and independent manifests covered 27, 23, 67, 77 and 376 entries respectively. The review and provider manifests covered nine and six files. All 37 independent and completion receipts and the 128-site ledger were checked.

## What is stored

The host-local durable root is `~/.local/share/crust/archives`. These copies are outside temporary storage and separate from the published Git evidence. They are machine-specific, with no off-site redundancy or standalone operating-system image established.

* The CRust 1 commit directory holds the 28 original build files and 746 raw results, 546,853,862 bytes together. Its models subdirectories match the artifacts maps in [release.json](ci/evidence/growth-2026-12-27/release/release.json) for ResourceCFG (2), Temporal (1) and L0Accept (21). ResourceCFG came from the original release work directory. Temporal came from local cache and the L0 set from retained scalar-release storage, each checked against the actual growth release digests. The same-key cache ResourceCFG.olean differed and was excluded.
* The original compiled reference identity document is embedded in release.json. Its canonical identity SHA-256 is 0599f6b8a78d052c10b9e139ec26ad4c3736f8f795c6276f3b5535f07566eba0. Executable bytes matching bbf3579907ffe09714715573b3b066ef1610f35d12c3f899ed561a63063dc116 survive in the raw negative-control copies 2 and 3. Their accompanying identities are deliberately invalid. **Never invoke these fixture directories as qualified references.** The original standalone release directory is no longer populated. The current cache has a different model identity. No replacement reference installation was assembled. Preserve [reference validation](docs/lean-reference.md) and [byte refusal](docs/production/reproduction-review.md).
* The R4 commit directory named by the full freeze hash contains 348/348 matching entries, 435,218,142 bytes, split into 223 repository, 102 configured and 23 runtime files. The separately verified Keel bundle is alongside them. The signed inventory maps each archive pathname to its original location. Restore missing inputs only to recorded paths from verified copies, preserving executable permissions. Check system and toolchain dependencies independently. Do not overwrite mismatching originals.
* The provider-gate-f0b1d0a directory preserves both upstream archives, four patches and inspected source inputs. Match relative suffixes after /private/tmp/crust2-infra/providers/ against the provider ledger. Installed library hashes identify candidates only. Runtime callback provenance remains unresolved.

## Historical replay only

These instructions do not authorize new adoption or development. Use disposable full-history checkouts and fresh output paths. Preserve evidence in place. Never use a fresh build to replace a frozen input.

1. For CRust 1, use [growth qualification](ci/evidence/growth-2026-12-27/README.md), the [recorded release command](ci/evidence/growth-2026-12-27/release/release-pinned.sh.txt), toolchain record and pinned input manifests at 062251d. The archived results are sufficient for evidence inspection. A fresh qualification is a separate measurement, with no guarantee of artifact equality.
2. For R0–R4 use a clean checkout at 79e1918 with the exact archived runtime paths available. Copy the complete experiments/crust2/r4/results directory from 434af37 into that checkout as **untracked** files. The historical harness checks the entire tracked diff against the freeze. Follow the [Darwin invocation](experiments/crust2/r4/results/README.md) in that directory with a previously nonexistent output directory. It includes the earlier suites. Check all three freeze manifests before and after.
3. For the historical 37 attempts use a separate checkout at 9b559e1. Copy only run.py and Observe.lean from 2509c4e into a fresh experiments/crust2/transfer/results directory. The harness creates its own cohort folders. Use the Darwin environment in step 2, set LEAN_PATH to /private/tmp/crust2-r4/model followed by a colon and the exact CRUST2_RELEASE_MODEL path, and set W to a fresh scratch directory. Invoke /opt/homebrew/bin/python3.14 experiments/crust2/transfer/results/run.py with one argument at a time in order **completion**, **open**, **sealed**. Check signed inputs before and after each cohort and preserve the preceding cohort digest before sealed replay. Compare against the [registered ledger](experiments/crust2/transfer/results/README.md), including source gates, identities, effects, paired outcomes and failures. Elapsed times and new logs are separate observations. Do not overwrite the signed evidence or attempt the reserved future holdout.

No experiment or build was rerun for closure. Only integrity, provenance and archive checks were performed.
