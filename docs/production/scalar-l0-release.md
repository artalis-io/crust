# Scalar fields and executable L0 · local release review

Two private Darwin release runs started on 22 December 2026 and finished on 23 December. Both used base 25dfd6b plus uncommitted changes. The manifests identify the actual inputs. The release runs cover different inventories.

| Snapshot | Passed | Failed | Blocked | Files | Elapsed |
| --- | ---: | ---: | ---: | ---: | ---: |
| [Scalar fields](../../ci/evidence/scalar-release-2026-12-22/release/report.json) | 126 | 0 | 0 | 3,526 | 44,899 s |
| [Scalar fields with executable L0](../../ci/evidence/l0-executable-2026-12-22/release/report.json) | 128 | 0 | 0 | 3,550 | 44,560 s |

Both runs passed build, release, artifact, source and final manifest checks. Both private compiled-reference runs passed post-run verification. All four external checkouts stayed clean at their pins before and after each run. See the [scalar record](../../ci/evidence/scalar-release-2026-12-22/release/release.json) and [L0 record](../../ci/evidence/l0-executable-2026-12-22/release/release.json). The original [focused scalar evidence](../../ci/evidence/scalar-fields-2026-12-22/qualification.json) remains separate. Its implementation and receipt hashes [matched the scalar snapshot](../../ci/evidence/scalar-release-2026-12-22/identity.txt).

The [L0 delta](../../ci/evidence/l0-executable-2026-12-22/implementation.sha256) exactly accounts for 24 added and five changed files with no deletions. All 3,550 release inputs matched the working tree after qualification. The product kernel, ResourceCFG source, DirectRecord, compiled-reference implementation and existing exploration limits stayed unchanged. The two extra checks cover [21 synthetic scalar checks](../../ci/evidence/l0-executable-2026-12-22/release/scalar_fields/qualification.json) and [36 L0 checks](../../ci/evidence/l0-executable-2026-12-22/release/l0/qualification.json). The scalar-only run used the existing inventory. Its 24 focused checks, including three production readers, were run separately.

## Adoption

* [Frozen track](../../ci/evidence/scalar-fields-2026-12-22/rerun.json) retains 36 contract forms, 36 receivers, 17 signatures, 17 layouts, zero lowerings, zero resource verifications and zero registered properties out of 52. The corrected hdr_append property remains separate.
* [Conditional track](scalar-fields.md) covers three of three read-only readers with 14 reported premises each. [E13](e13-discharge.md) remains undischarged at all 14 identified direct sites. No resource transitions were verified.
* [Scalar loop](l0-executable.md) covers one production definition at alignment pin ee63966dcffc2f9392d22fb4d2d8f1f1cf8a3278. The caller still owes need ≤ SIZE_MAX / 2. Finite normal returns cover need and every reachable doubling is free of wrap. No termination or caller proof is claimed. This target is outside the 52. The accepted syntax is a single doubling form with an immediate guard exit. Extra early returns are refused.

The [six new statements](../../ci/evidence/l0-executable-2026-12-22/release/l0/statements.txt) use only propext and Quot.sound. All 123 historical statements and dependencies were audited, including the zero-, one- and three-iteration examples. The source checks, native and reference decisions, graph and proof boundary are documented in the L0 review. The evidence covers native agreement on the tested inputs. Lean proves the reference acceptance implication and does not verify Clang or C++.

## Reproduction boundary

The focused and release L0 runs produced identical graph bytes, theorem listings and qualification JSON. Their production input, contract, token digest and all 191 dependency content hashes agree. They share the L0 model key. The two sets of 21 compiled modules differ in ResourceCFG.olean alone. Each release verified its own pinned artifacts. Cross-build byte identity is a separate question.

The L0 reference receipt records provenance under `model`. The generic reproduction command searches for keys ending in `lean_model` and classifies a raw L0 receipt as predating provenance. That response cannot establish reproduction. The [release companion](../../ci/evidence/l0-executable-2026-12-22/release/l0/reference-provenance.json) and [focused companion](../../ci/evidence/l0-executable-2026-12-22/reference-provenance.json) bind each receipt by SHA-256 and expose its exact model object under the recognized key. These files are review evidence added after qualification. The implementation and original receipts are unchanged.

The additional [private rebuild](../../ci/evidence/l0-executable-2026-12-22/private-rebuild.json) returned `differs` (exit 1). Its toolchain, modules and key matched. ResourceCFG.olean differed from both earlier builds and all other artifacts matched. The cause remains unresolved. Preserve the refusal on byte mismatch. Before relying on automatic receipt reproduction, address the [raw lookup](../../ci/evidence/l0-executable-2026-12-22/raw-provenance-lookup.json) and investigate ResourceCFG build determinism separately.

```sh
python3 -B src/contracts/lean_model.py --lean "$LEAN" reproduce \
  ci/evidence/l0-executable-2026-12-22/release/l0/reference-provenance.json
```
