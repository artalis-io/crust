# M2c local release qualification record (2026-12-09)

These are local macOS release-tier runs. Every external production source was
read from a fresh clone at its declared pin. The wrapper is
`release-pinned.sh`. It reads the pins from `ci/qualification.py`, clones each
source afresh, checks revision, tree hash and clean state before and after,
copies itself into the results, and checks the snapshot manifest again at the
end.

## Run 1: failed (93 of 94)

| | |
|---|---|
| Wrapper | v1, sha256 `c29ff818…`. keel-alignment was cloned to `<run root>/pins/keel-alignment`. |
| Result | **Failed: 93 passed, 1 failed** (`platform/production-keel-alignment`) |
| Cause | The committed Keel alignment receipts record `configuration_sha256` over absolute include directories inside `/private/tmp/crust-keel-alignment`. Only that digest differed. This is a pre-existing location dependency of the receipts ([receipt-reproducibility.md](receipt-reproducibility.md)), independent of M2c and of verification soundness. |
| Evidence kept | `/private/tmp/crust-release-pinned-run1-results` (with `README.txt`) |
| Integrity | All four pins were exact and clean before and after the run |

This run is **not** counted as a successful qualification. A fresh, clean
clone of `e987b54d` placed at the recorded path passes the failed check
unchanged. The receipts were not modified.

## Run 2: passed (94 of 94)

| | |
|---|---|
| Wrapper | v2, sha256 `14791a73…`. The same as v1, except that keel-alignment is cloned fresh to `/private/tmp/crust-keel-alignment`, the location the historical receipts record. This is a temporary workaround, documented in the wrapper. |
| Result | **94 passed**, 0 failed; build and release exit codes 0; 9020 s |
| Snapshot | CRust HEAD `2a1bc54` plus the M2c working tree. The manifest is unchanged at the end. Commits `e454fd4`…`d1a0a36` contain exactly this snapshot. `docs/m2d-proposal.md`, part of the snapshot, is committed with the supporting documents. |

The pinned sources were identical before and after the run:

| Source | Revision | Tree |
|---|---|---|
| keel | `10fad338355998829987d9dd51244799fd4ef087` | `4d53d98538b4e8297d7df9019e900d2aa15acd38` |
| keel-alignment | `e987b54dd1d05cc5d1a0ef4205b417a663a341c8` | `d657a234bc111f9cd2f2d28f55abb6d19f7f6b02` |
| bitnet | `ab9e8e8661371ee33fb086980b675aae88246de5` | `cf3e0a13035177f4bf0820610bb62b01582bc6a5` |
| otto | `ad177d22752cb8f30dc4666496984e4056c52397` | `fa9a32f661368b851adec66371e60eb76b8a2427` |

Every pin had `pin_ok=yes` and `dirty=0`, both before and after.

## Earlier baseline

There was an earlier run (92/92) over a pre-hardening snapshot, using a
wrapper that read keel-alignment from an existing scratch checkout. It is
superseded by run 2. It is recorded here only because its pass depended on
that scratch checkout's location.
