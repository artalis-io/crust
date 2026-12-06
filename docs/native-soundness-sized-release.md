# Native soundness correction: symbolic extent in sized releases (2026-12-06)

Status: **corrected locally; awaiting review.**

This was a defect of the native verifier, not of any verified C code. No
fixture or production function releases a token-sized child by a literal size,
and no existing judgment changes (§5).

## 1. Defect

| | |
|---|---|
| Affected component | Native kernel (`src/kernel/kernel.cpp`): `release_sized` (literal-size form) and `destroy_sized_value` |
| Affected behaviour | An allocation whose captured extent is symbolic (an input token) was accepted for a literal-sized release of **0** bytes |
| Lean verdict | Rejected. Lean records no extent evidence for such an allocation (`createValue` uses `fresh dst none`), and a sized release needs evidence equal to the executed size. |
| Effect | Unsound acceptance: a token-sized child's size is at least 1, because the acquisition requires the token's range to start above zero |
| Reachability | A factory route (exported-record construction) that releases its token-sized child by a literal 0. In the consumer profile of N1 composition, a transported token-sized child would have been exposed the same way. |

**Root cause.** Natively, a token-sized allocation is recorded as
`AllocationRecord{extent = 0, token = key}`, and a consumed-record entry child
as `{extent = 0, entryExtent = true}`. Both use a numeric field that is not
evidence. The literal release compared the executed size with `extent` and
refused only `entryExtent`. The token marker was ignored, so 0 matched.
`destroy_sized_value` checked neither marker.

## 2. Correction

Both comparisons now refuse an allocation whose captured extent is symbolic
(`token` or `entryExtent`), with the existing `CR008`.

- **Unchanged:** the supported member-related release, a release by the
  related extent member of the owning record (`release_sized … member`). It
  never reads the numeric field.
- **Defensive only:** `destroy_sized_value` is not admitted in the allocator
  instance profile natively or in Lean, and only that profile creates token or
  entry-child allocations. Its correction therefore has no reachable effect
  today.

No transition, effect or terminator was added. Lean is unchanged.

## 3. Audit of every native consumer of recorded allocation extent

| Site | Use | Ambiguous? |
|---|---|---|
| `release_sized`, literal form | Executed size equal to `extent` | **Yes:** corrected |
| `destroy_sized_value` | Executed size equal to `extent` | **Yes** (unreachable for symbolic extents): corrected |
| Typed access (`extent < record bytes` refuses) | Lower bound for typed storage | No. A zero numeric field can only refuse, never accept. |
| `export_record`, root | `token` checked explicitly, then `extent == record bytes` | No |
| `export_record`, child | Positivity from the literal value or the token's range, not from `extent` | No |
| `release_sized … member` | The relation, not `extent` | No |

No other native operation reads the recorded extent of an allocation.

## 4. Controls

The controls are in
[`tests/contracts/native_soundness/sized_release.py`](../tests/contracts/native_soundness/sized_release.py)
and its `sized_release/*.ir` fixtures, registered as
`contracts/native-sized-release`. The native kernel and Lean must give the
expected verdict on each.

| Fixture | Expected (native = Lean) |
|---|---|
| `token_release_zero` (the reproducer) | rejected |
| `token_release_nonzero` | rejected |
| `token_export` (positive control) | accepted |
| `confined_token_path_zero` (the defect on one successful path only) | rejected |
| `confined_both_exact_paths_export` | accepted |
| `literal_release_exact` (concrete literal evidence) | accepted |
| `literal_release_zero` | rejected |
| `mixed_release_literal_size`, `mixed_release_zero` (literal and token paths) | rejected |
| `entry_child_related_member_release` (supported related-member release) | accepted |
| `entry_child_literal_release`, `entry_child_zero_release` (missing evidence) | rejected |
| `factory_destroy_sized_value` | unsupported |
| `sized_destroy_exact` | accepted |
| `sized_destroy_zero` | rejected |

**Detection.** Against the uncorrected kernel, exactly `token_release_zero` and
`confined_token_path_zero` disagree: native accepts and Lean rejects.
`--unfixed-kernel` records this.

## 5. Receipt impact

The audit ran the uncorrected and corrected kernels over every graph of the
release regression: 1,322 captured or receipt graphs, plus the repository's
graphs. No pre-existing graph changes its native verdict. The only differences
are the new fixtures:

- two change from accepted to rejected;
- one changes only its reported witness path.

No previously accepted judgment relied on the defect.

## 6. A remaining precision difference (sound; not corrected)

A child acquired through a scalar local that denotes an extent literal is
recorded differently by the two engines:

- **Native** records the literal's byte count as evidence. This is sound,
  because the local denotes that immutable literal.
- **Lean** records no evidence (`createValue`).

An exact literal release of such a child is therefore accepted natively and
rejected by Lean (`scalar_local_literal_release`, pinned in the controls). This
is not a soundness defect; Lean is the more conservative engine.

For N1 composition, the accepted policy is **conservative evidence
normalisation**. The native transport carries only the extent evidence the Lean
reference has. It does not invent evidence or reinterpret symbolic extent as
concrete. No Lean precision extension is introduced.
