# Keel `buf_on_data` hardening: read-only assessment and pin proposal

Status: **assessment (2026-12-09). The pin update was authorized in principle
and is implemented locally, uncommitted, for review (§5).** Keel's source is
not modified.

## 1. The revision

| | |
|---|---|
| Revision | `cab77b023a8a17e7292eb7d7d8ed6d7c5fd8a97e`, tree `78ab961a364af3db184e09ce92b980114673331b` |
| Provenance | On public `main` (PR #590). Signed with the maintainer key `F0F8DBD206844EC1` (good signature). Parent `98ec42e1` (3.6.3). |
| Ancestry | Descends from both CRust pins: `10fad338` (75 commits) and keel-alignment `e987b54d` (51 commits). |
| Keel CI | Run 48337929716 on that exact SHA: `success` (`gh run view` lists 25 successful jobs; the Keel session reported 30 checks passed and 1 skipped) |
| Change | `if (len > SIZE_MAX - br->len) return -1;`, first in `buf_on_data`, unconditional. Keel adds a boundary test, `buf.unlimited_len_add_wrap_rejected`. |
| How it was read | A separate clone (`/private/tmp/crust-keel-hardening`). The shared Keel checkout was not fetched or modified. |

**For the translation unit CRust analyses**, the changes between `e987b54d` and
`cab77b02` are:
- comment-only additions to `include/keel/http_body_reader.h`;
- the 7-line guard in `http_body_reader_buffer.c`, which shifts later lines
  by 7.

`allocator.h` and `allocator_validate.h` are unchanged.

## 2. CRust on the unmodified function at `cab77b02`

Both routes refuse it identically, under the exclusive borrowed contract with
the M2a signature and the M2b scalars and relations:

```
CR851: provider formal data outside its admitted use (line 39) on buf_on_data
```

This is the same declaration-level refusal as at the current pins: the byte
source's use in `memcpy` (M5), formerly line 32. No arithmetic in the
production body is judged, so this is **not** production verification.

## 3. The arithmetic the guard discharges

These are engine-level checks on a graph built from the hardened lines 15–23,
in scratch only and not added to the qualified tree. Each line below is the
native verdict, then the Lean verdict:

| Graph | Native | Lean |
|---|---|---|
| Guard, limit test, room test, `need = len₀ + n` | accepted | accepted |
| The same graph without the guard | `CR008 unsigned addition not established without wrap` (path 0 2 5 6, the unlimited mode) | rejected |

The guard establishes `n ≤ SIZE_MAX − len₀` on every later path, so the
addition is representable. This comes from the source's own guard. No
allocator limit, `PTRDIFF_MAX` bound or caller bound is introduced, and no
other premise is added.

**An M2c correspondence gap found here.** The **source** transcription of the
same lines is refused by both correspondence checkers, identically:
`unsupported scalar condition operands`.

- **Cause.** Clang types `SIZE_MAX - br->len` as `unsigned long`: a literal
  minus a `size_t` member. That is the same canonical type as `size_t`, but
  the checkers compare the spelling `size_t`. M2c admits a bare literal
  spelled as `size_t`'s canonical type, but not an expression whose spelling
  comes from one. Lowering, which compares canonical types, admits it.
- **Proposed refinement (not made).** Admit any operand whose spelled type is
  the body's single `size_t` canonical spelling. Add the hardened sequence as
  a fixture, with its no-guard and off-by-one controls. This changes M2c
  code, so it needs another release run before commit.

## 4. Pin proposal (for authorization; nothing changed)

**Option A (recommended): move `keel-alignment` from `e987b54d` to
`cab77b02`.** This pin carries the `buf_on_data` assessments. The move needs:

- `platform/production-keel-borrowed`: the expected first refusal moves from
  line 32 to line 39.
- `platform/production-keel-alignment`: its committed receipts record source
  line positions and dependency digests that change with the source. New
  receipts must be **added** as a new versioned set, not rewritten. This
  should be sequenced with the location-independent configuration identity
  migration ([../receipt-reproducibility.md](../receipt-reproducibility.md)),
  so they are not regenerated twice.
- A full release run, with pinned-source integrity before and after.

**Option B: also move the general `keel` pin** (`10fad338`, 75 commits behind).
This affects:
- `external/ctest-keel` and `platform/ctest-keel-darwin` (Keel's own build);
- `external/allocator-stage-a-keel`;
- the stdlib-free, buf-destroy and factory production checks;
- `platform/native-correspondence-interfaces`.

The release run needs a Keel-configured build. This is broader and
independent of the hardening.

**Proposed sequencing:**

1. Review M2c, and the correspondence refinement in §3.
2. Commit M2c.
3. Authorize Option A, possibly together with the configuration-identity
   migration.
4. Decide Option B separately.

Under any option, the unmodified production function stays refused at the
`memcpy` (M5), and M2d (`docs/m2d-proposal.md`) is still needed for
lines 16–25.

## 5. The pin update: `keel-alignment` to `cab77b02` (uncommitted, for review)

**Before the change:**

- **Merged and qualified.** `cab77b02` is on public `main` (PR #590), signed by
  the maintainer key, and Keel CI run 48337929716 concluded `success` on that
  SHA.
- **Every relevant change since `e987b54d`,** taken from the analysed unit's
  version-2 identities at both revisions:
  - compiler, flags, roots: the same;
  - dependencies: 56 at each revision. Two changed:
    `keel/http_body_reader.h` (comments only) and
    `protocols/http/http_body_reader_buffer.c` (the length guard);
  - the configured `keel/alloc_config.h`: unchanged;
  - the preprocessed unit: changed, as the source changed.
- **The published alignment binding is re-established.**
  - `make alloc-alignment` gives `KL_ALLOC_ALIGNMENT=8`.
  - The configured header's SHA-256 is `1dfa4738…`, the published value,
    unchanged.
  - The target is `arm64-apple-darwin25.6.0`.
  - The derived binding verifies in both routes, with identical binding
    records.

**What changed:**

| File | Change |
|---|---|
| `ci/qualification.py` `PINS` | `keel-alignment` set to `cab77b02`; the comment records `e987b54d` |
| `keel_alignment.py`, `keel_borrowed.py` | `PIN` set to `cab77b02`; `HISTORICAL_REVISION` names `e987b54d`. The borrowed check's expected first refusal moves to line 39. |
| `keel/buffer_factory.published.cab77b02.json` (new) | The published contract with provenance for this revision: Keel CI run 48337929716 and PR #590, the contract published in PR #583, the header unchanged. The `e987b54d` contract file is unchanged. |

**New, versioned receipt sets.** The historical ones are preserved byte for
byte, and their hashes are pinned in the new provenance record:

- `keel/alignment/v2/cab77b023a8a/` holds the factory, destroy and
  composition receipts (version 2), plus `provenance.json`: the revision, the
  tree, the identity `9cf6fde8…`, the configured header, the alignment
  provenance, and the file hashes of every `e987b54d` receipt.
- `keel/borrowed/cab77b023a8a/` holds `buf_on_complete` and `buf_on_error`.
  Only `source_sha256` differs from the `e987b54d` receipts; the graphs are
  identical.

**Requalification at `cab77b02`.** These were run from a clone at another
location (`/private/tmp/crust-keel-relocated/elsewhere/keel-cab`), so the
receipts are also shown to be relocation-independent. Both routes verify, with
identical binding records and premises:

- the factory `kl_http_body_reader_buffer`;
- the destructor `buf_destroy`;
- the source-bound factory-to-destructor composition;
- the borrowed providers `buf_on_complete` and `buf_on_error`.

**`buf_on_data`.**

- **Production.** The unmodified function is refused identically by both
  routes at line 39 (`memcpy`, M5). This is **not** verification of the
  function.
- **Arithmetic (synthetic).** Its hardened arithmetic, transcribed (lines
  15–23), verifies in both routes after the correspondence correction
  ([../checked-arithmetic.md](../checked-arithmetic.md) §4.1). This is
  synthetic evidence about those lines only.

