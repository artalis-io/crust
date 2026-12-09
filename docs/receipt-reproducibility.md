# Receipt reproducibility: location-bound configuration identities

Status: **deficiency recorded (2026-12-09); correction implemented and
qualified locally (2026-12-09), uncommitted, for review (§7).** §3–§5 are the
original proposal; §7 records what was built and where it differs. This is a pre-existing issue in how production receipts
identify a compilation configuration. It is separate from M2c and from
verification soundness. No verdict depends on it. It only decides whether a
receipt can be reproduced from a checkout at another location.

## 1. The deficiency

A derived alignment binding (`src/contracts/derived_alignment.py`, and its
native twin in `src/frontend/native_route.cpp`) records
`configuration_sha256 = sha256(canonical JSON of profile[flags, include_dirs,
absent_include_dirs, system_dirs, target])`.

`include_dirs`, `absent_include_dirs` and `system_dirs` are **absolute paths**,
both in the Python route (`translation.py`) and natively (`realPath`). So the
identity of an unchanged configuration changes when:

- the configured source tree is checked out somewhere else;
- the SDK is installed elsewhere.

The committed Keel alignment receipts (`tests/ownership_adoption/keel/alignment/*.receipt.json`,
commit `6c9053b`) were produced from a checkout at
`/private/tmp/crust-keel-alignment`. The check's existing `<keel>` substitution
reaches only the visible path strings, not the digest computed over them.

**How it surfaced (M2c release qualification, 2026-12-09).**

The first full run with fresh pinned clones (`/private/tmp/crust-release-pinned-run1-results`)
had **93 passes and 1 failure**:

```
FAIL receipt factory equals the committed receipt
FAIL receipt composition equals the committed receipt
failed   platform/production-keel-alignment
```

- **Only the location differs.** The only differing field was
  `configuration_sha256`: `db3032…` committed, against `8a7a53…` from
  `<pins>/keel-alignment`. Every verdict, binding value, header digest and
  premise was identical.
- **Confirmed by relocation.** A fresh, clean clone of `e987b54d` placed at
  `/private/tmp/crust-keel-alignment` passes the check unchanged.
- **Why the earlier 92/92 baseline passed.** It happened to use a checkout at
  that path.

**The current workaround is temporary.** The release wrapper clones
keel-alignment afresh to that fixed path, and documents why. This is a
qualification workaround, not an acceptable permanent requirement.

**Not affected:**
- verdicts and soundness;
- the integrity of the snapshot (contents are digested separately);
- the configuration header's identity (a content digest);
- every other receipt check.

The receipts are unchanged and stay so until a reviewed migration (§4).

## 2. What the absolute paths stand for

The paths cannot simply be dropped, because they carry semantic information:

| Information | Why it matters |
|---|---|
| The **set of search roots** and their **order** | Header resolution searches in order, so the same files in another order can resolve differently |
| Each root's **role**: user (`-I`) or system (`-isystem`) | Changes `<…>` lookup and diagnostics |
| **Absent roots** | A configured directory that did not exist is part of the search order, and resolution can depend on it |
| Each root's **location class** | (a) inside the pinned source tree; (b) generated inside it (`build/alloc_config/8`); (c) the toolchain's SDK or resource directory; (d) anything else |
| Implicitly, **which root each dependency resolved from** | Two roots may each hold `keel/alloc_config.h` with different contents |

Some information is **not** in the hashed profile today, and lives elsewhere:
- header **contents**: the snapshot digests, and the configuration header's
  `sha256`;
- the **compiler identity**: the version and driver digest;
- the **effective macro configuration**.

## 3. Proposed: a versioned semantic configuration identity (v2)

`configuration_identity = {"version": 2, "sha256": H, "components": C}`. Here `H`
is the SHA-256 of the canonical JSON of `C`, and `C` contains:

1. **`roots`.** The search order, each entry being:
   `{index, role: user|system, anchor, relative, state: present|absent, content}`.
   - **`anchor` is one of:**
     - `source`: inside the pinned source tree, identified by repository,
       revision and tree hash, not by location;
     - `generated`: under the source tree, produced by its own build;
     - `toolchain`: the SDK or resource directory, identified by SDK version
       and content;
     - `external`.
   - **`relative`** is the root's path relative to its anchor, canonicalized
     with symlinks resolved and no `..`. A root that escapes its anchor is
     `external`.
   - **`content`** is the SHA-256 of the sorted map from relative header path
     to header SHA-256, over the admitted headers under that root. For an
     absent root it is `null`.
   - **An `external` root keeps its absolute path in the identity.** It is
     therefore not relocation-invariant. This fails closed: relocating an
     unknown root changes the identity rather than being assumed harmless.
2. **`resolution`.** For each actual dependency of the analysed unit (Clang's
   `-M` set): `{spelling, root index, relative path, sha256}`. Two headers with
   the same filename in different roots, or with different contents, can never
   be confused.
3. **`flags`.** The configured flags verbatim, except that any path-valued flag
   operand is rewritten to anchored form `{anchor, relative}`. A flag whose
   path cannot be anchored is kept absolute, as in (1).
4. **`target`** (the effective triple), **`compiler`** (version, driver
   SHA-256, resource-directory content SHA-256), and **`macros`** (the SHA-256
   of the unit's predefined macro table, `-dM -E` with no input). These cover
   the ABI and the effective configuration.

**Provenance is diagnostic and kept out of `H`:**
- the absolute paths of every root;
- the host;
- the checkout location;
- the SDK path.

These are recorded next to the identity, so a reader still sees where a
receipt was produced.

**The required properties, and how they hold:**

| Property | How |
|---|---|
| The same configured tree at different locations gives the same identity | Roots are anchored by revision and tree, plus relative path and content; locations sit only in provenance |
| Header resolution order stays significant | `roots` is an ordered list with indices; `resolution` names the winning root |
| Dependency contents and identities stay significant | `content` digests per root; `resolution` digests per dependency |
| Flags, target ABI and effective configuration stay significant | `flags` (anchored), `target`, `compiler`, `macros` |
| Different headers with the same filename cannot be confused | `resolution` pairs each spelling with a root index, relative path and content digest |
| Relocation cannot weaken snapshot or dependency integrity | Snapshot digests are unchanged and still checked. Relocation-invariance is granted only to anchored roots whose content is digested; `external` roots stay absolute. |

**Both routes compute `C` and `H`** (Python `translation.py` /
`derived_alignment.py`, and native `native_route.cpp`), with identical canonical
JSON. Native/Python parity on `C` becomes part of the existing correspondence
qualification.

## 4. Proposed migration: versioned, preserving history

1. **Leave every committed receipt byte-for-byte unchanged.** The v1 field
   `configuration_sha256` keeps its meaning: an identity bound to the recorded
   location.
2. **New receipts carry both identities:**
   - `configuration_sha256` (v1, for continuity);
   - `configuration_identity` (v2);
   - `configuration_provenance`.

   They are committed **alongside** the historical ones, in a versioned
   location (for example `keel/alignment/v2/`). A migration record lists, for
   each historical receipt:
   - its v1 digest;
   - the location it was bound to;
   - the v2 identity computed in **one** run at that location, which shows
     both identities describe the same configuration;
   - the pinned revision and tree hash.
3. **Checks:**
   - v2 receipts are compared everywhere.
   - v1 receipts are compared only in an explicit legacy mode that names the
     recorded location. Elsewhere they are reported as `location-bound
     (historical)`, never failed or silently rewritten.
   - The wrapper's fixed-path workaround is then removed.
4. **Evidence classifications** of historical receipts are unchanged.

## 5. Qualification controls (to accompany the correction)

| Control | Expected |
|---|---|
| The same pinned tree at two locations (different depth and name; one reached through a symlink) | Identical v2; v1 differs, as documented |
| The SDK at another path with identical contents | Identical v2 (toolchain anchor by content) |
| A dependency changed (`alloc_config.h` contents, and `KL_ALLOC_ALIGNMENT` itself) | v2 differs; binding refuses on the header digest |
| Include directories reordered, with resolution unchanged | v2 differs (order is significant) |
| Include directories reordered so resolution changes | v2 differs, and `resolution` names the other root |
| Header substitution: two roots each with `keel/alloc_config.h`, different contents | v2 differs according to which one resolves; never conflated |
| The same filename and the same contents in two roots | Distinguished by root index |
| A root moved from user (`-I`) to system (`-isystem`) | v2 differs |
| An absent root made present, even empty | v2 differs |
| A root outside every anchor, relocated | v2 differs (`external` stays absolute; fails closed) |
| A changed flag, target or macro configuration | v2 differs |
| Same paths, different contents (tampering) | v2 differs, and snapshot integrity fails as today |
| Python and native routes | Identical `C` and `H` on every control |
| Historical receipts | Unchanged bytes; legacy mode passes at the recorded location; reported as location-bound elsewhere |

## 6. Not in scope

- **No change to any verification semantics, verdict or premise.**
- **The pinned-source integrity checks of the release wrapper** (revision,
  tree hash, clean tree) are independent of this identity, and stay as they
  are.

## 7. Implementation (2026-12-09, for review)

**Identity (version 2).** Both routes compute
`configuration_identity = {version: 2, sha256, components}` with identical
canonical JSON: Python `derived_alignment.configuration_identity`, native
`native_route.cpp`. The components are:

| Component | Contents |
|---|---|
| `compiler` | `{llvm: "22.1.8", target}`: the pinned version and the effective target |
| `flags` | The configured flags, verbatim. A path-valued flag would stay absolute, which fails closed. |
| `roots` | The search order: every `-I` root as `{role: user, state: present\|absent}`, then every system root as `{role: system, state: present}` |
| `dependencies` | Clang's `-M` set for the unit (natively, Clang's own `DependencyCollector` with system dependencies; this includes files probed by `__has_include` and files skipped by include guards). Each is recorded by the first present root, in search order, that contains it, with its path relative to that root (relative to the source's directory when no root contains it) and its SHA-256. |
| `preprocessed_sha256` | The SHA-256 of the unit preprocessed without line markers (`-E -P`) |

`configuration_provenance` holds the absolute source and root paths. It is
diagnostic only and not hashed. The version-1 `configuration_sha256` is kept,
with its meaning unchanged.

**Where it differs from the proposal (§3):**

- **No per-root content digest or anchors.** Native snapshots only the files
  a unit opens, so whole-root digests would need a second filesystem walk.
  The two components that decide semantics replace them:
  - the resolved dependencies, by root and content;
  - the preprocessed unit, which records every preprocessing decision
    (`__has_include` outcomes, conditional code).

  An unread header that cannot affect the unit no longer changes the
  identity. One that can is either a dependency (probed or skipped files
  included) or visible in the preprocessed output.
- **Path-sensitive preprocessing is not normalized.** `__FILE__` and similar
  expand into the preprocessed text, so such a unit's identity changes with
  its location. It is location-bound by construction, without a separate
  flag. Control: "path-sensitive preprocessing".
- **Driver digests are excluded.** Python hashes the `clang` executable and
  native hashes `libclang-cpp`, so the digests differ by construction. Each
  route's own compiler-identity check already enforces the pinned 22.1.8, and
  its receipt records it.

**Controls** (`contracts/configuration-identity`, 24 checks; both routes
verify and agree in every case):

| Case | Identity |
|---|---|
| The same tree at three locations (different depth and name; one through a symbolic link) | One identity. The version-1 digest differs. |
| A changed dependency | Differs |
| Include roots reordered, resolution unchanged | Differs |
| A substituted `lib/allocator.h` in an earlier root | Differs |
| The same `lib/allocator.h`, same contents, in an earlier root | Differs (another root resolves it) |
| The library root searched as a system root | Differs |
| An absent root; the same root present and empty | Each differs from the other and from the base |
| An extra definition | Differs |
| Path-sensitive preprocessing at two locations | Differs between the locations |

The existing `contracts/derived-alignment` suite now also requires the two
routes' binding records, version-2 identity included, to be identical.

**Receipts** (`tests/ownership_adoption/keel/alignment`):

- **Version 1, `*.receipt.json`.** Historical and frozen: byte-for-byte as
  committed with `6c9053b`. They are compared only at their bound location
  (`/private/tmp/crust-keel-alignment`) and only while that revision
  (`e987b54d`) is pinned, with the version-2 fields removed. Elsewhere they are
  reported as location-bound, never failed and never rewritten. `--write` can
  no longer write them.
- **Version 2, `v2/e987b54dd1d0/*.receipt.json`.** The same evidence, with
  the version-1 digest and the provenance removed. They are compared at any
  location.
- **`v2/e987b54dd1d0/migration.json`.** Written in one run at the bound
  location in which all three historical receipts compared equal. It records:
  - their file hashes;
  - the version-2 identity (`f4a234a7…`) of that same configuration;
  - the Keel revision and tree.
- **No partial writes.** Receipts are written only from a run with no other
  failure.

**Relocation, on Keel itself.** A fresh clone of `e987b54d` at
`/private/tmp/crust-keel-relocated/some/deeper/keel`:
- the historical receipts are reported as location-bound;
- the version-2 receipts and the migration record match;
- both routes verify.

**The wrapper** no longer fixes a location. keel-alignment is cloned into the
run's own pin directory, like every other source.

