# Keel allocator alignment: binding plan (read-only preparation)

Status: **read-only preparation (2026-12-05). Nothing implemented.** It
prepares the assessment for when Keel's allocator alignment contract is merged
and independently qualified. It does not authorize using that contract before
then.

## 1. Where things stand

**CRust.** The production factory `kl_http_body_reader_buffer` is refused
(`CR008` at line 67): `kl_malloc` declares no alignment, so the record has no
alignment evidence.

The labelled hypothetical premise `crust.dependency.keel-allocator-alignment`
is one field, set by the assessment script
(`tests/ownership_adoption/factory_assessment.py:98`):

```
kl_malloc  allocator_acquire  evidence=assumed  alignment=8
```

**Keel at CRust's pin (`10fad338`, `.github/workflows/verify.yml:11`).**

- **No alignment contract.** `include/keel/allocator.h` says nothing about
  alignment.
- **`kl_malloc` is pure dispatch.** It calls `a->malloc(a->ctx, size)` on a
  caller-supplied vtable (`src/allocator.c:18`). Keel's code therefore cannot
  provide an alignment guarantee itself. A Keel contract can only be:
  - a **requirement on every caller-supplied allocator** (a documented
    precondition of every boundary that accepts a `KlAllocator`); together with
  - a **property of the defaults Keel ships**. The hosted default wraps libc
    `malloc` (`src/allocator_default_stdlib.c`), whose fundamental alignment C
    fixes. Freestanding and UEFI profiles supply other defaults, such as
    `AllocatePool`, whose alignment can differ.
- **No generated configuration header.** The only generated header is
  `include/keel/version.h`, which is produced from `VERSION` by
  `tools/version_sync.sh` and committed. Keel is configured through Makefile
  flags (for example `-DKEEL_NO_COMPLETION`).
- **`max_align_t` was removed from the public header** (#264, for MSVC). The
  guarantee therefore cannot be stated as `_Alignof(max_align_t)` in a public
  header.

**Keel upstream.** `main` is at `82cc487d`, 15 commits past the pin. None is an
allocator alignment contract. The only file the buffer-reader receipts depend
on that changed is `include/keel/http_body_reader.h`, and that change is a
comment about HTTP/2 deadline semantics: no declaration or layout change.

## 2. What the contract has to be for CRust to use it

CRust's acquisition contract states that every non-NULL result of `kl_malloc`
is aligned to N. Each form Keel might choose maps onto it as follows.

| Keel form | Fits the existing representation? | Trust after binding |
|---|---|---|
| A public macro (for example `KL_ALLOC_MIN_ALIGN`), fixed per configuration, documented as a requirement on every supplied allocator and met by the shipped defaults | **Yes.** `allocator_acquire.alignment` is a power of two up to 4096. The correspondence check already requires every typed-record premise to equal it (`src/contracts/allocator_correspondence.py:809`). No semantic change. | Still `assumed`: callers' allocators meet Keel's published requirement. The trust item now cites Keel's contract and its provenance instead of a CRust hypothesis. |
| The same macro in a **generated** configuration header that varies by profile (hosted, freestanding, UEFI) | **Yes**, provided the frontend reads the header produced for the selected configuration | As above, bound to that one configuration |
| A runtime value (for example a new `KlAllocator` member) | **No.** It is a value carried by the descriptor. The checker would need a runtime alignment fact on the instance. **This is a semantic change and outside the current authorization.** | — |
| Prose only (documentation, no macro) | **No independent extraction**; not acceptable as a premise | — |

**Evidence policy (decided 2026-12-05).** There are three tiers:

| Premise | Classification |
|---|---|
| Hypothetical alignment assumption (`crust.dependency.keel-allocator-alignment`) | Conditional; **not counted** |
| Mechanically bound, published Keel allocator contract (this plan) | `verified_with_trust` **production-function evidence**. The contract remains a trusted behavioural premise. |
| Independently verified allocator implementations | Stronger evidence (not planned) |

The same premise tiers apply to `native_verified` results
([native-verified.md](../native-verified.md)). Under the same provenance,
scope and production-qualification requirements, a `native_verified` result is
eligible in place of `verified_with_trust`.

Publishing the contract does not prove that arbitrary custom allocators
comply. After qualification:

- the factory may count as a production-function receipt under the actual
  published contract;
- the factory-to-destructor composition may count as **source-bound
  production composition with trust**. It is not a verified C call sequence,
  verified indirect dispatch or a complete lifecycle.

The production inventory does not change until the actual contract is
integrated and qualified.

**Approved Keel direction.** A generated public configuration header with a
compile-time allocator alignment constant. No runtime allocator field,
mandatory runtime alignment check or allocator ABI extension is requested.
§6 was sent to the Keel workstream on 2026-12-05.

## 3. Binding procedure, when the contract lands

1. **Pin.** Record the exact Keel revision that contains the merged contract and
   the qualification run that qualified it. Do not move CRust's pin until this
   assessment is reviewed.
2. **Configuration.** Select the production configuration (target, profile,
   defines) and record it in the CRust translation profile.
3. **Extraction, independently of the lowerer.**
   - Read the macro from the header that the configured translation unit
     actually includes. The header is already in the translation snapshot;
     record its path and SHA-256.
   - Evaluate it with the configured compiler in the same translation profile,
     by preprocessing (`-dM -E`) and by a constant-expression probe such as
     `char probe[KL_X]` read from the record-layout dump. This is the technique
     `translation.py` already uses for its `_Alignof(int)` probe.
   - Both results must agree.
4. **Provenance.** Store a provenance record next to the contract row, not a
   bare number:
   - Keel revision;
   - header path and SHA-256;
   - macro name;
   - evaluated value;
   - configuration profile digest;
   - Keel qualification run.

   The receipt's trust text cites this record instead of the hypothetical.
5. **Rerun:** factory verification, destructor verification, factory exit
   compatibility (`compose`), and checked composition (`compose-run` plus the
   source binding).

## 4. Refusals (the binding stays refused, `CR008` unchanged)

- The header or the macro is absent in the configured translation unit.
- The macro is not an integer constant expression, or not a power of two up to
  4096.
- Preprocessing and the constant probe disagree.
- The value differs between Keel's configured build and the CRust frontend
  profile: different defines, target or header contents.
- The value is below the record's alignment (8 for `KlHttpBufReader` on the
  configured target).
- Keel's contract does not cover the allocator used in the selected
  configuration. For example, a freestanding profile whose default is not
  bound by the requirement.
- The contract is runtime-only (§2): refused pending a separately authorized
  semantic extension.

**The hypothetical stays in the assessment as a control:** it is never replaced
by an identical constant typed into JSON. A test fails if the bound value is
not derived from the header.

## 5. Effect of other Keel changes on existing results

- At CRust's pin there is nothing to reassess.
- Moving the pin to a revision that contains the contract requires rerunning:
  - the `buf_destroy` receipt;
  - the factory assessment;
  - the four production-function receipts;
  - the composition binding.

  Each must be compared field by field, as for every pin move. Any layout,
  declaration or source change in `http_body_reader.h`, the buffer reader
  source or `allocator.h` must be classified before acceptance.
- **Upstream `main` now:** the 15 newer commits change only a comment in
  `http_body_reader.h`. The open pull requests #568–#577 change `on_error`
  delivery semantics. They touch callback behaviour (F7, C1–C3), not the
  receipts' declarations, but the diff must be checked at the time the pin
  moves.

## 6. Sent to the Keel workstream (2026-12-05)

What CRust can bind without any semantic change:

- a public, freestanding-safe macro, or a generated configuration header, that
  states the minimum alignment;
- documented as a precondition on every `KlAllocator` accepted at a public
  boundary, and met by each shipped default in each profile;
- with a Keel-side check, such as a test or static assert on the defaults, so
  that the contract is qualified on Keel's side.

## 7. Keel candidate (reported 2026-12-06; not merged, not assessed)

The Keel workstream reports a candidate:

- **Revision:** branch `feat/alloc-alignment-public`, based on public `main`
  `82cc487d`. Unsigned and local. It has passed review and awaits the Keel
  maintainer's authorization.
- **Contract:** the public macro `KL_ALLOC_ALIGNMENT` in
  `include/keel/allocator.h`. Its value comes from the generated header
  `keel/alloc_config.h` (`KL_ALLOC_ALIGNMENT_CONFIGURED`).
- **Default allocators:** a per-platform table of their guarantees. On arm64
  macOS the guarantee is 8.
- **Static checks:** alignment assertions for every type Keel allocates.
- **Consistency:** a check against a mismatched consumer configuration.
- **Extraction:** a probe for independent extraction.
- **Residual:** no link-time check that the installed header and the linked
  library come from the same build.

None of this has been examined by CRust. The assessment in §3 starts only when
the merged revision and its qualification runs are reported.


## 8. Binding assessment against the merged contract (2026-12-07; read-only)

Keel was exported with `git archive` into a separate directory. Nothing in the
Keel repository was modified, and CRust's pin is unchanged.

### 8.1 Pin

| | Revision | Qualification |
|---|---|---|
| Contract merged | PR #583, merge `f46d19ed776c745cb5c02e75b445b8ab4c445fcf` (2026-12-06) | CI run 47608000803: one failure on macOS kqueue, `http_body_complete.stale_report_is_not_a_hangup`, outside the allocator work |
| **Proposed pin** | Keel `main` `e987b54dd1d05cc5d1a0ef4205b417a663a341c8`: the merge plus a kqueue fix | **CI run 47679504782 passed**; CodeQL, TLA+ models, Benchmark and Soak passed |
| CRust's current pin | `10fad338` | — |

From `10fad338` to `e987b54d` is 24 commits.

### 8.2 Contract and configuration

- **The contract:** `KL_ALLOC_ALIGNMENT` in `<keel/allocator.h>`. Its value
  `KL_ALLOC_ALIGNMENT_CONFIGURED` comes from a **generated**
  `keel/alloc_config.h` under `build/alloc_config/<n>/`.
- **Keel's own enforcement:**
  - The source copy carries no value, and the header **refuses to compile**
    without a configured copy. This was confirmed with CRust's compiler.
  - A conflicting `-DKL_ALLOC_ALIGNMENT` fails to compile.
  - `KL_STATIC_ASSERT_ALLOC_ALIGN` checks each allocated type. The buffer
    reader source asserts it for `KlHttpBufReader`.
- **The configuration assessed:** hosted, arm64 macOS, platform
  `darwin-libsystem`. Keel's build reports:
  - `KL_ALLOC_ALIGNMENT=8`;
  - origin: probed `alignof(max_align_t)`;
  - allocator guarantee 16.
- **Configured header:** `build/alloc_config/8/keel/alloc_config.h`, SHA-256
  `1dfa4738e8b92fb99d56981794e1c7c0e945a9796226732a7d296308828c8a04`.

### 8.3 Independent extraction, with CRust's pinned clang 22.1.8

| Method | Result |
|---|---|
| Preprocessing (`-dM -E`) of a unit including `<keel/allocator.h>` | `KL_ALLOC_ALIGNMENT` is `KL_ALLOC_ALIGNMENT_CONFIGURED`, which is `8` |
| Constant probe: `struct { char b[KL_ALLOC_ALIGNMENT]; }` has size 8, asserted at compile time | 8 |
| `_Alignof(max_align_t)` under CRust's profile | 8, equal to the value Keel's build probed with the system compiler |

### 8.4 The §4 refusal conditions, evaluated

| Condition | Result |
|---|---|
| Header or macro absent in the configured unit | Present, when the configured directory precedes `include/`. Without it, the unit does not compile. |
| Not an integer constant, or not a power of two up to 4096 | 8 |
| Preprocessing and probe disagree | They agree |
| Value differs between Keel's build and CRust's profile | Both 8. **Residual:** Keel probed with the system `cc`, CRust with clang 22.1.8; the integration must re-derive the value in CRust's profile and refuse on any difference. |
| Value below the record's alignment (8 for `KlHttpBufReader`) | Equal, so sufficient |
| The contract does not cover the configuration's allocator | The default `kl_malloc` on `darwin-libsystem` has a documented guarantee of 16 ≥ 8. Custom allocators remain a trusted obligation. |
| Runtime-only contract | No: compile-time |

### 8.5 Changes since CRust's pin, classified

- **Receipt-relevant files:**
  - `http_body_reader.h`: a comment only.
  - `http_body_reader_buffer.c`: one appended file-scope
    `KL_STATIC_ASSERT_ALLOC_ALIGN(KlHttpBufReader)`.
  - `allocator.h`:
    - the configuration `#include`, the preprocessor checks and the assert
      macro;
    - a comment on `realloc` (`new_size > 0`).

    No declaration or layout change.
- **Other headers:**
  - `async.h` and `http_server.h`: comments only.
  - `event_ctx.h`: one added declaration.
  - `http_request.h`: one removed declaration (`kl_http_request_await_body`),
    plus comments.
  - `http_response.h`: comments on an existing field.

  None is used by the buffer reader's functions, and no layout changes.

### 8.6 Assessment runs at `e987b54d`

These runs are **not production evidence**. They use the configured include
directory and the arm64 macOS system headers, with CRust's working tree:

| Run | Python/Lean | Native (activated) |
|---|---|---|
| `buf_destroy`, existing contract | `verified_with_trust` | `native_verified` |
| `kl_http_body_reader_buffer`, committed contract (no alignment declared) | `rejected`, CR008 | `rejected`, CR008 |
| The factory, with the acquisition's alignment set to the extracted 8 | `verified_with_trust` | `native_verified` |

The `buf_destroy` receipt against the committed receipt: **the lowered graph
is identical**, and the status, requirements and guarantees are unchanged. The
remaining differences are expected:

- source path;
- production-token digest, for the appended assertion;
- dependency digests, for the configured header;
- contract and audit digests;
- the correspondence and witness objects, which embed the source digest.

### 8.7 Bounded integration proposal (for review; not started)

**Scope:**

- the production factory `kl_http_body_reader_buffer`;
- the destructor `buf_destroy`;
- their **source-bound factory-to-destructor composition** in the one unit,
  `http_body_reader_buffer.c`.

There is no semantic change, and no change to `buf_on_data`, D2 or callback
dispatch.

1. **Contract provenance, not a constant.** The `kl_malloc` row declares its
   alignment as derived:

   ```json
   {"from": "KL_ALLOC_ALIGNMENT", "header": "keel/alloc_config.h"}
   ```

   - Both drivers (Python and native) evaluate it independently of lowering,
     in the configured profile, by preprocessing and by a constant probe.
     They refuse unless both give the same power of two up to 4096.
   - The receipt records the provenance of §3.4: Keel revision, header path
     and SHA-256, macro, value, profile digest, Keel CI run.
   - A typed constant in JSON stays refused (the §4 control).
   - This is a contract-schema and driver extension. It needs your
     authorization.
2. **Profile.** The production configuration's translation profile adds
   `build/alloc_config/<n>` ahead of `include/`. CRust generates it from the
   pinned Keel by `make alloc-alignment`, at qualification time, in a copy.
3. **Pin move** to `e987b54d`. Every Keel-dependent receipt is re-run and
   compared field by field, as in 8.6:
   - `buf_destroy`;
   - the factory assessment;
   - the four production-function receipts;
   - the composition binding.
4. **Verification.** The factory under the published contract, as production
   provider verification. Then `crust compose` (native) together with the
   qualified Python composition binding: `kl_http_body_reader_buffer` to
   `buf_destroy`, as source-bound abstract production composition with
   trust.
5. **Evidence (§2 policy and [native-verified.md](../native-verified.md)):**
   - The factory may count as one production-function receipt, as
     `verified_with_trust` or `native_verified`.
   - The composition counts only as source-bound abstract composition. It is
     **not** a verified C call sequence, verified dispatch or a complete
     lifecycle.
   - Custom allocators' compliance stays a trusted premise.
6. **Residuals to record:**
   - The installed header and the linked library are not checked for coming
     from the same build. Keel documents this.
   - The value depends on the platform configuration: 8 on arm64 macOS. Each
     production configuration is bound separately.

## 9. Production integration under the published contract (2026-12-07; committed `6c9053b`; inventory admitted 2026-12-08)

**Mechanism.** The generic schema extension of
[../derived-alignment.md](../derived-alignment.md). It is implemented in both
routes and qualified separately (`contracts/derived-alignment`).

**The integration.** `platform/production-keel-alignment`
(`tests/ownership_adoption/keel_alignment.py`) runs on the **unmodified**
Keel source at the new pin `keel-alignment` = `e987b54dd1d05cc5d1a0ef4205b417a663a341c8`
(Keel CI run 47679504782). The general Keel pin `10fad338` and every check
using it are unchanged.

### 9.1 Configuration

Keel's own `make alloc-alignment` reports:

- `KL_ALLOC_ALIGNMENT=8`;
- platform `darwin-libsystem`;
- origin: probed `alignof(max_align_t)`;
- allocator guarantee 16;
- configured header `build/alloc_config/8/keel/alloc_config.h`, SHA-256
  `1dfa4738…8c8a04`: the digest the published contract pins.

### 9.2 Results: 21 checks, all passing

| Function | Python/Lean | Native | Graph |
|---|---|---|---|
| `buf_destroy` (E1–E7 entry contract) | `verified_with_trust`, Lean replay accepted | `native_verified` | `28b93fd5…`, identical in both routes and to the committed receipt at the general pin |
| `kl_http_body_reader_buffer` (`buffer_factory.published.json`) | `verified_with_trust`, Lean replay accepted | `native_verified` | `f2ad3b3f…`, identical in both routes |

- **Binding:** `kl_malloc` alignment 8, from `KL_ALLOC_ALIGNMENT`. Both
  mechanisms give 8. The configured header's digest is the pinned one. The
  binding record and the trusted premises are identical in both routes.
- **Exit compatibility:**
  - Lean `compose` finds the declarations compatible;
  - Lean `compose-run` accepts `buf_destroy` from every transported factory
    exit;
  - the native composition agrees with Lean at every exit;
  - two altered consumers are incompatible: another extent member, and a
    stronger alignment premise.
- **Source-bound composition:** native `crust compose` issues
  `native_verified` (`source-bound abstract provider composition`). Its
  binding equals the Python reference binding: container `KlHttpBufReader`,
  first member `base`, members `alloc`/`data`/`cap`, alignment 8/8, one
  translation unit.
- **Controls:**
  - the committed contract without alignment is still rejected (CR008), in
    both routes;
  - an unbound literal 8 verifies but carries no binding or provenance, so it
    is not admissible as the published contract.
- **The hypothetical premise** `crust.dependency.keel-allocator-alignment` is
  removed from the factory assessment. At the general pin the assessment now
  checks only that the factory is refused (CR008), and the composition
  controls moved into this check.

**Receipts:** `tests/ownership_adoption/keel/alignment/`, comprising
`destroy.receipt.json`, `factory.receipt.json` and
`composition.receipt.json`. The checkout path is replaced by `<keel>`. Each
run compares against these.

### 9.3 Remaining trusted premises (as the factory receipt lists them)

- **The published guarantee:** `kl_malloc` returns blocks aligned to
  `KL_ALLOC_ALIGNMENT` = 8. That Keel's default or any custom allocator
  honours it is **not established**.
- The allocator primitives' contracts:
  - `kl_malloc`: a fresh base of exactly the requested extent, or null;
  - `kl_free`: consumes that base with its captured extent.
- **The allocator descriptor** `alloc` is valid; its instance and context stay
  live and unmodified by other agents during the call.
- **`kl_allocator_ops_valid`** is a pure query, checked against its inline
  definition, whose result is not interpreted: neither outcome establishes
  allocator compliance. F1 is partial.
- **`req`** is discarded. **`user_data`'s conversion to `size_t`** is
  implementation-defined, and every value is treated as possible.
- `sizeof(KlHttpBufReader) = 72` under the configured target.
- **The four stored function designators:** that later dispatch reaches them
  is not established. F7 is partial.
- No external interference with tracked allocations.
- **For `buf_destroy`:** the seven entry premises E1–E7, unchanged.

### 9.4 Production evidence inventory (admitted 2026-12-08, after hosted run 47999145040)

| Kind | Before | Admitted |
|---|---|---|
| Production-function receipts | 4: `stdlib_free`, `buf_destroy` (Keel `10fad33`); `bn_platform_aligned_free`; `trace_destructor` | **5**: the four, plus `kl_http_body_reader_buffer` (Keel `e987b54d`, published contract) |
| Verified buffer-reader providers | 1 (`buf_destroy`) | **2**: `buf_destroy` (re-verified at `e987b54d`) and the factory |
| Source-bound production compositions | 0 | **1**: factory to `buf_destroy` under explicit trusted premises |
| Verified direct C call sequences | 0 | 0 |
| Verified indirect dispatch | 0 | 0 |
| Complete production lifecycles | 0 | 0 |

**Obligations of `http_body_reader_buffer`** (19), derived from what the
receipts establish:

| Obligation | Evidence | Counted |
|---|---|---|
| F2: a null record result returns null and leaks nothing | factory `ensures`: every path returns NULL with nothing live, or the record | yes |
| F3: a null data result releases the record once, with the same instance and size | factory verified: the release is checked against the captured instance and extent on that path | yes |
| F4: on success the record owns `data`; its extent equals `cap` | exit premises: the owned child is installed with a positive extent, related to the extent member that holds exactly it. Value stores: `len = 0`; `0 < cap` | yes |
| F5: the stored allocator designates the instance that produced both allocations | exit premise: the descriptor member references the instance's storage | yes |
| F6: `&br->base` carries ownership of the whole record | the first-member export: the record is the whole allocation, its ownership carried by the result | yes |
| F1: the allocator passes `kl_allocator_ops_valid` | source-level evidence only (the query is uninterpreted) | **no** (partial) |
| F7: the vtable names the functions callers rely on | addresses recorded; dispatch not established | **no** (partial) |
| X1–X3 | counted before, under E1–E7. E1–E7 now hold at the factory's exits, abstractly. | unchanged |
| D1–D6, C1–C3 | not attempted | no |

**Newly discharged: F2–F6, 5 of 19.** The total becomes **8 of 19**:
X1–X3 and F2–F6. The composition adds no count of its own. It shows that the
factory's exits meet `buf_destroy`'s entry, but not that any caller performs
that call (C1), nor dispatch (F7, C2).

**Evidence:** each counted result has both a native `native_verified` receipt
and an independent Python/Lean `verified_with_trust` receipt with Lean replay
accepted. The configuration is macOS (arm64, Clang 22.1.8, SDK headers), as
for the other production-function receipts.
