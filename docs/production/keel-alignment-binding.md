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

