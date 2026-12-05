# Consumed-record providers: verifying Keel `buf_destroy`

Status: **the unmodified Keel `buf_destroy` is `verified_with_trust` under
E1–E7. The production receipt is qualified on arm64 macOS. The engines, graphs
and synthetic fixtures are also qualified on hosted x86-64 Linux. Frozen
baseline: `39fb492`.** The vertical target is
[buf-destroy-provider.md](production/buf-destroy-provider.md).

A consumed-record provider is a `void` function whose single formal points to
the first member of a live container record. The call receives ownership of
that record and of the child it owns, and must discharge both. The provider is
verified **under explicit entry premises E1–E7**. Whether its callers establish
those premises is not proved.

This is production-function evidence, not lifecycle evidence.

## What was added (P1–P5)

| Increment | Addition | Reuses |
|---|---|---|
| P1 consumed-record entry | `entry_record ROOT INSTANCE KEY ALIGN` on a consume-mode shape (`aggregate_drop`). The invocation starts from the premised inventory: the record as a live `.bytes` allocation of the premised instance with its premised extent and alignment, and nothing else. `scalar_function void BITS` marks a void provider. | The `aggregate_drop` consume shape (root released, children discharged, `close`/`cleanReturn`); the F3 consume-clause contract schema (`permissions`/`effects: consume`/`result: void`); the D3a instance profile |
| P2 first-member downcast | `T *r = (T *)formal;` binds `r` to the entry record and creates no resource. The formal may not be used otherwise. | Contract binding (first member at offset 0, same record type); correspondence re-derives the offset with an independent `offsetof` probe |
| P3 entry descriptor and owned members | `entry_descriptor MEMBER STORAGE` initializes the record's `desc` cell to the premised storage. `entry_child CHILD CAP live\|nullable` installs the owned child (D3c `owned_field`) in the record's lifetime. A nullable child is replayed both null and live. | D3b descriptor cells and load checks; D3c owned members, `fieldAccess`, `childrenVacant`, `clearFields` |
| P4 entry extent equality | The child carries no extent value. A `release_sized … member REC MEMBER …` takes its size from a `size_t` member, and both engines admit it only while the entry relation (child, record lifetime, member) holds. A member write, a move or a release of either operand ends the relation. | `release_sized`'s instance and base checks, unchanged. No symbolic value, arithmetic or second copy of `cap` exists. |
| P5 unaccessed nested members | In this route only, nested record and array members such as `base` stay outside the modeled inventory, like padding. They have no member row, cell, evidence or authority. Any access to them is unsupported. Member ordinals count modeled members only. | D1 layout validity (ordered, disjoint, in-bounds member intervals) |

No opaque member kind was needed for P5.

No new trusted primitive or axiom was added. The entry premises are recorded
in the receipt's trust inventory as `crust.entry.E1` … `E7`.

**How the trust inventory is derived.**

- Lowering reports each premise only as a structured key, such as
  `E1 record=KlHttpBufReader extent=72 alignment=8`.
- `src/contracts/entry_premises.py` derives two things from the contract
  row's `entry` object, the formal and the independently probed record size:
  - the keys lowering must report;
  - the receipt text.
- The driver refuses the provider unless the reported keys equal the derived
  ones and the text states every element of the frozen contract (`REQUIRED`).
- The text therefore has a single source and cannot drift from the contract.
- `contracts/entry-trust-inventory` checks every committed provider receipt
  against its contract. It also confirms that omitting, re-parameterizing or
  adding any key, and deleting any required element, is detected (112
  mutations).

The first committed receipt (`d09dbee`) omitted six frozen elements and was
corrected in place: see [qualification.md](qualification.md).

## Entry contract (frozen)

The contract is in
[buf-destroy-provider.md §3](production/buf-destroy-provider.md). It is
expressed as a standalone consume clause with an `entry` object:

```json
{"function": "buf_destroy", "linkage": "internal", "evidence": "definition",
 "permissions": [{"parameter": 0, "permission": "owned"}],
 "effects": [{"consume": 0}], "result": {"void": true},
 "entry": {"container": "KlHttpBufReader", "first_member": "base", "alignment": 8,
           "descriptor": "alloc", "owned": "data", "nullable": true, "extent": "cap"}}
```

**Where each premise is enforced.**

| Premise | What checks it |
|---|---|
| E1 record, extent, alignment | Entry inventory (`entry_record`). The extent literal must equal `sizeof(T)` from a separate probe. The alignment must be a power of two and a multiple of `_Alignof(T)`, checked at binding and in both engines. |
| E2 `self` = `&R->base` | Binding and correspondence: first member, offset 0 (independent `offsetof` probe), formal type, and a single use of the formal in the downcast. The dynamic type itself is premised. |
| E3 ownership transfer | The entry inventory contains only the record and child. `cleanReturn` and `close` require both discharged at every normal exit. |
| E4 descriptor | `entry_descriptor`. The storage must be the declared instance (`allocator_instance`) and the member must be the record's `desc` member. |
| E5 nullable child | `entry_child … nullable`: both entry states are replayed in both engines. |
| E6 `cap` relation | `entry_child`'s extent member is an unsigned size-width member. The relation is checked at each member-sized release and invalidated by writes and moves. |
| E7 no loans | Entry inventory: no loan or view slot is bound at entry. |

## Formal properties (Lean)

These theorems are in the `ConsumedRecord` section of `ResourceCFG.lean`.

| Theorem | Statement |
|---|---|
| `entry_inventory` | Every entry start owns only the premised record and, when present, its premised child. No ownership is manufactured. |
| `releaseMember_resource` | A member-sized release has exactly the resource transition of a sized release: the instance designated by the descriptor must be the child's captured instance, the record must be owned and unlent, and the child is vacated. |
| `releaseMember_requires_relation` | A member-sized release succeeds only while the relation names this live child, the live record lifetime of the shape's root and exactly this member, with the child installed in that lifetime. |
| `dropRelated_ends` | A member write ends every relation naming that member of that record lifetime. |
| `move_ends_relation`, `retire_ends_relation` | A moved or retired child leaves its relation. |

These existing results apply unchanged:

- `drop_discharges` and `cleanReturn` (complete discharge);
- the D3c theorems: an outstanding child blocks record release, record release
  clears children, and a lent record blocks children;
- the D3b descriptor-load theorems;
- `releaseSized_uses_captured_instance` and the base-offset check.

## Production blockers removed, by increment

Each row is a refusal that the unmodified `buf_destroy` (or its contract)
reached before the increment.

| Increment | Refusal removed | Production operation now admitted |
|---|---|---|
| P1 | `CR851 contract declaration binding failed for buf_destroy`: a closed caller needed descriptor formals and an `int` result; the projected consume clause gave "unresolved owned member on self" | The provider boundary: a void function receiving one consumed record |
| P2 | The cast declaration was refused by the closed-caller lowering | `KlHttpBufReader *br = (KlHttpBufReader *)self;` (line 46) |
| P3 | `br->alloc` had no premised storage; `br->data` was not an owned member of any acquired record | `if (br->data)`; `kl_free(br->alloc, br->data, …)`; `kl_free(br->alloc, br, …)` |
| P4 | `release requires a positive literal size operand` for `br->cap` | `kl_free(…, br->cap)` (line 48) |
| P5 | `unsupported integer record member` for the nested `base` | The `KlHttpBufReader` layout, with `base` outside the modeled inventory |
| P6 | Correspondence refused the record because Keel's Doxygen member comments appear as `FullComment` nodes. Documentation comments are now admitted, as they already were for allocator declarations. | The whole function |

**Still blocked.**

- The factory still has the earlier refusals:
  - the validity predicate;
  - non-allocator parameters;
  - runtime-sized acquisition;
  - nested callback stores;
  - first-member export.
- `buf_on_data` still has its earlier refusals: resize, `memcpy` with
  `string.h`, field-loaded arithmetic and a borrowed source.
- `buf_on_complete` and `buf_on_error` still need an exclusive-receiver
  provider with no consumption. This route does not provide it.

## Production result

| Item | Value |
|---|---|
| Source | Keel `src/protocols/http/http_body_reader_buffer.c` lines 45–50, unmodified, pinned at `10fad338355998829987d9dd51244799fd4ef087`, source SHA-256 `44b4eebf…34ed18b` |
| Configuration | Clang 22.1.8, arm64 macOS SDK system headers, `-I include -I src` |
| Contract | [tests/ownership_adoption/keel/buf_destroy.json](../tests/ownership_adoption/keel/buf_destroy.json) |
| Status | `verified_with_trust`; native kernel `native-invocation-checked`; Lean `safeProviderInvocation` accepted from both entry states |
| Graph SHA-256 | `28b93fd5597b133557a11d5a28ea78bb92a749e216f9726ac143fc13d12861c4` |
| Receipt | [tests/ownership_adoption/keel/buf_destroy.receipt.json](../tests/ownership_adoption/keel/buf_destroy.receipt.json), replayed by `external/production-function-keel-buf-destroy` |
| Evidence class | production-function provider under explicit entry premises; not lifecycle evidence |

**X1–X3 discharge evidence (under E1–E7).**

- **X1.** On the live-child path the graph releases `data` exactly once, with
  `release_sized 3 0 member 0 3 ulong 64 448`.
  - The kernel checks the instance designated by the `alloc` load against the
    child's captured instance, and the base offset is 0. The relation check
    holds: `cap` is member 3 of record lifetime 1 and is never written.
  - Lean `checkRelatedRelease` and `releaseResource` perform the same checks.
  - A second release, a release through `len`, an overwritten `cap` and a
    release through other storage are each rejected (fixtures and graphs).
- **X2.** On both paths the record is released last, with 72 bytes through
  the same instance. Its captured extent is checked. Releasing it before the
  child is rejected with `CR003`.
- **X3.** No member is read after the record release. A read after release is
  rejected with `CR001` (graph).

**Remaining caller-side obligations.** E1–E7 at every call through the vtable
`destroy` slot. These involve:

- the factory: F2–F6, including alignment through Keel's allocator contract;
- `buf_on_data`: preservation of E5 and E6 (D3, D4, D6);
- the connection lifecycle: C1 and C2;
- vtable identity: F7.

None is established here.

**Time and state space.**

- The production graph has 4 blocks and 2 entry states.
- The native kernel takes 0.13 s and Lean replay 1.6 s.
- The first driver run took about 15 minutes, dominated by building the Lean
  model cache; the warm run took 5.5 s.

## Still excluded

- Factory construction, callback dispatch and retention, general nested
  aggregate access, runtime-sized acquisition, resize, general scalar
  arithmetic, mutable size relations, D2 zero initialization and additional
  verification profiles.
- Providers that acquire.
- Providers with more than one owned child.
- Loops in the provider.
