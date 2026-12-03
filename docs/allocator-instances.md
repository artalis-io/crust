# Declaration-bound allocator instances

An allocation carries the allocator instance that acquired it. A release must name, through its evaluated descriptor, that same instance, the allocation base and the captured extent. This campaign exposes the existing provenance and sized-release semantics through actual C allocator dispatch interfaces. It adds no runtime metadata and no allocator interpreter. Replacement, arenas, packed storage, borrowed views and asynchronous resources are unchanged.

## Status

**Closed on 2026-12-03.** The bounded allocator-instance qualification is accepted. The last closure condition was a completed `resource_mutation` replay. It completed under the separately qualified shared compiled-model infrastructure ([lean-model-cache.md](lean-model-cache.md)), with every semantic judgment identical to this candidate's frozen run.

| Qualified state | Manifest SHA-256 | Files |
|---|---|---|
| F3 baseline | `c2c43503f2737baaf9452e1fd2fb01d3077792879a25138bab5151760231d35a` | 644 |
| Allocator candidate (this campaign) | `2fd6bd28c100627fad95df7723c9b58cef3491894213607841f170842fb7f639` | 675 |
| Shared-model infrastructure layer | `e7a2cef664f9b98d04fd0727798bb250e85fa74b057346300e557ef0869a5f88` | 687 |

The supported interfaces are Keel `KlAllocator` (Stage A) and bitnet.c `BnAllocator` (Stage B). The trust boundary and the conservative refusals are listed below. Stage C remains an unsuccessful production attempt: its blockers are recorded, and none are implemented. Allocator semantics will not be expanded further without new authorization.

## Representation

The allocation record already captured an allocator family, extent and alignment at a sized acquisition. The family was a static allocator slot. This campaign separates the slot that stores a descriptor from the instance it designates.

| Concept | Representation | Rule |
|---|---|---|
| Allocator family | Declared acquire/release pair in the contract (`allocator_acquire`, `allocator_release`). | Only declared primitives acquire or release. Formals are named by ordinal; the descriptor record is the pointee of the declared descriptor formal. |
| Allocator instance | A declared entry descriptor slot (`allocator_instance n`). The instance is named by the formal that supplies it. | Two declared formals are always distinct instances. This is conservative when they are in fact the same instance. |
| Descriptor storage identity | Any allocator slot: a formal's pointee or a local descriptor object. | Storage identity never implies instance identity. Only a designation does. |
| Designation | Kernel: a per-state map outside the ownership bindings. Lean: a vacant `designates` binding. | `allocator_copy` transports it, `allocator_invalidate` removes it, undeclared slots start with none. |
| Callback identity | Not represented. | Identical callbacks never establish identical instances. |
| Context identity and lifetime | Part of the instance premise. | The context of a declared instance remains live and unmodified by other agents for the invocation. A write to any descriptor member removes the designation. |

A whole-descriptor copy designates the same instance only when the acquire row declares `copy: same_instance`. For Keel and bitnet.c the justification is in the dispatch source: `kl_malloc`/`kl_free` and `bn_malloc`/`bn_free` read only `a->malloc`, `a->free` and `a->ctx`. A byte copy therefore dispatches to the same callbacks and context. With `copy: none` a copy designates nothing.

Distinct descriptor formals may name the same object. A write through one formal therefore also removes the designation of every other formal. Local descriptors are distinct automatic objects. Their addresses are only admitted as direct allocator-call operands.

### Acquisition and release

Each sized acquisition is preceded in its block by `allocator_require desc inst`. On the current path both engines check that the evaluated descriptor designates exactly `inst`. The existing `try_alloc_sized` then captures `inst` with the literal extent. The lowerer proposes `inst` from its own designation tracking. A wrong proposal is rejected; it cannot change what is captured.

`release_sized owner desc size offset` resolves the descriptor's current designation. It requires a live allocation of `owner` captured from that instance, an executed displacement of zero, and an executed size equal to the captured extent. It then performs the existing release, which also checks loans and retires the lifetime. A failed acquisition yields a null owner, which has no allocation to release. This rejects `kl_free(a, NULL, n)` although Keel defines it as a no-op. It is a known incompleteness, and it is exactly the requirement for bitnet.c's `bn_free`, which forwards NULL to the hook.

Inside the profile the legacy `destroy`, `destroy_with` and `destroy_sized_value` forms are refused. They name an instance directly and would bypass the designation.

### Profile

The profile is a closed `int` function whose formals are all declared descriptors. It may contain acquisitions into local object pointers, null tests of those pointers, local descriptor declarations, whole-descriptor and member assignments, sized releases and literal returns. Sizes and displacements are positive literals. A displacement is written as `(char *)p + k`. Any other construct is a frontend refusal, not a semantic judgment. Source correspondence also refuses any preprocessor directive inside the caller definition, because site numbers are counted in the main file. Owner presence tests are admitted only in programs that declare instances; a legacy sized invocation without them keeps its previous refusal.

## Evidence

| Layer | Implementation |
|---|---|
| Contract binding | `bindContracts` in `src/frontend/lowering.hpp`: declaration shape, `size_t`/`void *` formals, external linkage, no body, no attributes. |
| Lowering | Configured Clang plugin, same AST as admission (`acquireInto`, `releaseThrough`, `declareDescriptor`, `assignDescriptor`). |
| Source correspondence | `src/contracts/allocator_correspondence.py`, from Clang's JSON AST only. Every acquisition outcome path is compared event by event under one source-to-slot bijection. |
| Native execution | `crust-ir`: `ReleaseSized`, `AllocatorRequire`, `AllocatorCopy`, `AllocatorInvalidate`, the instance profile checks. |
| Independent replay | `ResourceCFG.lean`: decoder admission, `designated`, `apply` and `executionHistory` cases, `checkBaseOffset`. Existing theorems were extended to the new constructors; none was weakened. |
| Native validation | `tests/contracts/allocator_instances/harness.c` links the production dispatch functions with a tracking allocator per context, under every failure schedule. |

## Stage A: Keel

The caller is `tests/contracts/allocator_instances/keel_caller.c`. It includes Keel's production `<keel/allocator.h>` from revision `10fad338355998829987d9dd51244799fd4ef087` and calls `kl_malloc` and `kl_free`. It establishes the instance from its descriptor formal and acquires 16 bytes. If that fails it returns 1. Otherwise it copies the descriptor and acquires 32 bytes through the copy. If that fails it releases the first allocation through the copy and returns 2. On success it releases each allocation through the other descriptor and returns 0. The contract is `keel_interface.json`: two assumed rows, with `copy: same_instance`.

The caller passed source correspondence on its three feasible paths, native ownership execution and independent Lean replay. Linked against Keel's own `src/allocator.c` and a tracking allocator, it ran clean under every failure schedule. A second accepted control, `fixtures/recopied.c`, writes `copy.ctx` and then re-copies the whole descriptor before use. It shows that the designation follows the copy, not the storage address.

| Fixture | Intended violation | Engine verdict | Lean | Native tracker |
|---|---|---|---|---|
| `cross_context` | identical callbacks, different contexts | CR006 instance differs | rejected | foreign base |
| `wrong_instance` | distinct callbacks and contexts | CR006 instance differs | rejected | foreign base |
| `changed_context` | `copy.ctx` changed between acquisition and release | CR006 no designated instance | rejected | foreign base |
| `aliased_write` | write through formal `a` while `a == b` | CR006 no designated instance | rejected | foreign base, run with `a == b` |
| `wrong_size` | release size 32 for extent 16 | CR008 size differs | rejected | size mismatch |
| `interior` | `(char *)first + 8` | CR006 not the base | rejected | foreign base |
| `stale_lifetime` | the extent of a retired lifetime of the same variable | CR008 size differs | rejected | size mismatch |
| `double_release` | the same lifetime released twice | CR001 no live lifetime | rejected | retired lifetime |
| `failure_leak` | the first allocation leaked when the second fails | CR004 live at return | rejected | outstanding allocation |
| `result_binding` | release evidence swapped between the two results | CR008 size differs | rejected | size mismatch |

Every rejection is a driver `rejected` status from the native engine, reached after source correspondence accepted the lowering. No case counts a frontend refusal. For the accepted callers, four coordinated graph corruptions fail correspondence against the unchanged source:
- swapped release bases;
- a redirected release descriptor;
- a changed release size;
- a copy replaced by a descriptor write.

## Stage B: bitnet.c

The same mechanism, unchanged, verifies `bitnet/staged_pair.c` against bitnet.c's `include/bn_alloc.h` at revision `ab9e8e8661371ee33fb086980b675aae88246de5`. Neither `bn_alloc.h` nor `bn_alloc.c` is modified in that working tree. The caller makes two acquisitions, the second through a copy of a copy. It releases through three different descriptor objects and handles both failures. Its contract is `bitnet/bitnet_interface.json`, the same two-row form. `copy: same_instance` is justified by `bn_malloc` and `bn_free` in `src/bn_alloc.c`.

| Fixture | Verdict | Native |
|---|---|---|
| `staged_pair` | verified, Lean accepted | clean, 4 schedules |
| `unguarded_release` | CR001, Lean rejected | `bn_free` passed NULL to the hook |
| `bn_changed_context` | CR006, Lean rejected | foreign base |
| `bn_wrong_size` | CR008, Lean rejected | size mismatch |

### Chronology and the nature of this evidence

This is cross-interface reuse evidence. It is not a blind holdout.
- `BnAllocator` was inspected while the Stage A contract schema was being designed. It is structurally identical to `KlAllocator`.
- The decision to reject every release of a null owner was made knowing that `bn_free` does not guard NULL.
- The bitnet fixtures and contract were written before the freeze. A development pre-check ran them through the pipeline before the freeze hash was taken. No verifier change was made in response.
- The Stage A freeze recorded 61 verifier sources. Stage B was then run and passed against those exact files.
- The later independent-review repairs changed the verifier for both stages: a kernel admission restriction, a correspondence refusal and a new Lean theorem. Both stages were rerun on the final frozen candidate.

## Stage C: Keel staging lifecycle

Stage C ran on Keel's actual `src/protocols/http/http_compress.c`. The source SHA-256 is `1ee27d9588fe980d1399254fe4b2e64043601522ad781ce04e6abc1c5c9ae30a`, the same pin and flags used by F3. Both functions were refused at contract binding (CR851). The closest admissible contract declares formal 0 as a descriptor. Neither function has that shape: `stage_reserve` takes a receiver and a runtime `size_t need`, and `stage_release` returns `void`.

Production blockers, none implemented:
- **Field-projected descriptor:** the descriptor is `cs->alloc`, a pointer loaded from a receiver member, not a formal or a local.
- **Runtime-sized extent:** `kl_malloc(cs->alloc, need)` has a non-literal size. The release size is `cs->stage_cap`, a field read that must be related to the captured extent.
- **Conditional child ownership:** `if (cs->stage) kl_free(...)` releases an owned field only when it is present.
- **Pointer clearing and capacity update:** `cs->stage = NULL; cs->stage_cap = 0;`, and installing `nb` with `cs->stage_cap = need`.
- **Failure preservation:** if `nb` cannot be acquired, the old stage must survive unchanged.
- **Nested provider call:** `stage_reserve` calls `stage_release`, which needs a modular provider for a mutable receiver.
- **Scalar guard:** `need <= cs->stage_cap` compares a parameter with a field.

These interface-control fixtures are not evidence of production adoption. No production lifecycle is qualified.

## Trust boundary

Assumed external behaviour, per declared primitive:
- **Acquisition:** returns null, or a fresh base of exactly the requested extent from the designated instance. It does not retain or modify the descriptor storage.
- **Release:** consumes a base previously acquired from the same instance with exactly the captured extent. It does not retain or modify the descriptor storage.
- **Copying:** with `copy: same_instance`, a whole-descriptor copy dispatches to the same callbacks and context. The justification is the dispatch source cited above. The callbacks themselves are not verified.
- **Declared formals:** each is a valid descriptor whose instance and context stay live, and are not modified by other agents or threads, for the whole invocation. Context lifetime beyond the invocation is not claimed. No allocation outlives the caller.
- **Alignment:** none is claimed, because the profile performs no typed access.
- **Toolchain:** configured Clang 22.1.8 declaration and layout evidence, and Lean 4.19.0.

Not trusted:
- the caller's control flow;
- descriptor copies and writes;
- the evaluated designation at every acquisition and release;
- the released base and size;
- the absence of leaks on every feasible path.

These are checked by correspondence, the native kernel and Lean replay. Lean's `releaseSized_uses_captured_instance` proves that a successful release transition implies all of: the designated instance equals the captured allocator; the executed size equals the captured extent; the executed displacement is zero.

Known conservative refusals:
- `kl_free(a, NULL, n)`, although Keel defines it as a no-op.
- Two formals that are in fact the same instance are treated as different instances.
- A write that restores a descriptor's previous value still removes its designation.
- Runtime sizes, loops and `goto` are refused.
- A descriptor whose address escapes, `memcpy` into a descriptor, and pointer copies of owners are refused.
- Typedef-renamed descriptor types are refused, and so is any preprocessor directive inside the caller definition.

Keel's `kl_free` returns early on NULL; bitnet.c's `bn_free` passes NULL to the free hook. The mechanism requires a live base for every release, which is sound for both interfaces.

## Qualification

Frozen candidate: manifest digest `2fd6bd28c100627fad95df7723c9b58cef3491894213607841f170842fb7f639`, covering 675 files ([manifest](../tests/contracts/allocator_instances/receipts/candidate-manifest.sha256)).
- **Snapshot:** taken from the working tree after all review repairs.
- **Build:** Clang 22.1.8 with `CRUST_SANITIZE`, `CRUST_PRODUCTION_QUALIFICATION` and `CRUST_EXTERNAL_CONTRACT_TESTS`, out of tree.
- **Lean:** 4.19.0, the real binary.
- **Manifest checks:** identical before execution, after the scripted run, and after the final reruns.
- **Step log:** [frozen-steps.txt](../tests/contracts/allocator_instances/receipts/frozen-steps.txt).

| Check | Outcome |
|---|---|
| CTest, 123 tests | 121 passed on the first run. `compilation-database` and `contracts-acquired-byte-views` failed only because the snapshot was read-only, and they write to temporary copies of its files. After ordinary file modes were restored, with content hashes unchanged, both passed against the same build. |
| CI Lean modules, 10 | all compiled |
| `ResourceCFG` model compile | passed, including the new `releaseSized_uses_captured_instance` theorem |
| Local-call qualification and conditional kernel | passed |
| Differential suites, 21 | All 21 pass. **`resource_mutation` completed** with the shared compiled model ([lean-model-cache.md](lean-model-cache.md)): 88 CFGs, 9 accepted, 76 rejected and 3 unsupported; Lean agreed on all 88 verdicts, replayed 9 witnesses and rejected 6 corrupted proofs. These are the same lines as F3's passing run. It took 11 s with a 0.36 GB peak. Under the previous infrastructure, its `decisions` step re-elaborated `ResourceCFG.lean` from source. That timed out at 120 s, and again at an authorized harness-only 300 s ([diff](../tests/contracts/allocator_instances/receipts/resource_mutation/harness.diff), [measurements](../tests/contracts/allocator_instances/receipts/resource_mutation/runs.txt)), on both the F3 baseline and this candidate, with no regression. |
| Typed memory, function effects, mutable receiver | passed |
| F3 provider and composed callers | passed. The provider certificate SHA-256 is unchanged at `da40f331…f680f`. Both callers have four feasible paths, all returning 0. |
| Stage A, 12 fixtures | qualified ([receipts](../tests/contracts/allocator_instances/receipts/keel/)) |
| Stage B, 4 fixtures | qualified ([receipts](../tests/contracts/allocator_instances/receipts/bitnet/)) |

The earlier development-time F3 timeout and the SDK-related CTest failures were in the development build. The frozen checks that cover them pass: F3, and the `independent-annotation-review` and arithmetic CTests under the frozen configuration. The `resource_mutation` replay completed under the separately qualified shared-model infrastructure (manifest `e7a2cef6…`, [records](../tests/contracts/lean_model/receipts/)). Every semantic judgment there is identical to this candidate's frozen run.

### Independent review

**Engine semantics.** The reviewer ran more than 50 differential graphs through both engines and found no false acceptance. There were two findings:
- The kernel had widened owner presence tests for legacy sized programs without declared instances, so the kernel and Lean disagreed on such programs. This was repaired, and a regression probe was added.
- Lean had no theorem for `releaseSized`. One was added.

**Frontend and correspondence.** The reviewer tried about 57 C attacks and found no false acceptance. Every accepted case was clean natively, including with formals that actually alias.
- One correspondence gap was found: lines spliced from an included file. It could not cause a false acceptance, because operands and order come from the AST. It is now refused conservatively.
- A forged instance operand passes correspondence by design and is rejected by both engines.

### Reproduction

```sh
python3 tests/contracts/allocator_instances/probes.py build/src/kernel/crust-ir
python3 tests/contracts/allocator_instances/qualification.py --suite keel_suite.json \
  --driver build/src/contracts/crust-contracts --lean $LEAN --clang $LLVM/bin/clang \
  --audit build/src/admission/libcrust-admission-audit.so --kernel build/src/kernel/crust-ir \
  --results $OUT/keel --interface $KEEL
python3 tests/contracts/allocator_instances/qualification.py --suite bitnet_suite.json ... --interface $BITNET
```

## Addendum (2026-12-03): qualification coverage gap

The frozen qualifications recorded above did not run `ci/general_boundary.py` or `ci/arithmetic_inventory.py`. The latter fails from commit `1221d40` onwards: four allocator-instance operations and five wire directives have no numerical classification. See [qualification.md](qualification.md). The evidence above is unchanged.
