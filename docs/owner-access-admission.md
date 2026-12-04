# Experiment: owner `read`/`write` in the allocator-instance profile

Status: **unsuccessful; not part of the baseline.** Recorded 2026-12-04.

The code is preserved for reproducibility on the branch
`experiment/owner-access-admission`. That branch is not merged into the
qualified baseline, and it is not used by any receipt.

## Purpose

The allocator-field extension stores allocator identity in a record field,
for example `r->alloc = a`, and later releases through it. It needed the
kernel and Lean, not source correspondence, to check that the record is
accessible at each field store and load:

- not null;
- not yet released;
- not before its null test.

The plan used the existing whole-owner `read` and `write` operations. Both
engines already define them:

- kernel: the ownership step; `CR005` for a null owner, `CR001` without
  permission, `CR003` against a live loan;
- Lean: `accessResource`.

The allocator-instance profile did not admit them.

## Change tried

The change admitted the existing operations, with no new instruction, rule or
axiom:

- **Kernel.** `checkInstructionForms` in `src/kernel/kernel.cpp`, at the
  allocator-instance line. It admits `Op::Read`/`Op::Write` when the program
  declares allocator instances and the operand is an `owner` slot.
- **Lean.** The op filter of `decodeFunctionGraphForEntry` in
  `formal/lean/ResourceCFG.lean`. It admits `.access src _` when `instances`
  holds and `hasKind p src .owner`.

A clean build of the Lean model with this change compiled. Every existing
theorem therefore rechecks under the wider admission.

## Differential result

The 25 hand-written graphs are in
`tests/contracts/allocator_instances/access_admission.py` on the experiment
branch. The native kernel and independent Lean invocation replay agreed on
every graph.

| Case | Kernel | Lean |
|---|---|---|
| write, then read, through a live owner | `CR008` | rejected |
| repeated writes through a live owner | `CR008` | rejected |
| access, then release through a copied descriptor | `CR008` | rejected |
| write / read before the null test | `CR008` | rejected |
| write / read on the null path | `CR005` | rejected |
| write before acquisition | `CR001` | rejected |
| write to a never-acquired owner | `CR001` | rejected |
| write after release | `CR008` (the earlier live write fails first) | rejected |
| read after release | `CR001` | rejected |
| join of two live paths | `CR008` | rejected |
| join after a release on one path | `CR001` | rejected |
| join of a null path and a live path | `CR008` | rejected |
| reacquire, then access the new allocation | `CR008` | rejected |
| reacquire, then access before its null test | `CR008` | rejected |
| failed reacquisition, then access | `CR005` | rejected |
| second record does not inherit the first's permission | `CR001` | rejected |
| move; access through the vacated place | unsupported | unsupported |
| write under a shared loan; read under an exclusive loan | unsupported | unsupported |
| access through a descriptor slot (write or read) | unsupported | unsupported |
| access outside the instance profile | unsupported | unsupported |

## Why live sized allocations stay inaccessible

Every access to a live allocation obtained by `try_alloc_sized` is refused.
That includes the plain case: write, then read, through a live owner. This is
intended behaviour of the existing semantics, not a defect of the admission
change.

A sized acquisition creates **raw bytes with zero guaranteed initialized
bytes**:

- Lean binds `.bytes a k 0` (`createSized` in `ResourceCFG.lean`).
- The kernel records `prefixes[slot] = 0`.

Whole-owner access has no rule for byte storage:

- Lean's `accessResource` has no `.bytes` case.
- The kernel's ownership step returns `CR008 requires a bounded byte
  permission` whenever the backing has a prefix.

[verified-initialization.md](verified-initialization.md) states the design
intent: "A whole-owner or unbounded loan read cannot substitute for a bounded
read of this storage."

Access to byte storage is defined only through bounded byte views, and
initialization only as a contiguous prefix. Making whole-owner access succeed
would change the semantics and weaken the initialization guard. The
authorization excluded both, so the experiment stopped there.

## Consequences

- No record access permission over byte-backed storage can be obtained by
  admission alone.
- The allocator-field lowering (field slot, `allocator_copy` at the store,
  invalidation at release) is also preserved on the experiment branch. It is
  unqualified and not in the baseline.
- The question becomes how C aggregate initialization should be modelled. See
  [initialization-model-assessment.md](initialization-model-assessment.md).

## Reproducing

Check out `experiment/owner-access-admission` and build. Then run:

```sh
python3 tests/contracts/allocator_instances/access_admission.py \
  --kernel build/src/kernel/crust-ir --lean /path/to/lean-4.19.0/bin/lean
```

On that branch the suite's expected table records the observed verdicts above.
