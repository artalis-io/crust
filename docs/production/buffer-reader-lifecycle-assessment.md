# Keel buffer reader: the remaining obligations, and the next production milestone

Status: **read-only assessment (2026-12-08), for review. Nothing implemented.**

The source is Keel `e987b54d`,
`src/protocols/http/http_body_reader_buffer.c` (85 lines). The obligations
are the 19 of [http-body-reader-buffer.md](http-body-reader-buffer.md).

| Obligations | Status |
|---|---|
| X1–X3, F2–F6 (8) | Discharged |
| F1, F7 | Partial |
| D1–D6, C1–C3 | Open |

## 1. Where the general pipeline stops

Each semantic piece `buf_on_data` needs already exists somewhere:

- in the Lean model;
- in the literal or package profiles;
- in the specialized M9 engine.

The **configured allocator-instance profile excludes them by a guard**:

| Restriction | Where |
|---|---|
| The instance profile requires `p.localEntries.empty() && !p.scalars && p.interfaceLayout.empty()` and no shared input, so typed scalar arithmetic, local calls, first-member interfaces and borrowed inputs are excluded | `src/kernel/kernel.cpp:1452-1453` |
| Resize is admitted only with local entries and no integer record | `kernel.cpp:1584`; `formal/lean/ResourceCFG.lean:8699` |
| `memcpy` is not lowered | not in `src/frontend/lowering.hpp` or `src/contracts/*.py` |

Earlier **specialized** engines did verify this function, but they are not the
general pipeline:

- M9 verified the unchanged factory, `buf_on_data` and `buf_destroy` at Keel
  `2909507`, as `verified_with_trust` (`docs/m9.md`), covering replacement,
  extent, append offset, disjoint input and wrap. The zero-limit unchecked
  addition stayed open there, and resize compliance was assumed.
- M10 checked llhttp's `on_body` dispatching `buf_on_data` once
  (`docs/m10-callers.md`).

That is evidence of feasibility, not general capability.

## 2. Each remaining obligation

| Ob. | Existing capability | Gap | Kind |
|---|---|---|---|
| **F1**: the allocator passes `kl_allocator_ops_valid` | The query is explored on both branches. Correspondence checks it dominates each acquisition (`docs/exported-records.md`). | The query carries no meaning: hook availability is not allocator compliance. | A declared trust row is bounded; proving compliance is a large extension (verified hooks) |
| **F7**: the vtable names the functions callers rely on | `fn` members, designators, `store_function`: no load, call or dispatch | Slot immutability across `buf_on_data` is not stated; dispatch is not modelled | Immutability as an invariant is bounded; dispatch is large |
| **D1**: no `size_t` wrap | Checked typed arithmetic refuses wrap, with affine path facts (`docs/arithmetic.md`). `store_member` refuses unsigned wrap (`docs/arithmetic-consumers.md`). | Typed scalars are excluded from the instance profile. Comparing two tokens is unsupported (`arithmetic-consumers.md`). Operands loaded from fields are missing. | Bounded, but it joins two checker entry points |
| **D2**: resize request `new_cap ≥ len+len_in > 0`, with old size `cap` | Typed `try_replace` checks a positive representable request. `try_resize` exists in the literal profile. The member relation (P4) can supply `cap` as the old size (`docs/consumed-records.md`). | No instance-bound resize row; no old size read from a member | Bounded |
| **D3**: resize failure preserves `data`, `cap`, `len` and the invariant | `resize_outcomes`, `failure_preserves_storage`, the `preserve` policy (`docs/conditional-allocation.md`) | Not reachable through descriptor designation or records; the relation must survive the failure edge | Existing theorems plus the bounded instance-resize row |
| **D4**: success retires the old buffer; the new one is installed; `cap` updated | `success_retires_old`, `byte_resize_at_reused_address`. Re-relation by `store_value` exists for creation only. | Re-relating `cap` to a key captured by resize; the broken state between the two stores must not be observable | Bounded |
| **D5**: copy window inside `[0, cap)`; readable source; no overlap | Lean `windowAllowed_no_overlap`, `separate_no_common_byte`. Range `move` is memmove; non-overlap would need a disjointness check (`formal/lean/RANGE.md`). | `memcpy` is not lowered; no borrowed byte-source formal; symbolic window endpoints | Bounded; needs D1 first |
| **D6**: `len' ≤ cap` after the copy; the invariant restored at every return; reject paths unchanged | `close_restores_extents`, `aggregate_mut` open/close, in the package route only | No mutable inequality relation `len ≤ cap`; no "restore at every return" check in the instance route | Bounded |
| **C1**: each factory success is destroyed exactly once on every connection path | Proposed O1–O4 checked composition, not implemented (`provider-composition-assessment.md`) | Local calls carry no descriptor formal. Call-boundary correspondence is trusted. The real lifecycle is asynchronous. | Large (a same-unit direct harness alone would be bounded) |
| **C2**: no callback after `destroy` | None; callback retention is planned | Dispatch and retirement ordering | Large |
| **C3**: no body view outlives the reader | None; borrowed views across calls are restricted | View lifetime against the reader | Large |

`buf_on_complete` and `buf_on_error` (`(void)self;`) need only the
exclusive-receiver frame of increment 1 below.

**Increment 1 (borrowed-receiver providers, M1)** is accepted
([../borrowed-receivers.md](../borrowed-receivers.md)): both functions verify
as shared borrowed receivers by both routes and are in the admitted inventory.
`buf_on_data`'s refusals under the new effect are in its §8. The next
increment is assessed in [buf-on-data-m2-assessment.md](buf-on-data-m2-assessment.md).
Line citations in this document are at `99b0e1f`.

## 3. The composition admitted now, precisely

The factory-to-`buf_destroy` composition (`native_verified`, Lean
`compose-run` accepted) establishes:

- **The consumer from the producer's actual exits.** `buf_destroy` is
  verified from each **transported actual successful exit state** of the
  factory, under the published allocator contract: the factory's exit states,
  not only its exit declarations.
- **The source binding:** container, first member, descriptor, owned and
  extent members, and alignment 8 against 8, bound in the one translation
  unit.

It does **not** establish, and these remain external assumptions:

- that the allocator, default or custom, complies with its behavioural
  contract, alignment included;
- that an actual C call passes the factory's result to `buf_destroy`: the
  call boundary;
- receiver identity: that the `self` passed is that result;
- that the resource state is preserved between construction and
  destruction. In Keel, `buf_on_data` and the connection run in between.

It is source-bound abstract provider composition, **not** a verified C call
sequence, not verified dispatch, and not a complete lifecycle.

## 4. Proposed next milestone: a mutated-record provider for `buf_on_data`

The smallest meaningful extension toward a complete resource lifecycle is to
verify the unmodified `buf_on_data` in the general pipeline. It is the
non-consuming counterpart of the consumed-record entry and the exported-record
exit, and it ends at the same invariant (E1–E7), so it composes with both
existing providers. These are bounded increments, in dependency order, each
driven by the production source:

1. **Exclusive receiver entry, with an exit re-check.**
   - The entry inventory P1–P3 is lent, not consumed.
   - Every return re-runs the export check (`MeetsEntry`) on the same record
     lifetime.
   - Verifies `buf_on_complete` and `buf_on_error`, and fixes the frame.
   - Adds a trust row stating F7's slot immutability.
2. **Entry scalar cells.**
   - `len`, `cap` and `max_size` become entry tokens.
   - Premises: `len ≤ cap`; `max_size > 0 ⇒ len ≤ max_size`; `len_in`
     representable.
   - Token-to-token comparisons, and checked `-`, `+` and `* 2`, by admitting
     typed scalar terms into the instance profile.
   - Covers the reject path, D1, and part of D6.
3. **Instance-bound resize.**
   - `kl_realloc` with the descriptor from `alloc`, the old size from the
     `cap` relation, and the new size from a token.
   - The failure edge keeps the relation.
   - On success, `store_value` re-relates `cap` to the new extent.
   - Covers D2, D3 and D4.
4. **A mutable inequality relation:** `len ≤ cap` survives the stores to `cap`
   and `len`, and is re-checked at every exit. Covers D6.
5. **`memcpy`.**
   - The destination window `[len, len+n)` lies in the owned child.
   - A borrowed byte-source formal, as an entry premise.
   - A non-overlap check reusing `windowAllowed_no_overlap`.
   - Covers D5.

**Expected result** if all five succeed: `buf_on_data` verified, with D1–D6
discharged. The total would be 14 of 19. F1 stays a trust row, and F7 slot
immutability a premise.

C1–C3 and dispatch (F7, C2) then need the O1–O4 checked composition plus a
call formal that carries the descriptor. The asynchronous connection
lifecycle and callback retention are beyond that.

**Trust impact:** each increment adds explicit premises, never hidden ones.
The allocator's behavioural compliance, including resize's
failure-preserves and success-retires behaviour, remains trusted, as in M9.
