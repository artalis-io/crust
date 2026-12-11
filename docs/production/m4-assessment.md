# M4 assessment: buffer-state invariants across reallocation and the length update

Status: **read-only assessment (2026-12-11); nothing implemented.** It builds on
M2b–M2d (entry scalars, checked arithmetic, scalar assignment) and M3
([../receiver-reallocation.md](../receiver-reallocation.md)). It is scoped by
`buf_on_data` at Keel `ee63966`, lines 15–41, but proposes only general
semantics.

```c
27  char *new_data = kl_realloc(br->alloc, br->data, br->cap, new_cap);
28  if (!new_data) return -1;
29  br->data = new_data;
30  br->cap = new_cap;
31  }
39  memcpy(br->data + br->len, data, len);     /* M5 */
40  br->len += len;
41  return 0;
```

## 1. What holds after M3, and what does not

**Holds.**
- After M3, the child is the receiver's installed child, from the premised
  instance, related to `cap`.
- Every scalar member holds an immutable symbol.
- The path facts record the checked arithmetic and comparisons, as facts
  over symbols.

**Does not hold.** Three things that the buffer's callers rely on are
**neither checked nor guaranteed** at a provider's return.

1. **Declared entry relations are entry premises only.** `len ≤ cap` and
   `max_size > 0 ⇒ len ≤ max_size` are not exit obligations
   ([../entry-scalars.md](../entry-scalars.md): "not an exit guarantee"). An
   exclusive provider that stores into `cap` or `len` can therefore return a
   record whose current members violate a relation its callers assume. Both
   invariants (`borrowHoldsLegacy` and `borrowHoldsReplacing`) omit them.
   **This is the central M4 obligation.**
2. **There is no initialized-extent evidence for the child.** The entry child
   is an owner without byte-profile evidence. M3's replacement has prefix 0.
3. **There is no `+=` on a size member.** `br->len += len` is not lowered.

## 2. Three distinct quantities (scope item 7)

| Quantity | Carrier today | Proposed carrier |
|---|---|---|
| **Allocation extent** | The child's captured symbol, related to `cap` (E6). After M3, the replacement's captured `NEW`. | Unchanged |
| **Initialized extent** | None for the record child | A symbolic lower bound on the child's initialized prefix, tied to `len` by a declared premise (§4) |
| **Logical length** | The `len` member's symbol | Unchanged; bounded by relations that become exit obligations (§3) |

The three are never identified. The proposal adds no equality between
independently introduced symbols.

## 3. Relations as exit obligations (scope items 3, 4, 5)

**Proposal R-exit.** For an exclusive receiver, every declared entry relation
becomes an **exit obligation** over the members' **current** cells:

- For `le A B`: at each return, `A` and `B` must each hold a symbol `a`, `b`
  (a cell that is an integer literal is a constant row). The path facts at
  that return must then entail `a ≤ b`, by the existing `pathEntails` (Fourier–Motzkin
  with checked certificates).
- For `le_if_positive X A B`, with `x`, `a`, `b` the current symbols, either
  of these suffices:
  - the facts entail `x ≤ 0`;
  - the facts extended with `x ≥ 1` entail `a ≤ b`.

  This is the existing conditional-activation discipline, applied at the exit.

**Invalidation and restoration (item 5).** No state change is needed.
- Relations are evaluated at the exit over current cells, so a store simply
  changes which symbol the member holds. "Invalidation" is that the old
  symbol's relation no longer names the member. "Restoration" is that the
  facts entail the relation over the new symbols.
- Path facts are over immutable symbols and never go stale.
- M3's extent relation (`related`) stays as it is: it is the child/`cap`
  identity, not a numeric relation.

**Shared receivers** cannot store, so their cells equal the entry's. The
relations hold by their premises, and nothing changes.

**Legacy impact.** For providers that never store into a related member, the
exit obligation is the premise itself, trivially entailed.

This is nonetheless a **strengthening of an exit predicate for every exclusive
provider with relations**. Some currently verified fixture could fail it,
because providers that store into `len` without a bound were never asked. It
needs the same legacy accounting as M3 §2:
- a profile-dependent dispatch, or a qualification showing every previously
  admitted provider still passes;
- documented as a broadening of guarantees, not merely of checks.

**`buf_on_data` paths, checked by hand at `ee63966`.** On the no-growth path,
`len ≤ cap − len₀` holds, so `len₀ + len ≤ cap` (`cap` unchanged).

On the growth path, `cap' = new_cap` and the facts give `new_cap ≥ need = len₀ + len`, except on the
`new_cap = max_size` clamp:
- The limit test (line 18) gives `len ≤ max_size − len₀` when `max_size > 0`,
  so `need ≤ max_size = new_cap` holds there too.
- The final `len' = len₀ + len` then satisfies `len' ≤ cap'` on every path.
  It satisfies `max_size > 0 ⇒ len' ≤ max_size` from the same limit test.
- In the unlimited mode (`max_size = 0`) the conditional relation is
  vacuous.

All of these are linear facts already produced by M2c/M2d. No new arithmetic
is needed.

## 4. Initialized-prefix evidence (scope items 1, 2)

**Proposal P-init.** An **optional** entry premise names a size member, `len`,
as a lower bound on the child's initialized bytes: `entry_initialized CHILD
MEMBER`. "The first `len` bytes of the child are initialized". The exit
obligation is the same: the first current-`len` bytes of the current child are
initialized.

Representation: a per-lifetime **initialized-extent symbol**, `init(child)`,
held in the history like `related`, with the fact `len₀ ≤ init` at entry.

- **Failure of the reallocation (item 2).** The child's lifetime and history
  entry are untouched (R1, M3 failure edge), so `init` is preserved with no
  new rule.
- **Success (item 1).** Keel publishes (`allocator.h:22–24`, ee63966) that the
  first `min(old_size, new_size)` bytes hold the original's contents. This is
  an **assumed premise** like R1–R4. The proposal is an R5 row in
  `kl_realloc.contract.ee63966.json` and an `allocator_resize` contract field
  `preserves: "prefix"`. With it, the replacement's initialized symbol is
  `min(init_old, OLD, NEW)`.

  Rather than introduce `min`, M4 records only what is needed. If the path
  facts entail `init_old ≤ NEW`, the replacement gets `init_new = init_old`.
  Otherwise it gets no prefix evidence beyond 0. `init_old ≤ OLD` holds by the
  entry relation `len₀ ≤ cap = OLD`, and the growth path gives
  `NEW ≥ need ≥ len₀`.
- **Without R5** (an allocator contract that does not preserve contents), the
  replacement gets prefix 0, as in M3 today. That is sound, and it fails the
  initialized-prefix exit obligation whenever `len > 0`. This is what M3
  already reports: "no initialized-prefix evidence on success".

**Content preservation is not content reasoning.** The model tracks only "the
first `k` bytes are initialized", never their values. No arbitrary
memory-content reasoning is introduced.

**What extends the prefix is M5.** `memcpy(br->data + br->len, data, len)`
initializes bytes `[len₀, len₀ + len)`. Without M5, the prefix stays `len₀`,
and the exit obligation `init ≥ len'` with `len' = len₀ + len` **cannot be
discharged**. P-init's exit obligation is therefore only provable end to end
for `buf_on_data` together with M5. For providers that only shrink `len` or
do not write it, it is provable within M4.

## 5. The final length update (scope item 6)

`br->len += len` lowers as the checked addition `value_add L len₀ n` (M2c;
`CR008` unless `len₀ + n ≤ SIZE_MAX` is entailed, here by line 15's guard),
then `store_value root len L`. This is a lowering addition only (`+=` on a
`size_t` member of the entry record). The kernel and Lean semantics are
unchanged.

## 6. Independence from `memcpy` (scope item 8)

| Obligation | Without M5 | Needs M5 |
|---|---|---|
| R-exit: `len ≤ cap` and the conditional maximum, over current members, on every path including after the `len` store | ✓ (linear facts, existing `pathEntails`) | |
| Relation invalidation and restoration after member stores | ✓ (evaluated at exit over current cells) | |
| The checked `len` update (`+=`) | ✓ (lowering only) | |
| Initialized prefix preserved on reallocation failure | ✓ (M3 failure edge, unchanged lifetime) | |
| Initialized prefix preserved on reallocation success | ✓ under the R5 premise | |
| The copy's bounds: `len₀ + len ≤ cap'`, writing into the installed child | | ✓ (the byte write; the facts exist after M4) |
| The byte source's `len` readable bytes (line 39 refusal) | | ✓ (provider formal use) |
| Prefix extension to `len₀ + len` | | ✓ (the copy's effect on `init`) |
| P-init exit obligation for `buf_on_data` as a whole | | ✓ |

**M4 alone** therefore verifies the transcription of lines 15–30 plus the
`len` update without the copy, with the relational exit guarantee. That
transcription omits the copy, so it is not the function.

**`buf_on_data` itself** stays refused at line 39 until M5, and production
counts do not change in M4.

## 7. Proposed steps (not started)

1. **R-exit** in Lean and natively: the exit conjunct over current cells, with
   the conditional discipline. Legacy accounting as in M3 §2, plus a
   qualification inventory of every admitted exclusive provider against the
   new obligation.
2. **`+=` lowering** on size members, plus both correspondence checkers (an
   existing `arith` event followed by `vstore`).
3. **P-init**: the entry premise, the per-lifetime initialized symbol, the
   failure and success rules, the R5 contract field and the exit obligation.
   Separate decisions are needed on whether P-init is in M4 at all, given
   that it is only dischargeable with M5 for `buf_on_data`.
4. **Controls.**
   - Refusals: a provider that grows `len` past `cap`; one that shrinks `cap`
     below `len`; one that drops the limit test; a stale relation through a
     reassigned symbol.
   - The R5-absent prefix loss.
   - Shared receivers unchanged.
   - Differential and source suites, and failure-injecting concrete runs
     checking `len ≤ cap` and the initialized prefix in memory.
5. **A synthetic transcription** of lines 15–30 plus 40, without the copy.

**Decisions requested.**
- **D-M4-1:** R-exit as a profile-wide strengthening, or opt-in per contract
  (`relations_exit: true`).
- **D-M4-2:** P-init in M4, or deferred to M5, where it can be discharged.
- **D-M4-3:** R5 (content preservation) as a published-obligation premise
  from `ee63966`.
- **D-M4-4:** whether M4 includes `+=`.

**Excluded.** A general relational solver, nonlinear facts, `min`/`max`
terms, content values, `memcpy` semantics, callback dispatch, and any change
to the byte-profile resize.
