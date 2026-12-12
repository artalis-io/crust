# M5 assessment: the copy, and the complete `buf_on_data`

Status: **implemented as M5 (uncommitted, for review):** see [../byte-copy.md](../byte-copy.md). The proposal below is unchanged. It builds on M3
([../receiver-reallocation.md](../receiver-reallocation.md)) and M4
([../buffer-invariants.md](../buffer-invariants.md)). Its scope is the smallest
general capability that verifies `buf_on_data` at Keel `ee63966` as an
unmodified production function:

```c
39  memcpy(br->data + br->len, data, len);
40  br->len += len;
41  return 0;
```

After M4, the function's other lines are covered, synthetically:
- the guards, the limits, the growth and the reallocation;
- the install and re-relation;
- the relational exit obligations and the checked `len` update.

Line 39 is the only refusal, as the use of the byte-source formal outside its
admitted use. The initialized-prefix exit guarantee is undischargeable
without the copy's effect.

## 1. What exists and what can be reused

| Existing | What it gives | Gap for line 39 |
|---|---|---|
| Byte views (`view_bind`, `Window`, `bounded`, `initialize`) | Windows over a byte allocation with **literal** offsets and lengths. Initialization extends the prefix only contiguously (`w.offset ≤ initialized`), and is proved to stay within capacity. | Offsets and lengths are symbolic (`len₀`, `n`); the allocation's extent is a symbol. |
| Path facts, `pathEntails` (M2c, M2d, M4) | Linear obligations over immutable symbols, checked by certificate | None: the bounds of a symbolic window are linear obligations |
| M4 `prefixBounds` | The child's initialized prefix as a symbolic bound list | Extension by a write is not modelled |
| `provider_input N byte_source` | A declared pointer formal: "any pointer value; no ownership, initialization, accessible extent, non-aliasing or length is assumed" | No premise at all; the copy needs some |

**Reuse.**
- The view discipline: exclusivity, and the contiguity rule for
  initialization.
- The path facts and `pathEntails` for every bound.
- `prefixBounds` for the destination.

What is new is one **symbolic** byte-copy effect, not a general byte-region
calculus.

## 2. Premises (trusted, caller-side) and obligations (mechanical)

### Trusted caller premises (new, explicit, opt-in in the contract)

**B1. Byte-source extent.** The formal `data` is readable for at least `L`
bytes, where `L` is a declared size formal (here `len`, the same call's
formal), and initialized over those `L` bytes.

Contract:
`inputs: [{"parameter": 1, "kind": "byte_source", "readable": "len"}, {"parameter": 2, "kind": "size"}]`.

The premise names **its own** length formal explicitly. **Nothing about the
byte source is inferred from a scalar formal's value**: without the
declaration, the source remains "any pointer value", and a copy from it is
refused.

**B2. Non-overlap.** The byte source does not overlap the receiver's record
or its owned child, in either lifetime.

This is a caller premise, because the callee cannot establish it. It is the
`memcpy` precondition, stated as part of the same declaration:
`"disjoint": true`. It is required whenever the source is copied into a
receiver-owned region.

**B3. No interfering writer.** No other access to the source during the
call. The existing "no unmodeled interfering writer" assumption is extended
to the source.

All three appear as trusted premise rows in receipts, distinct from the
mechanically established obligations below.

### Mechanically established obligations (per copy)

For `memcpy(r->child + OFF, src, N)` with `OFF` and `N` size_t values:

**O1. Destination authority.**
- The child is the receiver's current installed child, from the premised
  instance.
- The receiver is exclusive.
- The child is not lent.
- No replacement is pending (the M3 window refuses the copy anyway).

**O2. Destination bounds.** `OFF + N ≤ cap(child)` is entailed. Here
`cap(child)` is the child's captured extent: for a replacement, its captured
`NEW`; for the entry child, the extent member it is related to. Concretely:
- `OFF + N` is checked representable (M2c).
- Then `OFF + N ≤ captured` is entailed.

  On `buf_on_data`'s growth path this is `len₀ + len ≤ new_cap`, with
  `new_cap ≥ need` and, under the clamp, the limit test. On the no-growth
  path it is `len ≤ cap − len₀`. Both are already in the path facts.

**O3. Offset contiguity for initialization.** `OFF ≤ init` is entailed for
some bound list `S` with `OFF ≤ s` for all `s ∈ S`. That is the existing
contiguity rule (`w.offset ≤ initialized`), symbolic.

If it does not hold, the write is still admitted but extends no evidence.

**O4. Source bounds.** `N ≤ L` is entailed, with `L` the declared readable
length (B1). In `buf_on_data`, `N` is `len` itself, so `N ≤ L` is `len ≤ len`.

**O5. Pointer arithmetic.** `r->child + OFF` is evaluated once, as a byte
pointer (`char *`) offset from the child's base by a size_t value. It is
in-bounds (O2), and no pointer is formed past `base + cap`, which O2 covers.

Only `char *`/`unsigned char *` displacement of an owned child is admitted.
This is the released-base displacement form that already exists for literals
(`releaseThrough`), here generalized to a size_t value.

### Effect

**Prefix extension.** If O3 holds, the child's evidence becomes `S'`, with
`min(S') = OFF + N`. This is representable without `min`:
- by contiguity, `OFF ≤ min(S)`;
- the new prefix is at least `OFF + N` and at least `min(S)`;
- the bound list is therefore replaced by `[OFF + N's result symbol]`.

That is sound because `OFF + N ≥ OFF`, every byte below `OFF` was already
initialized, and `[OFF, OFF + N)` is now written.

The result symbol is the checked sum's fresh symbol from O2. No new arithmetic
is introduced.

**Contents.** Not modelled. Initialization is the only claim.

## 3. Interaction with reallocation

- **Failure:** the child and its evidence are unchanged (M3/M4). The copy
  after the `if (len > cap - len)` block runs on the old child with the old
  bounds, and `len ≤ cap − len₀` gives O2.
- **Success:** the copy runs on the installed replacement after the
  discharge. Its evidence under R5 is `S ∪ {new_cap}` with `S = [len₀]`, so
  O3 is `len₀ ≤ len₀` and `len₀ ≤ new_cap`, both entailed. Without R5 the
  replacement has no evidence. The copy is still admitted, but the
  initialized-prefix exit obligation then fails, conservatively.
- The pending window already refuses the copy between the resize and the
  discharge.

## 4. Final exit guarantees

After line 40 (`len' = len₀ + len`), at both returns:

- `len' ≤ cap` (M4; unchanged by M5);
- `max_size > 0 ⇒ len' ≤ max_size` (M4);
- the initialized prefix: `len' ≤ min(S')`, where `S' = [len₀ + len]` after
  the copy. That is `len' ≤ len₀ + len`, which the definitions entail. The
  copy's result symbol and `len'` are both defined as `len₀ + len`, by
  `value_add` facts.

The early returns (`-1`) leave everything unchanged, and their obligations are
the entry premises.

With B1–B3, R1–R5 and the entry premises (E1–E10), this is the complete
function, under its trusted premises.

## 5. Implementation sequence (for review)

1. **Contract and premises.** `byte_source` gains `readable` (a declared size
   formal) and `disjoint`, with trusted premise rows B1–B3 in both routes.
   Graph: `provider_input N byte_source readable L disjoint`.
2. **The copy effect.** `copy_bytes CHILD OFF N SRC` in Lean and natively:
   - O1–O5 as guards over the path facts;
   - the prefix replacement;
   - window membership (the pending window refuses it).

   Theorems:
   - **bounds:** every written byte index lies in `[0, cap)`;
   - **source:** `N ≤ L`;
   - **contiguity:** the evidence after the copy is sound when it was before;
   - **failure-free:** no effect on any other binding, history entry or
     relation;
   - **legacy:** programs without `copy_bytes` are evaluated exactly as
     before.
3. **Lowering:**
   - `memcpy(r->m + OFF, src, N)` with `m` the owned child, `OFF` and `N`
     size_t values and `src` a declared readable byte source;
   - the destination pointer arithmetic evaluated once;
   - the result discarded;
   - any other `memcpy` shape refused.

   Both correspondence checkers bind the destination member, the offset and
   length operands, and the source formal.
4. **Controls:** each refused with the specific obligation named.
   - a copy past `cap`, and one past the readable length;
   - a gap before `OFF` (evidence unchanged);
   - an undeclared source, and a source without `disjoint`;
   - a copy in the pending window, and on a shared receiver;
   - a copy into the entry child after an unrelated store;
   - an off-by-one `OFF`;
   - concrete runs under ASan with source buffers of exactly `L` bytes, and
     with reallocation failure injected.
5. **Production.** `buf_on_data` at `ee63966`, unmodified, under its contract:
   - `exit_relations`;
   - `initialized: "len"`;
   - R5 on `kl_realloc`;
   - `byte_source` with `readable: "len"` and `disjoint`.

   Both routes, receipts, and Keel provenance for R5 and the byte-source
   premises. Only then does the production count increase: by one
   production-function, `buf_on_data`.

**Excluded.** General byte-region reasoning, content values, `memmove` or
overlapping copies, copies into non-child regions or from non-declared
sources, and callback dispatch (how `on_data` is reached).

**Decisions requested.**
- **D-M5-1:** the byte-source premise form (`readable`, `disjoint`), as
  trusted caller obligations stated in the provider contract.
- **D-M5-2:** whether a copy without O3 is admitted with no prefix effect,
  or refused.
- **D-M5-3:** whether B2 is stated per source, or as a profile premise for
  every byte source.
