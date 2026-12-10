# M2d proposal: the remaining scalar arithmetic of `buf_on_data`

Status: **proposal for review (2026-12-09); implemented 2026-12-10 as
[scalar-assignment.md](scalar-assignment.md), which records the differences
(the operation is `value_mul`/`value_div`; equality substitution was added to
keep elimination within its limits).** This is a
read-only assessment. It covers the arithmetic constructs `buf_on_data` still
needs after M2c ([checked-arithmetic.md](checked-arithmetic.md)). It is bounded
to scalar `size_t` values. Allocation, ownership replacement, relational
mutation, `memcpy` and dispatch stay outside it.

## 1. What remains

Line numbers are those of Keel `10fad338` and `e987b54d`. At `cab77b02` (PR
#590, the proposed `keel-alignment` pin) every line from 11 on moves down by
7, after the new guard `if (len > SIZE_MAX - br->len) return -1;`. With that
guard, the line-15 addition is discharged by the source itself: the
transcription of `cab77b02` lines 15–23 verifies in both routes
([checked-arithmetic.md](checked-arithmetic.md) §4.1). Without the guard, it
stays refused.

| Line (Keel `10fad338`) | Construct | Under M2c |
|---|---|---|
| 15 | `size_t need = br->len + len;` | Checked addition, supported. Refused (`CR008`) on the unlimited-mode path at `10fad338` and `e987b54d`, and **must stay refused** unless a source guard or an independent contract bounds it. At `cab77b02` the source guard bounds it. |
| 16 | `size_t new_cap;` | A declaration without an initializer: unsupported |
| 17 | `if (br->cap > SIZE_MAX / 2)` | Constant division: unsupported |
| 18 | `new_cap = need;` | Reassigned scalar local: unsupported |
| 20 | `new_cap = br->cap * 2;` | Multiplication by a constant: unsupported |
| 21–22 | `if (new_cap < need) new_cap = need;` | Comparison of a reassigned local, then reassignment |
| 23–24 | `if (br->max_size > 0 && new_cap > br->max_size) new_cap = br->max_size;` | The same, under a short-circuit guard |
| 26–30 | `kl_realloc`, then `br->data = new_data; br->cap = new_cap;` | M3 reallocation, ownership replacement and relational mutation: **out of M2d** |
| 33–34 | `memcpy`, `br->len += len` | M5, and relational mutation: **out of M2d** |

## 2. Proposed operations

### 2.1 Reassigned scalar locals

**Source.** `size_t x;` declares an unassigned local. `x = e;` assigns it,
where `e` is an M2c operand or a checked operation.

**Graph.** No new operation. A declaration emits nothing. An assignment emits
the operation for `e`, if any, then **`value_set x src`**, which already
exists for factories.

**Reuse:**
- **Lean `apply .valueSet`.** It rebinds the local to the source's symbol, and
  the symbol itself is immutable. M2d relaxes its guard from "factory"
  (`p.exitRecord.isSome`) to "factory, or provider with path facts".
- **Native `Op::ValueSet`.** The same relaxation, plus the authority lists.
- **Reading an unassigned local** is already `CR001` in both engines.

**Joins.** States are never merged: facts are part of state identity, and
each explored path keeps its own binding. So `new_cap` denotes `need`'s symbol
on one path and `2·cap`'s on another, without any merge or widening. Loops are
refused, as now.

**No relational mutation.** Rebinding a local changes no member, and no entry
relation is re-established.

### 2.2 Constant division

**Source.** `a / K`, with `K` a positive constant.

**Graph.** `value_div L A c:K D`.

**Semantics.** For unsigned `a` and `K ≥ 1`, `d = ⌊a / K⌋` is characterized
exactly by two affine rows: `K·d ≤ a` and `a ≤ K·d + K − 1`. With the range
`0 ≤ d ≤ 2^bits − 1`, these are appended to the facts.

- **There is no obligation.** Division by a positive constant cannot overflow.
- **`K = 0` is unsupported.**
- **Two constants** give a constant result: the rows determine it, and
  `SIZE_MAX / 2` is `2^63 − 1` on LP64.
- **Out of scope:** a symbolic divisor, `%`, shifts and signed division
  (`CInt.binary` has their C semantics, but no path-fact characterization is
  proposed).

### 2.3 Checked multiplication by a constant

**Source.** `a * K` or `K * a`.

**Graph.** `value_mul L A c:K D`.

**Semantics.**
- **Obligation:** `K·a ≤ 2^bits − 1`, entailed from the path facts by the
  M2c procedure. Otherwise `CR008 unsigned multiplication not established
  without wrap`.
- **Definition:** `D` is defined by `D − K·a = 0`.
- **Out of scope:** a product of two symbols is not linear and stays
  unsupported.

**Representability of the reasoning.** `K` enters the rows as a coefficient.
Elimination products may then exceed `__int128` sooner than in M2c. The native
procedure then drops rows, which is conservative
([checked-arithmetic.md](checked-arithmetic.md) §3, and the elimination
controls). For `buf_on_data`, `K = 2`.

### 2.4 Capacity-growth conditions

These need no new operation, only comparisons of reassigned locals and of
division results, with M2c's branch-local facts. On the bounded path of
`buf_on_data` they would establish, at line 25:

- `need = len₀ + n`;
- `new_cap ≥ need`;
- `new_cap ≤ max_size` when `max_size > 0`;
- `cap ≤ 2^63 − 1 ⇒ new_cap ≥ 2·cap`, by case on the line 17 branch.

These are **facts about locals at that point**. They are not exit guarantees,
and they are not stored into the record. What M3 needs, such as `new_cap > 0`
and `new_cap ≥ cap` for `kl_realloc`, would be stated and checked there.

## 3. Reuse

| Needed | Existing |
|---|---|
| Rebinding a local to an immutable symbol | `valueSet` (Lean `apply`, native `Op::ValueSet`), factory route |
| Facts, entailment, conditional relations, fresh result symbols | M2c: `pathEntails`, `pathContext`, `valueArith`, `providerCompare` |
| Exact, checked integer elimination with conservative limits | `GraphArithmetic.close` / native `closeRows` and their controls |
| C semantics of `*` and `/` on typed values | `CInt.binary` (`.mul` checked, `.div` by nonzero), for the source-correspondence argument |
| Scaling rows | `Affine` weights (`scale`, `weighted`) in Lean; `rowCombine` natively |

## 4. Formal plan

1. **New effects.** Add `valueMul` and `valueDiv` (or a scaled-operand
   variant), keeping `valueArith` and its theorems unchanged. Prove the
   analogues of `valueArith_store` and `valueArith_obligation`:
   `K·a ≤ 2^bits − 1` for multiplication, and the floor characterization for
   division.
2. **Relax `valueSet`'s guard.** This changes a definition, not any theorem
   statement. The invocation theorems then cover the extended semantics.
3. **Leave existing statements and axioms untouched**, as in M2c.

## 5. Qualification plan

- **Graphs, deterministic:**
  - `2·cap` at `cap = 2^63 − 1` (accepted) and at `cap = 2^63` (`CR008`);
  - `SIZE_MAX / 2`;
  - `a / 0` (unsupported);
  - a reassigned local read on one path, and its other path's binding never
    used;
  - an unassigned read (`CR001`);
  - the `buf_on_data` growth sequence with each guard removed in turn.
- **Small domain.** Extend the M2c brute force with `×K` and `÷K`, for
  `K ∈ {1, 2, 3}`.
- **Elimination controls** at the native limit, with large multipliers.
- **Source.** Fixtures for each construct, and concrete runs under
  `-fsanitize=unsigned-integer-overflow` (already in place).
- **Production.** A transcription of lines 11–25 (`pa_keel_prefix`) moves from
  unsupported to: `CR008` at line 15 in the unlimited mode (unchanged), and
  verified with the unlimited mode refused first. The unmodified production
  function stays refused at line 32 (`memcpy`, M5).

## 6. Boundary

| M2d (proposed) | Later |
|---|---|
| Unassigned declarations and reassignment of `size_t` locals | Stores of computed values that re-establish relations (relational mutation) |
| `÷` a positive constant, `×` a constant, checked | Symbolic products, symbolic divisors, `%`, shifts, signed arithmetic |
| Growth conditions as branch-local facts | `kl_realloc` (M3), ownership replacement of `data`, `cap` updates |
| — | `memcpy` (M5), `br->len += len`, dispatch |

The unguarded unlimited-mode addition stays refused. M2d introduces no
allocator limit, `PTRDIFF_MAX` bound or caller bound.
