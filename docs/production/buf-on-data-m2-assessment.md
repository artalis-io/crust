# M2 assessment: provider signatures, entry scalar evidence and checked `size_t` arithmetic

Status: **read-only assessment (2026-12-08), for review. Nothing implemented.**

M2 is the next increment toward `buf_on_data` (Keel `e987b54d`,
`src/protocols/http/http_body_reader_buffer.c:8-35`). It covers the
function's signature and its first two conditions:

```c
static int buf_on_data(KlHttpBodyReader *self, const char *data, size_t len) {
    KlHttpBufReader *br = (KlHttpBufReader *)self;
    if (br->max_size > 0 && len > br->max_size - br->len) return -1;
    if (len > br->cap - br->len) { ... need, new_cap ... kl_realloc ... }   /* M3 */
    memcpy(br->data + br->len, data, len);                                  /* M5 */
    br->len += len;
    return 0;
}
```

The goal is a **general provider-contract extension**, not a
`buf_on_data` profile. M2 ends when the general pipeline verifies the
synthetic analogues of this prefix, and Keel `buf_on_data` is refused precisely
at `kl_realloc` (M3).

Line numbers below are at `8f11583`.

## 1. Where the pipeline stops today

**The provider contract is one formal, with a void result.**

| Layer | Location |
|---|---|
| Lowering | `src/frontend/lowering.hpp:468-471` |
| Normalize | `src/contracts/function_effects.py:20,26-27` |
| Correspondence | `allocator_correspondence.py:265,896,966`; native `correspondence.cpp:1022-1024,1813` |
| Kernel | `kernel.cpp:1405-1407`: a void provider has no scalar return |
| Lean | `ResourceCFG.lean:4494`: `decodeReturn` refuses `return_int` in a void provider |

**There are no entry scalar cells.** `entryState` seeds only the descriptor
cell and the child's extent relation (`kernel.cpp:608-629`). A typed load of
`len`, `cap` or `max_size` is rejected (`CR008`, `kernel.cpp:792`; Lean
`initializedField`, `:2311-2318`).

**Conditions are `int` only in providers.**

- `scalarValue` requires `int` (`lowering.hpp:1637`). A `size_t` condition is
  refused with "unsupported scalar condition operands" (`:1807`).
- `NotEqualInt` is the only comparison outside the factory.

**Comparisons and tokens belong to the factory.**

- `compare_branch` handles gt/ge/lt/le/eq/ne, but only for the exported-record
  construction (`lowering.hpp:1725-1780`; `kernel.cpp:1390-1395`; Lean
  `exportComposes`, `:3754-3760`).
- It compares a token against a constant. Two independent tokens are refused
  (`kernel.cpp:2199`).
- There is no arithmetic on tokens.

**Typed scalars are outside the instance profile.**

- Native `instanceProfile` requires no `scalars` and no local entries
  (`kernel.cpp:1530-1533`).
- Lean has the same requirement (`:3781-3792`).
- Parametric programs and allocator instances are exclusive in Lean (`:8677`).

## 2. What can be reused

| Need | Existing semantics | Reuse |
|---|---|---|
| Checked `size_t` `+`, `−`, `×` | Lean `CInt.binary`: a wrap is undefined, not modular (`:74-76`); `convert` (`:22-23`) | Reuse as the reference arithmetic, unchanged |
| Value-preserving member stores | Native `kernel.cpp:771-783`; Lean `:2141-2143` (an unsigned wrap is refused) | As is, for `br->len += len` (M5) |
| Comparison against a constant, with per-edge range refinement | The factory `compare_branch`: kernel `:2183-2240` and the Lean `compare` term | Generalize out of the factory |
| Symbolic inputs with ranges | `ValueInput` and tokens (`tokens[t] = sizeBits`) | Generalize the source of a token: from a `size_t` formal, and from an entry member |
| Extent relation and its invalidation on write | `related`; `store_value` re-relation at creation | Unchanged in M2; extended in M3 |
| Affine path facts, Fourier–Motzkin | Python `arithmetic.py` (`docs/arithmetic.md:21,35-37`) | Differential reference only. The native route must not depend on Python, so native and Lean need their own fact domain (§4) |
| Borrowed-return check | M1 `borrowedReturn` / `borrowHolds` | Unchanged: integer members are not part of the invariant |

## 3. The arithmetic obligations of the `buf_on_data` prefix

Notation:

- `L = br->len`, `C = br->cap`, `X = br->max_size`, `n = len`;
- `S = SIZE_MAX`, `P = PTRDIFF_MAX`.

| Expression | Obligation | Discharged by |
|---|---|---|
| `X > 0` | none | |
| `X - L` (only when `X > 0`) | `L ≤ X` | entry premise `X > 0 ⇒ L ≤ X` |
| `n > X - L` | none (comparison of two `size_t`) | |
| `C - L` | `L ≤ C` | entry premise `L ≤ C` |
| `need = L + n` (M3 branch: `n > C - L`) | `L + n ≤ S` | `X > 0`: from the first check, `n ≤ X - L`, so `L + n ≤ X`. `X = 0`: **not** from any check: see below |
| `C > S/2`, `C * 2` | `2C ≤ S` on the else edge | the guard |
| `new_cap` clamps | none | |
| Request to `kl_realloc` (M3) | `new_cap ≥ need > 0` | In the branch, `n > C − L ≥ 0`, so `n ≥ 1` and `need ≥ 1`. When `X > 0` the clamp keeps `need ≤ X`. |
| `memcpy` window (M5) | `L + n ≤ C'` | the branch outcome: either `n ≤ C − L`, or a successful resize to `C' = new_cap ≥ need` |
| `br->len += len` (M5) | `L + n ≤ S`, and `L' ≤ C'` re-established | the same facts |

**The zero-limit addition (D1).** When `max_size == 0`, nothing in the
function bounds `L + n`. Its comment, "safe: checked above or cap >= len",
does not establish representability. M9 left this open. The general fact
that closes it is an object-size bound:

- `n` is the length of a readable source object;
- `C` is the size of a live allocation;
- so `n ≤ P` and `C ≤ P`;
- with `L ≤ C`, that gives `L + n ≤ 2P < S`.

This must be an **explicit entry premise**: "every object, including the byte
source and every allocation, has size at most `PTRDIFF_MAX`". It is not
proved here. No other new premise is needed for the prefix.

**Conversion obligations.**

- The prefix has no casts.
- `SIZE_MAX / 2` is a constant expression of the configured target.
- Returns are `int` literals (`-1`, `0`), with no conversion.

## 4. The proposed sequence

### M2a: provider signature extension (qualified on its own)

**Contract.** A record provider (consumed or borrowed) may declare:

- additional formals:
  - `{"parameter": i, "kind": "size"}`: a `size_t` input, which becomes a
    token with the full `size_t` range;
  - `{"parameter": i, "kind": "byte_source"}`: a pointer, carried opaquely
    until M5 and refused if dereferenced;
- `"result": {"int": 32}` with literal returns.

**Scope.** Normalize (both ports); lowering (formals bound, literal returns);
kernel and Lean (`return_int` / `return_value` in a provider, the token formal);
both correspondence checkers (formal declarations, return literals); E-premise
text for the new formals.

**No new arithmetic.** M2a changes the contract boundary and both
correspondence checkers, and nothing else. Qualifying it alone keeps any
correspondence defect apart from arithmetic defects.

**Qualification.**

- Synthetic providers that only return literals or compare an input against
  a constant (reusing `compare_branch`).
- Controls: undeclared formals, a wrong formal kind, a non-literal return, and
  corrupted formal declarations in the contract and graph together.
- Keel `buf_on_data` then refused at the first member load.

### M2b: entry scalar cells

**Contract.** `entry.scalars` names integer members with an entry value:
`len`, `cap`, `max_size`. `entry.relations` declares the premises:
`len ≤ cap`; `max_size > 0 ⇒ len ≤ max_size`; and the object-size bound
of §3.

**Semantics.**

- Each named member starts as an initialized cell holding a fresh token, in
  both engines (`entryState` / `entryStarts`).
- The `cap` token **is** the child's captured extent `K` (E6): one symbol, not
  two. The relation and the cell agree by construction.
- A store to a named member replaces its token, as today. A store to `cap`
  still ends the relation.

**Premises.** New entry premises E8 (scalar members) and E9 (relations), with
text derived by `entry_premises` in both ports. They are trusted
caller-established premises, like E1–E7.

**Qualification.** Typed loads of named members accepted; unnamed members
still `CR008`. Controls: a relation omitted; a relation strengthened in the
contract and graph together.

### M2c: comparisons and checked `size_t` arithmetic in providers

**Semantics.**

- `compare_branch` generalized from the factory to providers, with operands
  that are affine terms over tokens and constants.
- Checked `+` and `−` over `size_t` tokens, and `×` by a constant.
- Each operation carries an explicit representability obligation.
- Path facts are affine inequalities over tokens: the entry relations plus the
  branch outcomes. The decision procedure is a small, exact procedure (bounded
  Fourier–Motzkin over at most a few variables), implemented **natively and in
  Lean independently**, with the existing Python `arithmetic.py` as the
  differential reference.
- Lowering: `size_t` conditions and locals (`need`, `new_cap`) as scalar
  locals, through the existing `define`/`value` forms.

**Scope.** The instance profile admits these terms in providers only. The guard
at `kernel.cpp:1530-1533` and Lean `:3781-3792` are relaxed for the new terms
only; local entries and the shared input stay excluded.

**Qualification.**

- Adversarial: wraps at each operation; a missing premise; a comparison with
  swapped operands; the zero-limit addition without its object-size premise,
  which must be rejected.
- Differentials: native and Lean per-path facts and verdicts; Python affine
  checking on the same paths.

**Expected Keel result.** `buf_on_data` refused precisely at `kl_realloc`:
no instance-bound resize row (M3). The arithmetic obligations of §3 that
precede it are discharged, and the zero-limit addition is discharged under the
explicit object-size premise.

### Should the signature extension be qualified separately?

**Yes, as M2a.**

- It is general, small, and changes the contract and correspondence boundary,
  the most safety-relevant interface, without touching arithmetic.
- It can be qualified with literal returns and constant comparisons alone.
- M2b and M2c then change semantics only inside the engines and lowering,
  against a stable contract.

## 5. Boundaries and risks

- **Not in M2:**
  - `kl_realloc` (M3);
  - the `len ≤ cap` relation surviving stores (M4);
  - `memcpy` and the byte source's readability (M5);
  - callback dispatch;
  - call sequences.
- **The largest risk is M2c's decision procedure:** two independent
  implementations of affine reasoning that must agree. It is bounded by:
  - the small variable count (four tokens);
  - the path-fact differential against Python;
  - keeping the procedure exact (refuse rather than approximate).
- **Trust grows by:**
  - E8/E9 (member values and their relations at entry);
  - the object-size premise.

  All are explicit receipt premises; none is hidden.
