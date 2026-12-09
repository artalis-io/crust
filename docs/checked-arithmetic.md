# Checked size_t arithmetic and comparisons in record providers (M2c)

Status: **implemented and qualified locally (2026-12-09); uncommitted, for
review.** This is the third of the three M2 increments
([production/buf-on-data-m2-assessment.md](production/buf-on-data-m2-assessment.md)).

M2c is general: nothing in it names Keel or a particular container. It adds:
- comparisons of `size_t` values, with path refinement;
- checked unsigned `+` and `−`.

It adds no multiplication, division, mutable scalar local, relational mutation,
memory access, `memcpy` or dispatch.

## 1. Operations

A record provider (consumed or borrowed) whose contract declares entry scalars
(M2b) or a `size` formal (M2a) may use the following `size_t` operands:

| Operand | Source | Graph |
|---|---|---|
| A nonnegative integer constant, up to `SIZE_MAX` | `0`, `SIZE_MAX` (a literal of `size_t`'s canonical type) | `c:N` |
| The `size` formal | `len` | `input_value ORD LOCAL SYMBOL`: a fresh symbol over `[0, SIZE_MAX]`, then `v:LOCAL` |
| A declared entry scalar | `r->len` | `load_value` (M2b, claim-checked), then `v:LOCAL` |
| A checked sum or difference | `a + b`, `a - b`, or a local `size_t x = a ± b;` naming it | `value_add` / `value_sub LOCAL A B SYMBOL`, then `v:LOCAL` |

Operands are used in two places:

- **Comparisons.** `<`, `<=`, `>`, `>=`, `==` and `!=` appear in `if`
  conditions, including `&&` and `!`, as `compare_branch OP A B @L yes no`.
- **Value stores.** `r->m = x;` is the M2b `store_value`, allowed for
  exclusive receivers only.

**Refused (unsupported), by lowering and by both correspondence checkers:**
- multiplication, division and shifts;
- a declaration without an initializer, or a reassigned scalar local;
- a non-`size_t` operand (a 32-bit member, a signed conversion);
- a `size` formal used as a truth value.

A byte-source formal remains discard-only. A `size` formal binds **only** a
scalar. It never implies that a byte region of that length exists, is
initialized or readable, has an owner, or does not alias anything.

## 2. The fact procedure

**State.** The path facts are a store slot (`path_facts SLOT`, slot kind
`facts`), empty at entry. A fact is a row `[c, a₀, a₁, …]` meaning
`c + Σ aᵢ·xᵢ ≤ 0` over the store's symbols. The values are **mathematical
integers**, not C values.

**The context at a program point** is:

1. the path facts of this path;
2. `0 ≤ x ≤ 2^bits − 1` for every ranged symbol (entry scalars, the `size`
   formal, checked results);
3. every unconditional entry relation `A ≤ B` (E9, a trusted premise);
4. each conditional relation `X > 0 ⇒ A ≤ B`, added **only** where
   `1 − X ≤ 0` is itself entailed by 1–3.

**Entailment** (`pathEntails`). A goal row `r ≤ 0` is entailed if it is a
constant row with `c ≤ 0`. Otherwise it is entailed if Fourier–Motzkin
elimination over `¬r` together with the context derives a contradiction. Over
the integers, `¬r` is `1 − r ≤ 0`. The elimination is the existing
`GraphArithmetic.close`, whose contradiction certificate (nonnegative weights)
is re-checked.

**Refusal is the default.** Entailment fails, and the operation is refused,
when any of these occurs:
- more than 96 premises;
- more than 1024 pairs in a column;
- in native code, a coefficient outside `__int128`, which drops the derived row;
- in Lean, a coefficient with magnitude at least 2^512.

No SMT solver is used.

**Comparisons.** In a provider with path facts:
- **Two constants** compare exactly, and only one edge exists. A constant
  outside the type is unsupported.
- **Otherwise both edges exist.** The true edge appends the comparison's rows
  and the false edge appends its negation's: `a < b` becomes
  `a − b + 1 ≤ 0`, `a == b` becomes two rows, and `!=` adds none.
- **Facts are branch-local.** They belong to that edge's state only. At a join,
  the explored states stay separate: one path's fact never reaches another.
- **`&&` and `!`** lower to branches in evaluation order, so a right operand is
  evaluated only on the paths where the left one holds.

**Checked arithmetic.** `value_add L A B D` requires that `A + B ≤ 2^bits − 1`
is entailed. `value_sub` requires that `B ≤ A` is entailed. The other bound
follows from the operand ranges, which are in the context. On success:

- `D` must be a fresh symbol, unbound on this path and distinct from every
  entry, input or result symbol. It gets the range `[0, 2^bits − 1]`.
- The facts gain `D − (A ± B) ≤ 0` and `(A ± B) − D ≤ 0`.
- `L` denotes `D`.

Otherwise the result is `CR008 unsigned addition (subtraction) not established
without wrap`.

**Machine arithmetic.** The only machine type is `size_t`, of width
`size_bits` (64 or 32). Constants are checked against that width. No
promotion, conversion or signed type enters: lowering refuses any operand
whose type is not the target's `size_t`. Because the obligation is exactly
"the mathematical result is in range", a checked result equals the C result.

**Symbols.** Symbols are immutable:
- A result symbol is never reused. A second definition on the same path is
  `CR008`; a definition naming an entry, input or result symbol is unsupported.
- No fact transfers between distinct symbols except through the defining rows.
- A load claims its member's current symbol (M2b). After `r->len = 0`, a load
  of `len` is `CR008`, so no relation about `len`'s entry symbol describes the
  rewritten member. A value read **before** the write still denotes the old
  symbol, and its facts remain true of that value.

**Consistency of entry premises.** Relations are only `≤`, possibly
conditional. The all-zero valuation satisfies every set of them, so the entry
premises are always consistent. Contradictory **path** facts make a path
infeasible: obligations on it are entailed vacuously, which is sound, and they
never hide a feasible path (graph case "an infeasible path beside an unsafe
feasible one").

**Not provided:**
- **No scalar exit guarantee.** A borrowed provider's exit check is unchanged
  from M1; nothing is claimed about `len` or the other scalars at return.
- **No relational mutation.** Storing a checked sum into `len` rebinds the
  member to the result symbol. No entry relation is re-established for it.

## 3. Formal model and soundness

`formal/lean/ResourceCFG.lean`:

- **The core.** `GraphArithmetic` (`close`, `close_sound`) is moved, as text
  only, ahead of `apply`.
- **Representation.** `Kind.facts` and `Binding.facts`; the effect
  `Effect.valueArith`; and `Program.factsSlot` / `inputValues`.
- **Rows.** The row helpers, `operandRow`, `rangeRows`, `relationRows`,
  `conditionalRows`, `negatedGoal`, `pathEntails`, `pathContext`, `arithGoal`
  and `compareRows`.
- **`apply .valueArith`**, and `providerCompare` for comparison outcomes.
- **Decoding.** `path_facts`, `input_value`, `value_add` / `value_sub`, and
  full-width constants (`wideConstant`, at most 2^64 − 1, matching the native
  reader).
- **Validation.** In `entryComposes`, the authority lists (both receiver modes
  admit `valueArith` and the comparison) and the instance profile.

| Theorem | Statement |
|---|---|
| `pathEntails_sound` | `pathEntails ctx r = true → Holds ctx env → value r env ≤ 0` |
| `pathContext_sound` | If the facts, ranges and unconditional relations hold, and each conditional relation holds as an implication, then every row of `pathContext` holds. A conditional row is activated only where its condition is entailed. |
| `valueArith_store` | A successful `valueArith` changes exactly the result's range, the local, and the facts (by the two defining rows), and only after its entailment check succeeded. |
| `valueArith_obligation` | If `valueArith` succeeds, then under every valuation satisfying the context, the arithmetic goal holds. That is, `A + B ≤ 2^bits − 1`, or `B ≤ A`: the mathematical result is representable. |

### Four guarantees, kept separate

**1. Soundness of the affine inference procedure (proved in Lean).**

```lean
theorem pathEntails_sound {ctx r env} (h : pathEntails ctx r = true)
    (valid : GraphArithmetic.Holds ctx env) : GraphArithmetic.value r env ≤ 0
```

For every integer valuation `env` of the symbols: if every context row holds,
then the goal row holds. `pathContext_sound` adds that the context built at a
program point holds whenever the facts, ranges and unconditional relations
hold and each conditional relation holds as an implication. These theorems are
about mathematical integers and rows only. They say nothing about C.

**2. Representability of accepted arithmetic results, in the model (proved in
Lean).**

```lean
theorem valueArith_obligation {p s add v a b d s'}
    (ok : apply p s (.valueArith add v a b d) = some s') :
    ∃ f rows bits ra rb, p.factsSlot = some f ∧ s[f]? = some (.facts rows) ∧
      p.sizeBits = some bits ∧ operandRow p s a = some ra ∧ operandRow p s b = some rb ∧
      ∀ env, GraphArithmetic.Holds (pathContext p s rows) env →
        GraphArithmetic.value (arithGoal p add bits ra rb) env ≤ 0
```

**Scope.** Take any model step that accepts a `valueArith` in store `s`, and
any valuation satisfying that store's context. Under that valuation:

- for `add`, `a + b ≤ 2^bits − 1`;
- for a subtraction, `b ≤ a`.

The other bound comes from the operand range rows, which are in the context:
`a + b ≥ 0`, and `a − b ≤ 2^bits − 1` because `a ≤ 2^bits − 1` and `b ≥ 0`.
Validation keeps constants within `size_t`.

`valueArith_store` adds that the step changes exactly three things: the
result's range, the local's binding, and the two rows defining the result.

What the theorem does **not** say:

- that the context's premises hold in an actual execution. E9 relations are
  trusted entry premises;
- anything about C source;
- anything about the native kernel.

**3. Source correspondence with C arithmetic (checked, not proved).**

- Lowering admits an operand only if its type is the target's `size_t`
  (Clang canonical types), so no promotion or conversion occurs.
- For unsigned `size_t`, C's `+` and `−` equal the mathematical result exactly
  when that result is in range. That is what guarantee 2 establishes for the
  graph's operation.
- Both correspondence checkers bind each source operation and comparison to
  its graph instruction, in evaluation order, with identical traces.
- The concrete sanitizer runs corroborate this; they are not a proof.

**4. Native implementation against Lean (qualified, not proved).**

- **Verdict agreement.** Native and Lean verdicts agree on every graph case
  and every small-domain case; return states agree on accepted graphs.
- **One-directional difference.** Native's coefficient handling is
  conservative relative to Lean (above).
- **Ground truth.** The brute-force reference (Python, arbitrary precision)
  confirms every acceptance independently of both engines.
- **Scope.** This is qualification evidence about the implementation. It is
  not a theorem.

**Existing theorems.** The invocation theorems (`borrowedProviderInvocation_sound`,
`borrowedScalarProviderInvocation_sound`, `safeProviderInvocation_sound`,
`safeScalarProviderInvocation_sound`, `checkOutcomes_sound`) cover the
extended semantics unchanged. `entry_inventory` keeps its statement; its proof
now goes through `entryRanged_keeps_owners`, because seeding ranges, inputs
and facts never makes a slot an owner.

**No existing theorem statement changed** (all 327 compared with HEAD), and 7
theorems were added. `#print axioms` for each theorem above gives
`[propext, Quot.sound]`. There is no `sorry`.

**Native** (`src/kernel`). An exact port of the procedure:

- checked `__int128` rows (`rowCombine` returns nothing on overflow);
- `closeRows` with the same bounds;
- the same context order and conditional activation;
- `CR008` / `CR001` / `CR900` refusals;
- facts included in the state order, so states with different facts are
  never merged.

### Native coefficient limits are strictly conservative

**Overflow is detected before any invalid value exists.** Every native product,
sum and negation goes through `__builtin_mul_overflow`,
`__builtin_add_overflow` or `__builtin_sub_overflow`. A result is stored only
when the operation succeeded, so no wrapped or truncated coefficient is ever
stored.

**On failure, the procedure gets weaker, never stronger:**

| Where | On overflow | Why it is sound |
|---|---|---|
| Inside elimination (`closeRows`): a derived row | The row is dropped | Every derived row is a nonnegative combination of premises (weights `−q[j] > 0` and `p[j] > 0`), so it is a consequence. Dropping a consequence removes conclusions only: an infeasible system may look undecided, but a feasible one never looks infeasible. |
| A negated goal (`negatedGoal`) | Entailment fails | The operation is refused (`CR008`). |
| The context (`pathContext`): range, relation and condition rows | No context, so nothing is entailed | Refusal |
| Comparison facts (`compareRows`) | `CR008 comparison outside the verifier's bounds` | Refusal |
| The rows defining a checked result | `CR008 checked result outside the verifier's bounds` | Refusal |

**Limits never produce evidence.** More than 96 premises, or more than 1024
pairs in one column, return "not infeasible" in both engines. So entailment
fails and the operation is refused. Exhausting a limit can never verify
anything.

**The difference from Lean is one-directional.** Lean computes with unbounded
integers and drops a derived row only at magnitude 2^512. A row Lean keeps but
native drops can only make native refuse where Lean accepts. Native
`infeasible` always implies Lean `infeasible`.

**From a valid graph, only the elimination case is reachable.** Graph rows
have coefficients in −2…2 and constants of at most 2^64 + 1, so the refusals
outside elimination cannot occur. No graph-level qualification case reaches
the elimination limit either. The **elimination probes** (`crust-ir
--close-rows`, Lean `close-rows`) exercise it directly.

### `contracts/path-arithmetic-elimination`

Sixteen hand-fixed controls:

- **The `__int128` boundary.** An eliminated sum of 2^127 − 2^63 is kept.
  A sum of exactly 2^127 is dropped: native answers undecided, Lean answers
  infeasible.
- **Products.** A product of 2^120 is kept. A product of 2^140 is dropped by
  native while Lean decides it: the conservative difference.
- **The most negative coefficient**, −2^127, is read exactly.
- **Lean's own bound.** A derived coefficient of 2^600 is dropped by Lean, so
  Lean is undecided. Native refuses that input as malformed.
- **Limits.** 96 premises and 1024 pairs are decided. 97 premises, and 1056
  pairs, are undecided in both, even for a trivially infeasible system.
- **Malformed rows:** a coefficient beyond `__int128` (native), a
  non-numeric token, a doubled sign, and unequal widths.

A seeded differential adds 40 bounded systems (every variable in `[0, 3]`),
with rows scaled by up to 2^63. For each: native `infeasible` implies Lean
`infeasible`, and every `infeasible` verdict is confirmed by brute force.

### A separate correction: full-width graph constants in Lean

**This is a pre-existing limitation, corrected separately from M2c**, and it
is intended as its own commit.

- **Before.** Lean decoded a constant operand (`c:N`) with the slot parser
  `natural`: at most ten digits, at most 2^32 − 1. The native reader has
  always used `std::from_chars` into `uint64`. A graph with a constant of
  2^32 or more was therefore decoded natively but unsupported in Lean. This
  affected factory comparisons as well.
- **After.** `wideConstant` decodes any nonempty run of decimal digits up to
  2^64 − 1, which is the native rule. Slot operands (`v:N`) keep `natural` in
  both engines.

**`contracts/graph-constants`** runs 50 graphs, decoded or refused identically
by both engines:

- factory and provider comparisons at 0, 1, 2^32 − 1, 2^32, 2^63, 2^64 − 2
  and 2^64 − 1, and with 30 leading zeros;
- provider arithmetic;
- the 32-bit rule: a constant above 2^32 − 1 is decoded, then refused as
  outside `size_t`;
- malformed constants: 2^64, 23 digits, `-1`, `+1`, `0x10`, `1e3`, empty,
  `1_000`, and a split token;
- slot operands of 2^32.

**Before and after, on the factory base graph** (HEAD's Lean model built
separately):

| `c:` | native | Lean at HEAD | Lean now |
|---|---|---|---|
| 0, 4294967295 | accepted | accepted | accepted |
| 4294967296, 2^63, 2^64 − 1 | accepted | **unsupported** | accepted |
| `000…0007` (31 digits) | accepted | **unsupported** | accepted |
| 2^64 | CR900 | unsupported | unsupported |

The correction removes exactly the earlier disagreements and introduces none.

**Effect on earlier evidence: none.** No graph, receipt or document outside
`tests/contracts/path_arithmetic` contains a constant of ten or more digits.
No previously qualified factory comparison, graph or receipt is decoded
differently, and no evidence classification changes.

## 4. Correspondence

Both checkers (the Python `allocator_correspondence` and the native
`crust correspond`) produce identical traces:

- **Events.** Source operands are evaluated left to right, as lowering does:
  `vload` for member loads, `arith` for each `+`/`−`, `compare` for each
  comparison, and `vstore` for value stores, which resolve a named result.
- **Headers.** `path_facts` and `input_value` are matched against the
  contract's `size` formal, and the formal's declaration is bound to the
  graph's local.
- **Constants.** An integer literal is a `size_t` operand when its type is
  spelled as `size_t`'s canonical type, taken from the body's own `size_t`
  nodes (which must give exactly one spelling).

### 4.1 Correction: `size_t` compatibility by canonical type (2026-12-09, for review)

**The gap.** Keel's hardened guard is `len > SIZE_MAX - br->len`. Clang types
`SIZE_MAX - br->len` as `unsigned long`. That is `size_t`'s canonical type on
LP64, but it is not spelled `size_t`. The rule above admitted such a spelling
for a bare literal only, so both checkers refused the expression. Lowering,
which compares canonical types (`hasSameType`), admitted it.

**The correction**, in both checkers, with identical traces:

- **Configured canonical type.** `size_t`'s canonical type is established from
  the translation unit itself. Three sources must agree on exactly one type:
  - its `typedef … size_t` declarations;
  - the declared `size` formals;
  - every body node written as `size_t`.

  Clang's JSON gives a node's written type and, when it is sugared, its fully
  desugared type. The canonical form is the desugared type if present.
- **Operands.** An operand or named result is a `size_t` exactly when its
  canonical type is that one:
  - typedef chains desugar to it;
  - a distinct integer type of the same width does not match
    (`unsigned long long` on LP64, `unsigned long` on ILP32 and LLP64);
  - a signed type never matches.

  The rule compares canonical type identity, not text; it has no exception
  for `unsigned long` or `SIZE_MAX`. Conversions are not modelled here: an
  implicitly converted operand has the converted type, and lowering refuses
  any operand whose type is not the target's `size_t`. Arithmetic semantics
  are unchanged.
- **Event sites.** An operand-expression event (`arith`, or a provider
  `compare`) whose first token comes from a macro takes the macro's expansion
  line, which is what lowering records. This applies only when the expansion
  lies inside the analysed definition, which already holds no directive.
  Every other macro site (a member load, for instance) stays refused.

**Controls** (`contracts/path-arithmetic`, 7 cases):

| Case | Both routes |
|---|---|
| Keel `cab77b02` lines 15–23, transcribed (`SIZE_MAX - br->len`) | verified, Lean replay accepted |
| The guard off by one (`SIZE_MAX - br->len + 1`) | `CR008` |
| A comparison beginning with a macro (`SIZE_MAX - br->len < len`) | verified |
| A named result declared through `typedef size_t span_t` | verified |
| `unsigned long long` (the same width as `size_t` on LP64, a distinct type) | unsupported |
| A member load spelled through a macro | unsupported (`unsupported macro evaluation site`) |
| Another target configuration (`x86_64-pc-windows-msvc`, where `size_t` is `unsigned long long`) | unsupported: only the pinned driver's native target is admitted |

**Target configurations.** Both routes admit only the native target, so the
cross-target behaviour is established with Clang alone in
`contracts/size-type-identity`, over four targets:

| Target | ABI | `size_t` | Accepted | Refused |
|---|---|---|---|---|
| x86_64 Linux | LP64 | `unsigned long` | `size_t`, `SIZE_MAX - x`, `unsigned long` | `unsigned long long` |
| arm64 Darwin | LP64 | `unsigned long` | `size_t`, `SIZE_MAX - x`, `unsigned long` | `unsigned long long` |
| x86_64 Windows | LLP64 | `unsigned long long` | `size_t`, `SIZE_MAX - x`, `unsigned long long` | `unsigned long` |
| i386 Linux | ILP32 | `unsigned int` | `size_t`, `SIZE_MAX - x` | `unsigned long` (same width), `unsigned long long` |

## 5. Qualification

### `contracts/path-arithmetic-graphs`

**48 deterministic graphs** are judged by the kernel and by Lean against
hand-fixed verdicts. Return states are compared for the accepted ones.

| Group | Cases |
|---|---|
| `SIZE_MAX` boundaries | `n + 0` ✓; `n + 1` ✗; `n + 1` after `n < SIZE_MAX` ✓; after `n <= SIZE_MAX` ✗; `n + 2` after `n < SIZE_MAX` ✗; `SIZE_MAX − len` ✓; `SIZE_MAX + SIZE_MAX` ✗ (no wrap in the verifier); `SIZE_MAX − SIZE_MAX` ✓; `1 + (SIZE_MAX − 1)` ✓; `2 + (SIZE_MAX − 1)` ✗ |
| Underflow | `n − 0` ✓; `n − 1` ✗; after `n > 0` ✓; after `n >= 0` ✗; `0 − 1` ✗ |
| Widths (32-bit record and `size_bits 32`) | `n + 1` after `n < 2^32 − 1` ✓; `n + 2` ✗; `cap − len` ✓; `len + n` wraps at 2^32, so ✗; a comparison or arithmetic constant outside `size_t`: unsupported |
| Relations | `cap − len` ✓; `len − cap` ✗; `max − len` after `max > 0` ✓; without it ✗; after `max >= 0` ✗; on the `max > 0` false edge ✗; `cap − len` without the relation ✗; `len ≤ cap ∧ cap ≤ len` ✓ |
| Short-circuit, branches, paths | the bounded-append shape ✓; a difference before its guard ✗; a fact on its own edge ✓; after the join ✗; from the sibling edge ✗; one unsafe path among safe ones ✗; an infeasible path ✓; an infeasible path beside an unsafe feasible one ✗ |
| Symbols and writes | a result symbol reused, or one equal to an entry symbol or to the formal's symbol: unsupported; a load claiming another member's symbol ✗; a load after `len` was rewritten ✗; a value read before the rewrite ✓ |
| Verifier limits | a short dependent chain ✓; a 40-step chain beyond 96 premises ✗ (refused, not wrapped) |
| Shape | arithmetic without path facts: unsupported; shared receiver ✓ |

✓ accepted, ✗ `CR008` (Lean rejects).

**Exhaustive small-domain comparison.** The random cases are seeded with
20261209, and 200 are run in CI. Each case does the following:

1. Bound `n`, `len` and `cap` to `[0, 5]` by path facts, so the true domain is
   exactly 6³ valuations.
2. Add up to three random comparisons (variable/variable or variable/constant).
3. Apply one checked operation: a subtraction, or an addition of a constant
   near 2^64 − 1, which tests full-width interaction.
4. Compare both engines with brute-force enumeration in Python's
   arbitrary-precision integers.

Result: **95 accepted and safe, 102 rejected and unsafe, 3 rejected though
safe (incompleteness), 0 accepted and unsafe.** Native and Lean agree on all
of them. Python is only the reference here, never a native dependency.

### `contracts/path-arithmetic` (21 cases, 6 corruptions)

Every case goes through both routes, which agree on the status and the
refusal. Verified cases also require identical graphs, premises, guarantees
and correspondence records, and Lean replay accepted.

**Concrete runs.** Every fixture is also compiled with
`-fsanitize=unsigned-integer-overflow` (the fixture only), plus ASan and UBSan.
It is run over `len ∈ {0, 1, 26, 27, 59, SIZE_MAX − 1, SIZE_MAX}`, with
`max_size ∈ {0, 64}` and the child live and null, under the entry relations
(`len 5`, `cap 32`).

| Case | Result | Concrete wrap witnessed |
|---|---|---|
| `n + 1` after `n < SIZE_MAX` (source `SIZE_MAX`) | verified | none |
| `n − 1` after `n > 0` | verified | none |
| `cap − len` (exclusive, shared) | verified | none |
| `max_size > 0 && len > max_size − len`, then `len + n` (bounded append) | verified | none |
| a checked sum stored into `len` | verified | none |
| `n + 1` unguarded | CR008 | `len = SIZE_MAX` |
| `n − 1` unguarded | CR008 | `len = 0` |
| `max_size − len` without `max_size > 0` | CR008 | `max_size = 0` |
| the guard after the difference it protects | CR008 | `max_size = 0` |
| a fact not carried past the join | CR008 | `len ≥ SIZE_MAX − 4` |
| one unsafe path among safe ones | CR008 | `len = SIZE_MAX` |
| the unlimited mode: `len + n` (buf_on_data lines 11–15, transcribed) | CR008 | `max_size = 0`, `len ≥ SIZE_MAX − 1` |
| `cap − len` without the relation | CR008 | none: the contract omits the premise |
| `len` rewritten, then read | CR008 (`value load requires a symbolic member`) | none: deliberately conservative |
| shared: a checked sum stored | unsupported (authority) | — |
| multiplication; a 32-bit member; a signed conversion; a formal compared without a `size` declaration | unsupported | — |
| buf_on_data lines 11–25, transcribed | unsupported: `expected plain initialized automatic declaration` (`size_t new_cap;`) | — |

**Corruptions.** Each is accepted by both engines, then refused by **both**
correspondence checkers, with identical traces:

- a subtrahend constant changed;
- a guard's constant changed;
- a comparison operand substituted (`cap` for `cap − len`);
- the `size` formal replaced by `len`'s entry value;
- addition operands reordered;
- formal kinds swapped in **both** the contract and the graph.

### Earlier suites

- **M2b.** "A comparison of entry values" is now verified.
- **M2a.** "The size formal compared" became "the size formal tested as a
  truth value", which is still unsupported.
- **Keel's `buf_on_data` signature variants** are now refused first at the
  byte source's use (line 32), not at `len` (line 11).
- **Everything else is unchanged:** M1 (38 graphs; 21 fixtures, 6
  corruptions), consumed records (26) and exported records (36).

**Performance.** The native kernel decides the bounded-append graph and the
40-step chain in under 10 ms each. Lean takes about 1.2 s per graph, mostly
module loading. The graph suite (48 cases and 200 random) runs in about 60 s.
The source suite runs in about 3 minutes, mostly in Clang and the sanitizer
runs.

## 6. Production assessment: `buf_on_data`

The function is the same at both pins: Keel `10fad338` and alignment
`e987b54d`, which only adds an assertion at the end of the file. It is
assessed unmodified, under the exclusive borrowed contract with the M2a
signature and the M2b scalars and relations. Both routes refuse it
identically:

```
CR851: provider formal data outside its admitted use (line 32) on buf_on_data
```

Line 32 is `memcpy(br->data + br->len, data, len)`, the byte source's use
(M5). This declaration check precedes lowering, so no arithmetic in the
production body is judged.

**What M2c would decide, from the transcriptions:**

1. **Lines 11–15 (`pa_append`).** The unlimited-mode addition
   `size_t need = br->len + len` is refused:
   ```
   CR008 unsigned addition not established without wrap
   ```
   The path is `max_size == 0` and `len > cap − len`, and the sanitizer
   witnesses the wrap at `len = SIZE_MAX`. The addition is **not** proved.
   - No `PTRDIFF_MAX`, allocator-limit or caller-bound assumption is made.
   - Whether HTTP/1 or HTTP/2 bounds the body is not an arithmetic premise.
   - It stays unproved until the source guards it, or an independently
     established contract does.

   With such a guard (`pa_append_bounded`, `max_size < 1` refused first),
   every operation is verified.
2. **Lines 16–25 (`pa_keel_prefix`).** These are refused at line 16,
   `size_t new_cap;`, a mutable scalar local. Behind it,
   `br->cap > SIZE_MAX / 2` needs division and `br->cap * 2` needs
   multiplication. All three are outside M2c.
3. **Then:**
   - `kl_realloc` (M3 reallocation);
   - `br->data = new_data; br->cap = new_cap;` (relational mutation);
   - `memcpy` (M5);
   - `br->len += len` (a compound assignment and relational mutation).

Keel's hardening guard is on a branch from Keel main `9f64a984`. No revision
has been delivered. When it is merged and qualified, it will get a read-only
assessment and a proposed pin update; the pins stay unchanged until then.

## 7. The M2c / M3 boundary

| M2c (this increment) | Later |
|---|---|
| `size_t` comparisons, with branch-local linear facts | Mutable scalar locals and reassignment |
| Checked `+` and `−`, with representability under `size_bits` | `×` and `/` (including by a constant), shifts, signed arithmetic |
| Facts over immutable symbols, with conditional relations activated only when entailed | Relations re-established after writes (relational mutation); scalar exit guarantees |
| The `size` formal as a scalar symbol | Byte-source extent, readability or non-aliasing (M5) |
| — | Reallocation (M3), `memcpy` (M5), dispatch |
