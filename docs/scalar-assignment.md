# Reassigned scalar locals, constant multiplication and division (M2d)

Status: **implemented and qualified locally (2026-12-10); uncommitted, for
review.** M2d builds on M2c ([checked-arithmetic.md](checked-arithmetic.md))
and implements [m2d-proposal.md](m2d-proposal.md). It is general: nothing in
it names Keel.

It adds no allocation, ownership replacement, relational mutation, `memcpy`,
dispatch, symbolic multiplication, symbolic division, `%`, shifts, nonlinear
solving or external solver.

## 1. Operations

In a record provider with path facts (entry scalars, or a `size` formal):

| Source | Graph | Semantics |
|---|---|---|
| `size_t x;` | Nothing: an unassigned local | Reading it before an assignment is `CR001` in both engines (comparison, arithmetic or assignment from it) |
| `x = y;`, `x = a + b;`, `x = a * K;`, … | The value's operation, if any, then `value_set x y` | `x` now denotes `y`'s symbol. No symbol changes. |
| `x = K;` (a constant) | `value_add x c:K c:0 S` | `x` denotes a fresh symbol `S`, defined `= K` |
| `size_t x = <value>;` | As an assignment to `x`'s own local. A `+ − * /` result names its local directly, as in M2c. | |
| `a * K`, `K * a` | `value_mul L a c:K S` | **Checked:** `K·a ≤ 2^bits − 1` must be entailed, otherwise `CR008`. `S` is then defined by `S = K·a`. |
| `a / K` | `value_div L a c:K S` | **The exact unsigned quotient** `⌊a / K⌋`. No obligation. |

`K` is a positive integer constant of `size_t`'s canonical type: a literal,
possibly implicitly converted, up to `SIZE_MAX`. `K = 0` and `K > SIZE_MAX`
are unsupported.

**Refused:**
- a product of two values (`len * len`);
- a factor read at run time (`len * b->small`);
- symbolic divisors, `%`, shifts and signed operands;
- assignment to a parameter.

**Division is integer division, never rational division.** `S = ⌊a / K⌋` is
recorded by its exact integer characterization, `K·S ≤ a ≤ K·S + K − 1`, and,
for a constant dividend `c`, by `S = c / K` itself.
`quotient_rows` proves the characterization in Lean:
`K·(a / K) ≤ a ≤ K·(a / K) + K − 1`. Elimination over these rows is sound for
the integer quotient, because every integer solution is a rational one.

**Assignment semantics.**
- Every assignment establishes the local's current value: the symbol it now
  denotes.
- Facts are about symbols, so a fact about the earlier value stays true of
  that value and never describes the reassigned local (control: "a reassigned
  local's earlier bound").
- Each path keeps its own bindings and facts. States are never merged, so a
  branch-specific assignment is judged on each path separately, and a path on
  which the local is unassigned is `CR001` (control: "assigned on one branch,
  read on both").
- Receiver authority is unchanged. `value_set`, `value_mul` and `value_div`
  change only locals, so they are admitted for shared and exclusive receivers
  alike, like `value_add`. No resource invariant changes.

## 2. The fact procedure: equality substitution

Each checked result is defined by an equality, a row together with its exact
negation. Fourier–Motzkin elimination multiplies such pairs against every
other row. On `buf_on_data`'s growth sequence that exceeded the pair limit: 165
× 55 pairs at column 32 of 48, from 32 premises. So M2d substitutes
equalities **before** elimination, in M2c's `pathEntails`. The shared
`GraphArithmetic.close` is unchanged.

- **The rule.** Take a premise `p` whose exact negation is also a premise
  (`value p = 0`), with a coefficient ±1 at a variable column `j`: the first
  such `p` in order, and the last such `j`.
  - Every other premise `x` of the same width becomes `x − (x[j]·p[j])·p`.
    Under any valuation with `value p = 0` it has the same value, and it no
    longer mentions `j`.
  - `p` and its negation are dropped.
  - This repeats, at most once per premise.
- **Lean.**
  - `substituteRow`, `unitColumn`, `substituteOnce`, `substitute`;
  - `substitute_holds`: every valuation satisfying the premises satisfies the
    substituted premises;
  - `pathEntails_sound` keeps its statement, and its proof applies
    `substitute_holds` before `close_sound`.
- **Native.** An exact port, with every product, difference and negation
  checked. On overflow, nothing is entailed, so native can only refuse more.
- **Completeness.** Over the rationals, the substituted system (without `p`)
  is satisfiable exactly when the original is, so substitution changes no
  rational verdict. It only keeps elimination within its limits. The earlier
  M2c verdicts are unchanged: 48 graphs and 200 small-domain cases.

## 3. Formal results (`formal/lean/ResourceCFG.lean`)

**What was added:**
- `Effect.valueScale (mul : Bool) (v : Slot) (a : Operand) (k : Nat) (d : Slot)`;
- `scaleGoal` and `scaleRows`;
- `apply .valueScale`;
- decoding of `value_mul` / `value_div`;
- validation in `entryComposes` (operands, a fresh result, `0 < k < 2^bits`);
- the shared and exclusive authority lists;
- instance-profile admission.

`valueSet` is admitted in record providers with path facts: its guard,
`exportComposes`, and the provider decoder (`entryValueInstruction`).

| Theorem | Statement |
|---|---|
| `valueScale_store` | A successful scaling changes exactly the result's range, the local's binding and the facts (by `scaleRows`). It requires `0 < k < 2^bits`, and for a multiplication that `scaleGoal` was entailed. |
| `valueScale_obligation` | For an admitted `a * k`, every valuation satisfying the context satisfies `k·a − (2^bits − 1) ≤ 0`: the product is representable, so the C multiplication does not wrap |
| `quotient_rows` | `0 < k → k·(a / k) ≤ a ∧ a ≤ k·(a / k) + (k − 1)` over `Int`: the division rows describe the integer quotient |
| `substitute_holds` | Holds of the premises implies Holds of their substitution |

**No existing theorem statement changed.** All the M2c theorems and the 327
earlier ones were compared with HEAD; 6 theorems were added.

**Axioms.** Every theorem above, and `pathEntails_sound`,
`valueArith_obligation`, the invocation theorems and `entry_inventory`,
depends on `[propext, Quot.sound]` only. A first proof of
`substitute_holds` brought in `Classical.choice`, through `simp` discharging a
list-length mismatch. It was replaced by `Nat.noConfusion`, so the axioms are
those of HEAD. There is no `sorry`.

The guarantees stay separate, as in M2c:

- **Proved in Lean:** the inference procedure and the obligation.
- **Checked by correspondence:** that the graph matches the C source. The
  operations are lowered only for operands of the target's `size_t`; a
  constant factor or divisor is a literal converted to `size_t`.
- **Qualified, not proved:** native against Lean.

## 4. Correspondence

Both checkers produce identical traces. They reuse the factory's `vset` event
for assignments and M2c's `arith` event for scaling (`mul`/`div`, with
`("c", K)`), and follow lowering exactly:

- the non-constant operand of `*` is the operation's first;
- a constant assignment is `arith add (c,K) (c,0)`;
- `x = x` emits nothing;
- `size_t x;` registers an unassigned local.

## 5. Qualification

### `contracts/scalar-scaling-graphs` (39 graphs; 160 small-domain cases)

Native and Lean verdicts are compared on every graph, and return states on the
16 accepted ones.

| Group | Cases |
|---|---|
| Multiplication boundaries | `n·1` ✓; `n·2` ✗; `n·2` after `n ≤ 2^63 − 1` ✓; after `n ≤ 2^63` ✗; `n·3` at `⌊(2^64 − 1)/3⌋` ✓ and at that `+ 1` ✗; `SIZE_MAX·1` ✓; `SIZE_MAX·2` ✗; `n·SIZE_MAX` after `n ≤ 1` ✓; after `n ≤ 2` ✗ |
| Malformed | `n·0`, `n·2^64`, a symbolic factor, `n/0`: unsupported |
| Division | `n/1` ✓; `SIZE_MAX/2 = 2^63 − 1` ✓; `≠ 2^63` ✗; `7/2 = 3` ✓; `≠ 4` ✗; `n/2 ≤ n` ✓; `2·(n/2) ≤ n` ✓; `n ≤ 2·(n/2)` ✗ (odd `n`) |
| Capacity doubling | `cap·2` after `cap ≤ SIZE_MAX/2` ✓; on the `cap > SIZE_MAX/2` edge ✗; after `cap ≤ SIZE_MAX/2 + 1` ✗ |
| Assignment | An unassigned local compared, multiplied or assigned from: `CR001` |
| | Assigned, then compared ✓ |
| | Reassigned: the new value's facts apply ✓; the old value's do not ✗ |
| | Assigned on one branch, read after the join: `CR001` |
| | Assigned differently per branch: each path judged ✗, or both safe ✓ |
| | Self-assignment: unsupported |
| | A reused result symbol: unsupported |
| | Shared receiver ✓ |
| Verifier limits | A chain of 7 doublings ✓; a chain of 39, beyond the premise bound ✗ (refused, never wrapped) |

✓ accepted, ✗ `CR008` (Lean rejects).

**Small domain.** Every variable is bounded to `[0, 6]`, with random facts.
Each case applies either:
- a multiplication by a constant, drawn from 1, 2, 3 and full-width boundary
  factors such as `⌊(2^64 − 1)/6⌋` and `+ 1`;
- or a division followed by a check on the quotient.

Each case is compared with brute-force enumeration in arbitrary-precision
integers. Result: **101 accepted and safe, 59 rejected and unsafe, 0 rejected
though safe, 0 accepted and unsafe.** Native and Lean agree on all of them.

### `contracts/path-arithmetic` (40 cases, 11 corruptions; M2d adds 12 and 5)

Both routes are run on every case, plus concrete runs under
`-fsanitize=unsigned-integer-overflow`. The input grid adds `cap = 2^63` with
a null child, which satisfies the entry relations.

| Case | Result | Concrete wrap |
|---|---|---|
| `buf_on_data` `cab77b02` lines 15–31 (guard, limits, capacity growth), transcribed | **verified**, Lean replay accepted | none |
| The same growth without the length guard (`e987b54d`) | `CR008` (the addition) | `len = SIZE_MAX` |
| `cap * 2` without a bound | `CR008` (multiplication) | `cap = 2^63` |
| `cap * 2` under `cap ≤ SIZE_MAX/2 + 1` | `CR008` | `cap = 2^63` |
| `2 * (len / 2) <= len` | verified | none |
| `2 * (len / 2) - len` (odd `len`) | `CR008` (subtraction) | `len = 1` |
| A local read before any assignment | `CR001` | — |
| Assigned on one branch, read on both | `CR001` | — |
| A reassigned local's earlier bound | `CR008` (multiplication) | `cap = 2^63` |
| A constant assigned, then scaled | verified | none |
| A product of two values; a factor read at run time | unsupported | — |
| `len * 2` under a bound (was unsupported in M2c) | verified | none |
| `buf_on_data` lines 11–25 at `e987b54d` (was unsupported at `size_t new_cap;`) | `CR008` (the addition) | `len = SIZE_MAX` |

**Corruptions.** Each is accepted by both engines, then refused by both
correspondence checkers with identical traces:
- a doubling factor changed;
- a quotient's divisor changed;
- an assignment's source substituted;
- an assignment dropped;
- formal kinds swapped in **both** the contract and the growth graph.

**Unchanged:**
- M2c: 48 graphs and 200 small-domain cases (verdicts unchanged by
  substitution);
- elimination, 16 controls and 40 random systems;
- graph constants, 50;
- M1, M2a, M2b, consumed and exported records;
- derived alignment and configuration identity;
- the Keel production checks at `cab77b02`.

**Performance.** The native kernel decides the growth graph (56 explored
return states) in under 10 ms. Lean takes 0.35 s. The M2d graph suite runs in
about 50 s, and the source suite in about 3.5 minutes.

### Release-tier regression (local, 2026-12-10)

| | |
|---|---|
| Wrapper | v3 (sha256 `af814793…`), pins cloned into the run's own directory |
| Result | **96 passed, 1 failed**, in 7 412 s. Not counted as a pass. |
| Failure | `platform/lean-model-cache-security`: `StopIteration` at `cache.py:226` |
| M2d and production checks | All passed: `contracts/scalar-scaling-graphs`, `contracts/path-arithmetic`, `contracts/path-arithmetic-graphs`, `contracts/path-arithmetic-elimination`, and all Keel production checks at `cab77b02` |
| Pinned sources | keel `10fad338`, keel-alignment `cab77b02`, bitnet `ab9e8e86`, otto `ad177d22`: `pin_ok=yes`, `dirty=0` and the same tree before and after the run |
| Snapshot | Manifest unchanged |

**About the failure.** The check copies the Lean toolchain and alters one of
its `lib/lean/Lake/**/*.olean` files, to show that a changed toolchain gets a
different identity. The local toolchain at `/private/tmp/crust-lean-419` no
longer has any file under `lib/lean/Lake`. All 14 directories remain empty,
last modified at 2026-12-10 00:02, while its other 1 303 `.olean` files are
intact.

**Investigation (2026-12-10).**

- **What was missing.** The `/private/tmp` toolchain lacked 3,274 of the 4,581
  files in the pinned per-file manifest: 1,591 `.lean`, 1,471 `.ilean`, 168
  `.olean` (149 of them under Lake), 4 dylibs, the static libraries, headers
  and several executables. Every remaining file was byte-identical to the
  manifest.
- **When.** The 2026-12-09 run had recorded the complete toolchain identity
  (`library_sha256 1e5731dd…`). The M2d run, started 2026-12-10, recorded
  `e80d292b…`, so the files were already missing when it started. **The
  complete toolchain identity was therefore not established for that run.**
- **Evidence about the cause.**
  - The unified log shows `launchd` spawning the system's daily
    `com.apple.tmp_cleaner` at 2026-12-10 00:00:00.
  - That job, `/usr/libexec/tmp_cleaner`, deletes regular files under `/tmp`
    whose access, modification and change times are all more than 3 days old.
    It removes only empty directories that are themselves old.
  - The emptied `lib/lean/Lake` directories remain, last modified at 00:02:21.
  - The missing files are of kinds the runs never read; files that were read
    survive with recent access times.

  This is strong circumstantial evidence. The job does not log what it
  deletes, so the attribution is not proven.

**Environment correction.**

- The official `lean-4.19.0-darwin_aarch64.tar.zst` was downloaded again:
  329,275,227 bytes, SHA-256 `94d4246f…6cea7`. It matches the digest recorded
  in the persistent manifest. That digest was fixed at first observation
  (2026-12-05); GitHub publishes none for this asset, so it is **not**
  publisher-authenticated.
- Extracted, it matches all 4,581 manifest entries, with no extra file.
- The persistent installation
  `~/.local/share/crust/toolchains/lean-4.19.0-darwin_aarch64` is
  byte-identical to that extraction. It is read-only, owned by the verifying
  user, with no ACL in the tree. Its only ancestor ACL is the home directory's
  deny-only entry, which grants nothing. The hardened policy accepts it
  unchanged (`library_sha256 1e5731dd…`).

**Requalification**, against the same snapshot (manifest unchanged) and the
same build:

1. **Formal, contracts and production lanes** with the persistent read-only
   toolchain: **86 passed, 1 failed.**
   - The pins were exact and clean before and after.
   - The failure was `platform/lean-model-cache-security` again, for a
     different reason: its harness clones the toolchain and writes into the
     clone, which a fully read-only installation does not allow
     (`PermissionError`).
2. **A second verified installation,**
   `~/.local/share/crust/toolchains/lean-4.19.0-darwin_aarch64-owner-writable`.
   - Its contents are the same archive extraction (4,581 files verified, none
     extra).
   - Its permissions are the archive's own: owner-writable, no group or other
     write, no ACL.
   - Neither the harness nor the cache policy was changed.
3. **`platform/lean-model-cache-security` rerun alone** with that toolchain:
   **passed** (`library_sha256 1e5731dd…`, snapshot unchanged).

**Recorded separately:**
- the original run, 96 passed and 1 failed (not counted as 97/97);
- the environment correction;
- the requalification above: 86 + 1 checks passed across the formal,
  contracts and production lanes.

That a fully read-only toolchain cannot run the cache-security harness is
recorded for review. The harness was not changed.

## 6. Production assessment: `buf_on_data` at `cab77b02`

**The production function.** It is unmodified and is refused identically by
both routes at line 39:

```
CR851: provider formal data outside its admitted use (line 39)
```

That is the `memcpy` byte-source use, M5. It is a declaration-level refusal
that precedes lowering, so **`buf_on_data` itself is not verified**. Its
arithmetic is assessed through the synthetic transcription above, of lines
15–31 verbatim, which **verifies** in both routes.

| Line | Obligation | Discharged by |
|---|---|---|
| 15 | `SIZE_MAX - br->len`: no underflow | `br->len ≤ SIZE_MAX` (its range) |
| 18 | `br->max_size - br->len`: no underflow | E9 `max_size > 0 ⇒ len ≤ max_size`, active under the `max_size > 0` guard (`&&`) |
| 21 | `br->cap - br->len`: no underflow | E9 `len ≤ cap` |
| 22 | `br->len + len`: no wrap | **the source's new guard** (line 15): `len ≤ SIZE_MAX − br->len` (M2c) |
| 24 | `SIZE_MAX / 2` | the exact quotient, `2^63 − 1` (M2d) |
| 27 | `br->cap * 2`: no wrap | the `else` edge, `cap ≤ SIZE_MAX / 2` (M2d) |
| 25, 27, 29, 31 | Assignments to `new_cap`, defined on every path that reads it | M2d |

**No allocator limit, `PTRDIFF_MAX`, caller bound or HTTP body-limit premise
is used.** The only premises are the E8/E9 entry relations, as in M2b.

**Facts available at line 32,** on the reallocation path (`len > cap −
br->len`), from those lines alone:
- `need = br->len + len`;
- `need > cap`;
- `new_cap ≥ need`;
- when `max_size > 0`, `new_cap ≤ max_size`.

They are not exit guarantees, and nothing is stored.

**Remaining obligations, outside M2d:**

| Line | Construct | Increment |
|---|---|---|
| 33–34 | `kl_realloc(br->alloc, br->data, br->cap, new_cap)` and its failure path | M3: allocator-instance reallocation, and the size relations it needs (`new_cap ≥ need > cap`) |
| 35–36 | `br->data = new_data; br->cap = new_cap;` | Ownership replacement of the child, and relational mutation (the extent relation re-established for `cap`) |
| 39 | `memcpy(br->data + br->len, data, len)` | M5: the byte source's readable extent, and the destination's `len ≤ cap − br->len` |
| 40 | `br->len += len` | Checked addition (the guard already discharges it), a compound store, and relational mutation (`len ≤ cap` re-established) |

## 7. The M2d / M3 boundary

| M2d (this increment) | Later |
|---|---|
| Unassigned declarations, reassignment, definite initialization | Relations re-established after member stores (relational mutation) |
| `× K` (checked) and `÷ K` (exact) for positive constants | Symbolic products and divisors, `%`, shifts, signed arithmetic |
| Equality substitution before elimination | — |
| Growth conditions as branch-local facts over immutable symbols | `kl_realloc` (M3), ownership replacement, `memcpy` (M5), dispatch |
