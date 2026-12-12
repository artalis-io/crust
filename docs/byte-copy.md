# Symbolic byte copy (M5)

Status: **implemented, qualification in progress (2026-12-11); uncommitted, for
review.** M5 implements decisions D-M5-1 to D-M5-3 of
[production/m5-assessment.md](production/m5-assessment.md):
- explicit source-specific byte-region premises;
- copies that would leave an initialization gap are refused;
- explicit source-specific non-overlap.

It adds one effect, `copy_bytes`, and three trusted caller premises. It adds no
memory-content model and no general byte-region calculus.

## 1. Premises (trusted, caller-side; declared per source)

Each is a separate graph header and a separate receipt row, with the contract
as provenance. None is a mechanically established fact about actual calls.

| Header | Premise |
|---|---|
| `source_region SRC LEN` | The byte-source formal `SRC` is a valid readable region of at least the value of the `size` formal `LEN`. Those bytes are initialized, and the region stays valid throughout the invocation. |
| `source_disjoint SRC` | The region does not overlap the receiver's record or its owned child, in any lifetime. |
| `source_unshared SRC` | No write to the region interferes during the invocation. |

**The scalar formal alone establishes nothing.**
- Without `source_region`, a copy from the source is refused statically.
- The source's only arithmetic content is the bound `N ≤ L`, through the
  length formal's own symbol.
- A zero-length copy still needs all three premises: pointer validity is
  never inferred from `N = 0`.

**Reallocation.** The premises are keyed to the formal, not to any allocation
lifetime, so they hold across a successful reallocation of the destination.
No source evidence refers to a retired lifetime.

## 2. The copy

`copy_bytes CHILD OFF N END SRC` is `memcpy(child + off, src, n)`. `END` is
the local holding the checked `off + n`, from a preceding `value_add` whose
representability is established.

**Store-level authority** (Lean `apply`; native `CR003`):
- an exclusive receiver;
- its premised child;
- live, either the entry child or an installed replacement;
- not lent.

No binding changes (`copyBytes_store`).

**Obligations** (Lean `copyObligations`; native `CR008`), entailed by the path
facts at the copy:
- the three source premises are declared, and no replacement is pending;
- `END = OFF + N`, in both directions;
- `N ≤ L`, the declared source length;
- `END ≤ cap`, the destination's capacity: a replacement's captured extent,
  or the entry child's extent member, to which the child must still be
  related;
- `OFF ≤ b` for every prefix bound `b` of the child's current lifetime, which
  must be nonempty, and for a replacement also its captured extent. Otherwise
  there would be a gap, and the copy is refused (D-M5-2).

The pending window also refuses a copy between a resize and its discharge,
because `copy_bytes` is not one of the window's allowed operations.

**Initialization effect.** After the copy, the first `END` bytes are
initialized:
- bytes below `OFF` were already initialized;
- `[OFF, END)` is now written.

The evidence stays the old list when `END` is entailed at most every old
bound, because that is stronger. Otherwise it becomes `[END]`. No maximum
operator is introduced, and no claim is made past `END` or past the
allocation's extent. Initialized means written, not equal to any particular
contents.

## 3. Formal guarantees

| Theorem | Statement |
|---|---|
| `copy_sound` | Under every valuation satisfying the copy point's premises: `END = OFF + N`, `N ≤ L`, `END ≤ cap` and `OFF ≤` every bound. The source premises are declared, no replacement is pending, and the evidence afterwards is the old list or `[END]`. |
| `copyObligations_parts`, `copyChecks_sound`, `copyCapacity_length`, `operandRow_length`, `dot_rowAdd`, `rowAdd_length` | The structure and arithmetic behind `copy_sound` |
| `copyBytes_store` | A copy changes no binding |
| `copyTransition_pending` | A copy changes only the prefix evidence |

The final relational and initialized-prefix exit obligations are M4's:
`prefix_sound`, `exitRelation_*_sound` and `exitObligations_declared`, over
the updated evidence.

**The copy's history step is kept apart.** The prefix update is applied in
`resourceTransition` through `copyTransition`, not in `executionHistory`.
Inside `executionHistory`, the definition would have referred to `pathEntails`
(`[propext, Quot.sound]`). The historical theorem
`typed_reads_preserve_history` states `executionHistory`, and it gained
`Quot.sound` in that first version. With the separate step its axioms are
restored, and `executionHistory` has exactly its M4 meaning.

**Statements changed** (against the M4 head): two.
- `observed_legacy_history` gains the hypothesis that the effect is not a
  copy, alongside its existing exclusions. It has no callers.
- `transition_history` (an M4-closure lemma) now states that a transition's
  history comes from `executionHistory` followed by `copyTransition`.

**Axioms.** Every public theorem from before M5 keeps exactly its previous
axioms. The 9 new theorems are constructive.

The `Effect` type's derived decidable equality needs a larger elaboration
budget (`set_option maxHeartbeats 1000000 in`). This affects elaboration time
only.

## 4. Source level

**Contract.** A `byte_source` input may declare all three premises:
`{"parameter": 1, "kind": "byte_source", "region": {"length": 2}, "disjoint": true, "unshared": true}`.
`length` must name a `size` input. Receipts list five separate trusted
premise rows, all with the contract as provenance:
1. region and extent;
2. initialization;
3. lifetime;
4. non-overlap;
5. non-interference.

**Lowering.**
- `memcpy(r->m + OFF, src, N);` lowers to the operand loads,
  `value_add END OFF N` (checked) and `copy_bytes CHILD OFF N END SRC`.
- Requirements:
  - the destination is the owned child's `char`/`signed char`/`unsigned char`
    pointer (C byte arithmetic; other pointee types scale and are refused);
  - `OFF` and `N` are size_t values;
  - the source is exactly the declared byte-source formal;
  - the result is discarded.
- The macOS fortified form `__builtin___memcpy_chk(dst, src, n,
  __builtin_object_size(dst, 0))` is admitted as the same copy. Its only
  other behaviour is an abort, which never returns.
- Every other shape is refused, including `memmove`, another destination, a
  non-formal source and a used result.

**Correspondence.** Both independent checkers bind the call to:
- the destination child, the offset, the length and the end;
- the source formal and the site;
- the `source_*` headers to the contract, exactly.

Their traces are identical. Python now carries a macro argument's expansion
line into nested operands, as native already did.

**Kernel serializer.** It prints `copy_bytes` and places the `source_*`
headers after the provider inputs they name. Without that, the kernel refused
the round-tripped graph. Semantics are unchanged.

**Source suite** (`platform/byte-copy`, Darwin: the SDK's `string.h`):
- 14 cases with identical verdicts from both routes, and 4 corruptions refused
  by both checkers with identical traces;
- concrete runs under ASan and the unsigned-overflow sanitizer, with the
  source buffer allocated at exactly `n` bytes and with reallocation success
  and injected failure;
- verified cases never wrap or fault, keep `len <= cap` and the maximum
  relation in memory, and hold exactly the expected bytes;
- the refused overflow, extent and length fixtures do fault concretely.

**Graph suite** (`contracts/byte-copy-graphs`): 18 graphs with identical
verdicts from the kernel and Lean.

## 5. Production: `buf_on_data` at Keel `ee63966`

The **complete, unmodified** function verifies through both routes:
`verified_with_trust` with Lean replay accepted, and `native_verified`. The
routes produce identical graphs, premises, guarantees and correspondence
records, and native and Lean agree on all 52 return states.

The receipt is `tests/ownership_adoption/keel/borrowed/ee63966dcffc/buf_on_data.receipt.json`,
under the contract `tests/ownership_adoption/keel/buf_on_data.json`.

**Trusted caller premises:**
- `kl_realloc` R1–R5, published allocator obligations bound in
  `kl_realloc.contract.ee63966.json` (R5: lines 22–24 and 135–136);
- the byte source's region, initialization, lifetime, non-overlap and
  non-interference;
- the entry premises E1–E10, including a live child, which is what Keel's
  factory guarantees.

These are premises about callers, not established facts about actual
callback invocations.

**Mechanically established:**
- every arithmetic operation without wrap;
- the reallocation's admission, the install and the re-relation;
- the copy's bounds, source length, authority and no gap;
- at every return: the receiver invariant, `len <= cap`,
  `max_size > 0 => len <= max_size`, and the first `len` bytes initialized.

**Controls,** each refused identically by both routes:
- without R5: a gap after the replacement;
- with a nullable child: the prefix is not established;
- without the region premise: the source formal is outside its admitted use;
- without `disjoint` or `unshared`: refused as outside the receiver's
  authority.

**Native performance:** 511 ms end to end, of which the kernel is 155 ms,
correspondence 40 ms and the compiler-identity step 270 ms.

The inventory (`docs/qualification.md`) records 8 production-function receipts
and 5 verified buffer-reader providers.

## 6. Fortified `memcpy` (review)

**The admitted expression.** With the configured macOS SDK, `memcpy(D, S, N)`
in `buf_on_data` expands to

```c
__builtin___memcpy_chk(br->data + br->len, data, len, __builtin_object_size(br->data + br->len, 0));
```

(seen in the frozen translation's preprocessed output and in Clang's AST).

Lowering and both independent correspondence checkers admit **exactly** this
form:
- the fourth operand is `__builtin_object_size` applied to an expression
  structurally identical to the destination `D`, with type `0`;
- in lowering, structural identity is Clang's canonical `Stmt::Profile`;
- in both checkers, it is the AST compared without node identities or
  locations, with referenced declarations compared by identity.

`D`, `S` and `N` are bound exactly as for plain `memcpy`: the destination
child, the offset, the byte-source formal and the length. Any other fortified
form is refused, including another queried expression, another type, or
another arity. The plain library `memcpy` is admitted too.

**Normal return.** `__builtin___memcpy_chk(D, S, N, B)` returns normally
exactly when it performs `memcpy(D, S, N)`. Otherwise it aborts and never
returns. Clang never evaluates `__builtin_object_size`'s operand, so it has
no effect.

**Scope of the guarantees.** Every M3–M5 guarantee concerns **normal
returns**: the exit obligations are checked at `return` statements. A
fortified-check abort is **outside the guarantee**: it is neither modelled nor
excluded.

No absence of abnormal termination is claimed. In particular, the obligation
`OFF + N ≤ cap` does not establish `N ≤ __builtin_object_size(D, 0)`, whose
value is compiler-determined. For a heap allocation it is commonly unknown,
in which case the check never aborts. That is not claimed either.

**Controls** (`platform/byte-copy`):
- the plain `memcpy` (the fortifying macro undefined): verified;
- `__builtin_object_size` of another expression: refused (unsupported);
- type 1: refused (unsupported);
- every other fixture's `memcpy` is the exact fortified form, and those are
  verified.

## 7. Changed statements, serialization and qualification record

**Changed statements** (M5 against the M4 head):

1. `observed_legacy_history`: one more hypothesis, `∀ c o n d x, op ≠ .copyBytes c o n d x`.
   Its conclusion (the history is `afterEffect`) is unchanged for every other
   effect. It has no callers, so no historical guarantee depends on it.
2. `transition_history` (M4 closure):
   - It previously stated `executionHistory p f e = some h`.
   - It now states `∃ w, executionHistory p f e = some w ∧ copyTransition p f e w = some h`.
   - For every non-copy effect, `copyTransition` is `some w`, so the two are
     equivalent there: the historical semantics of non-copy effects are
     unchanged.
   - Its only users, `resource_pending` and `resource_idle`, keep their
     statements.

The heartbeat adjustment (`set_option maxHeartbeats 1000000 in` for `Effect`)
affects elaboration only. No definition or proof term depends on it.

**Graph serialization.** The kernel prints `copy_bytes CHILD OFF N END SRC`,
and prints the `source_*` premise headers after the `provider_input` headers
they name. A serialized graph therefore re-reads with:
- every premise;
- every operation;
- the line numbers that correspondence binds.

The production `buf_on_data` graph round-trips: `crust verify` re-reads it
before the kernel. Kernel semantics are unchanged.

**Qualification record:**
- **First M5 release regression: 103/105.** `formal/differential-resource_cfg`
  and `contracts/function-effects` failed, because the generated proof template
  (`function_proof.py`) lacked `copyTransition` in its simplification set.
  Corrected; both requalified (2/2).
- **The release build directory was found damaged** (`CMakeCache.txt` and
  `crust-contracts` missing). It was reconfigured and rebuilt with the same
  LLVM 22.1.8 configuration. The cause is not established.
- **Second M5 release regression: 105/105.** Pins clean, snapshot manifest
  identical.
- **The fortified-form tightening** (lowering and both checkers; three new
  controls) was requalified separately over every contracts check and both
  Keel production checks.

**Hosted qualification record.** The first hosted run of the M5 commits
(48949372639) failed its `formal` job. The runner exits with status 2 when a
selected check is blocked, and the source suite was registered as a
`self-contained` check restricted to Darwin, so it was blocked on Linux. Its
85 other checks passed, with 0 failed.

The suite is now registered in the `platform` tier as `platform/byte-copy`,
like the other Darwin-only properties. Its command and content are unchanged.
