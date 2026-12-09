# Record-provider signatures (M2a)

Status: **implemented and qualified locally (2026-12-08); uncommitted, for
review.** The first of the three M2 increments
([production/buf-on-data-m2-assessment.md](production/buf-on-data-m2-assessment.md)).
This is a general extension of the record-provider contract, consumed and
borrowed alike. It adds no arithmetic, memory access or trusted primitive, and
names no library.

## 1. The contract form

A record provider's contract (the consumed-record or borrowed-receiver form)
may add:

```json
"inputs": [{"parameter": 1, "kind": "byte_source"}, {"parameter": 2, "kind": "size"}],
"result": {"scalar": true}
```

- **Formals.** `inputs` lists the formals after the receiver, in signature
  order (ordinals 1, 2, …), each exactly `{parameter, kind}`.
  - `size`: a formal of type `size_t`.
  - `byte_source`: a pointer to const bytes (`const char *`,
    `const unsigned char *`, `const signed char *` or `const void *`).
- **Result.** `{"scalar": true}` declares an `int` result. `{"void": true}`
  is unchanged.
- **Anything else is refused** (`unsupported … entry contract`): another key
  on an input (for example `readable`), another kind, out-of-order or missing
  ordinals, an empty list, a permission on a further formal, or `inputs`
  outside a record provider.
- **Normalized form.** The normalized parameter records `inputs` and
  `result: "scalar"` only when present, in both normalizers, so every
  existing contract normalizes exactly as before.

### Scalars, pointers, resources and regions stay distinct

**A declared formal binds nothing:**

- no slot, value, resource or region;
- in particular, a byte source carries **no** ownership, initialization,
  accessible extent, non-aliasing or length.

**A declared formal may only be discarded** (`(void)len;`). Since M2c a
`size` formal may also be a `size_t` operand of comparisons and checked
arithmetic ([checked-arithmetic.md](checked-arithmetic.md)); a byte source
stays discard-only. Any other use
(a comparison, a read through it, a release, an installation, an assignment)
is refused at its first occurrence: `provider formal NAME outside its admitted
use (line N)`. Guarantees about these formals would have to come from explicit
contract premises checked independently, and this increment adds none.

The receipt states each formal as an explicit non-assumption:

```
F.data=crust.provider.byte_source: any pointer value; no ownership, initialization,
  accessible extent, non-aliasing or length is assumed; not used, except discarded
F.len=crust.provider.size: any size_t value; no bound is assumed; not used, except discarded
```

## 2. Correspondence with the declaration

Lowering, and both correspondence checkers independently, check the
declaration against the contract:

| Property | Refusal |
|---|---|
| Formal count: the receiver plus exactly the declared formals | `provider signature differs from its contract` (lowering), `provider declaration differs from its consumed-record contract` (correspondence) |
| Result: `void` or `int`, as declared | the same |
| Receiver identity: formal 0 is the container's first member, unqualified, as in M1 | `consumed receiver is not an unqualified record pointer`, and the existing E2 checks |
| Each formal's type, in order | `provider formal type differs from its contract` |
| Every use of a declared formal is a discard | `provider formal NAME outside its admitted use (line N)` |
| The graph's `provider_input` headers equal the contract's formals | `unexpected graph prerequisites` |
| Each returned literal equals the source's, on each path | `returned result differs` |

Both correspondence checkers produce identical traces. The new obligations are
evaluated only for a contract with formals or an `int` result, so existing
traces are unchanged.

## 3. Results and the receiver invariant

- **Results are integer literals.** An `int` result is an integer literal,
  possibly negated, within `int`, at every return. Lowering refuses anything
  else (`record provider returns only integer literals`). Both engines refuse a
  computed result in a record provider:
  - native `checkInstructionForms`: `record provider result other than an
    integer literal`, `… outside its int type`;
  - Lean `entryComposes`.
- **A reachable return without a result is rejected** by the existing scalar
  return check (`CR008 missing scalar result`; Lean rejects).
- **The receiver invariant is independent of the value.**
  - A borrowed provider's exit check (`borrowedReturn` / `borrowHolds`) runs
    at every return, whatever it returns.
  - A consumed provider's discharge check (the `CR004` scan / `f.store.all
    vacant`) does too.
  - A return giving back a dangling child is rejected (`CR007`) whether it
    returns 1 or 0.
- **Authority is unchanged.** The shared and exclusive operation lists of
  [borrowed-receivers.md](borrowed-receivers.md) §2 apply as before.

## 4. Formal model

`formal/lean/ResourceCFG.lean` adds:

- `Program.providerInputs`, decoded from `provider_input` headers in order;
- in `entryComposes`, the literal-only result form;
- two invocation checks over the existing `.scalar` return kind, with their
  soundness theorems. The existing void checks and their theorems are
  unchanged.

```lean
def borrowedScalarProviderInvocation (p : Program) :=
  checkOutcomes .scalar p [] (fun f _ => borrowHolds p f)
theorem borrowedScalarProviderInvocation_sound (ok : borrowedScalarProviderInvocation p fuel q = true) :
    OutcomePath .scalar p [] (fun _ => True) (fun f _ => borrowHolds p f = true) q

def safeScalarProviderInvocation (p : Program) := checkOutcomes .scalar p [] (fun f _ => f.store.all vacant)
theorem safeScalarProviderInvocation_sound (ok : safeScalarProviderInvocation p fuel q = true) :
    OutcomePath .scalar p [] (fun _ => True) (fun f _ => f.store.all vacant = true) q
```

The exit predicate ignores the returned evidence: it holds at every return
whatever the value. No new axioms: `propext` and `Quot.sound`, as for
`checkOutcomes_sound`.

## 5. Qualification

### `contracts/provider-signatures-graphs` (18 graphs)

Native kernel and Lean verdicts agree on all 18. For the 8 borrowed graphs that
are not refused, the return states agree (`borrow-exits`).

| Cases | Result |
|---|---|
| Formals declared, results 0 and −1; one `size` formal with a void result; two returns with different results; exclusive child emptied with result 1, else 0; consumed provider with result 0; the existing one-formal void form | accepted |
| Result 1 with the child released and the member dangling | `CR007` |
| Consumed provider not releasing its record | `CR004` |
| A reachable return without a result | `CR008` |
| A computed result; a result outside `int`; a void provider returning a value; formals out of order; an unknown kind; a formal outside a record provider; a shared store; an exclusive record release | unsupported |

### `contracts/provider-signatures` (26 cases, 2 existing providers, 6 corruptions)

Every case runs through both routes, which agree on the status and the refusal.
The verified cases also require:

- identical graphs, premises, guarantees and correspondence records;
- Lean replay accepted;
- a native AddressSanitizer run (child live, and null) checking:
  - the result is one of the source's literals;
  - the caller's record is intact (every byte, for shared);
  - for consumed, nothing leaks.

| Group | Result |
|---|---|
| Byte source and size discarded; one `size` formal with void; formals never mentioned; two results; exclusive child emptied with a status; consumed with a status | verified, both routes |
| Result 1 with the member dangling | rejected `CR007` |
| Exclusive record release; shared store | unsupported (authority) |
| Size compared; read through the byte source; byte source released; byte source installed as the child | unsupported: `provider formal … outside its admitted use` |
| Non-literal result | unsupported |
| `int` size; non-const byte source; formals in the other order; receiver not first; an undeclared formal; a declared formal missing; `int` declared void; void declared `int` | unsupported, with the precise reason |
| Byte source declared `readable` for the size; as an owned region; given a shared permission; formals declared out of order | refused at the contract |
| Existing one-formal void providers (`pool_on_complete`, `pool_clear_child`) | verified, with graphs identical to their `8f11583` receipts |

Corruptions refused by **both** correspondence checkers, with identical traces,
after both engines accept the corrupted graph:

- a result changed in the graph (positive, and negative);
- a formal dropped from the graph;
- formal kinds swapped in contract **and** graph;
- a formal dropped from contract **and** graph;
- the `int` result declared void in contract **and** graph.

## 6. Production assessment: `buf_on_data`

Under an exclusive borrowed contract with the M2a signature (byte source,
size, `int` result), both routes admit the declaration and refuse the body
identically, at its first use of a declared formal:

```
CR851: provider formal len outside its admitted use (line 11) on buf_on_data
```

Line 11 is `if (br->max_size > 0 && len > br->max_size - br->len)`, which
needs M2b (entry values of `max_size` and `len`) and M2c (comparison and
checked subtraction). Signature admission is **not** production verification
and discharges no obligation. The inventory is unchanged.

## 7. A correspondence parity correction found during qualification

**What was found.** The first M2a release run failed
`platform/native-correspondence-interfaces` on one generated mutation: a
BitNet allocator-instance caller's graph truncated to its first few bytes.

**Why it appeared now.** The mutation stream is seeded, but its keyword
pool is read from `ResourceCFG.lean`. The new `provider_input` keyword
changed the stream, so that truncation was exercised for the first time.

**The divergence predates M2a** (reproduced with `8f11583`'s checker).
Both checkers refused such a graph, with different reasons:

- The Python reference evaluates `headers[1][2]` unconditionally, so a graph
  with fewer than two header lines is `structural` there.
- The native checker treated only a short second line as structural.

**The correction** (native only, to match the reference):
`if (headers.size() < 2 || headers[1].size() < 3) structural();`. All 547
truncations of that graph now produce identical traces. No verdict changes:
both checkers refused these graphs before and after.
