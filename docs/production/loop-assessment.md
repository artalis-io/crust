# Inductive loop verification: read-only architectural assessment

Status: assessment only. No loop semantics is implemented. Baseline: verifier `e573b58`, benchmark `keel-http-response-52`.

## 1. Where loops stop today

| Layer | Present behaviour | Evidence |
|---|---|---|
| Lowering (provider route) | `while` is admitted only on a plain int parameter (`condition requires a plain int parameter`). The provider path facts assume forward edges ("every edge points forward") | `src/frontend/lowering.hpp` around 4513 and 4531 |
| Provider verifier (Lean and native) | `checkOutcomes` explores a finite tree: every path to a return, under fuel `blocks.length + 1`. A back edge would exhaust the fuel and be refused. That is sound, but no loop can be verified | `ResourceCFG.lean` `checkOutcomes`; CLI `invocation` |
| Older ownership route | a worklist over a finite set of valuations converges on cyclic graphs ("Convergence does not imply program termination") | `src/kernel/SEMANTICS.md`. That route carries no path facts, no histories and no record or child state, so it does not cover provider loops |
| Special case | `kl_http_multipart_next` is verified by a closed, single-function induction rule (`docs/m12-loop.md`). It does not generalize | `src/production/loop12.ir` |

## 2. Recommended design: an invariant-cut loop as a local borrowed provider

**Partial correctness for any number of iterations; no unrolling; termination kept separate.** The design maps a loop onto machinery the provider route already has:

| Loop concept | Reused machinery |
|---|---|
| Explicit loop invariant | a contract clause at the loop's source position. It uses the existing vocabulary: entry scalars (E8), relations (E9) over the loop-carried members, the owned child "current" (installed and related, M3), the initialized prefix (E10 and M4). No new premise class |
| Entry establishment | at the head, the incoming frame must **entail** the invariant. The checks are those of the existing exit obligations (M4: exit relations over current member symbols, entailed by path facts; `borrowHoldsReplacing` for the child), with no pending replacement and no outstanding loan |
| The head state | a **havoc** frame. Each loop-carried member gets a fresh symbol with the invariant's rows, as `freshBindings` and `dispatchStoresWith` already do for applied summaries. The child gets a fresh current lifetime, installed and related to the root. Its prefix bounds are the invariant's. The root's identity is kept |
| Back-edge preservation | the body path that reaches the back edge must entail the invariant again: the same check as entry, then the path ends there |
| Mutable scalar facts | loop-carried members are exactly the havoc'd ones. Every other member keeps its symbol (`OutcomeClass.unchanged`) |
| Resource lifetime across iterations | the child's outcome per iteration is `preserve` or `replace` (the existing `ChildOutcome`). The havoc'd child is "current", so iteration count never matters |
| Successful and failed reallocation | unchanged M3 semantics inside the body. A failed `kl_realloc` in a later iteration is an early return from a havoc'd head state. It is judged by `borrowHoldsReplacing` against the **current** child, which yields exactly the corrected `hdr_append` failure clause (§4) |
| Initialized prefix | carried by the invariant. R5 and the M4 discharge re-establish it across a resize |
| Early returns | ordinary returns from body blocks, checked against the function's exit obligations: the existing return check, run from the havoc'd state |
| Loop exit | the head's negated condition continues on the forward graph |
| Source correspondence | both checkers must match `while (cond) body`: the head block is the condition (lowered by the existing `branchOn` path facts), the back edge targets the head, and the invariant clause is bound to that statement. This is a new correspondence obligation in both checkers |
| Native and Lean | both need the head entailment and the havoc. The native kernel ports the Lean definitions, as M1.2 did |

**Formal soundness (the dominant cost).**
- **Executable semantics changes.** New definitions are needed: the head check, the havoc frame, and a cut exploration (`checkOutcomesLoop`, which ends a path at a back edge once preservation is checked). That is **new executable semantics** and needs review.
- **Required theorem.** If the cut exploration accepts, every execution with any number of iterations satisfies the existing exit obligations at each normal return. The proof is by induction on the iteration count, with a **frame refinement**: every concrete head frame satisfying the invariant is an instance of the havoc frame under a substitution of its fresh symbols.
- **What it rests on.** It needs a symbol-substitution stability lemma for the provider transitions over path facts.
- **What can be reused.** The M1/M1.2 summary-application proofs (`dispatchHistory_frame` and related) already show that applying fresh-symbol outcome classes is sound. The loop rule is the same pattern, applied to the program's own body.
- **Termination** is not claimed, consistent with the existing statements.

**Rejected alternative: bounded unrolling.** It verifies only up to k iterations, does not meet the arbitrary-iteration requirement, and grows the graph exponentially with nested branches.

## 3. Targets

| Target | What it isolates | Needs beyond loops |
|---|---|---|
| **L0** (synthetic): a scalar-only member loop on an embedded-interface record, e.g. `while (r->lim < r->len) { if (r->lim > SIZE_MAX / 2) return -1; r->lim *= 2; }` | head entailment, havoc, back edge, checked arithmetic; no resource change | nothing |
| **L1** (synthetic): the `hdr_append` growth loop on an embedded-interface record (`buf_on_data` written with a `while`) | resize inside the loop, current child, prefix across iterations, early failure return | nothing (embedded designation) |
| **P1** (production): `hdr_append`, against its **corrected** property (`corrections.json`) | the first meaningful resource verification on `keel-http-response-52` | DC1 |
| **P2** (production, second): `comp_tlsq_grow_cap` (Keel `completion_http_server.c:297`, `while (ncap < need) ncap *= 2;`) | a pure scalar loop whose overflow safety rests on its callers' bound | a pure scalar contract form (part of C6) and a declared caller premise |

**Is there a smaller production function that needs loops but no new signature or allocation capability?** A bounded survey of Keel's `src/` (functions of at most 25 lines containing a loop) found none. Every candidate also needs one of:
- direct records;
- pure or transport forms;
- linked-list traversal through pointer members;
- atomics;
- external calls.

`hdr_append` itself needs only DC1 plus loops. Its signature (receiver, byte source, size) and its single owned child already fit. So it is the minimal meaningful production target. That is evidence for the order below; it is not an assumption that DC1/DC2 alone will produce meaningful verification. They will not (`dc1-formal-gate.md` §6).

## 4. `hdr_append` against its corrected property

The corrected clauses, and the rule that discharges each:

| Corrected clause | Discharged by |
|---|---|
| On every return, the child is the unique live allocation of `res->alloc` with extent `hdr_cap`, and `hdr_len <= hdr_cap` | `borrowHoldsReplacing` and the exit relation, at each return from the havoc'd head |
| The first `hdr_len` bytes hold their entry contents | the invariant's prefix bound, R5 across resizes, and the M4 discharge |
| On success, `hdr_len` grows by `len` and the appended bytes come from `data` | the M5 checked copy after the loop exit, with `hdr_len + len <= hdr_cap` from the negated head condition |
| On failure, `hdr_len` is unchanged and `hdr_cap` is at least its entry value | the invariant: `hdr_len` unchanged (not loop-carried), and `hdr_cap ≥ entry hdr_cap` (a relation to the entry symbol) |

**Invariant for P1:** `hdr_len = hdr_len₀`, `hdr_len <= hdr_cap`, `hdr_cap ≥ hdr_cap₀`, `hdr_cap > 0`; the child is current from `res->alloc` with extent `hdr_cap`; prefix ≥ `hdr_len`.

## 5. Revised production adoption priorities

1. **DC1 and DC2: direct-container designation and `const` receivers.** The formal gate passed. Expected yield: admission movement and at most trivial verification. Child release by member is deferred, per the gate's limits.
2. **Inductive loop reasoning (this assessment).** First L0 and L1, then P1 (`hdr_append`, corrected property), which would be the first meaningful resource verification on the benchmark.
3. **Wider provider signatures** (C3).
4. **Pointer and array parameter admission** (C4 and C5).
5. **Multiple owned fields** (C8). This is needed for `reset`, `free` and `body_copy`.
6. **Pure and transport contract forms** (C6 and C7). A small pure-scalar subset could be pulled forward to enable P2, if review wants a second loop target.

Advanced dispatch, destroy dispatch and connection-lifecycle extensions remain deferred. Every step is measured on the unchanged 52-function benchmark, with admission progress, original-property verification, corrected-property verification and partial results reported separately.
