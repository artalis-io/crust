# Proposal: direct-container record contracts (DC1) and const receivers (DC2)

Status: **proposal for review, read-only.** Nothing is implemented. The verifier baseline stays `e573b58`, frozen. The evidence for this proposal is benchmark `keel-http-response-52` (registration `2219098`, results `8cf98d9`).

## 1. Objective and boundaries

**Objective.** Admit an ordinary C record pointer `T *res` as a *borrowed* receiver whose record is `T` itself, without requiring an embedded first-member interface at offset 0.

**In scope:**
- **DC1:** direct designation for borrowed receivers, exclusive or shared, through a non-`const` `T *`.
- **DC2:** a `const T *` receiver, admitted only as a **shared** loan.

**Out of scope, and refused:**
- general container-of reasoning;
- direct designation for *consumed* records, whose release presupposes a whole allocation;
- direct designation together with an interface or dispatch (L3b/L3c), direct calls (M1, M1.2), access paths (L3d) or entry conditions (S1-C);
- loops whose conditions read members (section 6);
- more than one owned child;
- wider signatures (C3), pointer-argument and array admission (C4, C5).

**Unchanged:**
- the embedded-interface designation, byte for byte: every existing contract, receipt, premise text and graph;
- the Lean executable semantics (`ResourceCFG.lean` definitions) and the native kernel.

## 2. Where embedded designation is enforced today

| Layer | Location | Check |
|---|---|---|
| Contract normalizer (reference) | `src/contracts/function_effects.py` `normalize` | `container, first_member, descriptor, owned, extent` all present; the last four distinct |
| Contract normalizer (native) | `src/frontend/native_route.cpp` `normalize` | the same, ported |
| Configured binder (both routes) | `src/frontend/lowering.hpp` consumed/borrowed entry (around line 1012) | E2: `*record->field_begin() == firstMember`, offset 0, unqualified, and its record equals the receiver formal's pointee (`consumed receiver is not the container's first member`); the receiver is an unqualified record pointer |
| Reference correspondence | `src/contracts/allocator_correspondence.py` (around 650–663) | `formal is not the container's first member at offset 0`: the formal's type equals the first member's type plus ` *` |
| Native correspondence | `src/frontend/native_route.cpp` and the correspondence port | the same requirement |
| Premise text | `lowering.hpp` (around 2474); `src/contracts/entry_premises.py` (E2) | `E2 first_member=…`; *self equals &R->base … the downcast pointer designates one resource R* |
| Lean model | `EntryRecord` (`ResourceCFG.lean`:666) | **no first-member field.** The model sees only the root slot `e.root`. The projection is a source-correspondence fact, not a model fact |

The last row is why DC1 needs no change to the executable semantics: embedded versus direct designation is invisible to the model. The model does, however, carry one fact about the root that becomes false for typical direct records (section 4).

## 3. Exact definitions

**Contract (both normalizers).** The `entry` object gains an optional key `"designation"`, with value `"embedded"` (the default when absent: exactly today's behaviour) or `"direct"`.

| Designation | Required keys | Receiver formal | Permission |
|---|---|---|---|
| `embedded` (unchanged) | `container, first_member, alignment, descriptor, owned, nullable, extent` | `F *` where `F` is the type of `container.first_member` at offset 0 | `owned` + `consume`, or `shared`/`exclusive` |
| `direct` (DC1) | `container, alignment, descriptor, owned, nullable, extent`. `first_member` must be **absent**. `descriptor, owned, extent` distinct | `T *`, unqualified, where `T` is exactly `container` (canonical type equality, through a typedef or tag) | `shared` or `exclusive` only; `owned`/`consume` refused |
| `direct` with a `const` receiver (DC2) | as `direct` | `const T *`, with the qualifier on the pointee only | `shared` only; `exclusive` refused |

Also refused with `direct`:
- `interface`, `calls`, `path`, `accesses`, `imports`, `condition` and `values` (scope boundary; each a separate future question);
- a receiver formal cast to any other type, its address taken, or the receiver stored, passed or returned (a new admitted-use rule for the receiver, the counterpart of the existing provider-formal use rule).

The scalar, relation, exit-relation, initialized-prefix and `inputs` keys are unchanged.

**Binder.** A direct entry resolves the container exactly as today. The E2 check is replaced by: the receiver formal's pointee, canonically and with qualifiers removed, is the container's record, and the qualifier is empty (DC1) or exactly `const` (DC2, shared only). The member checks (descriptor, owned, extent, scalars, relations) are unchanged.

## 4. Trusted premises

The premise structure is unchanged except for E1, E2 and E4, which get **direct variants**. Their keys are distinct, so existing receipts are unaffected:

| Premise | Embedded (unchanged) | Direct (DC1/DC2) |
|---|---|---|
| E1 | R is a live allocation holding exactly one complete record; *the record is the whole allocation*, captured extent `sizeof`, base aligned | **E1d:** `res` designates storage holding one complete `T` object, live for the whole call, aligned to `alignment`. **No allocation identity, allocator or whole-allocation claim is made for R**: R may be embedded in another object, static, or on the stack |
| E2 | self equals `&R->base` (first member, offset 0); the downcast designates R | **E2d:** `res` is non-null (unless `nullable`) and is R; no projection and no cast |
| E3 | loan, shared or exclusive | unchanged. For DC2 the mode is `shared` |
| E4 | `R->alloc` designates instance I; *R and its child were captured from I* | **E4d:** `R->alloc` designates instance I, stable for the call; *R's child was captured from I*. Nothing is said about R's own allocation |
| E5–E10 | owned child, extent, permissions, scalars, relations, initialized prefix | unchanged |
| non-interference | "no external interference with tracked allocations" | unchanged, and still explicit. For DC2 it is **not** derived from `const` |

**DC2 and `const`.** `const` is used only as an admission check: a `const T *` receiver must be a shared loan. It is never a premise:
- No ownership is inferred from it.
- No deep immutability is inferred. The owned child's bytes and `R->alloc`'s target are not made immutable by a `const T *`.
- No absence of interference is inferred. Another agent may hold a non-`const` alias. Exclusion of that remains the explicit E3/E7 and non-interference premises.

A shared loan already admits only member loads, pointer tests, descriptor loads, scalar literals and shared sub-loans (`borrowed-receivers.md` §2). `const` adds no authority and removes none.

**Burden.** DC1 introduces no new premise class: E1d, E2d and E4d are variants of existing classes with strictly weaker claims about R. A direct receipt therefore carries the same count of entry premises as the embedded receipt for the same body.

## 5. Formal layer: affected theorem statements

**The issue.** The model's initial frame binds the root as an allocation of the entry instance: `record.set e.root (.bytes (some e.inst) e.key 0)`, with history evidence `entryRoot e layout = ⟨.incoming e.root, …, some ⟨e.inst, layout.bytes, some e.alignment⟩⟩` (`ResourceCFG.lean`:4490 and 11755–11759). E1d deliberately does not premise this. So DC1 needs a theorem that the root's allocation evidence cannot be observed in the admitted programs. Without one, a direct receipt would silently rely on the embedded E1.

Where the root's allocator or extent evidence appears in executable checks:

| Use | Reached by DC1 programs? |
|---|---|
| `receiverReady` (`a == e.inst`, evidence equality), at dispatch points only | no: interface and dispatch are refused with `direct` |
| `checkedRoot` (`allocation.allocator == allocator`, extent, alignment), on the `localStorage` route only | no: not a record-provider route |
| `exportRoot`, the factory route | no |
| the return check's "given back in entry lifetime": `live.evidence = (entryRoot e layout).evidence` (theorems around 12501–12627) | yes, but it compares the root with its own entry evidence, which is preserved under any consistent substitution |
| the child's instance (`borrowChildCurrent`: `i == e.inst`; replacement bytes `some e.inst`; the pending resize record) | yes, but these concern the **child's** instance. E4d still premises that the child comes from I |

**New theorems** (statements; the executable definitions and every existing theorem statement stay unchanged):
1. `borrow_root_rebase_step`. Let `p.borrowShape`, `p.entryRecord = some e`, `p.entryInterface = none`, no direct or nullable targets, no path and no `localStorage`. Then for every instruction `i` and frame `f`: `stepInstr p (rebase a k n f) i = (stepInstr p f i).map (rebase a k n)`. Here `rebase a k n` replaces the root's store binding `.bytes (some e.inst) e.key _` with `.bytes (some a) k n`, and its live evidence with allocator `a` and extent `n`, consistently. Alignment is kept (E1d keeps it).
2. `borrow_root_rebase_returns`. Under the same hypotheses, the normal-return obligation (the lent record given back with E1d, E4d and E5–E6 re-established, exit relations, initialized prefix) holds for `rebase a k n f` if and only if it holds for `f`.
3. `borrow_direct_sound`, the corollary. If `verify p = some ()` under those hypotheses, every guarantee of the existing borrowed-receiver theorems (`verified_path_tree`, `ownership_actual_machine_edge`, the exit-relation and prefix theorems) holds for runs whose root has **arbitrary** allocation evidence, with E1d in place of E1.

**Feasibility is not established.** Before any implementation, I propose a **one-day N0-style formal gate**: prove theorems 1 and 2 over the unchanged definitions, or report exactly which transition observes the root's evidence. If one does, DC1 stops and returns for review. The alternative is a fresh, never-designated instance for the root, which would change `EntryRecord` and therefore the executable semantics. That is not proposed.

## 6. First production target: `hdr_append` against `buf_on_data`

Similar source shape does not establish equivalent requirements. Operation by operation:

| `hdr_append` operation | `buf_on_data` counterpart | Capability | Status |
|---|---|---|---|
| receiver `KlHttpResponse *res` (direct; the response is embedded in `KlHttpConn`, an HTTP/2 stream or the stack) | `KlHttpBodyReader *self` + downcast (embedded; `KlHttpBufReader` is its own allocation) | designation, E1/E2/E4 | **missing: DC1** (with E1d, since R is not a whole allocation) |
| `if (len > SIZE_MAX - res->hdr_len) return -1;` | the identical guard | path facts, checked subtraction | reusable unchanged |
| `while (res->hdr_len + len > res->hdr_cap) { … }` | a single `if (len > br->cap - br->len) { … }` | a loop whose condition reads members, with a resize in the body | **missing.** The provider lowerer admits `while` only on a plain int parameter (`condition requires a plain int parameter`, `lowering.hpp`:4531); provider path facts assume forward edges ("every edge points forward", :4513). An inductive loop-fact capability is **new semantics**: a declared invariant such as `hdr_len <= hdr_cap ∧ hdr_cap > 0 ∧ child live from I ∧ prefix ≥ hdr_len`, checked at entry and preserved by the body |
| `if (res->hdr_cap > SIZE_MAX / 2) return -1;` | `if (br->cap > SIZE_MAX / 2)` (selects the new capacity) | constant division in a guard | reusable unchanged |
| `new_cap = res->hdr_cap * 2` | `br->cap * 2` | M2d `valueScale` | reusable unchanged (inside the loop, it needs the loop facts) |
| `kl_realloc(res->alloc, res->hdr_buf, res->hdr_cap, new_cap)` | the same call | allocator resize R1–R5 | reusable unchanged; the positive request needs `hdr_cap > 0` as a loop invariant |
| `if (!new_buf) return -1;` | the same | R1, failure preserving | reusable, **but see the erratum below** |
| `res->hdr_buf = new_buf; res->hdr_cap = new_cap;` | `br->data = …; br->cap = …` | install the replacement; relate the extent | reusable unchanged |
| `memcpy(res->hdr_buf + res->hdr_len, data, len)` | the same form | M5 checked copy extending the prefix | reusable; it needs `hdr_len + len <= hdr_cap` from the **negated loop condition** at loop exit (requires the loop capability) |
| `res->hdr_len += len` | `br->len += len` | a size_t member store with a checked addition | reusable unchanged |
| no `max_size` | the `max_size` relation | — | `hdr_append`'s contract simply omits it |
| `KlHttpResponse` layout: about 35 members (including the embedded `KlDrain`, function pointers, `uint64_t`, `KlTls *`) | `KlHttpBufReader`: 6 members | record layout correspondence | **unverified.** The layout model's handling of unaccessed members of this record must be checked in the gate (`unmodeledMembers` exists; its coverage for this record is not established) |

**Registration erratum (the registration itself is unchanged).** `hdr_append`'s registered property says "on failure (-1) the original allocation, `hdr_len` and `hdr_cap` are preserved". **The source does not satisfy this.** If the loop's second or a later iteration fails (`hdr_cap > SIZE_MAX / 2`, or `kl_realloc` returns null), the function returns -1 after an earlier iteration has already replaced `hdr_buf` and doubled `hdr_cap`. The strongest true failure clause is: *on failure the record still owns exactly one live allocation of `res->alloc`, recorded as (`hdr_buf`, `hdr_cap`), with `hdr_len` unchanged and `hdr_len <= hdr_cap`.* Under the benchmark rules the registered property is not weakened. Any future verification of `hdr_append` against the true clause is reported as a **partial** result, never as V-R. A corrected, source-supported property is registered separately in `tests/ownership_adoption/generality/corrections.json` and measured as its own track. The original benchmark and denominator are unchanged. This is the only R-category property I found to be stronger than its source (the other five were rechecked against the source).

**Conclusion for the target.** DC1 is necessary but not sufficient for `hdr_append`. Verifying it needs DC1, a loop-fact capability (new semantics, separately reviewed), and the layout check. Even then, the result is partial against the registration.

## 7. Correspondence requirements (both checkers, independently)

1. The receiver formal's declared type is exactly `container *` (DC1) or `const container *` (DC2): canonical record identity from Clang, not spelling.
2. There is no explicit or implicit cast of the receiver to another pointer type. Its address is not taken. It is not stored, returned or passed, except as the receiver of a member access.
3. The container is a complete struct with the configured layout. The descriptor, owned and extent members resolve to declared fields with the existing type checks.
4. For DC2, there is no cast removing `const` from the receiver or from any member access through it.
5. The premise keys emitted (E1d, E2d, E4d) are the direct variants, and both checkers derive them from the contract independently.
6. A `direct` contract with any out-of-scope key is refused by both normalizers before lowering.

## 8. Qualification controls (permanent)

**Regression (must be byte-identical):** every existing embedded receipt:
- `buf_on_data`, `buf_on_complete`, `buf_on_error`;
- the consumed `buf_destroy`;
- S2, S4, S1 A and B;
- the combined S1 receipt;
- every factory and closure receipt.

Also: the full release inventory (123), and an unchanged formal audit (no new axioms).

**Positive (synthetic, in-repository):**
- a direct exclusive append without a loop: the `buf_on_data` body on a directly passed record;
- a direct shared reader;
- a DC2 `const` shared reader;
- each verified by both routes with Lean, and receipts carrying E1d, E2d and E4d.

**Negative (each refused by both routes, for its intended reason):**
- `direct` with `first_member` present;
- `direct` with a `consume`/`owned` permission;
- `direct` with `interface`, `calls` or `path`;
- the receiver formal of a different record type than `container`;
- the receiver cast to another record (container-of attempt);
- the receiver's address taken or the receiver stored;
- a `const` receiver with `exclusive`;
- `const` cast away and then written;
- a write through a `shared` direct receiver;
- release of R through a direct receiver;
- release of the child under `shared`;
- the embedded contract applied to a direct body;
- a direct contract applied to an embedded body.

**Formal:**
- theorems 1–3 kernel-checked, with no new axioms;
- non-vacuity: a concrete rebased frame (root evidence from an allocator different from I) reaches a normal return accepted by the return check.

**Benchmark:** re-run `keel-http-response-52` unchanged and append a history entry (levels as in `tests/ownership_adoption/generality/README.md`).

## 9. Expected benchmark movement (prediction, to be measured, not claimed)

| Level | e573b58 | Expected after DC1 | after DC1 + DC2 |
|---|---|---|---|
| receiver admission | 0 | 29 (B1 functions without a `const` receiver) | 36 |
| signature admission | 0 | ≤ 10: the 9 whose next established gate was the receiver itself, plus `hdr_append`. The 19 with B3, B4 or B6 as their next gate stay refused | ≤ 17: adds the 7 whose next gate was the `const` receiver |
| lowering | 0 | few: loops, external and function-pointer calls, and unverified callees refuse most | few |
| registered property | 0 | expected **0 V-R**. Candidates for **V-T**: only `stream_begun` (DC2), plus `stream_open` and `stream_can_begin` (DC2, and they need a nullable direct receiver) | 0–3 V-T |

**What this means for priorities (for your decision).** DC1 and DC2 alone are expected to move the admission gates and yield at most trivial verification. The first **meaningful** resource verification on this benchmark (`hdr_append`) additionally needs loop facts. If meaningful results are the goal of the next cycle, the review may want to schedule "bounded inductive loop facts for record providers" right after DC1/DC2, ahead of wider signatures. I have not reordered the stated priorities.

## 10. Plan, if approved

1. **Formal gate, time-boxed to one day:** theorems 1–2 over the unchanged definitions. Stop and report if they fail.
2. Normalizers, binder, premise variants and both correspondence checkers.
3. Synthetic positives, negatives and regression; the benchmark re-run; one complete immutable release.
4. Results returned for review before any commit or push.
