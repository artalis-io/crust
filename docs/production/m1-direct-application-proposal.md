# Proposal: M1 direct modular contract application (read-only; not implemented)

This proposal is for review. It changes no code. It answers milestone acceptance §5: how a direct call of a
verified function can apply that function's qualified contract, reusing the L3 machinery that applies a
provider's contract at an indirect dispatch. It also assesses M2 (nullable intermediate path levels), defers M3,
and identifies the smallest production target.

Line numbers refer to `formal/lean/ResourceCFG.lean` at `3de8103`.

## 1. What L3 already separates

An indirect dispatch is executed by `frameTargets` (4577) on `Term.dispatch slot recv pr args cur fr test yes no`:
`dispatchAdmitted` (4552) gates the step, then `successors` runs `dispatchStores` (1843), `dispatchFacts` (1786)
and `dispatchHistory?` (2812).

`dispatchAdmitted` is already two different things in one conjunction:

| Role | Conjuncts |
|---|---|
| **Target resolution** | `receiverInterface p f = some I`; `I.slots.lookup slot == some provider`; `S.table == some I.table`; `S.iface == some I.slots` |
| **Contract application** | receiver identity `e.root == recv`; `receiverReady`; `permissionOk`; layout equality; `entryMatchesEntry`, `closureAt`, `interfaceClosure` (the provider's entry premises, discharged here); `claimsOk`; `freshOk`; result handling; `argumentOk` per input; E1's state agreement |

The successors use only `provider` (the `dispatchTargets` key), `recv`, `cur`, `fr` and `test`; never the slot.

The soundness chain proves application, given the resolved summary:
`dispatch_summary_core`, `dispatch_summary_sound` (15489), the decoded composite, and `dispatch_closed_sound`
(17613). Resolution enters only in two places:
- `target : p.dispatchTargets.lookup pr = some S`;
- `decodeCaller_target` (16589), which ties `S` to `summaryOf P` for the provider graph decoded from the embedded
  source.

**Conclusion.** A direct call needs a second resolution mechanism. It does not need a second application model.

## 2. Proposed design

### 2.1 Model: a distinct resolution feeding a common application

- **New term `Term.call (recv pr : Nat) (args) (cur fr) (test) (yes no)`.** `Term.dispatch` is kept unchanged, so
  every existing statement keeps its exact form.
- **Factor `applicationAdmitted p f recv pr args cur fr test`** out of `dispatchAdmitted`:
  - `dispatchAdmitted = indirectResolves p f slot pr ∧ applicationAdmitted …` holds by definitional unfolding. It
    is proved as an equation lemma, not by restating `dispatchAdmitted`.
  - `callAdmitted = directResolves p pr ∧ applicationAdmitted …`.
  - `directResolves` holds when `p.dispatchTargets.lookup pr = some S` and `S` is marked a direct target (a field
    on the target entry, below). There is no interface lookup: the callee's identity is fixed by the binding
    (§2.2), not by a slot.
- **`frameTargets` gains one arm:** `.call … => if callAdmitted … then successors p f.store (.call …) else none`.
  The `successors` arm for `.call` is literally the `.dispatch` arm without the slot: the same `dispatchStores`,
  `dispatchFacts` and `dispatchHistory?`.
- **Proofs: one application lemma, two instances.**
  - Refactor the bodies of `dispatch_summary_core` and `dispatch_summary_sound` into an `application_*` lemma whose
    hypothesis is `applicationAdmitted`.
  - The existing theorems become instances, with unchanged statements; `call_summary_sound` and
    `call_closed_sound` are new instances.
  - The supporting results that do not mention the slot are reused verbatim: the U1–U3 invariants, the bridges,
    `classStore_*`, `dispatchFacts_per_class`, `withEntry_complete`, range and prefix soundness, non-vacuity.
- **Expected proof work:** the refactor, plus the `.call` arms of the step, projection and reachability lemmas that
  case on `Term`. `frameTargets_project` and `allNextPoints` currently enumerate `.dispatch`; each gains a mirrored
  case.

### 2.2 Qualified direct-provider identity

- **The pin.** The binding is the L3c pin unchanged: function, linkage, unit SHA-256, verified graph SHA-256, and
  effective contract SHA-256. A direct callee is named by the contract's `calls: [{"function", "id", …pins}]`
  instead of an interface slot.
- **The lowering** resolves the `CallExpr`'s direct callee (its canonical `FunctionDecl`, not its spelling). It
  requires the callee to be exactly the pinned function, and emits `call` with the pinned id.
- **Both checkers** bind the call to the pin with the same nine L3c checks:
  - unit;
  - graph;
  - effective contract;
  - definition and linkage;
  - configuration;
  - shared header identity;
  - the callee's canonical type against the call's;
  - layout;
  - calling convention.

  The interface-table check does not apply; the callee-type check replaces the slot-type check.
- **Same-unit `static` callees** (S1 calls `conn_body_complete`) are verified in the caller's own unit as a
  separate function. Their receipt must still be the pinned, qualified one.
- **No resolution by name.** As in L3c, a same-named function in another unit is never resolved by name.

### 2.3 Call-site premise discharge

The callee's receipt lists its premises. At a direct call each is either discharged by the caller or propagated to
the caller's own premise rows. Nothing is silently dropped.

| Callee premise | At the call site |
|---|---|
| E1–E7, E10 (the record, descriptor, child, extent, permissions) | **discharged in the model**, as for a dispatch: `entryMatchesEntry`, `closureAt`, `permissionOk`, `claimsOk` |
| E11, E12 (interface and provenance) | discharged by `interfaceClosure` against the caller's premised interface. The same factory and slots are required |
| P rows (the callee's access path) | **composed, not re-premised.** The callee's path must be a suffix of the caller's: the argument is the caller's path object at level *k*, and the callee's steps (member, `within`, designation, nullability) equal the caller's steps from *k*. Checked syntactically by both checkers; the callee's P*j* is the caller's P*k+j* |
| I1 (identity) | implied by the caller's I1 over the composed path, re-checked in the caller's source |
| N1, T1 | implied by the caller's N1 and T1. They cover every object on the caller's path, a superset of the callee's |
| W rows (callee writes) | **propagated.** The caller must declare the same writes, with identical footprints, since they are the same objects by path composition. The caller's W rows cover them, and the caller's ensures include them |
| C rows (callee imports) | **propagated, never discharged.** The caller carries the callee's C rows as its own C rows, labelled imported. Imported premises are not promoted by composition |
| Value formals | the call's argument must be a literal or one of the caller's own value formals |

### 2.4 Nested verified callers

A callee that itself dispatches or calls (S2 dispatches to `buf_on_complete`) has a summary computed from its own
`Returns` (13393). `Returns` steps through `frameTargets`, so the callee's own dispatches are already applied
through *their* summaries. Nesting is therefore compositional by construction, once decoding supports it:

- **`decodeCaller` becomes recursive.** It decodes an embedded callee graph that has its own embedded targets as a
  caller, attaching its `dispatchTargets`, to a fixed depth bound (2 suffices for S1 → S2 → buf_on_complete).
- **`decodeCaller_target` gains a nested form.** It gives `decodeCaller src = some P ∧ summaryOf P = some S` for a
  nested target. The well-formedness lemmas (`decodeFunctionGraph_wf`, `entryComposes`) need versions for programs
  that carry targets.
- **The kernel graph embeds the callee's kernel graph,** which embeds its own providers. The kernel and the Lean
  decoder must agree on the nesting format.

### 2.5 Resource-transition summaries, entry-conditioned outcomes, frame preservation

- **Summaries.** A callee's summary has the same form as a provider's: classes of value × child outcome × unchanged
  members × entry state. A void callee has no value. An int callee's value feeds `test`, as a dispatch's result does.
- **E1.** Applies unchanged: `withEntry` filters by the caller's child state, and `withEntry_complete` gives
  completeness.
- **Frame.** Preservation is unchanged. `classStore` keeps everything outside the receiver record and its child.
  The callee's path-object writes have no model effect (E2) and are covered by the propagated W rows. The callee's
  imports are covered by the propagated C rows.

## 3. Smallest production target

- **No target exercises M1 alone.** No small Keel function makes a direct call whose argument is its own path root.
  Every caller of `conn_body_error` and `conn_body_complete` other than S1 is a large state-machine function:
  - `conn_dispatch_request_body` (http_connection.c:1104–1312);
  - `conn_ingest_body` (:2458–2506).
- **S1 `kl_http_request_body_complete` is the smallest target, with M1 and M2′ below; no container-of reasoning.**
  - The non-null branch calls S2 with `c = req->_server_ctx`. With the caller's path
    `req → _server_ctx (designates KlHttpConn) → req.body_reader`, S2's path `c → req.body_reader` is a suffix
    from level 1, so M1's path composition applies.
  - The null branch dispatches through `req->body_reader`. The two branches are exclusive, selected by the test of
    `_server_ctx`.
  - Under M2′, each branch premises its *own* path to the one premised record R (or null). Only one path is
    evaluated in any execution, so nothing relates them. This is not M3: no claim that `c->req` is `*req` is made
    or needed.
  - The accessor expansion (M4) is also needed, for `kl_http_request_conn`.
- **A resource-free alternative, for comparison:** `conn_end_keepalive_answered` → `conn_end_keepalive` →
  `conn_head_committed` (http_connection.c:479–496).
  - It exercises direct identity, path composition, W propagation, and replacing a trusted import (C row) with a
    *verified* read-only callee.
  - But it has no receiver record, so it would not exercise resource-transition summaries. It would also need a
    contract form without an entry record.
  - Not recommended as M1's first target. It would be a reasonable second.
- **Recommended order:**
  1. synthetic direct calls with an identical path (`f(c) { …; g(c, 1); }`), including nested S2-like callees;
  2. S1, with M2′ and M4.

## 4. M2: nullable intermediate access paths (separate assessment)

- **Today.** L3d premises every intermediate step non-null. Only the receiver (the last step) may be nullable, and
  its null alternative "premises nothing and establishes nothing".
- **M2 proper.** A nullable intermediate level whose null alternative ends the path, so no receiver is reachable.
  - **Model:** reuses the existing null-receiver alternative (`entryRootNullable`); no new semantics.
  - **Lowering and checkers:** admit the null test of a path local at level *k* < *n* as selecting that
    alternative. They must refuse any dereference of levels > *k* on it, and extend the path-use accounting to the
    intermediate test.
  - **Premise rows:** P*k* reads "either null or designates …", with levels > *k* premised only in the non-null
    alternative.
  - **Size:** small to medium, comparable to E2's embedded step.
- **M2′ (what S1 needs).** The null alternative of the intermediate level uses a different path to the same
  premised receiver.
  - **Source:** the intermediate test is an unmodelled condition, which already exists as `edges`. Each branch has
    its own premised path, checked by both checkers (path-use accounting per branch, I1 per branch).
  - **New trusted premise rows:** conditional path rows ("when `req->_server_ctx` is null, `req->body_reader`
    designates R or null").
  - **Model:** no change. The model has one entry record, and the branches are exclusive.
  - **Size:** medium.
- **M3 (general related paths and container-of) is deferred**, as directed.

## 5. Estimates and risks

| Work | Kind | Size |
|---|---|---|
| `applicationAdmitted` factoring and the `Term.call` arms | Lean definitions; equation lemmas | small |
| Application lemmas and `call_*_sound` instances | Lean proof refactor; existing statements unchanged | medium |
| Nested decoding (`decodeCaller` recursion, `decodeCaller_target` nested, wf) | Lean, kernel, decoder | medium–large |
| Direct binding (pins, callee identity) | lowering, both checkers | medium (reuses L3c) |
| Premise composition and propagation (P suffix, W, C) | both checkers, premise rendering | medium |
| M2′ conditional paths | lowering, both checkers, premise rows | medium |
| M4 accessor expansion | lowering, both checkers | small |

**Risks:**
- **Statement changes.** The refactor must not change a historical or L3 statement; equation lemmas, not
  restatements, keep them fixed.
- **Nesting soundness.** Nested decoding is the largest proof item. Its well-formedness lemmas are where a gap could
  appear.
- **New premise class.** M2′ adds conditional path premises.
- **Imported premises** must stay labelled as such through every level.

**Not proposed:**
- general inlining;
- container-of;
- relational summaries;
- frame enter and leave contracts;
- S3 and S5;
- lifecycle semantics.
