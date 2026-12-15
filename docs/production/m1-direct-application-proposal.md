# Proposal: M1 direct modular contract application — revision 2 (for review; not implemented)

- **Revision 1** is `0e82e79`.
- **What changed.** Revision 2 answers the E1/E2 final-closure directive (§§2–9): the architecture approved in
  principle, nested providers, exact definitions and theorems, path composition, transitive premises, M2 and M2′,
  and targets.
- **Scope.** Nothing here is implemented. No historical or L3 statement changes. The 571 previously audited axiom
  sets stay as they are.
- **Line numbers** refer to `formal/lean/ResourceCFG.lean` at `841b782`.

## 1. The approved direction, and what already exists

Two mechanisms resolve a target. They feed **one** contract-application model:

| | Resolution | Application |
|---|---|---|
| `Term.dispatch slot recv pr …` (L3, unchanged) | the receiver's interface binds `slot` to `pr` | `applicationAdmitted` + `dispatchStores` / `dispatchFacts` / `dispatchHistory?` over the qualified summary `S` of `pr` |
| `Term.call recv pr …` (M1, new) | `pr` is a qualified direct target of this program | the same |

**Facts that make this a small change to the model:**

- **The slot is unused after admission.** The `successors` arm (1904) and the `afterEdge` arm (2965) for
  `.dispatch` ignore the slot, the receiver and the arguments. They use only `provider`, `current`, `fresh`,
  `test`, `yes` and `no`.
- **The core soundness theorem is already resolution-free.** `dispatch_summary_core` (15379) mentions neither the
  term nor the admission. It is stated over `summaryOf P = some S`, `Returns`, and `dispatchFacts … (withEntry S b)`.
- **Resolution is one conjunct.** In `dispatchAdmitted` (4552) it is the receiver interface plus
  `I.slots.lookup slot == some provider && S.table == some I.table && S.iface == some I.slots`.
  - In the native kernel, resolution is admission checks (2) and (6) (kernel.cpp:3977, 3985). Checks (1), (3)–(5),
    "declarations", "interface", E5, E8–E10 and (8)–(24) are application.

**The model's existing local-call path is not the engine for M1.**
- **What it is:** `Effect.callLocal` (469) with `CheckedPath`, `ProviderContract` (4967), `apply_bound_provider`
  and `localBinding`. It executes a callee entry *of the same program* by binding its locals. It is not modular
  summary application.
- **M1 neither extends it nor uses it,** and it keeps its present scope.
- **One engine only.** No third engine is introduced: M1 applies contracts only through L3's summary machinery.

## 2. Formal definitions (exact proposals)

### 2.1 Program and term

```lean
-- Program: one field. Summaries of direct targets live in the existing table, keyed by their pinned id.
structure Program where
  …
  dispatchTargets : List (Nat × DispatchSummary) := []
  directTargets : List Nat := []        -- M1: ids that a `call` may resolve to (qualified direct providers)

inductive Term
  …
  | dispatch (slot recv provider : Nat) (args : List Nat) (current fresh : List Slot) (test : Option (Cmp × Int))
      (yes no : Nat)
  -- M1: a direct call of a qualified provider, applying its summary exactly as a dispatch does.
  | call (recv provider : Nat) (args : List Nat) (current fresh : List Slot) (test : Option (Cmp × Int))
      (yes no : Nat)
```

### 2.2 Common application and the two resolutions

```lean
-- Everything in dispatchAdmitted except target resolution, verbatim and in the same order.
def applicationAdmitted (p : Program) (f : BlockValues) (S : DispatchSummary) (recv : Nat) (args : List Nat)
    (current fresh : List Slot) (test : Option (Cmp × Int)) : Bool :=
  match p.entryRecord, p.integerRecord, p.factsSlot with
  | some e, some layout, some fs =>
    match f.store[fs]?, f.history.live e.root with
    | some (.facts rows), some root =>
      match root.fields with
      | some object =>
        e.root == recv && receiverReady p f && permissionOk p S &&
        layout.members == S.layout.members && layout.bytes == S.layout.bytes &&
        entryMatchesEntry p (dispatchStub S) && closureAt p (dispatchStub S) f &&
        interfaceClosure p (dispatchStub S) f &&
        claimsOk S object current fresh && freshOk p f fs current fresh && (test.isNone || !S.void) &&
        args.length == S.inputs.length &&
        (S.inputs.zip args).all (fun x => argumentOk p f S args rows x.1.1 x.1.2 x.2) &&
        (S.consumes || childNullIn p f.store == childNullAt p f.history)
      | none => false
    | _, _ => false
  | _, _, _ => false

def indirectResolves (p : Program) (f : BlockValues) (slot provider : Nat) (S : DispatchSummary) : Bool :=
  match receiverInterface p f with
  | some I => I.slots.lookup slot == some provider && S.table == some I.table && S.iface == some I.slots
  | none => false

def directResolves (p : Program) (provider : Nat) : Bool := p.directTargets.contains provider

def callAdmitted (p : Program) (f : BlockValues) (recv pr : Nat) (args : List Nat) (current fresh : List Slot)
    (test : Option (Cmp × Int)) : Bool :=
  match p.dispatchTargets.lookup pr with
  | some S => directResolves p pr && applicationAdmitted p f S recv args current fresh test
  | none => false
```

**How `dispatchAdmitted` is handled.** Its definition is **not edited**. Its decomposition is a theorem:

```lean
theorem dispatchAdmitted_eq {p f slot recv pr args cur fr test} :
    dispatchAdmitted p f slot recv pr args cur fr test =
      match p.dispatchTargets.lookup pr with
      | some S => indirectResolves p f slot pr S && applicationAdmitted p f S recv args cur fr test
      | none => false
```

Its proof unfolds both sides and reorders the Boolean conjunction with `Bool.and_comm` and `Bool.and_assoc`.

**Why a direct call keeps the interface check.** `interfaceClosure` stays in the application: a direct callee
that premises an interface (as S2 does) must find the caller's premised interface equal to its own.

### 2.3 The new arms (each a copy of the `.dispatch` arm, without the slot)

```lean
-- successors (1904)
  | .call _ provider _ current fresh test yes no => dispatchStores p s provider current fresh test yes no
-- afterEdge (2965)
  | .call _ provider _ current fresh _ _ _ => h.dispatchHistory p outcome provider current fresh
-- frameTargets (4577)
  | .call recv pr args cur fr test yes no =>
    if callAdmitted p f recv pr args cur fr test then successors p f.store (.call recv pr args cur fr test yes no)
    else none
```

The other definitions that case on `Term` get the same treatment: `dests`, `parseTerm` (the text `call RECV PR
ARGS CUR FR TEST YES NO`), `termWritesNoRecord`, `symbolicTerm`, `literalTerm`, `NumericalTerm`,
`termCertificate`, `constructDests`, `entryComposes`, `Program.resizesChild` and `decodeFunctionGraphForEntry`.
There are 11 explicit `.dispatch` arms today, each mirrored.

### 2.4 Decoding: flat unchanged; nested added beside it

- **Flat.** `decodeCaller` (14005) is **unchanged**. It decodes embedded providers with `decodeFunctionGraph`
  (flat, no targets of their own), so `dispatch_decoded_sound` and `dispatch_closed_sound` keep their statements.
- **Nested.** A new depth-bounded decoder handles callees that themselves dispatch or call.

```lean
-- Limits (§3): depth ≤ 3 below the caller, ≤ 16 embedded graphs in total, ≤ 4 MiB of graph text.
def decodeCallerAt : Nat → String → Option Program
  | 0, source => decodeCaller source            -- depth exhausted: flat only (a nested marker then fails to parse)
  | d + 1, source => do
    let (callerLines, providers, directIds) ← splitEmbedded source   -- `provider ID [direct]` … `end_provider`, nested
    let p ← decodeFunctionGraph ("\n".intercalate callerLines)
    let targets ← providers.mapM fun (id, ls) => do
      let P ← decodeCallerAt d ("\n".intercalate ls)                -- structural recursion on d: terminates
      guard !P.entryRootNullable
      return (id, ← summaryOf P)
    guard ((targets.map (·.1)).eraseDups.length == targets.length)
    guard (directIds.all fun i => (targets.map (·.1)).contains i)
    return {p with dispatchTargets := targets, directTargets := directIds}

def decodeCallerNested (source : String) : Option Program := do
  guard (source.length ≤ 4 * 1024 * 1024 && embeddedCount source ≤ 16)
  decodeCallerAt 3 source

theorem decodeCallerNested_flat {source p} (noNested : nestedMarkers source = false) :
    decodeCallerNested source = some p ↔ (withinLimits source ∧ decodeCaller source = some p)
```

`summaryOf` is unchanged. Applied to a decoded callee that carries targets, it already steps through that callee's
own dispatches and calls with *their* summaries, because `returnOutcomes` and `Returns` step through
`frameTargets`. This is what makes nesting compositional.

## 3. Nested providers: acyclicity, termination, limits, identity

- **Termination.**
  - `decodeCallerAt` recurses structurally on `d`.
  - `summaryOf` is already total, with fuel `P.blocks.length + 1`.
  - The nested provider text is a finite tree, so decoding is bounded by the text.
- **Acyclicity (initial profile).** The provider dependency graph must be acyclic, by qualified identity
  (function, linkage, unit SHA-256). This is checked in the binding layer, which owns identities, before any
  decoding:
  - **direct recursion** (`f` calls `f`) is refused;
  - **mutual recursion** (a qualified identity on its own ancestor chain) is refused;
  - an identity may appear in **several branches** (a DAG). Each occurrence is verified and pinned identically;
  - there is no recursive verification, no recursive contract and no fixed point.
- **Limits:**
  - dependency depth ≤ 3 below the caller;
  - ≤ 16 embedded graphs in total, counted with multiplicity;
  - ≤ 4 MiB of graph text;
  - and the existing per-function work limits.

  Exceeding any limit refuses (`CR008`, "dependency limit"). The limits are configuration constants recorded in
  each receipt.
- **Exact identities.**
  - A pin is the L3c pin: function, linkage, unit SHA-256, verified graph SHA-256 and effective contract SHA-256.
  - The effective contract of a callee that itself pins providers *contains those pins*, so the caller's pin
    transitively binds the whole dependency tree.
  - The receipt records the tree explicitly: each node with its pins and its parent edge (the call or dispatch
    site).
- **Conservative refusal.** If any nested qualification fails (unverified, substituted, a cycle, over a limit, or
  a binding check), the caller is refused. No summary is derived from an unqualified dependency.
- **Can provider verification and receipts be reused unchanged?**
  - **Verifying a provider in its own unit: yes, unchanged.** It is the same `crust verify` with that provider's
    own `--provider` units.
  - **The binding (`dispatch_binding.py` and its native equivalent): no.** It needs bounded modification:
    - a direct-callee variant of its slot-type check (the callee's canonical type against the call expression's);
    - recursion over the dependency tree, with the identity chain, the acyclicity check and the limits;
    - supplying each nested provider's unit to its own verification.
  - **The receipt format: additively.** A `dependencies` tree is added; existing fields are unchanged.

## 4. Common application soundness: statements

**The common lemma** is `dispatch_summary_core` itself, unchanged and resolution-free. Add:

```lean
-- The common step: an admitted application of S's summary (whatever resolved it) has the successors of
-- dispatchStores, and the core applies. Exactly dispatch_summary_sound's body after admission.
theorem application_summary_sound
    {p P : Program} {S : DispatchSummary} {F : BlockValues} {recv pr : Nat} {argList : List Nat}
    {cur fr : List Slot} {test : Option (Cmp × Int)} {yes no : Nat} {out : List Fact}
    {q : ExecutionPoint} {f : BlockValues} {r : (providerKind P).Evidence} {envc envp : Nat → Int}
    {rowsF : List GraphArithmetic.Row} {fs : Slot}
    (adm : applicationAdmitted p F S recv argList cur fr test = true)
    (stores : dispatchStores p F.store pr cur fr test yes no = some out)
    (target : p.dispatchTargets.lookup pr = some S)
    (sum : summaryOf P = some S) (borrowed : P.receiver.isSome = true) (wfP : entryComposes P = true)
    (start : q ∈ entryStarts P) (entryState : childNullIn P q.store = childNullIn p F.store)
    (ret : Returns (providerKind P) P q f r)
    (hfs : p.factsSlot = some fs) (hrows : F.store[fs]? = some (.facts rows))
    (hc : GraphArithmetic.Holds rows envc)
    (hf : closureFacts P f = rowsF) (hp : ExitPremises P f.store rowsF envp)
    (inst : ∀ (j : Nat) (x : Nat × Slot) (c : Slot), S.entry.scalars[j]? = some x → cur[j]? = some c →
      envp x.2 = GraphArithmetic.value (slotRow p c) envc) :
    ⟨dispatch_summary_sound's conclusion, verbatim⟩
```

**Instances and direct-call counterparts:**

| Existing theorem (statement unchanged) | Proof after M1 | Direct-call counterpart (new) |
|---|---|---|
| `dispatch_summary_sound` (15489) | `dispatchAdmitted_eq` + `application_summary_sound` | `call_summary_sound`: identical hypotheses with `step : frameTargets p F (.call recv pr argList cur fr test yes no) = some out` |
| `dispatch_decoded_sound` (16617) | unchanged (flat decoding) | `call_decoded_sound` (flat) and `call_decoded_nested_sound` (`decodeCallerNested`) |
| `dispatch_closed_sound` (17613) | unchanged | `call_closed_sound` (flat) and `call_closed_nested_sound`; also `dispatch_closed_nested_sound`, since a nested dispatch target must be stated too |
| `successors_rangeOk` (16005), `frameTargets_project`, `resource_successor_target`, `allNextPoints` and every proof casing on `Term` | each gains a `.call` case identical to its `.dispatch` case | — |

**The direct-call conclusions** are the dispatch conclusions verbatim:
- there is a class in `S.classes` matching the return's value and child outcome;
- its successor store `classStore p F.store S cl fr` and facts appear in `out`;
- the facts hold in `postEnv`;
- symbols outside `fr` are unchanged;
- the caller's range rows hold.

**Guarantees preserved, and where:**

| Guarantee | Mechanism, shared by both terms |
|---|---|
| Entry-premise discharge | `entryMatchesEntry`, `closureAt`, `interfaceClosure` in `applicationAdmitted` |
| Receiver permission | `permissionOk`, `receiverReady` |
| Entry-conditioned applicability | `withEntry` in `dispatchStores`; the state-agreement conjunct; `withEntry_complete` |
| Resource identity and lifetime transitions | `classStore`, `dispatchHistory?`, `dispatch_child_fresh` |
| Allocator provenance | `closureAt` (E4) and the summary's child outcomes |
| Frame preservation | `classStore_unaffected`, `dispatchHistory_frame` |
| Scalar and extent ranges | `dispatchFacts`, `successors_rangeOk` |
| Initialized prefix | the E10 premise in `closureAt`, and U3 |
| Normal-return-only scope | `Returns` and `summaryOf` are over normal returns only, unchanged |

**New proof obligations, the complete list:**
1. `dispatchAdmitted_eq`.
2. `application_summary_sound`, a refactor of `dispatch_summary_sound`'s body, with `dispatch_summary_sound`
   re-proved through it.
3. A `.call` case in every proof that cases on `Term`. The 11 explicit `.dispatch` arms are known; any `cases t`
   closed by `simp` over every constructor is found by compiling.
4. `call_summary_sound`, `call_decoded_sound` and `call_closed_sound`.
5. Nesting:
   - `decodeCallerAt` totality and its limits;
   - `decodeCallerNested_flat`;
   - a nested `decodeCaller_target` (`∃ src P d, decodeCallerAt d src = some P ∧ P.entryRootNullable = false ∧
     summaryOf P = some S`);
   - well-formedness of decoded programs that carry targets (`entryComposes`, and the `decodeFunctionGraph_wf`
     analogue);
   - `dispatch_closed_nested_sound` and `call_closed_nested_sound`.
6. Non-vacuity witnesses (§9).

**Not new:** the class, store, history, facts and range lemmas. They are reused verbatim.

**The meaning of nested soundness.** A nested callee's `Returns` steps through its own dependencies' summaries,
each sound by the same theorem one level down. Soundness of the whole tree is that theorem applied at each level.
There is no new semantic argument, only the decoding and well-formedness obligations above.

## 5. Access-path composition

Suffix matching is the structural precondition. The semantic properties come from existing access-path semantics,
discharged as follows:

| Property | How it is preserved at `g(x)` called from `f`, with `x` the caller's path value at level *k* |
|---|---|
| **Live object identity** | `x` must be a *path read* at level *k* (`pathLevel(arg) = k`, both checkers), so the caller's I1 covers it. The caller's P*k* premises that it designates a live object of type `T_k`. The callee's P0 (root non-null, live, readable) is discharged when level *k* is non-nullable, or when the call is dominated by the caller's actual null test of that same path value. Otherwise refused |
| **Configured member identity** | Each callee step must name the same `FieldDecl`, the same `within` chain and the same designation as the caller's steps from *k*. Same unit: canonical declaration identity. Across units: names plus the L3c configured-layout equality of every record on the path |
| **Pointer designation** | Explicit designations must be equal. An implicit step's pointee type is compared canonically |
| **Nullability** | A callee step may be nullable where the caller's is not. A callee step premised non-null where the caller's is nullable is refused unless the call is dominated by the caller's null test of that level (needs M2 for intermediate levels) |
| **Permission** | `permissionOk` (the callee's loan mode ≤ the caller's) in `applicationAdmitted`. A callee's W writes require the caller to hold write permission for the same members (W propagation, §6) |
| **Stability** | The caller's P rows premise that each path member is written by no one during the caller's call, which includes the callee. The callee writes only its declared W members, and the caller's own footprint check proves them disjoint from the caller's path members in the caller's layout |
| **Non-interference** | The caller's N1 covers every object on its path for the whole call, callee included; the callee's path is a subset of it. Only the callee's imported calls (C rows) act outside, and they propagate (§6) |

**Out of scope:** no alias analysis, no container-of, and no identity inferred from two different paths.

## 6. Transitive trusted premises

Every premise of a direct callee (and, recursively, of its dependencies) ends up in exactly one place: **discharged**
(model or checker, with the reason recorded), or **propagated** verbatim into the caller's premise list. Both
checkers compute the callee's premise keys from its pinned normalized contract with the shared renderer
(`entry_premises` / `pathRows`). They refuse if any key is unaccounted for, or of an unknown class.

| Callee premise class | Disposition at the call site | Recorded as |
|---|---|---|
| E1–E7, E10 (record, descriptor, child, extent, permission, prefix) | discharged in the model (`applicationAdmitted`) | "discharged at `file:line` by admission" |
| E8, E9 (scalars, relations) | discharged in the model (`closureAt`) | same |
| E11, E12 (interface, provenance) | discharged by `interfaceClosure` against the caller's own E11 and E12 | same |
| P*j* (path) | discharged by composition (§5) onto the caller's P*k+j* | "composed onto P*k+j*" |
| I1 | discharged by the caller's I1, re-checked over the argument read | same |
| N1, T1 | subsumed by the caller's N1 and T1 | "subsumed" |
| **W** (writes) | **propagated**: the caller must declare each callee write as its own, at the composed level with identical footprints | the caller's W row, annotated `[from g at file:line]` |
| **C** (imports) | **propagated, never discharged**: the caller carries the callee's C row | the caller's C row, annotated `[imported by g at file:line]` |
| M5 byte-source premises (region, disjoint, unshared) | the argument must be the caller's own byte-source formal with the same premises; **propagated** | the caller's source rows |
| Conditional path premises (M2′, when implemented) | propagated | annotated |

**What this prevents:**
- **Concealment.** A callee premise missing from the caller's evidence refuses.
- **Promotion.** A propagated row keeps its class and its `[from …]` provenance chain. A C row is never rendered as
  established, at any depth.
- **Unbound identity.** The caller's receipt binds the whole dependency tree (§3): each node's pins, and its
  premise set as rendered from its pinned contract.

## 7. M2 and M2′

**M2: a plain nullable intermediate path.** The null alternative at level *k* < *n* ends the path: no receiver.
- **Model:** no change. It reuses the null-receiver alternative (`entryRootNullable`): the null alternative of the
  root premises and establishes nothing, and it is selected by the actual null test.
- **Lowering and both checkers:**
  - admit the null test of a level-*k* path read as selecting that alternative;
  - refuse any read of levels > *k* on it;
  - count the test in the path-use accounting.
- **Premise rows:** P*k* reads "either null or designates …", and levels > *k* are premised only on the non-null
  alternative.
- **Size:** small to medium.

**M2′: conditional path premises (what S1 needs).** The two branches of an intermediate null test reach the one
premised record R through *different* paths.
- **Branch selection.** The test of `req->_server_ctx` is an unmodelled condition (S2's capability), lowered to
  `edges`.
- **Each branch explicitly assumes its own designation.** It is not established. Two trusted rows, each stated in
  the receipt:
  - **D_null:** "when `req->_server_ctx` is null, `req->body_reader` is null or designates R";
  - **D_live:** "when `req->_server_ctx` is non-null, it designates a live `KlHttpConn` whose `req.body_reader` is
    null or designates R".
- **Each branch is checked on its own path.** Both checkers verify, per branch, that every path read uses only that
  branch's path (I1 per branch), and that no read of the other branch's path occurs.
- **No identity from convergence.** That both branches reach the same callee or record is never used. The two
  designations are separate premises.
- **Null and live alternatives stay separate.** In each branch R's own null and live alternatives come from the
  entry starts, so the graph explores both branches × both states, and E1's filter applies per state.
- **Size:** medium. It adds a new premise class (conditional designation).

**M3** (related paths, container-of) stays deferred.

## 8. Targets

**The M1-only synthetic source target (proposed first).** Two levels of nested verified callers over the existing
synthetic reader (`LimitBuf`, unit A's `feed_impl`), with no M2:

```c
/* level 2: dispatches; writes; an import (S2-like) */
static int g(SConn *c, const char *at, size_t len) {
    if (c->paused || sconn_resumed(c)) { c->cut = 1; return 1; }
    if (c->req.reader) { if (c->req.reader->feed(c->req.reader, at, len) < 0) return -1; }
    return 0;
}
/* level 1: a verified caller of g; one more declared write */
static int h(SConn *c, const char *at, size_t len) { c->owed = 2; return g(c, at, len); }
/* the caller under test: applies h's summary, which embeds g's, which embeds feed_impl's */
int f(SConn *c, const char *at, size_t len) { if (h(c, at, len) < 0) return -1; return 0; }
```

It exercises:
- qualified direct identity at two levels;
- nested decoding;
- the path suffix (identical paths here);
- W propagation (`cut`, and `owed`, a new `int` member of a fixture-local variant of `SConn`) and C propagation
  (`sconn_resumed`) through two levels;
- E1 through `feed_impl`'s summary;
- the result test of a call.

The controls are in §9.

**S1** needs M1, M2′ and M4, as accepted.

**`conn_end_keepalive` as a later production application: assessed, not first.** Its shape:
`c->req.keep_alive = 0; if (!conn_head_committed(c)) c->res.keep_alive = 0;`
- **Writes:** E2 (`within: ["req"]` and `["res"]`).
- **Its call of the static `conn_head_committed`:** direct application if that function is verified. But its result
  `c->res.headers_sent || c->res.send_offset > 0` is an int computed from reads, and summaries today carry only
  literal outcome values. The call would need an unconstrained-value outcome class, or would stay a C import.
- **No receiver record.** `applicationAdmitted` requires an entry record, so a resource-free contract profile would
  be needed: a small, separate design.

Recommended after M1 and the synthetic target, as its own increment.

**Deferred:** M3, S3, S5, frame enter and leave, shared counters (`carry_mark`) and arbitrary callbacks.

## 9. Controls and non-vacuity

**Adversarial source controls.** Each must be refused by both routes with identical reasons:
- **Identity:**
  - a pin for another function;
  - a unit substitution;
  - a graph substitution;
  - an effective-contract substitution;
  - a nested provider's pin substituted (transitive identity);
  - a same-named `static` in another unit;
  - a call of an unverified function;
  - a call through a function-pointer variable (not direct).
- **Dependencies:**
  - direct recursion;
  - mutual recursion (f → g → f);
  - depth 4;
  - 17 embedded graphs;
  - text over the limit.
- **Paths:**
  - an argument that is not a path read;
  - an argument at the wrong level;
  - a member, `within` or designation that differs from the callee's path;
  - a callee step premised non-null where the caller's is nullable and untested.
- **Permission:** an exclusive callee under a shared caller.
- **Premises:**
  - a callee W not declared by the caller;
  - a callee W declared with a different footprint;
  - a callee C dropped from the caller's premises;
  - a callee C rendered as established;
  - an unknown callee premise class.
- **Results:** the callee's result tested against a void callee, or against a test the summary cannot route.

**Graph corruption controls.** Both checkers must refuse with identical traces:
- the call's provider id, receiver, arguments, current or fresh symbols, test or successors changed;
- a `call` turned into a `dispatch` and the reverse;
- a nested provider block removed or duplicated;
- `direct` dropped from a provider header.

**Non-vacuity:**
- **Kernel-checked witnesses** (`L3Witness`, `decide` only):
  - `callAdmitted` holds on a concrete program;
  - `call_summary_sound`'s hypotheses are all discharged, for a retained, a replaced and a null class;
  - `decodeCallerAt 2` of a concrete two-level text yields a summary whose classes are those of the composed
    returns;
  - `dispatchAdmitted_eq` evaluated on the existing witnesses `wP`, `wS`.
- **Evaluated evidence** (`NonVacuity.lean`): the synthetic target's nested returns, every class covered, all
  internal hypotheses holding.
- **Axiom audit:** new theorems use `propext` and `Quot.sound` only; previously audited axiom sets are unchanged.

## 10. Native implementation boundaries

- **Kernel (`kernel.cpp` / `kernel.hpp`):**
  - `DispatchCall` gains a `direct` flag, or a sibling `DirectCall` sharing the admission body;
  - admission is split into `resolveIndirect` (checks 2, 6), `resolveDirect` (the target is in `directTargets`)
    and the unchanged application checks (1, 3–5, declarations, interface, E5, E8–E10, 8–24);
  - `summaryOf` and the per-class successors are unchanged;
  - nested `provider ID [direct]` blocks are handled by a depth counter in the reader, with the same limits;
  - the `call` text form is read and printed.
- **Lowering (`lowering.hpp`):**
  - a `CallExpr` whose direct callee (canonical `FunctionDecl`) is a pinned direct target is lowered to `call`;
  - its first argument must be a path read at a declared level whose remaining path equals the callee's;
  - its further arguments are the callee's inputs, by the existing argument rules;
  - its result may be discarded, tested against a literal, or returned as a literal outcome;
  - anything else is refused. There is no inlining and no `callLocal` fallback.
- **Both correspondence checkers (`allocator_correspondence.py`, `correspondence.cpp`):**
  - a source `call` event paired with the graph's `call`, as the `dispatch` event is today;
  - the direct binding (pins, callee identity, canonical type);
  - suffix composition (§5) and premise accounting (§6);
  - trace identity;
  - the new contract key `calls: [{"function", "id", "argument", pins…}]` in both normalizers.
- **Route (`native_route.cpp`, `check.py`):**
  - recursive provider verification over the dependency tree, with the identity chain, acyclicity and limits;
  - nested kernel-graph embedding;
  - the receipt's `dependencies` tree.

## 11. Implementation increments (each qualified before the next)

1. **Factor.** `applicationAdmitted`, `indirectResolves`, `dispatchAdmitted_eq` and `application_summary_sound`;
   `dispatch_summary_sound` re-proved through them.
   - No new term, and no statement change.
   - Gate: full axiom audit unchanged, and the graph suite native against Lean unchanged.
2. **Flat calls.**
   - `Term.call`, `directTargets` and all the arms; `callAdmitted`, `call_summary_sound`, `call_decoded_sound`
     and `call_closed_sound`.
   - Kernel `call` and the admission split.
   - Graph suite cases: calls to leaf callees, native against Lean.
   - Witnesses.
3. **Source.**
   - Lowering, both checkers and the route for direct calls to *leaf* callees (no dependencies of their own).
   - Path composition and premise accounting.
   - Synthetic suite and corruption controls.
4. **Nesting.**
   - `decodeCallerAt` and `decodeCallerNested`, the limits and the acyclicity checks.
   - The nested theorems.
   - The kernel reader and route recursion.
   - The two-level synthetic target (§8) and its controls; nested non-vacuity.
5. **Qualification.** The focused set, then one complete release-tier run, then hosted Linux.

M2, M2′, M4 and S1 are separate and need separate authorization.

| Increment | Size, relative to L3b + L3c |
|---|---|
| 1 | about 0.1 |
| 2 | about 0.3 |
| 3 | about 0.4 |
| 4 | about 0.5 |

The largest risk is in 4: well-formedness of decoded programs that carry targets.
