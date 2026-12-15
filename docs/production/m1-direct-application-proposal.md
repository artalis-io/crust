# Proposal: M1 direct modular contract application — revision 3 (final review; not implemented)

- **Earlier revisions:** revision 1 is `0e82e79`; revision 2 is `56f7072`.
- **What changed in revision 3** (the M1 final design review):
  - cycle identity is the configured function definition, independent of contract and receipt digests (§3.1);
  - the depth, count and text limits are stated over the expanded dependency structure, with counting
    conventions, and bound actual decoding and verification work (§3.2);
  - the base case of the nested decoder is a leaf, which corrects revision 2's off-by-one (§2.4);
  - premises are instantiated with their provenance and discharge reasons (§6);
  - the inductive soundness argument is stated (§4.1);
  - the fixture's nesting is genuine, with nested non-vacuity (§§8, 9).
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
-- Depth convention (§3.2): the caller is at depth 0; a graph embedded in a depth-k graph is at depth k+1.
-- decodeCallerAt d decodes a graph that may embed graphs down to d levels below it; at 0 it is a leaf:
-- decodeFunctionGraph, which parses no `provider` block (a nested marker fails to parse, so it is refused).
def decodeCallerAt : Nat → String → Option Program
  | 0, source => decodeFunctionGraph source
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

-- The complete nested text is the expanded dependency tree (a repeated dependency is embedded once per
-- occurrence), so these bounds count every occurrence and every byte that is actually decoded.
def decodeCallerNested (source : String) : Option Program := do
  guard (source.length ≤ 4 * 1024 * 1024 && embeddedCount source ≤ 16)
  decodeCallerAt 3 source

-- With no nested and no `direct` markers, nested decoding is the existing flat decoding.
theorem decodeCallerNested_flat {source p} (noNested : nestedMarkers source = false)
    (noDirect : directMarkers source = false) :
    decodeCallerNested source = some p ↔ (withinLimits source ∧ decodeCaller source = some p)

-- One level down, for the induction (§4.1).
theorem decodeCallerAt_target {d : Nat} {src : String} {p : Program} {pr : Nat} {S : DispatchSummary}
    (h : decodeCallerAt (d + 1) src = some p) (t : p.dispatchTargets.lookup pr = some S) :
    ∃ src' P, decodeCallerAt d src' = some P ∧ P.entryRootNullable = false ∧ summaryOf P = some S
```

`summaryOf` is unchanged. Applied to a decoded callee that carries targets, it already steps through that callee's
own dispatches and calls with *their* summaries, because `returnOutcomes` and `Returns` step through
`frameTargets`. This is what makes nesting compositional.

## 3. Nested providers: identity, acyclicity, limits, termination

### 3.1 Dependency identity and cycles

**Two identities, kept apart:**
- **The definition identity** is what cycle detection compares: `(unit content SHA-256, function name, linkage)`.
  - It names the underlying function definition in its translation unit.
  - It deliberately excludes the configuration, the effective contract digest, the verified graph digest and any
    receipt digest.
  - So re-pinning the same function under another contract, graph, receipt or configuration cannot make a cycle
    look acyclic.
  - Excluding the configuration is the conservative choice: the same source function under two configurations is
    still a cycle.
- **The binding identity** is what each edge pins: the L3c pin (function, linkage, unit SHA-256, verified graph
  SHA-256, effective contract SHA-256) plus the configuration identity checked by the L3c binding.
  - It is checked independently at every edge and is never used to decide acyclicity.

**Cycle rejection.** Each route computes, before any decoding or provider verification, the chain of definition
identities from the caller down to each dependency occurrence. It refuses (`CR008`, "dependency cycle") when:
- **direct recursion:** a direct callee's definition identity equals its caller's;
- **mutual recursion:** any occurrence's definition identity appears among its ancestors.

**Not a cycle.** The same definition reached through two branches (a DAG) is not a cycle. It is expanded once per
occurrence (§3.2), and every occurrence must bind to the same pins.

**Not introduced:** no recursive verification, recursive contract, fixed point or verification cache.

### 3.2 Limits, counting conventions and work bounds

**Conventions:**
- **Depth.** The caller under verification is depth 0. A graph embedded in a depth-*k* graph, whether a dispatch
  provider or a direct callee, is at depth *k*+1. A leaf is any graph that embeds nothing.
  - In the target chain, f is at 0, h at 1, g at 2 and `feed_impl` at 3: exactly at the limit.
- **Occurrences, not identities.** The dependency structure is expanded into a tree. A definition reached by *m*
  paths is embedded, decoded, summarized and verified *m* times. Every bound counts occurrences.
- **Embedded graphs** are all graphs at depth ≥ 1 in the expanded tree.
- **Graph text** is the complete nested kernel-graph text of the caller, including every embedded block.

**Limits** (configuration constants, recorded in each receipt; exceeding any refuses with "dependency limit"):

| Limit | Value | Bounds |
|---|---|---|
| Depth | ≤ 3 | decoding recursion (`decodeCallerAt 3`) and verification recursion |
| Embedded graphs | ≤ 16 occurrences | the number of `decodeFunctionGraph` and `summaryOf` evaluations in the model, and of provider verifications in each route: at most 16 + 1 for the caller |
| Graph text | ≤ 4 MiB | the bytes decoded and parsed |
| Per graph | the existing limits | each function's own verification and summary work (`summaryOf` fuel, path and paths-explored limits) |

**Total work** is therefore at most 17 bounded single-function verifications and summaries per caller.

**Order of checks.** The routes check the count and depth limits on the expanded identity tree *before* verifying
any dependency, so a structure over the limit costs no verification.

### 3.3 Termination

- **Decoding.** `decodeCallerAt` recurses structurally on its depth argument.
- **Summaries.** `summaryOf` is total, with fuel `P.blocks.length + 1` over finitely many entry starts.
- **Routes.** Their recursion follows the expanded tree, bounded by depth 3 and 16 occurrences, and they compute
  identities before recursing.

There is no unbounded recursion anywhere.

### 3.4 Exact identities and conservative refusal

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
   - `decodeCallerAt_target` (§2.4);
   - well-formedness of decoded programs that carry targets (`entryComposes`, and the `decodeFunctionGraph_wf`
     analogue);
   - `dispatch_closed_nested_sound` and `call_closed_nested_sound`.
6. Non-vacuity witnesses (§9).

**Not new:** the class, store, history, facts and range lemmas. They are reused verbatim.

### 4.1 The inductive soundness argument over admitted acyclic dependencies

**Setting.** The model's semantics of a program `P` is its `Returns` relation. `Returns` steps through
`frameTargets`, so it applies each of `P`'s own dispatches and calls through the summaries in `P.dispatchTargets`.
The claim at every level is the existing modular one:
- a target's summary covers every normal return of that target's own `Returns`, from every entry start;
- every admitted application of the summary, by `.dispatch` or by `.call`, yields the per-class successors stated
  in the conclusion.

**Statement, by induction on the decoding depth `d`:**

```lean
-- the nested counterpart of dispatch_closed_sound / call_closed_sound: for every d, with the caller decoded at
-- depth d+1, the target's summary is summaryOf of a program decoded at depth d, and the conclusion is the
-- existing one verbatim
theorem call_closed_nested_sound {d : Nat}
    {source : String} {p : Program} {q : ExecutionPoint} {b : Block} {F : BlockValues}
    {recv pr : Nat} {argList : List Nat} {cur fr : List Slot} {test : Option (Cmp × Int)} {yes no : Nat}
    {out : List Fact} {S : DispatchSummary} {fs : Slot} {rows : List GraphArithmetic.Row} {envc : Nat → Int}
    (dec : decodeCallerAt (d + 1) source = some p) (reach : Reached p q) (hb : p.blocks[q.pc]? = some b)
    (hF : evaluateEffects p q b.ops = some F)
    (step : frameTargets p F (.call recv pr argList cur fr test yes no) = some out)
    (target : p.dispatchTargets.lookup pr = some S)
    (hfs : p.factsSlot = some fs) (hrows : F.store[fs]? = some (.facts rows))
    (hc : GraphArithmetic.Holds rows envc) (rangesC : GraphArithmetic.Holds (rangeRows p F.store) envc) :
    ∃ src P, decodeCallerAt d src = some P ∧ summaryOf P = some S ∧
      ⟨the remainder of dispatch_closed_sound's conclusion, verbatim⟩
-- dispatch_closed_nested_sound: the same with `.dispatch slot recv pr …`
```

**Proof structure.**
- **Base case, `d = 0`.** The target was decoded by `decodeFunctionGraph`, a leaf. With
  `decodeCallerNested_flat`, this is the flat setting of the existing `dispatch_closed_sound` and the new
  `call_closed_sound`, whose statements are unchanged.
- **Step, `d + 1`.** `decodeCallerAt_target` gives the target as `summaryOf P` with `P` decoded at depth `d`.
  - The step's conclusion is `application_summary_sound`, reached through `dispatchAdmitted_eq` or `callAdmitted`.
    It needs only `summaryOf P = some S`, `Returns`, and the well-formedness of `P`.
  - `P`'s own `Returns` already applies `P`'s targets through their summaries. Those targets are decoded at depth
    `d − 1`, and their soundness is the induction hypothesis at their own call and dispatch sites in `P`.
- **What the induction needs.**
  - well-formedness of decoded programs carrying targets: `entryComposes` and the `decodeFunctionGraph_wf`
    analogue;
  - `decodeCallerAt_target`.

  No new semantic argument: each level is an instance of the one application theorem.
- **Why acyclicity is needed.** The induction is on `d`, which is finite by construction. The definition-identity
  check of §3.1 additionally refuses structures that would represent recursion, so no level's summary depends on
  itself through a chain the model cannot see.
- **What is not proved.** No theorem relates the model's summary semantics to a concrete C execution beyond what
  L3 already states. M1 adds no claim of that kind.

**Direct-call resolution and the common soundness.** `callAdmitted` unfolds to `directResolves p pr` and
`applicationAdmitted …`, with the summary `S` the one at `p.dispatchTargets.lookup pr`. `directResolves`
contributes only that `pr` is a qualified direct target; its qualification (the pins and the definition identity)
is enforced by the routes and the checkers before decoding. Every soundness conclusion comes from
`applicationAdmitted` and `summaryOf`, exactly as for dispatch.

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

## 6. Transitive trusted premises: instantiation, provenance, disposition

Every premise of a direct callee, and recursively of its dependencies, ends up in exactly one place:
- **discharged** mechanically, with its reason recorded; or
- **propagated**, instantiated, into the caller's premise list.

Both checkers compute the callee's premise rows from its pinned normalized contract with the shared renderer
(`entry_premises` / `pathRows`), independently of each other. They refuse if any row is unaccounted for, or of an
unknown class.

**Instantiation.** Each callee row is instantiated against the actual call before it is discharged or propagated:
- **formals:** each callee formal is replaced by the caller's actual argument;
  - the receiver-path formal becomes the caller's path expression at level *k*, e.g. `c` → `req->_server_ctx`;
  - a value formal becomes the caller's literal or value formal;
  - a byte-source or size formal becomes the caller's own formal of that kind;
- **levels:** the callee's P*j*, W*j* and C*j* are renumbered to the caller's levels *k*+*j*;
- **resources:** the callee's R (its entry record) is the caller's R. This is the application's receiver identity
  (`e.root == recv` in `applicationAdmitted`), not an inference.

**Each propagated row carries both forms:**
- its **instantiated meaning** at the caller, e.g. "the object `c` designates is writable at member `cut`";
- its **original provenance**: the callee, its pins, its original key, and the call site. For example:
  `W0 write=cut [from g W0 write=cut, call at f.c:12, g unit 5e…, contract 9a…]`.

Nested propagation appends to the chain (`[from g … via h …]`), so the full provenance remains visible at the top.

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

**Discharge reasons.** Every mechanically discharged row is recorded in the receipt with its reason and site. The
reasons are a fixed vocabulary:
- `admission: entryMatchesEntry`, `admission: closureAt`, `admission: interfaceClosure`, `admission: permissionOk`;
- `composition: P<k+j>`;
- `identity: caller I1`;
- `subsumed: caller N1`, `subsumed: caller T1`.

**W and C rows remain trusted unless separately discharged.** No M1 mechanism discharges a W or C row:
- W is propagated, and the caller's own footprint check re-applies to it in the caller's layout;
- C is propagated and labelled imported at every depth.

**What this prevents:**
- **Concealment.** A callee premise missing from the caller's evidence refuses.
- **Promotion.** A propagated row keeps its class and its provenance chain. A C row is never rendered as
  established, at any depth.
- **Unbound identity.** The caller's receipt binds the whole dependency tree (§3.4): each node's pins and
  definition identity, and its premise set as rendered from its pinned contract.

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
/* level 1: a verified caller of g; one more declared write; g's result tested against a literal */
static int h(SConn *c, const char *at, size_t len) { c->owed = 2; if (g(c, at, len) < 0) return -1; return 0; }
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

The fixture uses a fixture-local `SConn` variant with an added `int owed` member. A call's result may only be
discarded or tested against a literal (the existing two-way `test` form). Returning a call's result directly, which
would need value-by-value routing, is not proposed.

**Required: genuine nested application, not flattened execution.** The qualification must establish each of these,
and refuses otherwise:
1. **h and g are verified as functions in their own right.** Each has its own receipt and graph, verified separately
   (`crust verify --function h` and `--function g`), and each is pinned by its caller.
2. **f's lowered graph contains no operation of h, g or `feed_impl`.** It contains exactly one `call` to h's pinned
   id, and an embedded `provider H direct` block whose graph is byte-identical to h's own verified graph. That
   graph in turn contains exactly one `call` to g and an embedded g block, which contains one `dispatch` to
   `feed_impl` and `feed_impl`'s embedded block. The harness checks this structure.
3. **f's outcome follows the summaries, not the callee bodies:**
   - a variant g′ whose summary has an additional class (one more literal return) changes the classes applied at
     h's call site, and then at f's;
   - substituting g′'s graph under g's pin refuses at h's binding;
   - substituting it under a correct new pin re-qualifies h, and changes f's receipt.
4. **The dependency tree in f's receipt** lists f (0), h (1), g (2) and `feed_impl` (3), each with its pins and
   definition identity.
5. **The propagated premises appear in f's receipt with provenance.** `W0 write=cut [from g via h]`,
   `W0 write=owed [from h]` and `C0 import=sconn_resumed [imported by g via h]`, each instantiated at f.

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
  - **cycle evasion attempts**, each still refused as a cycle (§3.1):
    - the same definition re-pinned under another effective contract;
    - the same definition under another verified-graph pin;
    - the same definition under another configuration;
  - depth 4 (one level beyond `feed_impl`);
  - 17 embedded graphs, reached by **repetition**: a DAG in which one definition is reached by enough paths that
    its occurrences, not its identities, exceed 16;
  - text over 4 MiB;
  - a limit exceeded with no provider verification performed: the route's recorded verification count must be 0.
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

**Independent correspondence (as check 115 does for E2).** Both checkers run without the lowering, on each caller's
accepted graph, with source variants that preserve line numbers. Every case must be accepted or refused as listed
below, with identical traces:
- **accepted:** f, h and g, each against its own graph;
- **refused:**
  - an extra direct call to h;
  - a call of h removed;
  - h replaced by a same-signature unpinned function;
  - the call's argument re-expressed through an alias;
  - the call moved into a different branch;
  - the result test changed.

**Non-vacuity:**
- **Kernel-checked witnesses** (`L3Witness`, `decide` only, on program terms constructed directly rather than by
  parsing text):
  - `callAdmitted` holds on a concrete caller with a direct target;
  - `call_summary_sound`'s hypotheses are all discharged, for a retained, a replaced and a null class;
  - **nested:** a concrete two-level structure. A depth-1 callee program `Pg` whose `dispatchTargets` hold a leaf
    provider's summary, and whose returns therefore pass through that summary. Its `summaryOf Pg` is the target of
    a `.call` in a depth-0 caller; `callAdmitted` holds there; and `call_summary_sound` applies with every
    hypothesis discharged, so a nested direct application is exercised in the kernel;
  - `dispatchAdmitted_eq` evaluated on the existing witnesses `wP`, `wS`.
- **Evaluated evidence** (`NonVacuity.lean`, interpreter): on the actual decoded synthetic chain
  (`decodeCallerNested` of f's nested kernel-graph text):
  - h's and g's summaries;
  - every class of f's call site applied;
  - all internal hypotheses holding;
  - each class covered by a nested return through g's summary.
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
  - its result may be discarded or tested against a literal (the existing two-way `test`), nothing else;
  - anything else is refused. There is no inlining and no `callLocal` fallback.
- **Both correspondence checkers (`allocator_correspondence.py`, `correspondence.cpp`):** each independently, from
  its own parse, without the lowering:
  - a source `call` event paired with the graph's `call`, as the `dispatch` event is today;
  - the direct binding: pins, the callee's canonical declaration, its canonical type against the call's;
  - suffix composition (§5): members, `within`, designations, nullability, the argument as a path read at level *k*;
  - premise instantiation and disposition (§6): the instantiated row set, each row's provenance, and the discharge
    reasons, compared with the route's premise list;
  - path-use accounting extended to call arguments;
  - trace identity between the two checkers;
  - the new contract key `calls: [{"function", "id", "argument", pins…}]` in both normalizers.
- **Route (`native_route.cpp`, `check.py`):** each independently:
  - computes the expanded dependency tree of definition identities (§3.1);
  - checks acyclicity and the depth and count limits *before* any provider verification (§3.2);
  - verifies each occurrence in its own unit, with no cache;
  - embeds the nested kernel graphs;
  - writes the receipt's `dependencies` tree (definition identity and pins per node, the parent edge, depth) and the
    limits applied.
- **Lean decoder:** `decodeCallerNested` enforces the same limits and depth convention on the text it receives, so
  a route that passed an over-limit structure would still be refused by the model.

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
   - `decodeCallerAt`, `decodeCallerNested`, `decodeCallerNested_flat` and `decodeCallerAt_target`.
   - The nested theorems (§4.1).
   - Definition identity, cycle rejection, the occurrence-counted limits.
   - The kernel reader and route recursion.
   - The two-level synthetic target with its genuineness checks (§8), controls and independent correspondence
     (§9); nested non-vacuity.
5. **Qualification.** The focused set, then one complete release-tier run, then hosted Linux.

M2, M2′, M4 and S1 are separate and need separate authorization.

| Increment | Size, relative to L3b + L3c |
|---|---|
| 1 | about 0.1 |
| 2 | about 0.3 |
| 3 | about 0.4 |
| 4 | about 0.5 |

The largest risk is in 4: well-formedness of decoded programs that carry targets.
