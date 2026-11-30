# Verification boundary and design decisions

The judgment concerns executions of one preprocessed C11 translation unit, under specified function effects, in a single thread. Certification requires every normal return to discharge its linear obligations. Divergence does not establish eventual release. Abort, nonlocal exit and signals need distinct semantics before admission. Bounds, provenance, effective type, alignment, arithmetic, data races and allocation size remain separate obligations. No whole-program memory safety follows.

## Research decisions

Rust MIR separates type checking and place operations from the borrow checker. Adopt the separation and explicit invalidation. C offers neither Rust's typed moves nor its alias discipline. A C declaration attribute attaches metadata to a declaration and cannot propagate permissions through a byte copy. [Rust compiler guide](https://rustc-dev-guide.rust-lang.org/borrow_check.html)

NLL computes lifetimes over program points. Polonius separates initialization, liveness and loan relations. Defer inferred end points until all alias-producing operations and escapes are represented. A last syntactic use before a loop back-edge can precede another dynamic use. [Polonius](https://rust-lang.github.io/polonius/)

Cyclone's region discipline motivates outlives constraints. A resettable region needs a fresh lifetime for each reset. Checked C tracks pointer bounds and invalidates facts affected by mutation. Its spatial contracts and compiler dialect would add independent obligations here. [Cyclone](https://cyclone.thelanguage.org/) · [Checked C dataflow](https://github.com/checkedc/checkedc-clang/blob/main/clang/docs/checkedc/Dataflow-Analysis-for-Collecting-Facts.md)

Use Clang's typed declarations and source manager. The Static Analyzer ownership attributes express allocator families, but warning-free exploration cannot certify exhaustive coverage. Clang's dataflow framework illustrates joins and fixed points. Lifetime Safety focuses on dangling references. Neither directly supplies linear discharge on every return. [Ownership attributes](https://clang.llvm.org/docs/AttributeReference.html#ownership-holds-ownership-returns-ownership-takes) · [Dataflow](https://clang.llvm.org/docs/DataFlowAnalysisIntro.html) · [Lifetime safety](https://clang.llvm.org/docs/LifetimeSafety.html)

Separation logic explains how a unique capability lends limited authority while retaining an obligation to regain it. RustBelt's lifetime logic models unsafe library abstractions at greater generality than this kernel requires. Retain the distinction between possession and current access authority. [RustBelt](https://people.mpi-sws.org/~dreyer/papers/rustbelt/paper.pdf)

## Concrete specification

Let O map storage places partially to fresh resource names, L map loan places to (resource, mode), and A be the live resources. Places denote bindings, distinct from both pointer representations and pointees. Each tracked local has independent initialization and permission validity conceptually. A moved-from C object may still hold its former bits. Any use treating those bits as authority fails.

| Obligation | Predicate on accepted executions |
|---|---|
| O1 | For each r in A, at most one p satisfies O(p)=r. |
| O2 | A move p→q requires q empty, transfers exactly O(p) and clears p. The set of live resources stays fixed. |
| O3 | Every access names a live resource through a bound place. Writers need exclusive authority. |
| O4 | A move source must acquire a fresh valid binding before use. |
| O5–6 | Destruction removes r from A and consumes its owner. Every access and destruction requires membership in A. |
| O7–8 | For each r, an exclusive loan implies exactly one loan for r. The owner cannot access r during exclusive lending or write during shared lending. |
| O9 | Destruction requires the loan preimage of r to be empty. |
| O10 | Every loan targets a live resource for its entire usable interval. Region references additionally require a live parent generation. |
| O11 | At normal exit every local owning obligation has been discharged or exported via contract. |
| O12 | Every externally visible effect must be subsumed by the audited contract for the linked definition. |

With two allocations from one site on different iterations, site identity can merge simultaneous live resources. Only rename identities bijectively within a whole state. Joining owner maps and loan maps separately also loses correlation. Branch over both successors when feasibility is unknown. A failing abstract path can reflect an infeasible C path, so a rejection need not establish a concrete runtime bug.

## Contract and region extension obligations

A function summary must bind its inputs and result to symbolic resources and state which capabilities survive normal return. A consuming argument alone cannot imply deallocation. A queue insertion can consume a handle while retaining the object. Borrowed returns require an explicit origin and the result loan must survive the call. Check argument overlap before applying effects simultaneously. Calls with multiple ownership effects in unsequenced C arguments require rejection unless every allowed order is covered.

Use separate object and arena identities. Each region allocation produces a child object in the current generation. Reset requires authority over the region and proof that all capabilities reaching old children are relinquished or explicitly invalidated. A parent move preserves child identities. No individual child destruction and no implicit privilege to mutate children through the arena handle. Nullable owner creation requires separate success and failure successors. The core models a known null separately from a place with invalid permission. In particular realloc failure retains ownership while success invalidates the old pointer even when its address is reused.

## Threat model and qualification gates

The TCB includes the actual preprocessed configuration, Clang parser and target ABI, lowering, worklist implementation, toolchain and trusted linked contracts. Source with different analysis-only behavior can trivially omit an operation with a conditional directive. Equivalence of production and verification preprocessing modulo annotation erasure is a distinct supply-chain assumption until mechanically checked. CRT, allocator, callback retention and physical retirement require external evidence. CI must pin the TU list, configuration, compiler, headers and boundary inventory independently of designations found in source. A checker that discovers zero annotations cannot detect removal of the final designation by itself.

Default-deny AST lowering is necessary even for apparently pure subtrees. VLA bounds can execute calls, and declaration cleanup attributes can execute implicit operations. Pointer assignment except checked transfer, arithmetic, pointer/integer conversions, void and qualifier casts, byte copies, struct copies, aggregates, unions, interior projections, double pointers, global/static access, callback and indirect calls, variadics, nonlocal jumps, inline asm, flexible arrays, atomics, volatile, signals and concurrency require distinct effect rules before admission. Never replay compiler commands from input. Hostile parsing also needs process isolation and resource limits for production deployment.

C11 is the only target standard initially. Qualify a later language or Clang release by auditing changed AST nodes, implicit operations, preprocessing and regression results before changing the pin.

## Milestone gates

1. Freeze per-operation rules and executable examples. Maintain separate proof and implementation ledgers.
2. Validate ownership transfers and all CFG edges independently of C.
3. Validate the frontend's accepted grammar, compilation configuration and annotation provenance before expanding control flow.
4. Introduce explicit loan ends and audited relational contracts before borrowed returns. Model nullable and generation-bearing effects before exposing arena APIs.
5. Reassess the Keel body-reader lifecycle once allocator families, projections and aggregate ownership are available.
6. Qualify with differential execution, mutation, sanitizers, fuzzing and independent review. Each false negative requires a narrower admission rule or a semantics-preserving fix.

### Composition of verified definitions

A direct call to a previously verified static definition in the same translation unit uses a closed summary. Its void result and plain int parameters carry no tracked permission. Actual arguments are int parameter reads or int literals, so evaluating argument expressions cannot consume caller permissions. The callee checks its own local obligations at each normal exit. Its summary therefore acts as the identity on the caller's resource state, and the caller inherits every transitive trusted assumption from the callee. The IR dump elides this identity transfer. Successful callee verification and absence of pointer escape are frontend refinement obligations. A static definition fixes the linked callee identity. Recursion, later definitions, interposable definitions and calls to rejected or unverified bodies have no such summary.

Freshness at a trusted creation boundary is relative to every live resource, including resources in suspended caller frames. An inspector, mutator or destructor must confine its resource effects to the declared argument. Without these frame conditions, reusing a verified callee summary would be unsound.
