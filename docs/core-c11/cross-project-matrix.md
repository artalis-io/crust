# Cross-project requirements matrix

The per-feature table in the [language inventory](language-inventory.md) gives site/function/file frequency. The [machine-readable matrix](data/matrix.json) joins each feature to target configuration, representative source locations, classification, current implementation and proposed obligation. A code can have a narrower safe subcase.

| Class | Constructs | Existing support | Design decision |
|---|---|---|---|
| A | scalar_decl integer_conversion arithmetic | Typed integer CFG/Lean for admitted profiles | Retain target types, all intermediate conversions and range obligations. Floating payload operations require separate treatment. |
| A | bitwise compound_assignment | Arithmetic only for admitted operators | Unsigned modular payload computation; prove shift widths and intended representability for resource uses. |
| A | pointer_decl address_of dereference member | Restricted declaration and place lowering | Track base, offset, compatible type, alignment and access; no entitlement from unowned pointers. |
| A | struct aggregate_field assignment | Owned fields in restricted package profiles | General field places and move/initialize operations; preserve partial obligations at joins. |
| A | InitListExpr DesignatedInitExpr CompoundLiteralExpr | Partial frontend | Lower initialization by actual evaluated subobjects. Block compound literals have storage lifetime; escaping their address fails. |
| A | ArraySubscriptExpr pointer_arithmetic | Partial view/byte CFG, relational subset | Prove array identity, element-width scaling, representability, bounds and initialized reads. |
| A | ConditionalOperator short_circuit ForStmt WhileStmt DoStmt SwitchStmt GotoStmt LabelStmt | Branches supported in parts; general loop/switch induction open | Lower original edges and prove effects on each reachable path. Preserve cleanup and fallthrough. |
| C | inc_dec nested_assignment | Only constrained expressions | Split only when sequencing, conversions, address evaluation and observability agree. Standalone ++ is an ordinary core operation. |
| B | direct_call | Declaration-bound subset and package-specific contracts | Typed effects at actual arguments; a callable function is not automatically trusted. |
| B | indirect_call | Selected historical dispatch; no general sealed provider proof | Prove admissible target set and stability. Retention and interference need E. |
| B | pointer_cast | Exact-type standalone binding; limited projections elsewhere | Restrict to provenance-preserving conversions with proved access type. Isolate raw reinterpretations as D. |
| D | pointer_integer | General round trips excluded | Use explicit domain bridge for OS or tagged handles; never infer storage lifetime from numeric bits. |
| D | union union_member | No general active-member calculus | Use checked discriminant plus separate fields if ABI permits. Union membership counts do not measure actual type punning. |
| D | variadic builtin attribute | Native audit restricts effects; individual primitive rules | Review ABI and executable effects per declaration. Separate ordinary library builtins from compiler intrinsics; pure attributes need no trust. |
| D | GCCAsmStmt MSAsmStmt vector_type | Outside general CFG | Preserve optimized kernels behind checked footprints; review platform constraints and clobbers. |
| E | AtomicExpr atomic_type thread_local volatile_read volatile_write | No general memory-order/interference judgment | Require synchronization/retirement or a narrow platform boundary. Volatile is not a synchronization operation. |
| F | flexible_array | No general tail-layout proof | Exclude implicit trailing extent; consider a described, aligned trailing allocation at a boundary. |
| A | macro_expansion | Configured preprocessing and operand checks | Admit by expanded semantics, preserve hidden evaluations, configuration and source identity. |
| A | other_binary | Partial scalar lowering | Comparisons and other operator kinds require type-specific semantics; comma expressions require sequencing. |

## Resource signals

Columns count **distinct direct-call sites** matching the recorded callee patterns. These observable signals are neither disjoint nor counts of semantic ownership transactions. Unwrapped assignments, non-C backends and indirect calls can hide lifecycles. [Matched patterns, locations and affected functions](data/coverage.json) · [Manually traced identities and obligations](data/resource-patterns.json)

| Signal | keel | hull | bitnet.c | inkleberry | otto |
|---|---:|---:|---:|---:|---:|
| heap and cleanup | 568 | 2432 | 1168 | 78 | 5743 |
| region and frontier | 14 | 143 | 84 | 7 | 386 |
| transfer / reference accounting | 96 | 451 | 56 | 169 | 45 |
| mapped or protected storage | 0 | 40 | 34 | 2 | 95 |
| external OS handle | 27 | 418 | 18 | 3 | 134 |
| registration / retirement | 273 | 296 | 69 | 23 | 51 |
| VM ownership interface | 0 | 10940 | 0 | 0 | 0 |
| thread / device interference | 35 | 495 | 101 | 16 | 143 |
| byte ranges and initialization | 127 | 570 | 30 | 70 | 241 |
| packed or vector kernels | 0 | 16 | 890 | 0 | 7 |

## Priorities across the measured families

| Capability | Security and performance stakes | Frontend and proof cost | Adaptation or audited alternative |
|---|---|---|---|
| Typed arithmetic, fields and control flow | Wrong stride, byte count or cleanup edge can invalidate every downstream ownership proof. Hot paths need zero bookkeeping. | Medium to high shared lowering and edge validation; reuse admitted scalar semantics. Loops need inductive state. | Prefer checked products and simple expressions; audit arithmetic helpers only with exact operand widths. |
| Conditional allocation, transfer and initialization | Leaks, duplicate release, stale spans and disclosure of unwritten bytes. Copying can dominate throughput. | Medium declaration binding and high cross-call composition cost; reuse existing CFG operations. | Preserve allocator instance, success discriminator and initialized prefix; isolate actual allocation primitives. |
| Regions and shared backing | Rewind or unmapping can invalidate many aliases. Bulk reclamation and zero-copy model access matter. | Medium frontend work, high proof cost for ordered marks and shared last-release. | Carry mark provenance and map lifetime; defer complex aliasing. |
| Callback tables and VM handles | Wrong target or rooting policy can free live native memory. Indirection often forms part of the ABI. | High contract compatibility and target-stability cost. | Keep sealed tables and explicit roots; audit runtime primitives with failure effects. |
| Retained I/O, device transfers and workers | Late access after teardown. Blanket synchronization can destroy overlap. | High new retirement and interference proof cost. | Keep per-operation completion evidence, audit backend primitives and defer unverifiable clients. |
| SIMD, packed data and foreign kernels | Wrong alignment, lane tail or block size can exceed a valid span. Scalarizing may defeat production performance. | High effort to prove intrinsic or device semantics directly. | Check wrapper geometry and trust narrowly scoped native kernels, retaining architecture-specific testing. |
