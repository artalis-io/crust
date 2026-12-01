# F1 frontend consolidation

Keep the typed CFG, ownership kernel, numerical semantics and witness checker fixed. The outstanding G4 operation is opening a caller's current package in a mutable call and resealing the initialized extent against the actual replacement child on each return. A numerical bound alone cannot grant the fresh caller loan.

| Layer | Annotated driver | Package overlay driver | F1 decision |
|---|---|---|---|
| Configuration | LibTooling and restricted compilation database | Pinned Clang driver, explicit project and system roots | Use the frozen driver profile for selected-definition admission. |
| Header discovery | Project-header scanner and in-memory filesystem | Redirect-only VFS, digested namespace and dependency list | Use the latter for configured inputs. The namespace also covers negative include probes. |
| Preprocessing | Rejects spelling before AST construction, including in otherwise unused headers | Native preprocessing, AST audit and time-dependent macro check | Keep global checks for effects outside function bodies, including file-scope assembly and symbol aliases. |
| Declarations | Clang declarations, attributes and original parameter types | Clang plugin plus JSON AST and ABI binder | Bind result provenance to a parameter declaration and position. Spelling selects an entry point, then the AST establishes the binding. |
| Expressions and places | C++ operand and binding visitors, resource-specific statement visitor | Python place and expression lowerers plus separate view-source path | First shared operation strips only parentheses and permitted implicit casts and resolves a direct binding. General lvalue, projection and sequencing lowering remains separate. |
| Control flow | C++ statement visitor | Path-oriented lowering, scalar branch inventory and successor checks | Retain original predicates, conditional evaluation and successor identity in a future shared lowering. |
| Evidence | Annotated verification and trust inventory | ABI-bound package roles, kernel execution, optional Lean replay | Standalone direct-return evidence is a provider-body judgment. Package and whole-CFG replay retain their existing scope. |

The configured driver records compiler identity, target, namespace digest, ordered search roots and flags. It accepts a restricted set of integer feature definitions and target plain-char flags. It refuses target changes and arbitrary driver flags. Compilation database import remains restricted to the older annotated route.

A parsed declaration can affect record layout, calling convention or link identity without executing code. Selected code can contain implicit evaluation in adjusted array parameters. The native audit checks selected declarations and direct call declarators where supported. Clearing it does not establish a transitive contract for every callee. The overlay verifier still requires verified or explicitly trusted effects for executed calls.

## First shared contract

For the common standalone subset the contract is a shared return from parameter position zero. Inline annotations and the external option select the same direct-return body rule. It requires a static single-definition provider, the expected parameter identity, and a single return of the permitted binding. The external route admits a single plain structure-pointer argument and identical result type. It introduces no allocator or destructor assumption. The returned permission depends on a valid caller loan. This check issues no CFG witness, entry ownership, extent or initialization judgment.

Run the configured admission driver with `crust-contracts --source unit.c --admit-function name` and the required include roots. Add `--shared-return-from 0` to require the provider result contract. An audited body receives `source_audited`. A successful provider check receives `verified_borrowed_return`. Absence of a proof is a refusal. Package overlays and other inline effects still require their existing binding rules.

## Architectural cost and remaining work

There are still two TU admission implementations, at least three source-lowering paths (annotated, package, acquired view), and four package schema versions. F1 shares one provider-body implementation and exposes configured admission independently of package roles. It adds driver surface and receipt validation. It does not reduce the count of full source languages or shrink the trusted compiler. The AST plugin and JSON dumper share Clang. Their comparison detects selected operand discrepancies but does not establish frontend refinement.

1. Establish production-versus-analysis token or AST equivalence for annotated TUs under the configured profile. A source may use the annotation switch to change the executable body. Replacing the annotated header scanner outright would remove an existing protection.
2. Factor declaration and ABI binding out of the role-group validator. Start with independently discharged caller inputs and explicit exit effects for release, transfer and inspection. Keep separate evidence requirements for assumptions and definitions. Removing the required roles from the schema without replacing their proof dependencies would be unsound.
3. Share expression evaluation sites, declaration-bound places and source edges before porting the remaining provider roles. Preserve side effects, operand identities and required conversions in correspondence tests. Use the fixed suites to measure ownership-engine reachability after each migration.
4. Retire duplicated visitors and schema-specific lowering only after compared judgments and negative tests cover their callers. Resume G4 only after these frontend boundaries and the frozen results have been reviewed.

## Frozen implementation measurements

Physical lines in top-level Python and C++ source/header files, excluding tests, CMake and generated binaries, changed as follows. The baseline uses the archived G4 candidate. The F1 column uses the post-review snapshot.

| Directory | Baseline files / lines | F1 files / lines |
|---|---:|---:|
| General Clang admission | 2 / 616 | 3 / 730 |
| Annotated frontend | 5 / 1,310 | 5 / 1,282 |
| Contract frontend | 14 / 4,301 | 14 / 4,337 |
| Total | 21 / 6,227 | 22 / 6,349 |

The net increase is 122 lines. The shared body check removes duplicate implementation pressure for this effect. A net simplification of the complete frontend has yet to be demonstrated.

## Independent review

Clang writes literal dollar signs doubled in Make-format dependency output. The previous shell-word parser could report the wrong header digest when both filenames existed. The configured reader now decodes that format and requires the main source in the frozen inventory. Tests cover two distinct header contents and special characters. The reviewer also identified a required premise on direct returns. A returned pointer can equal its input even when the caller cannot borrow through it. The standalone receipt explicitly requires live shared permission on the input and limits the returned permission to that loan.

The comparative regression checks matching inline and overlay outcomes for parenthesized returns, returning another binding, a hidden write, an adjusted parameter and a prior redeclaration. Configured-only cases include macros with different execution effects, a volatile pointer and a compiler attribute. These tests are evidence for the narrow common rule only.

## Frozen adoption comparison

| Cohort | Native compile | Configured selected-body audit | Whole selected definition with trust | Separate conditional client judgment |
|---|---:|---:|---:|---:|
| Original production set | 17/17 | 15/17 | 3/17 | 1/17 |
| Earlier holdout | 6/6 | 5/6 | 0/6 | 0/6 |
| Independent F1 holdout | 6/6 | 6/6 | 0/6 | 0/6 |

The configured column is a parallel diagnostic measurement. Existing selected-function ownership reachability remains 3/17, 0/6 and 0/6. All three configured refusals were miniz translation units over the 96 MiB JSON budget. Project-specific preprocessing workarounds would be misplaced. The available Clang AST already contains the declarations. Emitting only selected definitions plus the ABI and declaration dependencies they reference would address the transport limit without making the reachable executable audit optional. Any pruning of the export needs a completeness check on the selected body, original declarators and reachable calls.

For Keel and Hull, passing the configured audit identifies a useful next experiment. Bind standalone release and transfer contracts to actual pointer and allocator parameter declarations, lower through existing resource operations, and replay the resulting graph. Retained callbacks and asynchronous retirement remain distinct semantic gaps. Historical production certificates do not count toward this experiment. [Per-function measurements and reproducibility instructions](../tests/ownership_adoption/f1_holdout/README.md)

## Local qualification

The frozen candidate passed 81/81 native-tree CTest cases and a fresh sanitizer build with consumer directories physically absent passed 60/60. The isolated run also replayed constructor and borrowing-client graphs, the integer differential suite and package witnesses. All 24 formal/differential qualification commands passed locally using the existing digest-checked Lean module cache. Five general receipt suites replayed: json-c, HTSlib acquired-resource borrowing, first-member projection, conditional replacement and the empty-inventory constructor. Those results retain their contract assumptions and existing theorem scopes. Kernel, package, public annotation header and formal model source bytes matched the archived baseline. No hosted candidate qualification was performed.
