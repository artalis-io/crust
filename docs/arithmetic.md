# G3.5 arithmetic audit

## Baseline and design choice

The G3 candidate contains a C integer interpreter in its Python source lowerer. The C++ kernel sees immutable extent symbols, literal byte windows and ownership state. Lean replays the latter. Calling all three an arithmetic engine would hide an important boundary: a correct proof about an extent token cannot establish that the C allocation argument was evaluated in the right integer type.

| Location | Baseline representation or reasoning | Decision |
|---|---|---|
| contracts/check.py, admission/translation.py | Native predefined macros, separate size-width probe | Use one checked target profile for sizes and standard integer limits. |
| contracts/lower.py | Value tagged with a C type; literal or symbolic terms; per-path bounds, affine predicates, constant folding, sizeof tokens, status and pointer terms | Extract numeric transfer from resource effects. Preserve intermediate conversions even when a value-preserving cast can share a normalized solver term. |
| contracts/arithmetic.py | Sparse affine half-spaces and bounded Fourier–Motzkin elimination on rational relaxations | Retain only for obligations involving relationships among inputs. An infeasible relaxation proves a path impossible; feasibility alone proves no integer witness. |
| contracts/view_source.py | Lower subclass, separate shift/comparison evaluator for a fixed entry inventory | Share numeric evaluation. Continue using the profile-specific resource and initialized-prefix rules. |
| contracts/initialized_client.py, init_correspondence.py | Literal byte indices checked against public prefix, independent source operand check | Keep the distinction between an index, a field slot and an initialized extent. |
| kernel/kernel.cpp, kernel/reader.cpp | Size-width and literal admission, allocation extent tokens, ordered-subtraction containment and disjointness, initialized-prefix endpoints | Factor concrete window predicates. Preserve backing identity and permissions in the kernel. |
| formal/lean/ResourceCFG.lean | Natural-valued windows and literal table, graph well-formedness, executable state transitions and witnesses | Require checkable machine-width arithmetic at the numeric boundary. |
| package/package.cpp, package trace programs | Opaque size identity for release compatibility; bounded protocol experiments | Opaque identities allow equality only. The trace programs remain qualification fixtures. |
| src/production and milestone-specific Lean models | Separate parser ledgers, append budgets, growth, search and composition proofs | Historical evidence retains its existing labels. No dependency from scalar rules into this machinery. |

For a count scaled by element width, representability of the product is a prerequisite to comparing it with a byte extent. For a window, prove offset ≤ capacity and length ≤ capacity − offset before forming its end. Check initialized coverage separately on reads. A numeric proof cannot establish which allocation backs a pointer, whether pointer subtraction is defined, or who may write the bytes.

An exact evaluator handles closed terms. Typed intervals and path-local affine facts suffice for the existing symbolic consumers. Bounds learned on one path stay in the corresponding path state. The CFG verifier retains distinct reachable states at joins. Neither a nonlinear solver nor general heap reasoning is needed to preserve G3.

## C11 interpretation

Integer promotions precede arithmetic in C. For ordinary binary arithmetic and comparisons, the usual conversions determine a common operand type. Shifts promote their operands separately. The two sides can have different types. C rank distinguishes long from long long even when their widths coincide. An explicit cast can narrow a value before a later implicit widening. Folding the second conversion into the first without its intermediate type can change a result.

Unsigned conversion takes the residue modulo one greater than the destination maximum. Resource-size proofs can require the stronger value-preserving property. Signed conversion outside the destination range requires implementation evidence. Signed overflow, division by zero, an unrepresentable signed quotient and invalid shift counts cannot supply resource facts. Signed right shift of a negative value is implementation-defined. Relational reasoning over mathematical integers requires a proof that the relevant machine evaluation agrees with that interpretation. C11 rules relevant to this profile are §§6.2.5, 6.3.1.1, 6.3.1.3, 6.3.1.8 and 6.5.5–6.5.9. [WG14 N1570](https://www.open-std.org/jtc1/sc22/wg14/www/docs/n1570.pdf)

## Interface and abstract domain

The source-level representation is `Value(term, type, derivation)`. The type identifies a standard C integer type. The target profile maps it to rank, signedness and limits. A term denotes a normalized value. The derivation retains operand order and intermediate types for literals, casts and operations even when normalization can eliminate a value-preserving cast. CFG slots for allocation extents denote captured values. Slot numbers have no arithmetic interpretation.

Resource lowering invokes `Scalars.convert`, `binary`, `index`, `equal` and `decide` against the current path. A comparison requires operands converted to the same arithmetic type. Shifts require independently promoted operands. Established and contradicted are universal judgments under the current premises. Unknown leaves both outcomes possible. Unsupported means the domain cannot interpret the query or exceeded a budget. A required proof must be established. In particular, proving the opposite branch infeasible requires a contradiction, independent of how often the branch ran in native tests.

A path denotes valuations satisfying every typed parameter interval and every linear inequality in its premise list. Intersection with the taken comparison refines that path. Alternatives retain separate path contexts. The numeric layer does not merge a union by conjoining the predecessors' constraints. The Lean interval hull contains both inputs. A symbolic modulo conversion is an opaque term bounded by its destination type. Numeric equality of two opaque extents permits sized release only after the ownership layer has established allocator, base and permission compatibility.

Closed expressions support comparisons, checked addition, subtraction and multiplication, truncating division and remainder, restricted unsigned shifts, negation, and unsigned complement. The initialized-construction profile further requires value-preserving conversions. A C operation can be defined yet unsuitable as a size proof, including unsigned arithmetic whose mathematical result wraps. General bitwise binary operations, signed right shifts and symbolic division remain outside this domain. Symbolic addition, subtraction and unsigned multiplication require representability. Elimination handles multiplication by a constant as linear. A general product can use interval bounds but cannot serve as a nonlinear theorem. Elimination removes variables and refuses an expansion over 512 rows or oversized coefficients. Evidence serialization has separate limits. No external solver is required.

## Independent checking and correspondence

The shared Lean CFG contains executable integer expressions and arithmetic checks. Closed-expression replay checks a postfix derivation against a target width profile. Each step supplies an operation, result type with rank, and claimed value. Lean recomputes it. Affine replay accepts a contradiction only if nonnegative weights on the supplied premise rows cancel every variable and give a strictly positive constant. The kernel's byte-window record includes the view slot, target width, offset, length and endpoint. The CFG checker reconstructs the required records from the supplied graph. [Lean specification and theorem boundaries](../formal/lean/RESOURCE_CFG.md)

A separate native Clang traversal inventories arithmetic operand types and evaluates closed integer constant expressions. The driver checks the inventory against JSON AST lowering and compares eligible constant extents to the emitted numeric values. Both traversals share Clang's parsing and target configuration. For affine reasoning, a checked combination establishes inconsistency of its premises. An omitted symbolic source predicate, a wrong mapping from a premise variable to a CFG operand, or deletion of an entire arithmetic obligation together with its proof remains a correspondence risk. Interval replay recomputes symbolic sum, difference and four-corner product hulls, conversions, inequalities and representability relative to supplied input boxes. Every one-way scalar branch in an ordinary source-derived graph requires an infeasible-successor proof bound to its retained edge and excluded block. Deleting the branch condition record and the proof together is detected for this class. The mapping of the submitted premise rows to the predicate of that specific C edge remains open. The target macro probe, preprocessing configuration, source-to-CFG lowering, and external allocator effects remain trust boundaries.

## Development boundary

G4 symbolic invariants would consume facts at control-flow boundaries. Before admitting them, give each symbolic obligation a stable CFG use site and typed operands, enumerate the obligations independently at those sites, and replay the path or interval premises there. A negative fixture should delete an obligation and its proof together and still fail. This is a coverage and provenance problem. Enlarging the arithmetic domain would not solve it. HTSlib acquisition through realloc with a null base remains a separate conditional ownership effect.

[Reproduction commands and local qualification results](g35-qualification.md)

## Before and after on the same applications

The baseline is the local verified-initialization tree on top of commit `8a37680`. All 295 files in its prior qualification input manifest matched. The comparison uses the same constructor-to-borrow and json-c C sources, contracts, Clang and native profile.

| Measure | G3 | Arithmetic candidate |
|---|---:|---:|
| Lines in arithmetic.py, lower.py, view_source.py and witness.py together | 1,429 | 1,748 |
| Source numeric transfer paths for ordinary lowering and acquired views | Base evaluator with a view-specific operator implementation | One scalar evaluator, with profile-specific admission |
| Numerical representations needed at the source, CFG and proof boundaries | Typed value, solver row, extent slot, literal window | Typed value with derivation, solver row, extent slot, literal window |
| Separate target size probes used by the source arithmetic paths | 2 | 1 |
| Constructor, destructor and public client CFG witness bytes combined | 1,449 | 1,569 |
| json-c construction, mutation, destruction and public client CFG witness bytes combined | 2,717 | 2,717 |
| Constructor receipt bytes without Lean replay | 19,413 | 20,290 |
| json-c receipt bytes without Lean replay | 93,195 | 109,360 |

All seven serialized CFGs were byte-identical across these measurements. Median end-to-end times over three alternating invocations were 4.43 s and 4.68 s for the constructor fixture, and 8.67 s and 7.70 s for json-c. Qualification was running on the same host, so these numbers establish workload scale only. Larger receipts include separately serialized arithmetic derivations. The design improvement is a single source-level numeric transfer API and a smaller trust boundary for checked arithmetic results. Adding proof evidence and conversion checks increased the implementation size.

[Arithmetic consumers and operation-bound extent replay](arithmetic-binding.md) records the first independently derived use-site judgment and its production results.
