# Scalar field readers under a conditional entry contract

The reviewed baseline is C9 at `25dfd6b`. This work is uncommitted. The [frozen population and properties](../../tests/ownership_adoption/generality/registration.json) are unchanged.

## Measurements

| Stage | Frozen contracts, out of 52 | Separate E13 trial, out of 3 |
|---|---:|---:|
| Contract form | 36 | 3 |
| Receiver | 36 | 3 |
| Signature | 17 | 3 |
| Layout | 17 | 3 |
| Lowering | 0 | 3 |
| Resource checker accepted | 0 | 3 |
| Registered read set and no writes under E13 | — | 3 |
| Registered property without E13 | 0 | 0 |
| Meaningful resource transitions verified | 0 | 0 |

All 52 [rerun rows](../../ci/evidence/scalar-fields-2026-12-22/rerun.json) match C9, including diagnostics. Both routes refuse all 52. The historical diagnostic comparison agrees on 37 first reasons. The other 15 still have different wording or first refusals. The rerun tool has no separate layout counter. All 17 signature admissions reached body diagnostics after layout. Nine fail on scalar conditions, five on computed returns, one on the size_t initializer, one on an automatic declaration and one on the loop. The original hdr_append row and its separate corrected-property track remain unchanged.

The registered unit is the alignment revision `ee63966dcffc2f9392d22fb4d2d8f1f1cf8a3278`. It is independent of the product Keel pin. Each trial adds only `entry.predicate` to the prepared direct contract. The original functions and read-only properties are unchanged.

| Function and receipts | Exact ordered field tests | Null | Enumerated paths |
|---|---|---|---:|
| stream_begun [native](../../ci/evidence/scalar-fields-2026-12-22/begun.native.json) [reference](../../ci/evidence/scalar-fields-2026-12-22/begun.reference.json) | mode equals STREAM, headers sent | excluded | 3 |
| stream_open [native](../../ci/evidence/scalar-fields-2026-12-22/open.native.json) [reference](../../ci/evidence/scalar-fields-2026-12-22/open.reference.json) | mode equals STREAM, headers sent, stream ended is zero | returns 0 | 5 |
| stream_can_begin [native](../../ci/evidence/scalar-fields-2026-12-22/can_begin.native.json) [reference](../../ci/evidence/scalar-fields-2026-12-22/can_begin.reference.json) | headers sent is zero, stream ended is zero, mode differs from STREAM | returns 0 | 5 |

The two routes agree on graphs, correspondence, trust and guarantees. Lean accepted each reference replay. All three are read-only shared loans with trivial resource preservation. The checkers enforce the read sets through the complete single-expression syntax and contract comparison. No returned predicate value becomes a call summary.

Each receipt carries 14 premise lines. Three describe allocator interfaces, nine cover E1d through E9, one covers tracked interference and one is new. **E13 remains undischarged.** On the live arm the caller provides valid initialized representations, permission to read and non-interference for body_mode and headers_sent, plus stream_ended for open and can_begin. Initialization of hdr_len and hdr_cap gives no such evidence. Const grants no interference guarantee. Neither flags nor enums are restricted to a set of named values. The trial retains the original live child and descriptor premises even though the body reads neither. On a null receiver no member, child, loan or initialization is required. A live receiver with a null child is a different state, admitted only by a separate child-nullable contract.

## Representation and semantics

* The complete configured KlHttpResponse is 344 bytes, alignment 8. The direct borrowed root, descriptor, hdr_buf child, hdr_len and hdr_cap keep their C9 identities. Root storage remains allocator independent.
* The conditional view names declarations in that record and fixes byte offsets. headers_sent at 44 and stream_ended at 116 are signed 32-bit int. body_mode at 48 is a four-byte enum compatible with unsigned int. The view uses the actual member through its declaration identity. It creates no graph cell or second owner. Other unmodeled storage keeps C9 restrictions, including function pointers. No initialization or permission follows from layout.
* [The lowerer](../../src/frontend/lowering.hpp) admits a direct const shared receiver, no other parameters, an int result and a single return. The predicate is a homogeneous left-associated chain of two to four operands. `all` and `any` encode conjunction and disjunction. Only an initial `live` in a conjunction admits a nullable receiver. No evaluation follows a decisive left operand. There are no calls, stores, escapes, volatile or atomic loads, mixed logical trees or arbitrary expression conversions.
* `nz` and `zero` represent int truth and logical negation. `eq0` and `ne0` compare int with literal int zero. Signed int remains int after promotion. Negative nonzero values are true. `eq` and `ne` compare an enum member with an implicit enumerator from that enum. Both conversions to unsigned int must occur in the AST. STREAM has int value 3, preserved by conversion. The initial profile excludes explicit enumerator initializers. The full logical expression returns int 0 or 1.
* The [reference](../../src/contracts/allocator_correspondence.py) and [native](../../src/correspondence/correspondence.cpp) checkers reconstruct the ordered read plan independently, including skipped operands. The reference uses declaration IDs, enum membership, implicit numbering and separate compiler layout probes. Native also checks the configured Clang types and enum values. Both resolve a same-name typedef and tag only when they denote one declaration. A named incomplete struct declaration introduced by a pointer field occupies no storage. The actual field stays in the layout.
* Receiver presence uses the existing root alternative and `present`. Each field test uses the existing two-target `edges` and both successors are checked. Negation reverses targets. This conservatively forgets value correlations. The graph alone carries no field read authority. It needs the bound contract, source correspondence and premises. Attempts to infer arithmetic from these choices remain outside the profile.

## Formal gate and qualification

The [20 statements with axiom dependencies](../../ci/evidence/scalar-fields-2026-12-22/statements.txt) compile separately against the pinned model. [Fields](../../ci/evidence/scalar-fields-2026-12-22/Fields.lean) proves entry cells cannot supply an initialized integer and reuses the live rebasing and null-invocation theorems. [Predicate](../../ci/evidence/scalar-fields-2026-12-22/Predicate.lean) proves exact source and continuation traces including failed reads and skipped operands. [Project](../../ci/evidence/scalar-fields-2026-12-22/Project.lean) proves resource successor coverage of successful traces. [Total](../../ci/evidence/scalar-fields-2026-12-22/Total.lean) discharges presence for the pinned root bindings and totality for the three live views under initialization. The abstract places in these lemmas stand for the fields resolved by correspondence. The proof does not verify Clang, the lowerer or the correspondence implementations. ResourceCFG, DirectRecord, the kernel, compiled reference and qualification limits are unchanged.

[Focused results](../../ci/evidence/scalar-fields-2026-12-22/qualification.json) cover 24 checks including the three production trials. The synthetic disjunction enumerates six paths. The combined nullable test enumerates eight choice sequences, including duplicate null executions because the existing correspondence walker also enumerates the independent child choice. No child is read or premised on the null arm. Negative tests include wrong layout, skipped reads, swapped control, altered literals, missing trust, coordinated source and graph changes, side effects, qualification and a pre-normalized exclusive contract. The [direct suite](../../ci/evidence/scalar-fields-2026-12-22/direct-records.json) passed 20 cases and three corruptions. The [partial suite](../../ci/evidence/scalar-fields-2026-12-22/partial-records.json) passed 12 and five.

Earlier qualification harness attempts exposed a temporary-path alias, an omitted reference layout callback and a wrong edge in a mutation fixture. These were corrected before scoring. The coordinated mutation initially had different refusal classifications. The reference trace now names the same refusal and the test requires equal traces. This was focused local qualification. No full release or hosted closure was requested for this implementation.

After review, allow 1–2 working days for release integration and the immutable regression. Budget 1–2 days to assess whether real callers can discharge E13. That assessment will determine whether any conditional result can move onto the frozen track. No verified caller or meaningful resource transition is claimed. [L0 linkage](l0-general-linkage.md) is a separate review.

## Replay

Run the [formal replay](../../ci/evidence/scalar-fields-2026-12-22/replay.sh) with Bash and an absolute pinned `LEAN` path. The [qualification wrapper](../../ci/evidence/scalar-fields-2026-12-22/qualification.sh) takes `BUILD`, `KEEL`, `CLANG`, `LEAN` and `SYSTEM` as environment variables. Use the registered checkout for `KEEL` and the SDK include directory for `SYSTEM`. The local build used Clang 22.1.8 on arm64 macOS with sanitizers, production qualification and external contract tests enabled. The [implementation hashes](../../ci/evidence/scalar-fields-2026-12-22/implementation.sha256), [local binary identities](../../ci/evidence/scalar-fields-2026-12-22/local-binaries.sha256) relative to the build's src directory and [receipt hashes](../../ci/evidence/scalar-fields-2026-12-22/receipts.sha256) pin this run. The two historical regression suites were run separately.
