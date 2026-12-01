# Guarantee ledger

Implementation evidence is scoped to typed IR and to constructs the frontend actually lowers. See formal/ for the exact theorem statements and evidence. No implementation correspondence theorem has been established.

| Guarantee | Specified | Implemented | Tested | Formally established in abstract model | Implementation correspondence | Limitations |
|---|---|---|---|---|---|---|
| Nullable shared inspection returns the declared scalar from the executed field load | Declaration-bound, framed provider contract | Configured common CFG and Lean path proof | Sibling fields, changed width/offset, wrong result, unexecuted definitions, reversed successors and coordinated corruptions | `SatisfiesSharedReturn`, `CheckedPath.progress`, `GraphProof.sound` | Independent configured source comparison and typed graph replay | Valid initialized int and stable live permission at entry; separate C caller initialization and full C refinement open |
| Retired field evidence is inapplicable to a new allocation | Invocation-local logical names and content epochs | Common Lean effect/edge observation | Equal slot and extent, consuming/preserving failure and mutation through an exclusive alias | `InvocationReach.valid_history`, `nextPoint_stays_retired`, `retired_cannot_read` | Lifetime observations are derived from executed operations; existing byte-prefix rules remain in force | Field values for a fresh C allocation require an independently checked typed store |
| Captured range within two constructor-exported bounds | [Assessment](g4-generality-assessment.md) | executable numerical call decision in Lean | actual generic factory proves both bounds; C mutations refused | `public_range_from_seal` for a successful numerical result and the same sealed child | no source getter or mutable call binding for this lemma | establishes bounds only; grants zero permissions |
| Conditional public shared result | [Public contract](public-borrow-composition.md) | distinct success and null edges per call | wrong discriminator, leaked outer loan, substituted summaries | independent ownership witness for composed CFG | getter and import checked by Python linker | public extent fixed; literal read index checked in source layer |
| Indexed read through captured symbolic range | [CFG semantics](../src/kernel/SEMANTICS.md) | typed constructor CFG | shifted start, one-past, wrong origin, expired loan | finite-prefix simulation and `concrete_slice_read_byte` | independent replay on supplied CFG | constructor-local shared permission; public getter and mutable restoration open |
| Non-singleton constructor byte capacity and initialized prefix | [Operand inventory](symbolic-resource-operands.md) | typed constructor and independent close check | guarded runtime inputs, field reassignment and corrupted byte operands | captured requests, byte-step simulation and successful constructor seal | partial validation of child, offset, endpoint, operation and evaluation site | successful constructor return only; downstream mutable restoration remains open |
| Independent scalar bounded by a child’s initialized prefix | [G4 storage](symbolic-storage.md) | constructor export, metadata-bound resize and indexed views | missing writes, stale metadata, path-specific overclaim | shared CFG close and literal-store transitions | partial source operand and reaching-value validation | exact path values, fixed public read length |
| O1 unique owner | yes | kernel | transfer, duplicate | unique owner by representation | open | fresh creation assumed |
| O2 conservation | yes | kernel | overwrite, transfer | conditional move equation | open | one direct ownership-bearing field |
| O3 valid access | yes | kernel | owner/loan access | guarded execution semantics | open | handle access only |
| O4 use after move | yes | kernel | invalid source | open general preservation | open | no hidden aliases |
| O5/O6 destruction | yes | kernel | repeat destruction and invalid reads | open general preservation | open | external destructor trusted |
| O7/O8 loan modes | yes | kernel | shared and exclusive conflicts | guards and executable examples | open | explicit end |
| O9 exclusion during loan | yes | kernel | destroy under loan | destruction guard theorem | open | tracked loans only |
| O10 lifetime | partial | loans and region children | invalid use, reset, parent move | isolated generation lemma | open | no escaping child references |
| O11 discharge | normal exit | kernel | branch and loop obligations | executable exit check | open | no eventual-release claim |
| O12 boundaries | partial | explicit primitive contracts | unknown call rejection and inventory | open | open | no linked definition validation |

The independent review corpus lives in tests/review. The manifest in ci/ covers only the named TU under the fixed driver. Full source histories, broader configuration support and a full proof review remain qualification work.

Nullable owner creation is implemented with two correlated successor states. Null carries no discharge obligation. Testing a moved or uninitialized place fails. The sequential Lean model does not yet express nullable branching.

## Compositional milestone

| Guarantee | Specified | Implemented | Tested | Formally established in abstract model | Implementation correspondence | Limits |
|---|---|---|---|---|---|---|
| Allocator compatibility | yes | immutable allocator capabilities and path-specific origins | wrong origin, null, moves, joins | deep release rejects incompatible child allocator | open | distinct parameters may alias at runtime |
| No lost field obligation | yes | field owner and parent loan | partial cleanup, conflicts and deep release | installation conserves the ordered list of live allocations, shallow release excludes installed children | open | direct field with typed staging |
| Borrowed interface lifetime | yes | explicit first-member projection tied to parent | conflicting access, destruction, interior release | modeled projected borrow excludes dispatch | open | integer-only payload and conservative whole-parent loan |
| Destructor compatibility | yes | immutable singleton callback table with exact typed deep contract | wrong target, repeated consumption, wrong allocators | successful abstract dispatch consumes tree | open | linked effect trusted, mutable per-object tables unsupported |
| Header boundary | fixed profile | bounded snapshot and AST analysis | nested guards, hidden effects, shadowing | outside calculus | open | no general system or platform preprocessing |
| Owning interface export | yes | explicit terminal export with a checked layout and allocator summary | null and nonnull exits, double authority, wrong allocator, unresolved consumer | abstract projection preserves tree and excludes second projection | open | no import/recovery rule for a verified C caller |

## M8 production profile

| Guarantee | Specified | Implemented | Tested | Formally established in abstract model | Implementation correspondence | Known limits |
|---|---|---|---|---|---|---|
| Private package preserves base, allocator and extent through export | yes | source interpreter and C++ seal checker | real-source mutations, 512 private witnesses | seal and abstract projection lemmas | bounded witness agreement | one child, captured symbolic sizes |
| Client move and shared borrow preserve exclusive ownership | yes | opaque C client and C++ replay | separate-TU clients and exhaustive bounded traces | client composition under certified implementation | per-operation Lean, concrete and C++ agreement | no unconstrained alias or reentry |
| Consuming dispatch discharges the installed package | yes | independently extracted private destruction trace and checked callback binding | actual Keel bodies and alternative providers | modeled dispatch and complete discharge | release records compared, C refinement open | no intervening unverified mutation |
| Production source admission | selected native C11 configuration | frozen header namespace and original-type audit | source mutations and preprocessing parity | outside calculus | partial AST event multiset validation | no whole-link or cross-platform proof |

See [production qualification](m8.md) for the exact verification boundary and reproducible command.

## M9 mutable lifecycle

| Guarantee | Specified | Implemented | Tested | Formally established in abstract model | Implementation correspondence | Known limits |
|---|---|---|---|---|---|---|
| Exclusive open and valid close on either result | yes | production method and public client | actual Keel, conflicting loan, failure with changed state | public validity across sequences | bounded intermediate-state agreement | synchronous normal exits |
| Generation, provenance and extent after replacement | yes | path-sensitive replacement and offset validation | same-address, relocation, stale base and stale interior | preservation on failure and invalidation on success | concrete hook behavior trusted | positive extent, disjoint input |
| Public length bound across calls | yes | factory, method and client checks | repeated calls, move, overflow and incorrect replay | composition of entry and exit inequalities | independently replayed client bounds | static literal spans in C client |
| Updated package discharge | yes | parametric destructor replay | old-size and incomplete cleanup mutations | exact child and parent release ledger | native receipt for ordinary destructor operands | post-mutation lowering correspondence open |
| Multi-field nullable destruction | conditional precondition | generic field and helper interpreter | 32 multipart inventories and source mutations | open | open | establishing entry invariant throughout parser remains open |

## M10 initial qualification

| Guarantee | Specified | Implemented | Tested | Formally established in abstract model | Implementation correspondence | Known limits |
|---|---|---|---|---|---|---|
| Deferred consumption preserves the live suffix | yes | actual mp_apply_consume under a bounded exclusive window precondition | 3 entry paths, 6 rejected mutations | abstract consumption preserves bounds | source interpreter checks suffix, offset and extent | production caller must establish exclusivity and pending count |
| A borrowed prefix excludes mutation and cannot be revived by reborrowing | single-view model | executable Lean model | checked theorem scripts | prefix validity, exclusion, epoch and generation lemmas | C view admission open | no production PART_DATA or caller verdict |

## M10 expanded qualification

| Guarantee | Specified | Implemented | Tested | Formally established in abstract model | Implementation correspondence | Known limits |
|---|---|---|---|---|---|---|
| Range exclusivity, scoped reads, subviews and logical expiration | yes | Lean and C++ range IR; restricted C span reader | intermediate-state comparison, independent byte-set oracle and C retention mutations | range and window lemmas | bounded agreement | one backing per instance; multipart protocol imposes earlier expiration |
| Safe deferred slice handoff | two direct PART_DATA suffixes | actual output fields, length derivation, deferred counter | nullable output masks and handoff mutations | window model separately | branch/operand receipts; source search contracts open | no whole-parser or caller loan theorem |
| Mutable storage and failure effects | yes, within profile | growth helper, byte-compaction block, scalar-only error helpers | source mutations, native parser tests | old generation and bounded window results | partial independent AST/IR correspondence | open reserve-to-parser joins |
| Constructor establishes an empty destructible window | from named guard | checked factory suffix and matching helper/destructor configuration | null success/failure branches, adverse initialization | open for these C semantics | operand receipts; ABI zero-fill trusted | prefix before final length guard unverified |
| Production synchronous forwarding preserves package | explicit caller precondition | complete HTTP/1 llhttp on_body | 3 native cases, static forwarding mutations | no C caller proof in Lean | receiver, count, target and ordered operand checks | conditional route, exclusive reader, live input span; HTTP/2 open |

See [M10 production qualification](m10.md) for evidence boundaries.

## M11

| Guarantee | Specified | Implemented | Tested | Formally established in abstract model | Implementation correspondence | Known limits |
|---|---|---|---|---|---|---|
| Input reserve and append preserve the destructible window | yes | checked source and helper composition | source mutations, safe no-op growth variant | six scalar window properties | local branch entailments and bound AST operands | exclusive receiver and stable disjoint input required |
| Temporal views expire across invalidating transitions | yes | executable single-parser model | independent identity-based interpreter, intermediate snapshots | validity, exclusion, monotone epoch and observation-only suspension | source result and consumer checks have separate entry obligations | scheduler effect inference and arbitrary async retention open |
| Output borrowing on PART_DATA | defined normal returns | discriminator classification, default clears, checked publications and distinct client slots | changed outputs, helper tags and guard/control mutations | branch output lemmas | linked enum values, operand and statement edges | whole-loop invariant and bounds at cut |
| Request and span forwarded to parser execution | conditional | three-statement HTTP/1 entry prefix | swapped operands and omitted request store | open | ordered operand and field identities | external llhttp callback contract and request lifetime |
| Formal discharge from an accepted package witness | fixed program input and entry schema | independent Lean replay | corrupted traces, invalid programs | accepted_discharges | C++ emitter checked on one lifecycle | no production lowering or loop witness |

The [M11 assessment](m11.md) records the checked scope of each production path.

## M12 bounded native multipart profile

| Guarantee | Specified | Implemented | Tested | Abstract proof | Implementation correspondence | Limit |
|---|---|---|---|---|---|---|
| All admitted loop edges preserve byte credit and ownership inventory | yes | source-linked parser and metadata contracts | failure, control and operand mutations | ledger induction and CFG projection | resolved operations and selected native operands | bounds on signed count and matched pointer distance |
| PART_DATA range and temporal lifetime | yes | both publications and linked consumer | source and witness faults | abstract ticket safety | discriminator, view operands and consumer branch checks | caller must discharge the borrow |
| Copied string survives parser advancement | yes | checked VM normal-return paths | three native copy paths and ten source mutations | abstract independent copy only | Lua source effects and native layout checks | trusted GC, target layout and input stability |
| Physical retirement during cancellation | boundary specified | wrapper detachment only | callback order mutations | external capability premise | dynamic continuation target open | whole request unverified |

[Revision-bound qualification and reproduction](m12.md)

## G1 general contract frontend

| Guarantee | Specified | Implemented | Tested | Abstract proof | Implementation correspondence | Limit |
|---|---|---|---|---|---|---|
| A successful owned return transfers the declared root and every required owned field with the right family | yes | shared typed CFG kernel | partial cleanup, wrong-family releases, distinct private layouts | ResourceCFG package return and frame obligations | Lean replays actual C++ block-entry witnesses | native field placement and caller contract linking remain trusted implementation |
| Null factory exit retains no live allocation | yes | nullable CFG edges and return check | upstream allocation failures, omitted cleanup, native fault injection | nullable failure discharge | fixed source graph and altered witness tests | normal exits and stated primitive effects |
| Opaque clients preserve ownership without private field knowledge | yes | linked checked constructor and explicit consuming contract | byte-identical client CFG after private field count change | public CFG permissions and exit inventory | checked ABI and exact CFG replay | actual external destructor is assumed |
| Stored count matches pointer-vector extent | restricted | native C frontend extent and arithmetic obligations | short allocation, stale initialization, alternate control and helper forms | open | native sizeof identity and operand observations | outside the Lean ownership judgment |

G1 adds general coverage only for the admitted contract/CFG path. Earlier Keel, Hull and Lua receipts are catalogued as specialized evidence. [G1 scope](g1.md)

## General mutable packages

| Guarantee | Specified | Implemented | Tested | Abstract proof | Implementation correspondence | Limit |
|---|---|---|---|---|---|---|
| Positive-size replacement failure retains the old allocation and extent | shared CFG | separate failure successor | source fault injection and CFG mutations | ResourceCFG failure-frame theorem | intermediate state replay on supplied CFG | allocator contract and C lowering |
| Successful replacement consumes the previous owner even on address reuse | shared CFG | transfer into empty temporary; conflicting loans rejected | same-address native allocator and stale-owner regressions | fresh identity observation under stated freshness premise | CFG witness checker compares canonical live permissions | no untracked external aliases |
| Mutable exits restore the declared child inventory and scalar extent relationships | shared CFG | mutable package close | missing store and wrong-extent mutations | checked return predicate | independent replay on source-derived graphs | symbol identity, path feasibility and units supplied by frontend |
| Verified consuming method discharges root and children | shared CFG | child-before-parent release and empty exit | actual empty-list destructor | checked consume exit | independent CFG replay | element callback effects on populated containers remain open |

## General views and projections

| Guarantee | Specified | Implemented | Tested | Abstract proof | Implementation correspondence | Limit |
|---|---|---|---|---|---|---|
| An active byte view accesses its live backing within its declared range | shared CFG | target-width range validation and active permission checks | unknown capacity, out-of-bounds, conflicts, source reads | bounded access and exclusive-write theorems | Lean replays block-entry states | initialized prefix and source offset require separate admission evidence |
| Parked descriptors follow moves and survive preserving failure; successful retirement prevents reuse | shared CFG | owner transfer and success/failure edges | slot reuse, same address, retry after failure | non-resurrection under successful replacement | altered descriptor states rejected by replay | no automatic recovery of arbitrary C aliases |
| A first-member handle transfers the enclosing ownership inventory | declarative effect | source layout and origin checks, existing aggregate transfer | opaque cross-unit mutation and destruction; altered layouts | graph-level transfer and frame discharge | Clang record/field IDs and zero offset checked separately | static direct destruction, opaque integer interface payload |

### Ownership-type consolidation

| Guarantee | Specified | Implemented | Tested | Established in the abstract model | Correspondence | Limits |
|---|---|---|---|---|---|---|
| A borrowed result pins the selected input | Yes | Clang parameter ordinal to caller loan | Correct/incorrect provider, multiple inputs, renaming | CFG loan pins lender | Declaration-to-ordinal lowering reviewed and regression tested | One origin, restricted direct-return provider |
| A derived loan keeps its parent alive | Yes | Shared CFG | Branches, nested exclusives, siblings and corrupted parent links | `live_child_blocks_end`, `shared_cannot_lend_exclusive` | Executable witness replay | Explicit ends, tracked places only |
| Simultaneous fixed-size byte windows respect permissions | Yes | Shared CFG | Adjacent/disjoint/overlapping ranges | Executable range guard and bounded-use theorem | C++/Lean graph comparison | Checked literal intervals, initialized prefix supplied separately |
| Lifetime markers erase without a runtime access | Yes | C11 generic selection | Compiler and optimizer matrix | Outside the CFG | Native compiler evidence | Verified operands restricted to direct tracked bindings |

| Initialized construction guarantee | Specified | Implemented | Tested | Abstract formal result | Correspondence | Limits |
|---|---|---|---|---|---|---|
| A returned child has the claimed allocation extent and initialized prefix | Yes | Sized nullable CFG creation, exclusive initializing writes and aggregate export | C mutations and witness corruption | Sized success/failure, monotone bounded prefix, checked export | Checked indexed-store operands and trace; full C lowering open | Constant positive extent, contiguous prefix, supported scalar metadata |
| A separately compiled client reads only promised bytes | Yes | Declaration-bound getter, public range check, linked empty-entry CFG | Out-of-prefix read refused even with extra private writes | Initialized bounded read in shared CFG | Linker and public C index checks outside the theorem | Direct getter, lexical client loan, verified provider available at link |

| Arithmetic guarantee | Specified | Implemented | Tested | Abstract formal result | Correspondence | Limits |
|---|---|---|---|---|---|---|
| Closed standard integer operations respect admitted target conversions | Yes | Typed source transfer and native target profile | C11 oracle, signedness and width mutations | Checked expression replay and conversion theorems | Second Clang traversal for admitted operands | Ordinary checked sizes, selected C11 profiles |
| Symbolic bounds enclose the admitted arithmetic result | Yes | Typed input boxes, addition, subtraction, casts and four-corner products | Exhaustive small boxes and corrupted endpoints | Endpoint, containment and product lemmas | Lean replay relative to supplied boxes | Extraction and scope of input bounds remain correspondence obligations |
| A reported linear contradiction follows from its supplied inequalities | Yes | Nonnegative premise combination | Valid and corrupted certificates | Affine contradiction soundness | Premise extraction and obligation coverage remain open | Bounded linear elimination |
| A byte window has a representable endpoint | Yes | Subtraction-based containment and explicit width witness | Overflow and altered window rows | Containment and disjointness theorems | Independent replay relative to supplied CFG | Allocation identity and initialization checked separately |
| Sized creation and replacement request a positive target-representable extent on the supplied graph | Yes | Additional Lean extent judgment in witness replay | Six operand, store-order and lifecycle cases | Every reachable state satisfies the check, with exact symbol and literal lookup | Derived from typed terminators, replayed block effects and graph width | Opaque symbols remain unestablished. C-expression correspondence and justification of pruned paths remain open. |
| Symbolic replacement byte requests fit the declared target and match the child's element count | Yes | Common typed expression and branch records for version-two mutable and consuming providers | Four production replacements, early evaluation, target and graph corruptions | Concrete operand and request soundness on all finite prefixes of the supplied arithmetic projection | Actual branch/operand checks and bounded continuation validation; source substitution and omitted operations remain partial | Acyclic numeric subset under validated entry contracts. Other roles and arithmetic consumers retain their previous scope. |
| Both nullable byte requests and declared numerical export obligations of a typed constructor | Yes | Typed nullable request plus zero policy, field loads/stores and package return checks | Actual constructor, zero-path policy, missing or stale field and child-size substitutions | Concrete constructor snapshot simulation and numerical sealing on every reachable package export | Fixed-source request, ABI, declaration and constructor field checks | Declared child/count and constant scalar postconditions, acyclic typed providers |
| Numerical preconditions at every reachable literal allocation and view operation | Yes | Mandatory whole-graph eligibility and instruction-by-instruction replay | Initialized view lifecycle and malformed/legacy CFGs | Literal reachability, actual backing capacity, initialized read bounds and incompatible window disjointness | Relative to supplied graph and target width | Separate from C-source completeness, signed or symbolic expression simulation, and legacy package linkage |
| Every reached symbolic provider site satisfies its numerical obligations | Yes | Typed DAG replay, path refinements and mandatory site checks | Original concrete and symbolic execution of three production graphs, infeasible-mask and back-edge mutations | `expr_sound`, `verified_finite_prefixes` and `original_prefix_safe` over admitted machine inputs | Supplied graph and its retained edges checked independently; external C effects and complete lowering remain assumptions | Checked target arithmetic, declared package entry, no feasible symbolic loop back edge |
| A mutable package return restores the same defined count to each declared child and its metadata | Yes | Shared resource token updates plus graph-derived count and byte obligations | Actual json-c mutable paths and corrupted extent, token and metadata bindings | `original_mutable_export` on original-control resource execution; `constructor_return_sealed` covers constructor postconditions separately | Independent witness judgment is graph-relative | Successful modeled package returns, declared relations and target ABI; no whole-heap refinement |
| Positive-size allocation from known null or a live byte owner | Yes | Declarative preserving/consuming failure policies and a common two-edge terminator | Empty-entry C constructor/client, shrink/grow, stale views, wrong family, corrupted state and policy witnesses | `reached_resize_branches`, `resize_from_null`, `resize_live_inventory`, `byte_resize_at_reused_address` | Independent literal CFG replay; selected source base, allocator, policy, byte operand and write checks | External primitive semantics and fresh lifetime assumed. Full HTSlib first append remains unsupported. |

### F1 configured source admission

Selected-definition Clang audit and standalone direct borrowed-return evidence have distinct statuses. Neither issues a package, arithmetic or independently replayed CFG verdict. The existing G4 mutable-call transition remains open. See the [frontend audit and contract scope](f1-frontend.md).

The [standalone consuming-contract profile](f1-function-contracts.md) independently replays the release of incoming default-family owners on the supplied CFG. Caller permissions and the external release effect are premises. Whole-source lowering and general allocator compatibility remain separate obligations.

The [configured parameter-effects route](f1-configured-lowering.md) verifies Keel's unmodified stdlib release implementation under the default-family, non-null base precondition and an explicit external free contract. Its source-operand comparison and [Lean replay receipt](../tests/ownership_adoption/keel/stdlib_free.receipt.json) cover that selected definition. Arbitrary allocator dispatch, nullable callers and partial arena rewind remain outside the judgment.

Two further configured C11 production release bodies have restricted ownership receipts with independent Lean replay. OTTO's TLS destructor and bitnet.c's aligned release each consume a caller-supplied non-null default-family base through the assumed external release primitive. The experiment also records the separate source-admission outcomes of five preselected functions. [Scope, paired admission tests and reproduction](../tests/ownership_adoption/scoped/README.md)
