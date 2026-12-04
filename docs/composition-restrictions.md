# Remaining composition restrictions after D3a

Status: assessment only, 2026-12-04. No restriction was relaxed. Line numbers
refer to the D3a commit `5db0943`.

After D3a, typed records compose with allocator-instance allocations. This
document classifies every restriction that still excludes a feature from that
composition. Each one is either:

- **Invariant:** it protects a semantic invariant that composition would have
  to restate;
- **Route:** a historical route exclusion that kept a qualification closed;
- **Entry point:** a consequence of the feature being checked by a different
  checker entry point.

## Where the guards are

| Engine | Guard | Location |
|---|---|---|
| Lean | `instanceProfile` | `ResourceCFG.lean:3241` |
| Lean | invocation decoder, `admittedProgram` equality | `ResourceCFG.lean:7652–7668` |
| Lean | instance requirement | `:7647` |
| Lean | invocation op filter | `:7670–7690` |
| Lean | `checkedMember` | `:1857` |
| Lean | local-storage guard | `:3684` |
| Kernel | `instanceProfile` flag | `kernel.cpp:1097` |
| Kernel | local aggregate storage guard | `:984–995` |
| Kernel | admitted-terminator rule | `:1226` |
| Kernel | instance-premise check | `:1113` |

**The two engines exclude the same set through different guards.**

- Lean's `instanceProfile` names `relations` and `projection`. The kernel's
  flag names `scalars` and `interfaceLayout`.
- Lean's invocation decoder already rules out typed scalar graphs, relations,
  projections, windows and prefixes for **every** invocation graph:
  `admittedProgram` does not copy those fields.
- The kernel reaches the same set through its aggregate and local-storage
  guards.

The differential suites exercise this agreement only indirectly. Each lifted
exclusion should come with a direct kernel/Lean agreement test.

## Classification

| Restriction | Native guard | Lean guard | Protects | Existing semantics enough to lift? | New formal semantics? | Critical path | Lowering and correspondence |
|---|---|---|---|---|---|---|---|
| **Local providers** (`localEntries`) | `instanceProfile`: `localEntries.empty()` | `instanceProfile`: `localEntries.isEmpty` | **Invariant + Route.** Local calls are explored by `checkLocalBlocks`, with frames and formals. The formal kinds are `int`, place, shared, nullable shared and exclusive. **There is no allocator-descriptor formal**, so a designation cannot cross a call. | No | Yes: a descriptor formal that binds the callee's descriptor to the caller's designation | The lifecycle harness that calls the factory and then `buf_destroy` (after D3c) | Local-call lowering exists for the typed-memory route only. The allocator checker has no call events. |
| **Owned children and aggregate packages** (`shape`, `aggregate`, `ownedProjections`) | `instanceProfile`: `!p.aggregate`; local storage excludes `integerRecord` (`:991`) | `instanceProfile`: `shape.isNone`; local storage excludes `integerRecord` (`:3684`); `checkedMember`: `shape.isNone` | **Invariant.** One C member must have one representation. In the aggregate route an owned member is a child *owner slot* tied to the parent by `shape` and `ownedProjections`. A typed record would model the same member as a *cell*. Both live, they could disagree. The aggregate route also fixes one allocator family for the whole tree. | Partly. Installation into a field at acquisition already exists: `createSized … destination`, kernel `allocationField`, `AllocationHistory.installed`, `checkBoundRelease`, `hasProjectedRelease` | Yes, but bounded: a compatibility condition that owned members are never typed cells, plus instance-resolved release of installed children. Lifetime and identity reuse `installed`. | **D3c** | The aggregate route's correspondence handles owned-field allocation in the closed `malloc` profile. The allocator checker would need field-destination acquisitions and releases. |
| **Field-destination acquisitions in the instance profile** | (via the profile and `allocationField` rules) | `instanceProfile`: only `createSized … none` | **Route.** Instance acquisitions were qualified only into plain owner slots. | Yes for the transition. Its proofs (`sized_creation_outcomes` and the installed-uniqueness invariants) already exist. | Only the instance check on that path: `allocator_require` before a field-destination creation | **D3c.** This is exactly Keel's `br->data = kl_malloc(...)`. | As above |
| **Typed cells exclude owned-child trees** | local storage excludes `integerRecord` | `checkedMember`: `p.shape.isNone` | **Invariant**, the same single-representation rule | No | Yes, as in the owned-children row | **D3c** | As above |
| **Shared inputs** (`sharedFormal` / `sharedInput`) | `instanceProfile`: `!p.sharedInput` | `instanceProfile`: `sharedFormal.isNone`; the invocation runner refuses entry premises | **Entry point.** A nullable shared formal needs a caller entry premise (`SatisfiesField`) that closed invocation replay does not take. | No | Partly. An entry premise packaging both designations and borrowed inputs. A borrowed *byte* source, as for `memcpy`, also needs a bounded view formal, which no formal kind provides today. | After D3c: `buf_on_data`'s borrowed source (D5) and any receiver formal | Shared-field lowering exists for one integer field read only |
| **Projections and first-member interfaces** (`projection`, `firstMember`, `interfaceLayout`) | `instanceProfile`: `interfaceLayout.empty()` | `instanceProfile`: `projection.isNone`; `admittedProgram` excludes them | **Entry point.** Projected export is judged only by package-export graphs, not by invocation replay. | No | Yes: projected export and its inverse downcast in invocation replay | After D3c: export F6, and the receiver downcasts in `buf_on_data`/`buf_destroy` | The first-member clause is source-checked for aggregate export only |
| **Size relations** (`relations`, `extent_relation`) | local storage requires `g.extents` empty; relations exist only in package graphs | `instanceProfile`: `relations.isEmpty`; `admittedProgram` excludes them | **Invariant + Entry point.** Extent-to-metadata equality is checked at package close (`close_restores_extents`). Its metadata place is an `Extent` slot, a second representation of a C member (for Keel, `cap`) beside a typed cell. | No | Yes: a relation between a typed integer cell and an installed child's captured extent | After D3c: F4, X1, D2 (`cap` ↔ extent of `data`) | Exists for package graphs, not for typed cells |
| **Typed scalar graphs** (`scalars`, `scalarHeader`) | `instanceProfile`: `!p.scalars` | `admittedProgram` excludes `scalarHeader` (`GraphArithmetic` checks it separately) | **Entry point.** Path-sensitive symbolic arithmetic with entry values has its own checker and exploration. Instance extents are concrete literals in `AllocationEvidence.extent`. | No | Yes: symbolic captured extents, so an allocation's extent is a scalar term | After D3c: runtime-sized `init_cap`, the D1 arithmetic, `new_cap` | Typed scalar lowering exists in its own route |
| **Resize requires local providers** | admitted terminator: `!p.localEntries.empty() && Resize && !p.integerRecord` (`:1226`) | op filter: `.resize .. => !localEntries.isEmpty && integerRecord.isNone && sized` (`:7688`) | **Route + Invariant.** Resize was qualified only in provider routes. It names an allocator family directly, and nothing resolves it through a descriptor designation. Separately, no rule says what a resize of a typed record does to its cells; replacement forgets typed cells. | Partly: `try_replace`/`resize` and `failure_preserves_storage` exist | Yes: an instance-bound resize (descriptor check, captured instance kept). The exclusion of records can stay as long as only untyped children are resized. | After D3c: `buf_on_data` growth (D2–D4) | No instance resize contract row |

## Implications

**D3b (allocator-descriptor member kind).**

- None of the remaining restrictions blocks it. It operates entirely inside the
  instance profile, which now admits typed records.
- It needs a new cell kind and copy operations into and out of descriptor
  slots.
- It does not depend on Keel or on any alignment assumption. Generic fixtures
  over independently specified interfaces, such as D3a's `pool` and `arena`,
  are sufficient.

**D3c (owned-child member kind)** sits exactly on the owned-children rows.
The cheapest sound route looks like this:

1. **Reuse the existing installation semantics.** Admit field-destination
   creation in the instance profile under the descriptor check. Reuse
   `installed` for lifetime and identity, and projected release for releasing
   through the field.
2. **Add one compatibility invariant:** a member is either a typed cell or an
   installed-child field, never both. This replaces the blanket `shape`/record
   exclusion.
3. **Resolve child release through the descriptor designation,** as
   `release_sized` already does for plain owners.
4. **Require no installed live child** when the record is released.

This is new formal work, but bounded: mostly admission and compatibility
conditions over existing transitions. It needs no parallel resource model.

## Newly discovered semantic dependencies

1. **One representation per C member.** The same member can currently be
   modelled three ways:
   - a typed cell (D1);
   - an owned-child slot (aggregate route);
   - an `Extent` metadata slot (size relations).

   Any composition of those features needs a layout-level invariant that each
   member has exactly one representation. This is the real invariant behind
   several exclusions that look historical.
2. **Designations cannot cross calls.** No local-provider formal carries an
   allocator designation. A lifecycle harness that calls the factory and then
   the destructor needs one, even in the same translation unit.
3. **Instance-route field installation already exists formally.** Keel's
   `br->data = kl_malloc(...)` matches `createSized … destination`. D3c can
   reuse it rather than define move-into-field semantics.
4. **Asymmetric guards.** Kernel and Lean exclude the same features through
   different guards. Each lifted exclusion needs a direct agreement test.
5. **Several exclusions are entry-point boundaries.** Relations, projections and
   typed scalar graphs are checked by different checker entry points (package
   closure, export graphs, `GraphArithmetic`). Lifting them means composing
   checkers, not just relaxing an admission predicate.
