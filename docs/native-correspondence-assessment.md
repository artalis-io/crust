# N3: independent native source correspondence — architectural assessment (read-only)

Status: **read-only assessment (2026-12-06) at `ea1a812`. Nothing implemented.**

**Objective.** Reproduce, natively and independently of the C++ lowering, the
source correspondence that the qualified route performs in Python. That is the
check that the lowered graph is the source's graph: the same events on every
path, operands, layouts, declarations and contract premises.

After N3, the native configured route would reproduce the qualified route's
refusals, including `no_validity_check` and `validity_voided`. N4 would then
qualify it with no Python or Lean installed.

## 1. Inventory of the Python correspondence

All of it runs before the kernel (`check.py:404-447`). So a correspondence
refusal is `unsupported`, and precedes a kernel rejection. That ordering is
why `validity_voided` is `unsupported` in the qualified route.

### 1.1 `allocator_correspondence.py` (1,176 lines)

**Method.**

- A hand-written abstract interpreter over Clang's JSON AST: `source_path`,
  about 440 lines.
- **Path enumeration** is by re-execution: each unknown branch outcome
  restarts with both choices, up to 12 choices per path.
- **Admitted constructs:** blocks, `if` on tested pointers (and, for
  factories, a declared query, a `size_t` comparison, or `&&`), a single
  initialised declaration, assignment, the acquire and release primitives,
  restricted returns, and `(void)formal`.
- **Refused:** everything else, including loops, `switch`, `goto`, other
  calls, macro-expanded sites and directives.
- **Graph side:** an IR interpreter over forward edges only
  (`graph_path`, about 180 lines).
- **Comparison:** per path, the source and graph event lists must have equal
  length and kind at each position. One injective, kind-typed binding maps
  source ids to graph slots, and every slot the graph uses must be bound.
  Source lines must equal the graph's `@loc` values.

**Obligations, grouped by the responsibilities you named:**

| Responsibility | Obligations (refusal texts abbreviated) |
|---|---|
| **Allocator contract correspondence** | The acquire and release primitives: declarations without bodies, with the declared arity and formal types, no attributes, and consistent redeclarations. Each acquisition (literal, `sizeof` confirmed by probe, or factory `size_t` local) and each release (size, base displacement, descriptor) corresponds to `allocator_require`, `try_alloc_sized`, `extent_literal` and `release_sized` in the graph, with equal operands, extent and site. |
| **Validity-query requirements and ordering** ("F1 partial") | Query purity: defined once, returns `int`, one formal, a single returned pure predicate. **Ordering is checked per path:** a `True` outcome of the query validates its descriptor. A descriptor-member write, a descriptor write, or any write through an aliasing formal voids it. Every factory acquisition must find its descriptor validated: "acquisition not preceded by the declared descriptor query" (`:505-508`). **This is the refusal of `no_validity_check` (no query) and `validity_voided` (`alloc->tag = 0` after the query).** On the graph side: a `query` at the same position, and `allocator_require` immediately before each acquisition. |
| **Record member identity and layout** | Typed records: the independent layout row must equal the graph's `typed_record`/`integer_record` header. Every member store, read, pointer store and test matches the member's kind, bits and offset. Loans bracket one read. Owned members (`owned_field`, aggregate children; installation and extraction). Descriptor members (`load_descriptor`/`store_descriptor`, with the designation token checked). The alignment premise must equal the declared acquisition contract (`:809-811`). |
| **Entry premises** | Provider entry: the receiver downcast, and `entry_record`/`entry_descriptor`/`entry_child`/`aggregate_drop` equal the record size (by probe), the contract's alignment, ordinals and nullability. The nullable child is a path choice on both sides. |
| **Function effects** | Caller shape: descriptor formals and `int` result (instance providers); a single receiver and `void` (providers); allocator, discarded and input formals (factories). The container is resolved, its first member is at offset 0, and formal-use counts are checked. Factory exit: `exit_*`, tokens, `size_bits`, `value_input`/`value_set`/`compare_branch`/`store_value`/`store_function`, and the designator map. |
| **Source-to-graph translation** | The path-indexed event bijection; graph prerequisites (whitelisted headers, slot kinds and numbering, instance count); the source digest must match the snapshot. |

**Inputs, and where they come from:**

- **The JSON AST.** It comes from the **same Clang process that loads the
  lowering plugin**. That is the same parse, but not the plugin's tables:
  `events`, `layouts`, `sizes`, `scalar_constants` and `branches` are **not
  read**.
- **The graph text**, which is the object being checked.
- **The source bytes**, checked against the snapshot.
- **Separate probe compilations:** `sizeof`/`_Alignof`/`offsetof` enum probes,
  `-fdump-record-layouts`, and `-dM -E`.

### 1.2 `record_members.py` (172 lines)

- `record_layout`: AST fields plus the layout dump and the size and alignment
  probes.
- `container_layout`: `offsetof` probes. Nested and array members are left
  unmodelled. Owned members become `own`. For a factory, the callback
  sub-structure is flattened to `fn` members.

### 1.3 `entry_premises.py` (127 lines)

- No source analysis.
- Lowering's `crust.entry.*` trust keys must equal the E1–E7 keys derived from
  the contract's `entry`, the formal name and the record size.
- It then renders the E1–E7 receipt text and checks the required substrings.

### 1.4 `composition_correspondence.py` (137 lines; tests only today)

- The same translation unit and profile.
- The same container declaration, identified by file and offsets.
- Equal member offsets; the first member at offset 0 with agreeing
  result and receiver types.
- Each side's graph ordinals must designate the contract's members through its
  own container layout.

### 1.5 Configured compiler and source identity

- `Translation`: the pinned driver, the snapshot and its digests, and the
  dependency containment. N2 already reproduces these natively.
- The correspondence additionally checks the source digest against the
  snapshot.

**Function-effect normalisation** (`function_effects.py`) was ported in N2,
and its output is compared with Python's on every fixture.

## 2. Reuse without compromising independence

| Component | Reuse in N3? | Reason |
|---|---|---|
| Clang parser and semantic analysis (`clang-cpp`), the pinned profile, and N2's snapshot file system | **Yes: shared trusted dependency** | Today's Python correspondence already shares the parse with lowering. N3 improves on that with a **separate parse**: a second `ASTUnit` from the same snapshot bytes and flags. |
| Clang's record layout engine (`ASTContext::getASTRecordLayout`, `getTypeSize`) | **Yes: shared trusted dependency** | The Python probes run the same engine through separate compilations. Queried on the correspondence's own `ASTContext`, it is equally independent of lowering's queries. |
| N2's configuration, compiler identity, environment and contract normalisation | **Yes** | These are input preparation, not lowering. Normalisation is differentially checked against Python. |
| `lowering.hpp`, `audit_consumer.hpp`, `lowerConfigured`, and the audit receipt (`events`, `layouts`, `sizes`, …) | **No** | These are the implementation under check and its derived conclusions |
| The kernel's IR reader (`crust::parse`) | **Not recommended** | Python interprets the graph text independently of the kernel. A separate small reader for the correspondence subset (about 200 lines) keeps a reader defect from affecting both. |
| N1 `compose` | Only for the abstract result | The composition binding is new and independent: §1.4. |

**Shared trusted dependencies after N3:**

- Clang's parser, semantic analysis and layout engine, and the pinned
  configuration;
- the snapshot file system;
- LLVM support libraries (JSON, SHA-256);
- the C++ compiler that builds `crust`;
- the contract normaliser port;
- the correspondence implementation itself, which is differentially qualified,
  not proved.

## 3. Proposed architecture

**A separate static library, `crust_correspondence`** (`src/correspondence/`),
linked into `crust`.

- **Interface:** `check(const ASTContext&, source digest, graph text,
  normalized contracts, function) → Obligations | Refusal`.
- **Enforced boundary:**
  - it compiles without the frontend and admission include directories;
  - a build-time check fails if any file includes `lowering.hpp`,
    `audit_consumer.hpp` or the kernel headers.
- **Why a library:** a module inside `crust` would be smaller by about one
  build target, but its independence would rest on convention. A library
  target makes it mechanical at little cost.

**Contents, mirroring the Python structure:**

- the source path interpreter over Clang's `Stmt` tree (not JSON), with
  re-execution enumeration and the same admitted and refused constructs;
- the graph reader and forward interpreter;
- the event bijection;
- layout rows from the library's own `ASTContext`;
- the entry-premise keys and E1–E7 rendering;
- the composition binding (same `ASTContext`, so declaration identity is
  direct).

**Integration into N2:**

1. After lowering, a second, separately parsed AST is built from the same
   snapshot bytes.
2. The correspondence runs **before** the kernel, as in the qualified route,
   so refusal precedence and classification match.
3. The receipt records the correspondence result object.

**Evidence classification after N3:** this is a decision for you at that point.
N3 alone does not make the route production evidence; N4 qualifies the
standalone environment.

**Estimated size.** The Python is about 1,600 lines:

- `allocator_correspondence` 1,176;
- `record_members` 172;
- `entry_premises` 127;
- `composition_correspondence` 137.

The C++ estimate is **2,500–3,500 lines**, plus the qualification harness.
`typed_memory_correspondence` (824) and `standalone_correspondence` are out of
scope, as their routes are.

**Performance estimate:**

- a second parse: about 10–20 ms, like N2's audit compile;
- in-process layout queries in place of probe compilations: under 1 ms;
- path enumeration: at most 2^12 paths, small for the fixtures.

Expected cost per function: 20–50 ms, against about 1 s of compiler-identity
hashing per invocation. The Python correspondence with its probe compilations
accounts for much of the qualified route's 2.6–3.7 s without Lean.

## 4. Qualification design

**Obligation-level differential against the Python checker**
(`allocator_correspondence.check` and its companions).

- **On acceptance:** the full result object must be equal: `source_sha256`,
  `graph_sha256`, `feasible_source_paths`, `descriptor_formals`, the
  `consumed_record`/`exported_record` fields (container, first member, record
  size, alignment, nullable child or designators and queries), `checked`,
  `sizeof_extents`, and the rendered E1–E7 premises.
- **On refusal:** the same refusal, compared by message text, which
  identifies the obligation (ported verbatim), and by the source line.
- **Per-obligation trace.** For finer comparison than the first refusal, both
  implementations would emit an ordered list of discharged obligations (kind,
  path, source and graph sites). On the Python side that is a reporting-only
  addition that must not change any verdict. **It needs your authorization,**
  because it touches the qualified checker. Without it, the differential
  compares result objects and refusals.
- **Required coverage:**
  - every existing configured fixture (typed instances, allocator instances,
    `sizeof` extents, descriptor fields, owned fields, consumed records,
    exported records, composition pairs);
  - Keel `buf_destroy`, and the factory under its labelled premise;
  - **`no_validity_check` and `validity_voided`**: natively refused with the
    qualified message. After integration, the N2 `CORRESPONDENCE_ONLY` list
    must become empty while the two fixtures stay as permanent controls.
- **Coordinated corruption controls.** The existing graph-corruption lists,
  where both engines accept but the source or contract disagrees:
  - `MUTATIONS` in the exported-records, typed-instances, descriptor-fields,
    owned-fields and consumed-records suites;
  - the generated mutations of the allocator-instances and `sizeof`-extents
    suites.

  Each must be refused natively with the Python message.
- **Generated mutations:**
  - graph text, reusing the decoder differential's generator (operands,
    sites, ordinals, headers);
  - source, with seeded edits to fixtures: removing or moving the query call,
    inserting descriptor writes, swapping arguments, changing sizes and
    members, adding unadmitted constructs.

  Both checkers must agree on every one.
- **Independence controls:**
  - the build-time include check;
  - a control showing that the correspondence still refuses when the lowering
    is consistently corrupted (the corruption lists above, applied to the
    native route's own graph).
- **Composition binding:** the same-unit, cross-unit and twin-declaration
  controls of `composition.py`, natively.

## 5. Remaining trusted assumptions after N3

- Clang's front end and layout engine, as configured: shared by lowering,
  correspondence and the qualified route.
- The pinned configuration and snapshot.
- The correctness of the correspondence implementation itself, which is
  differentially qualified against Python, not proved.
- The declared allocator and contract premises, which are unchanged.
- The F1 validity check is path-based and source-level, as today. The other
  limits of the qualified route (F7 dispatch, lifecycle) are unchanged.

**Not addressed by N3:** standalone qualification with no Python or Lean (N4);
typed-memory, inspection and standalone routes; cross-unit composition.
