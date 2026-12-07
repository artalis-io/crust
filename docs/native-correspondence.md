# N3: independent native source correspondence

> **Since the activation after N4:** a successful result is `native_verified`, not `native_checked`, issued only when every required phase completed. See [native-verified.md](native-verified.md). This document records the milestone as qualified.

Status: **implemented for review; not committed.** The evidence class stays
`native_checked`. This is not production verification evidence and not
`native_verified` (that requires N4).

## 1. What N3 adds

Before N3, `crust verify` and `crust compose` (N2) lowered the source with
the shared audit consumer and verified the graph with the linked kernel. They
did not check that the graph is the source's graph. The receipt said so:
`not independently checked (requires N3)`.

N3 performs that check natively and independently of lowering. Before the
kernel, the library `crust_correspondence`:

1. parses the source again, separately, from the same snapshot bytes and with
   the same arguments;
2. derives every source event, layout and declaration from that second AST;
3. reads the lowered graph text with its own reader;
4. requires the two to agree on every feasible path, under one injective,
   kind-typed source-to-graph binding;
5. for consumed-record providers, validates and renders the E1–E7 entry
   premises;
6. for `crust compose`, checks the composition source binding.

A refusal at any step is `unsupported`, and the kernel does not run. The
route also fails closed: unless every function has a completed
correspondence result, and a composition has its binding, the result is
`unsupported` (`source correspondence did not complete`) and no kernel verdict
is sought. That is
the qualified route's order and classification. The native route now needs no
Python and no Lean for these configured routes.

No semantics, source subset or consumer profile is added. The library is a
port of the qualified Python checkers:

| Python | Native |
|---|---|
| `allocator_correspondence.check` | `Session::check` |
| `record_members` (`record_layout`, `container_layout`, `designator_struct`, `member_type`) | `Session::Impl` layout methods |
| the probe compilations of `translation.py` (`record_layouts`, `type_sizes`, `type_alignments`, `member_offsets`) | queries on the library's own `ASTContext` |
| `entry_premises.validate` | `entryPremises`, `Session::premises` |
| `composition_correspondence.check` | `compositionBinding` |

## 2. Independence

### 2.1 What the library is given

- Its **own `ASTContext`**, from a second `-fsyntax-only` compile in process.
  That compile uses the same argument vector as lowering and the same
  `SnapshotFileSystem`. A file is snapshotted on its first read and never
  reopened from disk, so both parses see byte-identical sources and headers.
  The analysed source's bytes come from that snapshot (`SnapshotFileSystem::bytes`).
- The **graph text**, as a string.
- The **normalized contract rows**: the same JSON that lowering was given.
- The source digest.

### 2.2 What it is not given

- lowering-derived mappings;
- the audit receipt (`events`, `layouts`, `sizes`, trust lines);
- kernel state and lowering receipts.

The one exception is the consumed-record entry check. Its input is lowering's
*reported* premise keys, the claim under test: `entry_premises.validate`
requires them to be exactly the contract's E1–E7 keys. The rendered premises
come from the contract and the correspondence AST.

### 2.3 Enforced boundary

`tests/contracts/native_correspondence/boundary.py` is the qualification
check `contracts/native-correspondence-boundary`. It checks three things:

- **Sources:** every `#include` in `src/correspondence/` names the library's
  header, an LLVM or Clang header, or a standard header. Nothing under
  `src/frontend`, `src/admission` or `src/kernel` is reachable, by path or by
  name.
- **Build:** the CMake target's only include directories are LLVM's and
  Clang's. It names no `crust_kernel`, frontend or admission target or
  directory.
- **Link:** the compiled archive references no kernel symbol (`crust::parse`,
  `crust::verify`, `crust::compose`, …), no lowering symbol (`lowerConfigured`,
  `bindContracts`, `crust::frontend::`) and no audit symbol. This excludes
  dependencies transitively, not only by spelling.

### 2.4 Permitted shared dependencies: the trusted base

| Dependency | Shared with | Why it is acceptable, and what it means |
|---|---|---|
| Clang's parser, semantic analysis and JSON AST serializer (`libclang-cpp`, identity-checked by N2) | lowering, and the Python checker (which reads the same JSON from `clang -ast-dump=json`) | The parse is separate, but the parser is the same. **A defect in Clang's front end that both parses reproduce identically is not detected.** N3 claims no independence from shared compiler defects. |
| Clang's record layout engine (`getASTRecordLayout`, `getTypeSizeInChars`, `getTypeAlignInChars`, `getFieldOffset`) | lowering, and the Python probe compilations | Queried on the library's own `ASTContext`. Shared trust in the layout engine, as in the qualified route. |
| N2's configuration, environment, compiler identity, flag whitelist, contract normalization and snapshot file system | lowering | Input preparation, not lowering. Normalization is differentially checked against Python (N2). |
| LLVM support (`json`, `SHA256`, `StringRef`) | everything | |
| The C++ compiler and standard library that build `crust` | everything | |
| The library itself | — | Differentially qualified against the Python checkers (§4). Not proved. |

### 2.5 Reading the AST through Clang's JSON serialization

The assessment proposed walking Clang's `Stmt` tree directly. The
implementation instead reads Clang's own JSON serialization of its separately
parsed AST (`TranslationUnitDecl::dump(…, ADOF_JSON)`). That is the input form
the Python checker reads, so the two decision procedures make the same
decisions over the same structure. Each decision can then be compared one to
one (§4), which the per-obligation differential requires.

The JSON node ids are the in-process node addresses. The library maps each id
back to its `Decl` or `Stmt` (a `RecursiveASTVisitor` index), but only to
query layouts and the operand types of `sizeof`. Every structural decision is
made on the serialization.

### 2.6 Layout and declaration facts

The Python checker obtains layout facts by compiling probe units that include
the unchanged source. N3 takes them from its own `ASTContext`, under the same
restrictions as the probes:

- A type spelling must match the probe grammar
  (`[A-Za-z_][\w *]*(\[\d+\])*`, or the function-pointer form), else
  `unsupported sizeof operand`.
- `offsetof` operands must match the probe's name grammar, else
  `unsupported offsetof operand`.
- A type the probe could not name at file scope (local, anonymous, variably
  modified or incomplete) is refused with
  `sizeof operand not established by the configured compiler`, as the probe's
  compile failure is.
- Record identity is the declaration, not its spelling.

## 3. The decision procedure

The port follows the Python control flow statement by statement, so that
obligations are evaluated in the same order. It keeps:

- the admitted constructs: blocks, the tested `if` forms, one initialized
  declaration, assignment, the declared primitives, restricted returns and
  `(void)formal`. Everything else is refused, with the same messages;
- **path enumeration by re-execution**, with the same limit: more than 12
  outcomes on a path gives `too many acquisition outcomes`;
- the forward-only graph interpreter and its edge rule;
- the event comparison, the binding, and the final checks.

Python's dynamic semantics are reproduced where the decisions depend on them:

- equality with `True == 1`;
- dictionary insertion order;
- negative list indexing;
- `int()` over ASCII: a sign, leading zeros and digit-separating underscores
  are accepted, and integers beyond 64 bits are kept exact;
- a missing key or a failed unpacking is a **structural** refusal: the
  Python checker's `KeyError`, `ValueError` or `IndexError`.

**The admitted graph encoding.** Graph text is ASCII. The reader breaks lines,
splits words and reads integers exactly as Python's `str.splitlines`,
`str.split` and `int()` do over ASCII:

| Element | Admitted |
|---|---|
| Line breaks | `\n`, `\r\n`, `\r`, `\v`, `\f`, `\x1c`, `\x1d`, `\x1e` |
| Word separators | the line breaks, plus `\t`, `\x1f` and space |
| Integers | an optional sign, decimal digits, single underscores between digits; exact at any size |

Any byte outside ASCII is refused before the graph is read:
`graph text outside the configured alphabet`.

Python's `str` and `int()` interpret such text through Unicode tables: line
separators, no-break spaces, and digits such as `١` or `１`
(`int("１") == 1`). The native reader does not approximate those tables. This
is an accepted **conservative restriction**: where Python accepts such a
graph, the native route refuses it.

The lowering's output is ASCII, so no lowered graph is affected. The syntax
and its Unicode support are not to be extended.

## 4. Qualification

### 4.1 Per-obligation traces

`allocator_correspondence.check` takes an optional `trace` dictionary. This is
a reporting-only change. The trace records:

- every `need` evaluation in order, with its message, outcome and context
  (setup, `source:TF…`, `graph:TF…`, `compare:TF…`, or final);
- for each path: the choices, the source events and the graph events;
- the final binding, in insertion order;
- the result object, or the refusal (the obligation's message, or `structural`).

AST ids are replaced by stable names (`kind:name:offset`). Integers beyond
64 bits are spelled `int:<decimal>`.

The native `Session::check` emits the same trace. `crust correspond` is a
qualification instrument with no verification status: it runs the library
alone on a supplied graph and prints the trace.

**Frozen reference** (`contracts/native-correspondence-frozen-reference`).
The checker as committed at `ea1a812`, before the trace, is stored byte for
byte in `tests/contracts/native_correspondence/reference/`, with its SHA-256.
On every configured fixture, coordinated corruption and seeded graph mutation,
the result object, or the exception's type and message, must be identical for:

- the reference;
- the current checker without a trace;
- the current checker with a trace.

**Result:** 472 comparisons, 0 differences: the traced checker decides
exactly as the frozen reference.

### 4.2 The differential (`contracts/native-correspondence`)

For every case, both checkers receive the same graph text, contract rows and
source bytes. The graph is the qualified route's lowering of the source. Both
**complete traces** must be equal: every obligation evaluation, every path's
events, the binding, the result object and the refusal.

Inputs:

- **Every configured fixture** of the typed-instance, descriptor-field,
  owned-field, consumed-record, exported-record and `sizeof`-extent suites:
  their `VERIFIED`, `REJECTED`, `UNSUPPORTED` and `SUBSTITUTED` tables, read
  from the suites' own scripts.
- **The composition pairs**, and `no_validity_check` and `validity_voided`.
- **Keel** `buf_destroy`, and the factory under its labelled hypothetical
  alignment premise.
- **Every coordinated corruption control** (the suites' `MUTATIONS`): graph
  edits that the kernel accepts but that contradict the source or the
  contract. Both checkers must refuse each one, identically. This is the
  negative control showing that corrupted lowering output is not accepted
  merely because the kernel accepts it.
- **Seeded graph mutations** (the decoder differential's generator: operands,
  sites, ordinals, headers, numerals, identifiers).
- **Seeded source mutations** of each fixture's function body: a statement
  deleted, duplicated or swapped, a literal changed, a member substituted.
  The mutated source is lowered again, so source and graph change together.

A case is also **adversarial** when its source lies outside the admitted
subset (`fixtures/adversarial.c`), each with the refusal both checkers must
give:

- a loop, `switch` and `goto`;
- a call to another function;
- a value comparison;
- assignment to a scalar local;
- a non-constant pointer member operand;
- released pointer differences and typed displacements;
- a file-scope descriptor;
- a descriptor write exposing a tracked pointer;
- a descriptor place through a pointer;
- **13 acquisition outcomes on one path**, which exhausts the exploration
  limit, and 12 outcomes, which is at the limit and explored.

Lowering refuses most of these first, so each is checked against the graph of
an admitted function in the same unit. The source analysis refuses before the
graph is read. Descriptor copies and writes, which lowering admits, are
checked against their own graphs, with mutations.

**Results** (release regression, arm64 macOS, 79 of 79 checks in 6,069 s):

| | `contracts/native-correspondence` | `platform/native-correspondence-interfaces` |
|---|---|---|
| Inputs | configured suites, composition, adversarial | the same, plus the Keel and BitNet allocator-instance suites, Keel `buf_destroy` and the factory |
| Complete-trace comparisons | 887 | 1,039 |
| — fixtures | 98 | 116 |
| — coordinated corruptions, refused by both | 17 | 17 |
| — graph mutations | 588 | 696 |
| — source mutations | 138 | 164 |
| — adversarial | 14 | 14 |
| — encoding controls | 32 | 32 |
| Disagreements | **0** | **0** |
| Classified (§4.3): native refusal of non-ASCII text | 25 (Python refuses 19, accepts 6) | 25 (Python refuses 19, accepts 6) |
| Obligation messages exercised | 156 of 156 | 156 of 156 |

A further 22 cases are refused by the qualified lowering, so neither
correspondence runs on them.

"Exercised" means the obligation was evaluated in at least one comparison.
The list of messages is extracted from the Python checker's source.

### 4.3 Discrepancies found and their classification

Every disagreement the differential found during development was investigated.
None was whitelisted.

| Finding | Cause | Resolution |
|---|---|---|
| Every source mutation disagreed, and the Python trace was empty | Harness: the mutated file's unresolved temporary path missed the translation's resolved-path key | Fixed in the harness. An empty trace is now a harness error, never a comparison. |
| A graph with an empty line after `shared`: Python `structural`, native `loan does not bracket exactly one member read` | Port: Python indexes `ops[j+1][0]`, which raises `IndexError` on an empty line | Fixed in the library (structural) |
| Numerals such as `١` and `１`: Python reached a later obligation, native `structural` | Port: Python's `int()` reads Unicode decimal digits | **Classified.** The native reader refuses non-ASCII graph text explicitly (§3). See below. |
| A trailing `\r`: Python **accepted**, native refused | Port: the first alphabet was printable ASCII only, but Python's `splitlines` and `split` treat ASCII `\r`, `\v`, `\f` and `\x1c`–`\x1f` as breaks and whitespace | Fixed in the library: Python's ASCII line-break and whitespace sets reproduced exactly; only non-ASCII bytes are refused |
| Negative member ordinals: Python indexes from the end | Port | Fixed in the library (Python indexing reproduced) |
| Integers beyond 64 bits (`18446744073709551616`) | Port: saturation would have changed traced values | Fixed in the library (exact values) |

**The classified difference: the conservative encoding restriction.** When
the native reader refuses `graph text outside the configured alphabet`, the
differential still requires all of the following:

- the graph contains a byte beyond ASCII;
- the native obligations evaluated so far are an exact prefix of the
  Python trace, followed by that one refusal;
- there are no native paths, binding or result.

Python's outcome is recorded, whether it refuses or accepts. Any other native
refusal of graph text is a disagreement.

**Encoding controls,** run on every invocation of the differential, on three
host fixtures (`exported_records pool_factory`,
`consumed_records pool_destroy`, `typed_instances pool_mixed`):

- ASCII variants that must give identical traces:
  - CR-LF line endings;
  - CR line endings;
  - vertical-tab and form-feed separators;
  - tab and unit-separator whitespace.
- Non-ASCII variants that the native reader must refuse:
  - a no-break space;
  - U+2028;
  - an Arabic-Indic digit;
  - a fullwidth digit;
  - a non-ASCII identifier.
- **The five classified graphs of the qualifying N3 run**, frozen in
  `tests/contracts/native_correspondence/encoding/classified.json` with
  Python's recorded refusal. Each must still be refused natively, and Python's
  outcome must still be the recorded one.

### 4.4 Discrepancy controls and route-level differential

- `no_validity_check` and `validity_voided` are now refused natively, before
  the kernel, with the qualified message
  `acquisition not preceded by the declared descriptor query`.
- N2's `CORRESPONDENCE_ONLY` list is **empty**. Both fixtures remain permanent
  controls in `contracts/native-route`, which also now compares:
  - the receipts' correspondence result objects;
  - the trusted premises, including the consumed-record E1–E7 premises;
  - the composition source binding: the result object, or the identical
    refusal message.
- Cross-unit and twin-container pairs cannot be stated to `crust compose`,
  which takes one translation unit, and are refused.

Lowering and the kernel are unchanged.

## 5. Receipts

The evidence class is unchanged: `native_checked`, not production evidence.
The receipt's `assurance` object records what actually ran. Each entry starts
as `not performed` and is set only when its phase completes:

- `source_correspondence`: independent native source correspondence
  performed, or performed and refused;
- `kernel`: native kernel verification performed;
- `composition`: performed and source-bound, or not applicable;
- `lean_replay`: not performed.

A receipt refused by the correspondence therefore says the kernel was not
performed. The permanent controls require exactly that.

Each provider row also carries:

- `source_correspondence`: the result object, as the qualified receipt's;
- the trusted premises, which for consumed-record providers are the validated
  E1–E7 lines.

A composition receipt carries `composition_binding`. Compiler, configuration,
source, dependency, contract and graph identities are recorded as in N2.

## 6. Performance

Arm64 macOS, load average about 6.8. Both builds are the
sanitizer-instrumented qualification builds, as in N2's measurement. Medians
of 5 runs per fixture (`tests/contracts/native_correspondence/performance.py`).

| Fixture | N2 end to end | N3 end to end | Increment | N2 peak | N3 peak |
|---|---|---|---|---|---|
| `typed_instances` `pool_mixed` | 0.91 s | 0.95 s | +0.04 s | 165 MB | 183 MB |
| `owned_fields` `acquire_release` | 0.91 s | 0.96 s | +0.05 s | 165 MB | 183 MB |
| `consumed_records` `pool_destroy` | 0.91 s | 0.94 s | +0.03 s | 164 MB | 182 MB |
| `exported_records` `pool_factory` | 0.92 s | 0.98 s | +0.06 s | 167 MB | 192 MB |
| `exported_records` `arena_factory` | 0.91 s | 0.98 s | +0.07 s | 167 MB | 191 MB |
| Keel `buf_destroy` (system headers) | 0.98 s | 1.13 s | +0.15 s | 183 MB | 257 MB |

**N3 phases (ms, medians):**

| Phase | Synthetic fixtures | Keel `buf_destroy` |
|---|---|---|
| Correspondence parse: the separate front-end parse of the same snapshot | 5.1–5.5 | 10.5 |
| Correspondence check: JSON serialization of that AST, the node index, layout and declaration facts, source and graph event extraction, comparison and binding | 25–52 | 131 |
| Kernel | 1.7–6.8 | 2.2 |
| Compiler identity (N2, unchanged, not optimized) | 600 | 600 |

The check is dominated by serializing the whole translation unit to JSON.
With Keel's system headers that is the 131 ms. No optimization was made.

## 7. Isolation (preliminary; not N4)

`contracts/native-route-isolation` passes with correspondence in the path:

- `crust` links only LLVM, Clang, libc++, the sanitizer runtime and
  libSystem;
- no source compiled into it creates a process;
- `crust verify` and `crust compose` give `native_checked` with process
  creation denied (`RLIMIT_NPROC=0`, an empty `PATH`, and on macOS a sandbox
  denying `process-fork`);
- a control confirms the restriction blocks process creation.

So the native route, correspondence included, runs no Python, no Lean and no
external compiler. This is preliminary; it is not N4.

## 8. What N3 does not do

- It is not N4. The standalone environment is not qualified, and receipts
  are not `native_verified`.
- It adds no semantics, source subset or consumer profile.
- `typed_memory_correspondence` and the inspection and standalone routes are
  out of scope, as are cross-unit composition, `buf_on_data`, D2 and callback
  dispatch.
- Clang's front end and layout engine remain a shared trusted dependency
  (§2.4).
