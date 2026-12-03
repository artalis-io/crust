# Shared compiled Lean model

The independent checker is the Lean module `ResourceCFG` (with `Ownership`).
Every receipt driver and most differential suites used to compile it from
source in a private temporary directory, and four suites elaborated the whole
source again on every `lean --run`. This layer compiles each exact model
version once and makes every check import that compiled model. It is
infrastructure only: the formal sources, the checker's entry points, every
verification input and expected judgment, and all proof and execution budgets
are unchanged.

## What is cached

Only compiled `.olean` files of model modules. Verification results are never
cached. Each graph, witness, batch and certificate is still decided by a fresh
Lean process that imports the model, exactly as before:

| Check | Before | After |
|---|---|---|
| Receipt drivers (`witness.py`, `linked_provider.py`) | compile both modules in a temporary directory per receipt, then `lean --run Run.lean …` | import the shared model, then the same `lean --run Run.lean …` |
| Provider certificates | the same compile, then `lean -DwarningAsError=true Provider.lean` | the shared model, then the same command |
| Function proofs (`Candidate.lean`) | compiled into the receipt's directory, imported from there | unchanged; the receipt directory follows the shared model on `LEAN_PATH` |
| `resource_mutation`, `initialization`, `resource_views`, `reborrows` | `lean --run formal/lean/ResourceCFG.lean MODE …` (re-elaborates the whole model) | `lean --run Run.lean MODE …` where `Run.lean` is `import ResourceCFG`; the same `main`, modes and inputs |
| `temporal` | `lean --run formal/lean/Temporal.lean` | `lean --run Run.lean` with `import Temporal` |
| `arithmetic_entry_environments` | the checks appended to a copy of the model source | a separate harness module that imports the model (see below) |
| Other suites and allocator Stages A and B | compile both modules once per run | the shared model |

## Identity

`src/contracts/lean_model.py` addresses an entry by the SHA-256 of a
canonical JSON document containing:

- the cache format version;
- the toolchain: `lean --version`, the SHA-256 of the given executable and of
  `<prefix>/bin/lean`, and a digest over every `.olean` and shared runtime
  library in `lean --print-libdir` (1,475 files);
- the compile procedure: command template, environment, and options (none);
- each model module in the transitive import closure, dependencies first,
  with the SHA-256 of its exact source and its import list;
- the toolchain modules those sources import (`Std`).

An import that is neither a top-level model source nor a toolchain module, a
cycle, a `prelude` module, an unreadable toolchain, or an unknown mode is an
explicit failure. Paths, timestamps, file names and repository revisions are
not part of the identity. `python3 src/contracts/lean_model.py --lean LEAN --key`
prints the complete identity document.

## Publication and reuse

- A missing entry is built under an exclusive per-key `flock`, so concurrent
  jobs wait for one compilation rather than duplicating it.
- The builder copies exactly the hashed source bytes into the staging
  directory and compiles from that copy, so the compiled bytes are the
  identified bytes. The environment is fixed (`PATH=/usr/bin:/bin`,
  `LC_ALL=C`, `LEAN_PATH` = staging directory).
- The staging directory is renamed into place in one step after every
  artifact and `provenance.json` is written read-only and `fsync`ed. Readers
  see no entry or a complete one. A failed or interrupted build publishes
  nothing.
- On every reuse the recorded identity document must equal the recomputed one,
  the set of `.olean` files must equal the module closure, and every artifact
  and staged source must match its recorded SHA-256. Otherwise the reuse fails
  explicitly. A damaged entry is never silently rebuilt.
- `provenance.json` records the identity, the artifact digests, the staged
  sources, the compile times and the build time. The last two are
  informational only.

Modes:

- `CRUST_LEAN_MODEL_MODE=shared` (default) uses `CRUST_LEAN_MODEL_CACHE`
  (default `~/.cache/crust/lean-models`).
- `CRUST_LEAN_MODEL_MODE=clean` compiles a private copy into the caller's
  scratch directory, the former behaviour. The shared cache is neither read nor
  written.
- `--rebuild` discards a shared entry and compiles it again.

There is no remote cache and no persistent Lean process.

## Private declarations in `arithmetic_entry_environments`

This suite's checks use six private definitions of the checker,
`parse`, `initialConstraints`, `Pending`, `entryFrame`, `step` and `expr`, all
in `CRust.ResourceCFG.GraphArithmetic`. They also use three private structure
projections: `Graph.terms`, `Graph.atoms` and `Node.op`. They used to be
reached by appending the checks to a copy of the model source.

The harness module now imports `ResourceCFG` and binds each of the nine by its
exact private name, `_private.ResourceCFG.0.<full name>`, using a four-line
term elaborator. The elaborator fails if the constant does not exist, and
Lean 4.19 core has no `open private`. Each local `private abbrev` is
definitionally the checker's own constant.

Lean refuses field notation on a private structure from another module, so
the two occurrences of `(g.terms[g.atoms[i]!]!).op` become
`op ((terms g)[(atoms g)[i]!]!)`. These are the same projections applied to
the same values. Nothing else in the checks changed. The suite prints the same
result line as before.

## Trust boundary

Added assumptions:

- The cache directory is local storage controlled by the verifying user. The
  digests detect damage and stale or mismatched entries. They do not defend
  against an attacker who can rewrite both an artifact and its provenance
  between validation and Lean's load. `clean` mode removes this assumption.
- `lean -o` compiles deterministically: the same inputs give the same
  `.olean` bytes. This is checked, not assumed, for the artifacts used. Two
  independent compilations of the frozen model produced byte-identical
  `Ownership.olean` and `ResourceCFG.olean`, and `clean` mode and `--rebuild`
  reproduce the shared artifacts' digests (see the cache test).

Unchanged: Lean's kernel checked every theorem when the model was compiled.
Importing an `.olean` does not re-check it, exactly as before, when each
receipt imported the `.olean` it had just compiled. The difference is that the
compilation may now have happened in an earlier run, which is why the cache
directory has to be trusted. Provider certificates are still elaborated with
`warningAsError`, and their `#print axioms` output is still inspected. The
receipts' `model_sha256` and `ownership_sha256` still name the model sources,
and the receipt drivers additionally require the compiled entry's recorded
source digests to equal them.

## Evidence

Records are in [`tests/contracts/lean_model/receipts/`](../tests/contracts/lean_model/receipts/).
The infrastructure layer is
[`infrastructure.diff`](../tests/contracts/lean_model/receipts/infrastructure.diff)
(SHA-256 `42898d2e…`). It is one new module (`lean_model.py`), the
`compile_model` change in `witness.py`, 15 harness edits and the new cache
test. `formal/lean`, `src/kernel` and `src/frontend` are byte-identical to the
frozen allocator candidate (manifest `2fd6bd28…`, 675 files), which is
preserved unchanged. The infrastructure snapshot has manifest `e7a2cef6…`
(687 files). That includes these documents and records written after the
candidate froze.

### Qualification

[`frozen-infra.sh`](../tests/contracts/lean_model/receipts/frozen-infra.sh)
repeats every step of the candidate's frozen qualification on a read-only
snapshot. It uses Clang 22.1.8 with sanitizers, the Keel and bitnet.c
interfaces, and Lean 4.19.0 behind a logging wrapper, and starts from an
empty cache.

| Check | Result |
|---|---|
| CTest, 123 tests | 121 passed. The two failures are the same two as in the candidate's frozen run: `compilation-database` and `contracts-acquired-byte-views` need write permission on the snapshot. Both pass on rerun with ordinary file modes; content hashes unchanged. |
| Model build | One compilation each of `Ownership`, `ResourceCFG` and `Temporal` for the whole run. The other 16 `lean -o` calls are 15 per-proof `Candidate.olean` and `Package.olean`, unchanged. 325 Lean invocations in total. |
| Cache test (33 checks) | passed |
| Formal modules, local calls, 21 differential suites, kernel conditional | all passed. Every output line is identical to the candidate's frozen run, except `resource_mutation`, which timed out there and now prints F3's historical lines. |
| `resource_mutation` | **completed**: 88 CFGs, 9 accepted, 76 rejected, 3 unsupported; Lean agreed on all 88 verdicts; 9 witnesses replayed; 6 corrupted proofs rejected. 11 s, 0.36 GB peak. |
| Typed memory, function effects, mutable receiver, owned children (F3 composed callers), allocator Stages A and B | all passed, with output identical to the frozen run |
| Receipts and qualification records (10 files) | identical to the frozen run after normalizing only snapshot paths, temporary directories, Clang AST addresses and the path-derived `namespace_sha256`. That covers verdicts, graph, model and certificate digests, certificates and axiom inventories. |
| Manifest | the same before the run, after it, and after the CTest rerun |
| Compiled artifacts | `Ownership.olean` `5ae01f80…`, `ResourceCFG.olean` `23e4d06d…`, the same bytes as four other independent compilations of the frozen model |
| Total wall time | 1,556 s, including CTest (781 s) and the cold model build (498 s). The candidate's frozen run took about 14,000 s with `resource_mutation` failing. That run was on a different day and is not a controlled comparison. The controlled comparisons follow. |

### Benchmarks

[`benchmarks.txt`](../tests/contracts/lean_model/receipts/benchmarks.txt). The
old and new trees ran serially in alternation on the same host, with the same
Lean and the same inputs, while 35–36 GB of swap was in use. "Old" is the
frozen candidate, which compiles the model per check. "New" uses a warm shared
entry.

| Measurement | Old | New |
|---|---|---|
| Cold model compilation | 424 s, 6.18 GB | 342 s, 6.54 GB (both produced identical artifacts) |
| Graph replay (`witness.replay_invocation`, Stage A graph) | 357 s, 360 s; 6.45 GB | 1.7 s, 1.3 s; 0.36 GB |
| Provider certificate (`_replay_provider_certificate`, owned children) | 480 s, 384 s; 6.37 GB | 2.2 s, 1.6 s; 0.40 GB |
| `resource_views` | 745 s, 6.83 GB | 8.5 s, 0.36 GB |
| `initialization` | 688 s, 6.67 GB | 5.1 s, 0.36 GB |
| `resource_mutation` | failed at its 120 s limit, 4.96 GB | 9.1 s, 0.36 GB, passed |

All old and new runs returned the same verdicts. The old-infrastructure
compilation count is not measured directly: it is one per receipt replay and
one per suite, by construction.

### Independent review

A separate read-only review checked the identity, the publication code and
every migrated harness. It found nothing blocking. It confirmed that all nine
private bindings name the declarations the old in-file code resolved to,
including `GraphArithmetic.step` rather than `CInt.Boxes.step` or
`CRust.step`. It confirmed that no other names change resolution and that
every suite runs the same `main` with the same modes, inputs and
expectations. It also confirmed that no verdict is cached, that
`warningAsError` and the axiom checks are unchanged, and that `clean` mode
never touches the shared cache.

Open items, not changed in this qualified layer. A follow-up is proposed in [lean-model-cache-hardening.md](lean-model-cache-hardening.md); it is not implemented.

1. **Compile timeout.** Every model compile now uses a 900 s per-module
   timeout. That is the receipt drivers' former value. The allocator
   qualification used 2,400 s, and the differential suites had no limit. A
   slower compile now fails explicitly instead of continuing. The observed
   compiles took 342–498 s.
2. **Writable cache.** Anyone who can write the cache directory can replace
   an artifact and its provenance together (see the trust boundary). Possible
   hardening: refuse a cache root or entry not owned by the user, or writable
   by group or others, or use `clean` mode for release receipts.
3. **Receipts.** Receipts record the model source digests, not the cache key
   or artifact digests. Recording them would change the receipt format, so it
   was deliberately not done here.
4. **`--rebuild` and concurrent runs.** `--rebuild` removes an entry that a
   concurrent run may be using, and that run fails explicitly. Do not rebuild
   during a run.

Minor items: entry validation covers only top-level `.olean` files; a killed
builder leaves residue in `.staging`; the staging directory itself is not
`fsync`ed before the rename (validation refuses an incomplete entry); the
header parser does not handle an import split across lines (a missed model
import makes the compile fail); and some OS errors are not wrapped as
`ModelIdentityError`.
