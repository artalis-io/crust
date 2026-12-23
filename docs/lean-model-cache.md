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

`src/contracts/lean_model.py` (format `crust-lean-model/2`, introduced by the
hardening; the first layer used `/1`) addresses an entry by the SHA-256 of a
canonical JSON document containing:

- the cache format version;
- the toolchain: `lean --version`, the SHA-256 of `<prefix>/bin/lean`, and a
  digest over every file in `bin/`, every shared library in the binary's
  rpath directories (`lib/`, which the loader searches first, and
  `lib/lean/`), and every library `.olean`;
- the compile procedure: command template, environment and options (none);
- each model module in the transitive import closure, dependencies first,
  with the SHA-256 of its exact source and its import list;
- the toolchain modules those sources import (`Std`).

The `lean` given must itself be the toolchain binary `<prefix>/bin/lean`, or
a symlink to it. Wrapper scripts and proxies are refused, because callers run
checks with the `lean` they were given: the binary that is identified is the
binary that compiles and the binary that checks.

The given path must not contain `..`. Lexical normalization would otherwise
differ from what the kernel resolves after a symlink. Before it is run at
all, the executable is checked hop by hop along its symlink chain:
- the directory holding each hop must pass the path policy below, so no hop
  can be repointed by others;
- each symlink must be owned by root or the verifier;
- the final file must be owned by root or the verifier, not writable by
  others and without an allow ACL. These
checks are repeated on every call, before the per-process toolchain memo is
consulted.

The binary must report the same prefix from the model directory and from the
caller's directory. The process environment must not contain loader or
toolchain redirections (`DYLD_*`, `LD_PRELOAD`, `LD_LIBRARY_PATH`,
`LEAN_SYSROOT`, `LEAN_CC`), because checks inherit it. Every toolchain file
must be owned by root or the verifier, not writable by others and without an
allow ACL, and toolchain symlinks must stay inside the prefix.

The header parser accepts whitespace, line comments and nested block comments
anywhere, including indented, and an `import` continued onto the next line.
Explicit failures: an import that is neither a top-level model source nor a
toolchain module, a cycle, a `prelude` module, an unidentifiable toolchain,
and an unknown mode. Paths, timestamps, file names and repository revisions
are not part of the identity. `lean_model.py --lean LEAN key` prints the
complete identity document.

## Publication and reuse

The cache root (`CRUST_LEAN_MODEL_CACHE`, default `~/.cache/crust/lean-models`)
has this layout:

```
<root>/             0700
  .locks/           0700  <key>.build (builders), <key>.lock (readers shared, publication exclusive)
  .staging/ .trash/ 0700
  .builds.log       0600  one JSON line per compilation
  <key>/            0555  exactly: <Module>.olean..., provenance.json, sources/<Module>.lean...
```

- **Root creation.** A missing cache root and its missing parent
  directories are created under umask `077`. They are private whatever the
  caller's umask (Ubuntu accounts default to `002`).
- **Path policy.** Before use, the root path is walked component by component
  with `lstat`:
  - every directory must be owned by root or the verifier, carry no
    access-granting (allow) ACL entry, and not be writable by group or others,
    except sticky ancestors such as `/tmp`; deny-only ACLs, such as a home
    directory's "everyone deny delete", are accepted;
  - a symlink is followed only if it is owned by root or the verifier and its
    directory passed the same test, so others cannot retarget it;
  - after the whole path, including any trailing `.` or `..`, has been
    consumed, the final directory (the root itself, or any scratch directory
    that receives artifacts) must belong to the verifier and be private: no
    group or other permissions.

  The caller's scratch directory is walked the same way.
- **Descriptor-based validation.** The root, the entry, `sources/` and every
  file are opened with `O_NOFOLLOW`, each relative to its already opened
  parent directory. The checks are made on the open descriptors (`fstat`):
  - each object is a regular file or directory of the expected type, owned by
    the verifier, not writable by others, and without an access-granting ACL;
  - each file has exactly one hard link;
  - the entry contains exactly the module `.olean` files, `provenance.json`
    and `sources/`, and nothing else; this also rules out a stray package
    directory shadowing toolchain modules;
  - the recorded identity equals the recomputed one, and every staged source
    matches its digest.
- **Private clone.** No check loads the shared entry by pathname. Under the
  shared lock, each artifact is cloned from its validated descriptor into a
  new private directory inside the caller's private scratch directory: an APFS
  `fclonefileat` clone where available, otherwise a byte copy through the
  descriptor. Each clone is then opened again, made read-only and hashed. The
  clone is the file Lean loads (`LEAN_PATH` points to it). Its digest must
  equal the recorded digest and, when a pin is set, the pinned digest.
- **Pinning.** `CRUST_LEAN_MODEL_PIN=<key>:<digest>[,...]` carries the
  expected artifact digests outside the cache. With a pin set, an unpinned
  identity (a stale model) or any digest mismatch is refused, whatever
  `provenance.json` says.
- **Building.**
  - Lock files and the build log are opened without `O_CREAT` first and
    created with `O_EXCL`, retrying. On this host, concurrent `O_CREAT` opens
    of a new name through a directory descriptor can spuriously fail with
    `ENOENT`.
  - Builders of a key are serialized by `<key>.build`. They discard residue
    left by a killed builder, copy exactly the hashed source bytes into a
    staging directory, and compile there with a fixed environment and a
    timeout (`CRUST_LEAN_MODEL_COMPILE_TIMEOUT`, default 2,400 s).
  - Every file is written read-only and `fsync`ed, then `sources/` and the
    staging directory are `fsync`ed. Under the exclusive `<key>.lock`, the
    staging directory is renamed into place and the root is `fsync`ed.
  - A failed, timed-out or killed build publishes nothing. Residue of a killed
    builder is removed by the next builder of that key, and residue of any key
    older than a day is removed once no builder holds that key's lock.
- **Rebuild.** `lean_model.py --lean LEAN rebuild` compiles a replacement
  without blocking readers.
  - If the published entry is valid, the replacement must reproduce its
    actual bytes, not just its record. Otherwise the rebuild is refused and
    the published entry is kept.
  - If the published entry is damaged, the explicit rebuild replaces it and
    logs `replaced_damaged_entry`. An entry that is a symlink or not a
    directory is refused; it is never followed or swapped. Ordinary use never repairs a damaged
    entry.
  - The replacement is exchanged with the published entry in one atomic
    `renamex_np(RENAME_SWAP)`, under the exclusive lock, which waits for
    readers that are opening or cloning. No crash point leaves the key
    without an entry. Readers that already have their private clone are
    unaffected.
- **Damage is never repaired silently.** A damaged or mismatched entry fails
  explicitly, and the error names the check that failed.

Modes and commands:

- **`CRUST_LEAN_MODEL_MODE=shared`** (default): the shared cache, as above.
- **`CRUST_LEAN_MODEL_MODE=clean`**: compiles a private copy into the caller's
  scratch directory. The shared cache is neither read nor written.
- **`lean_model.py --lean LEAN release --record R.json -- CMD...`**: isolated
  release qualification.
  - It creates a fresh private cache in a new private run directory, builds
    each root once, clones it, and exports the pin and
    `CRUST_LEAN_MODEL_PATH_<ROOT>`. The run directory's parent
    (`CRUST_LEAN_RELEASE_PARENT`, else `TMPDIR`) must belong to the
    verifier.
  - It runs `CMD`, then re-validates the entries and re-hashes the exported
    clones against the pin. It records the builds, the timings and the
    verification, and removes the run directory.
  - A change to the release's own clones or to the cache entry during the
    run, or a failed setup, makes it exit with status 70. A record is always
    written, the run directory is always removed (unless `--keep`), and the
    caller's environment is restored.
- **`lean_model.py --lean LEAN reproduce RECEIPT`**: rebuilds a receipt's model
  privately from local sources and compares the identity, toolchain, sources
  and artifact digests, for every `*lean_model` record in the receipt (one
  build per distinct record). A record whose `artifacts_sha256` disagrees with
  its artifacts is `inconsistent`. An older receipt with no record is reported as
  `predates-model-provenance`. That is correct for historical receipts, but
  absence alone cannot tell a historical receipt from a stripped one; that
  distinction rests on where the receipt came from.
- **`path`, `key`, `pin` and `provenance`**: inspection commands. `path`
  prints the shared entry without cloning. It is meant for a release run's
  private cache, not for use by checks.

New receipts carry an additive `lean_model` object (`linked_lean_model` for
linked providers). It contains the identity key, mode, format, toolchain
version and digests, the module source digests, and the artifact digests.
`model_sha256` and `ownership_sha256` are now taken from the compiled entry's
recorded source digests, so they name exactly the bytes that were compiled.
Historical receipts are never rewritten.

### Raw L0 reference receipts

The v1 doubling receipt puts its version in the graph header and its model
record under `model`. Supply the original reference receipt directly.

```sh
python3 src/contracts/lean_model.py --lean "$LEAN" reproduce \
  ci/evidence/l0-executable-2026-12-22/release/l0/comp_tlsq_grow_cap.reference.json
```

The reader checks the exact v1 envelope, theorem, contract and graph identity,
source membership, model format, final L0Accept module and artifact manifest.
The original envelope lacks a signature binding its fields together. The
reader therefore pins the complete parsed JSON of the three reviewed v1
reference receipts at f7e30c45. A pin covers the function, dependency paths,
token identity and provenance together. For another v1 receipt use
`--l0-pin HEX` with a SHA-256 supplied independently by its trusted producer.
The digest covers sorted compact JSON as encoded by `lean_model._canonical`
(ASCII escapes, no trailing newline). A digest derived solely from an
untrusted input cannot authenticate that input. Duplicate keys are refused.

Missing or mismatched L0 provenance is inconsistent. A valid lookup still
requires a private build and exact comparison. Exit 1 with `differs` means
that comparison failed. Neither lookup nor a successful artifact comparison
reruns C correspondence or proves a new source verdict. Historical direct and
linked model keys retain their existing handling. See the [review](production/reproduction-review.md).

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

| Adversary | Protection |
|---|---|
| **Other local users** (different uid, not root) | Prevented under the assumptions below. By mode bits and the absence of allow ACLs, they cannot write the private root, its control directories, entries, clones or scratch directories, or any directory on the trusted path to them, and cannot retarget a symlink on it. The cache refuses paths and files that would grant them such access, and the clone Lean loads is hashed after it is made. The same checks apply to the toolchain and the `lean` binary. |
| **Accidental or stale changes by the verifier's own account** (an old run, an editor, a half-finished copy, a manual rebuild) | Detected at each use. Every use re-validates the entry by descriptor and hashes the private clone. A pin set for a run detects even a consistent replacement of an artifact together with its record. A release run re-verifies its own clones and the cache entry at the end. A rebuild cannot replace a valid entry with different bytes. |
| **A compromised verifier account or host** | **Not protected.** Such an attacker can change the cache, the pin, `lean_model.py`, the toolchain, the kernel and the receipts. The only defence is detection elsewhere: receipts record the identity and artifact digests, and `reproduce` on an independently trusted, compatible environment rebuilds the model and compares. |

Same-account protection is only detection, and only at the times the checks
run. Not detected:
- an edit by a process of the verifier's account to one check's private clone
  (a read-only file in that check's private temporary directory) after it was
  hashed and before Lean opens it, because that clone is deleted with its
  check and never re-verified;
- toolchain changes made during a process after the toolchain was identified,
  because the identity is computed once per process.

Both require a deliberate act by the verifier's own account, which is threat C.

Qualified configurations:

| Host | Filesystem | Mechanisms | Evidence |
|---|---|---|---|
| macOS 26, Apple silicon | APFS | Extended-ACL API; `fclonefileat` clones; `renameatx_np(RENAME_SWAP)` | Adversarial cache test (115 checks); frozen release qualification |
| Linux x86-64 (Ubuntu 24.04), unprivileged user | ext4 | POSIX/NFSv4 ACL classification through extended attributes; byte-copy clones with device/inode check; `renameat2(RENAME_EXCHANGE)` | Adversarial cache test (128 checks) in an unprivileged container and on hosted GitHub runners |

XFS, Btrfs and tmpfs pass the Linux filesystem allowlist but have not been
qualified. Any other filesystem is refused.

Filesystem and operating-system assumptions:

- POSIX ownership and mode bits are enforced. ACLs are the only other
  discretionary grant considered.
  - **macOS:** extended ACLs are read through the ACL API, and any allow
    entry is refused.
  - **Linux:** every checked object must first be on a qualified local
    filesystem, established with `fstatfs` or `statfs`: ext4, XFS, Btrfs or
    tmpfs. Their permissions are mode bits plus POSIX ACLs. Any other type is
    *unsupported* and refused: network filesystems, FUSE, overlay and pseudo
    filesystems. On these, mode bits may not be enforced, or the ACL scheme is
    not exposed as `system.posix_acl_*`, and Linux reports an empty attribute
    list for filesystems without attribute support. Objects that pass are then
    classified from `listxattr` and `getxattr`:
    - *absent* (accepted);
    - *extended* (refused):
      - a POSIX access ACL with any entry beyond owner, owning group and
        other;
      - any default (inheritable) ACL;
      - any other `system.*` attribute, which covers NFSv4, CIFS/SMB and
        other uninterpreted ACL schemes;
    - *unreadable* (refused), including a malformed ACL.

    Inability to inspect is never taken as evidence of safety. An NFSv4 client
    is therefore always refused, because it fails the filesystem allowlist.
  - **Other systems:** refused.
- The kernel and root are trusted. Qualified configurations: macOS/APFS, and
  Linux/ext4 run as an unprivileged user.
- `O_NOFOLLOW`, `openat`-style `dir_fd` opens, `fstat` and `flock` behave as
  specified, and `rename` within a filesystem is atomic. `fsync` on files and
  directories makes a completed publication durable on APFS.
- Private clones: `fclonefileat` on APFS. On Linux, a byte copy through the
  validated source descriptor into an `O_EXCL`/`O_NOFOLLOW` file; the
  reopened clone must have the created file's device and inode before it is
  hashed.
- The atomic entry exchange is descriptor-relative:
  `renameatx_np(RENAME_SWAP)` on macOS, `renameat2(RENAME_EXCHANGE)` on
  Linux. There is no non-atomic fallback. If the exchange is unavailable or
  fails (for example on a filesystem without `RENAME_EXCHANGE`), the rebuild
  is refused and the published entry kept.
- Toolchain symlinks are checked for a trusted owner and a target inside the
  toolchain. Their mode bits are not checked: on Linux they are always
  `0777` and are not used for access control. Replacing a symlink requires
  writing its directory, which the walk checks.
- Lean loads `.olean` files by the `LEAN_PATH` it is given. It does not
  re-check imported modules in the kernel, so the integrity of the clone is
  what matters.
- Compilation is deterministic for a given identity. This has been observed
  on this host only: four independent compilations of the frozen model were
  byte-identical, and the cache test checks `clean` mode and rebuilds.
  Byte-identical output on other platforms, architectures or OS versions is
  not claimed. `reproduce` reports a difference rather than assuming
  identity.

Unchanged from before the cache: Lean's kernel checked every theorem when the
model was compiled, and each check imports the compiled model. Provider
certificates are elaborated with `warningAsError`, and their `#print axioms`
output is inspected. No verdict is cached.

## Evidence: shared-model layer

This is the evidence for the first layer (format `/1`) as qualified. Its open
items are addressed by the hardening below.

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

Open items for that layer, all addressed by the hardening ([lean-model-cache-hardening.md](lean-model-cache-hardening.md)):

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

## Evidence: hardening

Records are in [`tests/contracts/lean_model/receipts/hardening/`](../tests/contracts/lean_model/receipts/hardening/),
and the review is in [`hardening-review.md`](../tests/contracts/lean_model/receipts/hardening-review.md).
The qualified snapshot has manifest `3dcfc814b960f832ed614ce9934d3033357a0e490fe91186e706e631257089e1`
(699 files; HEAD `a22e5a7` plus the hardening). Formal, kernel and frontend
files are unchanged.

### Adversarial cache test

`tests/contracts/lean_model/cache.py` has 109 checks (108 outside a Git
checkout). It runs the production code with the real toolchain on a
two-module model and covers:

- **Path policy:** group-writable and non-private roots, foreign ownership at
  the path and descriptor level, access-granting ACLs on directories,
  artifacts and toolchain files (deny-only accepted), symlinked roots in
  untrusted directories, trailing `.` symlinks.
- **Symlinks, links and stray files:** symlinked entries and artifacts, hard
  links, unexpected files, packages and sources.
- **The executable:** wrappers, multi-hop executable chains through writable
  directories, `..` in the executable path, executables in writable
  directories (refused before running), loader environment variables.
- **Identity:** a changed toolchain library, a library injected earlier on
  the rpath, stale identities under a pin.
- **Substitution:** artifact substitution; simultaneous artifact and record
  substitution, undetectable without a pin and refused with one; incorrect
  and malformed pins.
- **Builds:** failed compilation; a builder killed during compilation and at
  publication; timeouts; a configurable 2,400 s default.
- **Concurrency and rebuilds:** concurrent first builders (one build);
  concurrent readers during rebuilds; a swap that waits for an active
  shared-lock holder; non-reproducible rebuilds refused; damaged entries
  refused on use and replaced only by an explicit, logged rebuild; old
  residue swept.
- **Modes:** clean mode and the byte-copy fallback.
- **Receipts:** receipt provenance; reproduction of new, forged, inconsistent
  and linked records; the CLI on real historical receipts (accepted as
  predating provenance and unchanged).
- **Release runs:** success, tampering with a clone or with the entry during
  the run, and setup failure.

### Frozen release qualification

[`frozen-harden.sh`](../tests/contracts/lean_model/receipts/hardening/frozen-harden.sh)
runs every step of the earlier frozen qualifications inside
`lean_model.py release`, using the real toolchain binary with no wrapper.

| Check | Result |
|---|---|
| Cache test | passed |
| CTest, 123 tests | **all passed in one run**. CTest now runs before the snapshot is made read-only; the manifest was checked unchanged afterwards. |
| Formal modules, local calls, 21 differential suites (including `resource_mutation`: 88 CFGs, 9/76/3, Lean agreed on all 88), kernel conditional | all passed, with output identical to the shared-model layer's run |
| Typed memory, function effects, mutable receiver, owned children (F3 provider certificates and composed callers, replayed fresh), allocator Stages A and B | all passed, with identical output |
| Receipts (10 files) | identical to the shared-model run after normalizing paths, temporary directories and AST addresses, and ignoring the additive `lean_model` records, of which there is one in each new receipt |
| Model compilations | **2 for the whole run**: `Ownership`+`ResourceCFG` (440 s) and `Temporal` (1.3 s), from the release build log. No harness or driver compiles a model itself (static check: 0 sites). |
| Release post-run verification | passed: the entries and the exported clones were unchanged, and the pin held |
| Manifest | unchanged after CTest, after the run, and at the end |
| Artifacts | `Ownership.olean` `5ae01f80…` and `ResourceCFG.olean` `23e4d06d…`, byte-identical to every earlier compilation on this host |
| Total wall time | 1,616 s (model build 443 s, checks 1,083 s, CTest 829 s within that) |

### Benchmarks

[`benchmarks.txt`](../tests/contracts/lean_model/receipts/hardening/benchmarks.txt):
the shared-model layer (commit 3) and the hardened layer ran serially,
alternating, with the same inputs, while 32–36 GB of swap was in use.

| Measurement | Shared-model layer | Hardened |
|---|---|---|
| Graph replay (Stage A, warm) | 1.31–1.89 s, 0.36 GB | 1.56–1.69 s, 0.36 GB |
| Provider certificate (warm) | 1.58–1.60 s, 0.40 GB | 1.85–1.87 s, 0.40 GB |
| `resource_mutation` | 8.8 s | 9.2 s |
| Cold compilation | 342–498 s (earlier runs) | 357 s; 508 s for a first build into a new cache; 443 s in the release run |

The hardening adds about 0.2–0.3 s per check: toolchain identification (the
2 s it already took), the path walk, descriptor validation, cloning and
hashing the clone. It does not reintroduce repeated compilation.

### Reproduction

`lean_model.py reproduce` on a new Stage A receipt rebuilt the model privately
from the snapshot's sources: `reproduced` on all fields (key, toolchain,
modules, artifacts) in 366 s
([record](../tests/contracts/lean_model/receipts/hardening/reproduce-stage-a.json)).
This ran **on the same host**. It demonstrates the procedure; it is not
independent-environment evidence. Reproduction on a different machine or
platform has not been qualified, and byte-identical output there is not
claimed.

### Remaining limitations

- **Compromised verifier account or host:** not protected; detection only by
  reproduction on an independently trusted, compatible environment.
- **Same-account edits not detected:** an edit to a per-check private clone
  between hashing and Lean's open, and a toolchain change during a process
  after identification.
- **Historical receipts:** a receipt without a `lean_model` record is
  accepted as historical. Absence alone cannot distinguish a stripped
  receipt.
- **Platform scope** (at the time of this layer, now superseded): only
  macOS/APFS was qualified, and POSIX ACLs were not inspected. The Linux
  portability layer added ACL classification, a filesystem allowlist and
  `renameat2(RENAME_EXCHANGE)`, and qualified Linux/ext4 as an unprivileged
  user. See *Qualified configurations* above and
  [qualification.md](qualification.md).
- **Path walk:** it is lexical. Paths containing `..` after a symlink may be
  refused even when the kernel would resolve them safely. This fails closed.

## Addendum (2026-12-03): qualification coverage gap

The frozen qualifications recorded above did not run `ci/general_boundary.py` or `ci/arithmetic_inventory.py`. The latter fails from commit `1221d40` onwards: four allocator-instance operations and five wire directives have no numerical classification. See [qualification.md](qualification.md). The evidence above is unchanged.

## Addendum (2026-12-10): a read-only toolchain in `platform/lean-model-cache-security`

**The problem.** The toolchain controls in `tests/contracts/lean_model/cache.py`
are:
- a changed library;
- a library with an access-granting ACL;
- a library placed earlier on the rpath.

They act on a private copy of the toolchain. The copy was an APFS clone
(`cp -cR`), which keeps the source's modes. A fully read-only installation
therefore gave a read-only copy, and the harness failed before any control ran
(`PermissionError`). This is what happened against the persistent read-only
Lean 4.19.0 installation (`docs/scalar-assignment.md` §5).

**The correction** changes the test harness only. The cache code, its
admission rules and every existing assertion are unchanged.

- **The copy.** It is a full byte copy (`cp -R`, or `cp -r --no-preserve=links`
  on Linux), never a clone or a hard link. Only the copy is then made
  owner-writable.
- **New controls before the existing ones:**
  - the copy has every entry of the installed toolchain;
  - the copy shares no file with the installation (no common device and
    inode);
  - no file or directory of the copy is group- or other-writable (symbolic
    links are excluded: their mode bits carry no meaning on Linux). The copy's
    modes are set explicitly (`chmod -R u+w,go-w`), whatever the umask;
  - the copy's library identity equals the installation's.
- **After the existing controls:**
  - the installed toolchain is unchanged: every entry's mode, owner, size and
    file, and its identity;
  - the copy is deleted.

**Qualification.** Against the persistent read-only installation
(`~/.local/share/crust/toolchains/lean-4.19.0-darwin_aarch64`):
- 120 checks passed (114 before the correction);
- independently afterwards, its per-file manifest and its metadata (mode,
  owner, size, inode) were unchanged.

It also passes against an owner-writable copy of the same verified archive.

The first hosted run of this correction (run 48553535619, `88a9f19`) failed on
Linux at the writability control. It counted symbolic links, whose `lstat`
mode is `0777` on Linux, and the copy's modes depended on the umask. Both are
corrected in the harness; the policy is unchanged.

