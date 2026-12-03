# Proposal: hardening the shared compiled Lean model

Status: **approved and implemented** in `src/contracts/lean_model.py`. The implemented mechanism is described in [lean-model-cache.md](lean-model-cache.md), which supersedes this proposal where they differ. The main difference: checks never load the shared entry by pathname. Each check loads a private clone made from the validated descriptors and hashes it. Original proposal follows. This addresses the open findings of the
independent review ([review](../tests/contracts/lean_model/receipts/review.md))
of the qualified infrastructure layer ([lean-model-cache.md](lean-model-cache.md)).
It changes no formal semantics, no checker behaviour, no verification inputs
and no expected judgment. Every change is confined to `lean_model.py`, the
receipt writers and the qualification script.

## Threat models

The mechanisms below defend against different adversaries. Each claim says
which one.

| Adversary | Can do | Defended by |
|---|---|---|
| **L: another local user** (different uid, no root) | Write anywhere the permissions allow; race on shared paths | Ownership and mode checks (1), pinned digests (2) |
| **A: an accidental or stale writer under the verifier's own account** (an old run, an editor, a half-finished copy) | Replace or damage files without trying to hide it | Digest validation (already there), pinned digests (2), non-destructive rebuild (5) |
| **C: a compromised verifier account or host** | Rewrite the cache, the provenance, `lean_model.py`, the Lean toolchain, the kernel and the receipts | **Nothing local.** Only detection after the fact on an independent host, by reproducible rebuild against the artifact digests recorded in receipts (3, 4) |

No mechanism on a single host can protect against C. The design does not claim
to, and the documentation should say so.

## 1. Cache ownership and permissions (defends against L)

- Create the cache root, `.locks`, `.staging` and `.trash` with mode `0700`.
- Before any use, `lstat` every path component from the cache root down to
  each artifact (in the style of ssh's `StrictModes`). Refuse if any of these
  hold:
  - a component is a symlink;
  - it is not owned by `geteuid()`;
  - it is group- or other-writable;
  - an entry contains anything except the module `.olean` files,
    `provenance.json` and `sources/` (this closes the stray-package shadowing
    nit).
- Refuse a root with a world-writable ancestor unless that ancestor is sticky
  (`/tmp`) and the root itself passes the checks.

Every failure is a `ModelIdentityError`. All OS errors are wrapped the same
way, which closes the error-type nit.

## 2. Pinned artifact digests (defends against substituting an artifact together with its record, by L or A)

`provenance.json` lives next to the artifacts it describes, so it can only
check itself. Each run should therefore carry its expected digests outside the
cache:

- The run script builds or validates the entry once, then exports
  `CRUST_LEAN_MODEL_PIN=<key>:<sha256 of the canonical artifact-digest map>`.
- When `CRUST_LEAN_MODEL_PIN` is set, every `model_directory` call
  recomputes the artifact digests and refuses on any mismatch with the pin.
  The provenance file is not consulted for this.
- A replacement made after the pin is fixed is then detected at the next use,
  whatever is written to `provenance.json`.

This is about 15 lines of code.

## 3. Receipts record the model identity and artifact digests (enables detection of C on another host)

New receipts get one optional, additive object:

```json
"lean_model": {
  "key": "<identity sha256>",
  "mode": "shared" | "clean",
  "toolchain": {"version": "...", "executable_sha256": "...", "library_sha256": "..."},
  "artifacts": {"Ownership.olean": "<sha256>", "ResourceCFG.olean": "<sha256>"}
}
```

- **Writers.** `witness.replay`, `replay_function`, `replay_invocation`,
  `_replay_provider_certificate` and `linked_provider` add it.
  `model_sha256` and `ownership_sha256` are taken from the compiled entry's
  recorded source digests, which are the bytes that were compiled. That closes
  the double-read time-of-check gap. In an unmodified tree the values are
  identical to today's.
- **Compatibility.** Historical receipts are never rewritten. Readers and
  comparison tools treat a missing `lean_model` as "receipt predates the
  cache" and accept it under the old rules. No existing key changes meaning.
  If `schema.py` validates receipt keys strictly, it gains this one optional
  key.
- **Reproducibility check.** Compilation is deterministic (four independent
  compilations matched), so an independent host can rebuild from the recorded
  sources and toolchain and compare its digests with the receipt's
  `artifacts`. A tool for this, `lean_model.py --reproduce RECEIPT`, is about
  20 lines.

## 4. Isolated release qualification (removes the cache from the trusted base for release runs)

Release qualification should depend on no state older than the run:

- `frozen-infra.sh` already does most of this: a fresh, empty cache root per
  run, one build in the `modules` step, every other check importing it. The
  proposal makes it the documented release procedure:
  - create the root with `mktemp -d` (mode `0700`);
  - build once and export the pin (2);
  - record the provenance with the run's results;
  - delete the root at the end.
- `clean` mode stays available but is not needed: a per-run root gives the
  same isolation with one compilation instead of one per check.

This defends against L and A for the whole run, and makes C detectable through
the run's recorded digests (3).

An optional extra for a release, not proposed as a default: re-check the
imported model with `lean4checker`, which replays every declaration through
the kernel. That costs about one more compilation per run. It guards against a
crafted `.olean`. It does not guard against a compromised toolchain.

## 5. Rebuilds that do not invalidate active readers (defends against A and operator error)

- **Readers** take a shared `flock` on `<key>.lock` before validating, and
  keep the descriptor open until the process exits. Each verification process
  then holds the entry for exactly its own lifetime.
- **Builders** of a missing entry upgrade to an exclusive lock, build,
  publish, then downgrade to shared. Concurrent jobs still compile once.
- **`--rebuild`**:
  - builds the replacement in staging without holding any lock;
  - checks that its artifact digests equal the existing entry's (determinism);
  - takes the exclusive lock, which waits until every active reader process
    has exited;
  - renames the old entry to `.trash` and the new one into place, then deletes
    the trash.

  If the digests differ, the rebuild refuses and reports non-reproducibility
  instead of replacing anything.

## Smaller items folded in

- **Compile timeout.** Default `CRUST_LEAN_MODEL_COMPILE_TIMEOUT` to 2,400 s,
  the largest historical model-compile limit, and keep it configurable. No
  proof or execution budget changes.
- **Toolchain identity.** Resolve and identify the toolchain through
  `lean --print-prefix`/`bin/lean`, and compile with that same binary, so an
  elan proxy cannot select a different toolchain.
- **Durability.** `fsync` the staging directory and its `sources/` before the
  rename. Remove stale `.staging` and `.trash` residue older than a day while
  holding the exclusive lock.
- **Import parser.** Accept indented block comments and multi-line imports.
  Today a missed model import already fails explicitly.

## Qualification of the follow-up

- Rerun `tests/contracts/lean_model/cache.py`, extended with these cases:
  - foreign-owner and permission refusals;
  - pin mismatch after a simultaneous replacement of artifact and provenance;
  - a rebuild waiting for an active reader;
  - a non-deterministic rebuild refused;
  - an additive receipt field present, and a historical receipt still
    accepted.
- Repeat the frozen qualification. Require semantic judgments identical to
  the current layer (`e7a2cef6…`), with receipts that differ only by the
  additive `lean_model` object.

Estimated size: about 150 lines in `lean_model.py`, about 25 across the
receipt writers, plus tests.
