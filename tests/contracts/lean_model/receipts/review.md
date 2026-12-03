# Independent review: shared compiled Lean model

A read-only review was made on 2026-12-03 by a separate reviewer agent that
received the code, not the author's conclusions. It ran no Lean and no tests,
only `diff`, `grep` and source reading. Its scope was the identity and
publication code in `src/contracts/lean_model.py`, the `compile_model` change
in `witness.py`, and every migrated harness compared with the frozen
allocator candidate (`2fd6bd28…`).

Verdict: nothing blocking.

## Verified

- `formal/lean`, `src/kernel` and `src/frontend` are byte-identical to the
  candidate. Under `src/`, only `lean_model.py` (new) and `witness.py` differ.
- The identity contains the format version, `lean --version`, the executable
  and `prefix/bin/lean` digests, every library `.olean` and top-level dylib,
  a fixed compile template, and the module closure in dependency order with
  source digests and imports. It contains no paths, timestamps or revisions.
  The build compiles the staged bytes that were hashed, in a scrubbed
  environment. Module names are the same as under the old `cwd=formal`
  compiles.
- Builds are staged and published by a single rename; a failed build is
  discarded. Reuse checks the key, the inputs, the exact artifact set and
  digests, and the staged sources. A per-key `flock` with a re-check inside
  the lock gives one build under concurrency. `clean` mode never reads the
  cache root.
- No verdict is cached. `-DwarningAsError=true` is still passed to the
  Candidate, Check and Provider modules, and the `sorryAx` and axiom-inventory
  checks are unchanged.
- All 13 differential suites, `kernel/conditional.py` and the allocator
  qualification run the same `main`, modes, inputs and expectations. The
  scratch directory stays on `LEAN_PATH` where `Candidate.olean` or the case
  modules need it.
- In `arithmetic_entry_environments`, all nine private bindings name the
  declarations the old in-file code resolved to:
  - `parse` 4129, `initialConstraints` 4149, `expr` 4655, `entryFrame` 4753,
    `Pending` 4756, and `step` 5444, which is `GraphArithmetic.step`, not
    `CInt.Boxes.step` 3759 or `CRust.step`;
  - the projections `Graph.terms`, `Graph.atoms` and `Node.op`.

  No other name changes resolution. The only edits to the check body are the
  two projection rewrites.

## Should fix (open, not changed in the qualified layer)

1. **Compile timeout.** Model compiles are limited to a uniform 900 s per
   module. Previously the receipt drivers allowed 900 s, the allocator
   qualification 2,400 s, and the suites had no limit.
2. **Writable cache.** A writer to the cache can replace an `.olean` together
   with its `provenance.json`. Lean does not kernel-check imported modules.
3. **Receipts.** Receipts do not record the cache key, the toolchain identity
   or the artifact digests. In `witness.replay`, `model_sha256` is read before
   `compile_model`, so the two reads are not atomic.
4. **`--rebuild`.** It deletes an entry that an unlocked reader may be about
   to load.

## Nits

5. If `lean` is an elan proxy, toolchain identification and compilation may
   resolve different toolchains.
6. Validation covers only top-level `.olean` files; a stray package directory
   inside an entry could shadow toolchain modules.
7. A builder killed with SIGKILL leaves residue in `.staging` and `.trash`.
   The staging directory is not `fsync`ed before the rename.
8. The header parser stops early on an indented block comment and on an
   import continued onto a second line. This fails explicitly; it never
   produces a silent mismatch.
9. Timeout, OS and permission errors are not wrapped as `ModelIdentityError`.
