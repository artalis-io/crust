# Independent review: cache hardening

One reviewer agent reviewed the hardening of `src/contracts/lean_model.py`,
`witness.py`, `linked_provider.py`, `tests/contracts/lean_model/cache.py` and
the documentation, on 2026-12-03. It was given the code and the approved
design, not the author's conclusions. Each round was read-only: it ran the
cache test and its own probes in temporary directories, made no edits, and
did not compile the real model. The review had four rounds, and every finding
was fixed before the frozen qualification.

## Round 1: nothing blocking; 9 should-fix items and nits

| # | Finding (threat) | Resolution |
|---|---|---|
| 1 | macOS ACLs were ignored; an inherited allow ACL let another user write entries (L) | `_allow_acl` (via `acl_get_fd_np`/`acl_get_link_np`) refuses allow entries on every path component and every descriptor; deny-only ACLs are accepted |
| 2 | The `lean` running checks was never vetted; a wrapper could run anything while receipts named the toolchain binary (L/A) | The given `lean` must be the prefix binary (wrappers and proxies refused); loader and toolchain environment variables are refused |
| 3 | The identity missed `lib/*.dylib`, which comes first on the binary's rpath (A) | The identity hashes all of `bin/`, the shared libraries in `lib/` and `lib/lean/`, and all library `.olean` files |
| 4 | Docs overstated same-account detection and rebuild guarantees | Corrected |
| 5 | `secure_directory` skipped the final checks for paths ending in `.`/`..` symlinks | The final checks now run after the walk |
| 6 | `linked_lean_model` not reproduced; no consistency check; duplicates rebuilt | Fixed; the historical-versus-stripped limit is documented |
| 7 | Vacuous or weak tests | Replaced by real CLI runs, descriptor-level ownership, ACL, fallback, swap-wait, release-tamper and other cases |
| 8 | `release` leaked state on errors | Record, cleanup and environment restore are guaranteed |
| 9 | A crash between rebuild renames could lose the entry; no residue sweep | Atomic `renamex_np(RENAME_SWAP)`; aged residue is swept |
| 10 | Pin validation, non-object provenance, root-owned prefixes, toolchain-named modules, short writes | Fixed |

## Round 2: 6 of 10 closed; new findings

| Finding | Resolution |
|---|---|
| Concurrent `O_CREAT` through a directory descriptor spuriously returns `ENOENT` on this host, making first use flaky | `_open_or_create`: open without `O_CREAT`, create with `O_EXCL`, retry. 4×300 stress runs gave 0 failures, and three consecutive runs of the test passed |
| The given executable ran before its directory was vetted; the memo skipped the vetting | The executable is vetted before running and on every call |
| No ACL check inside the toolchain tree | Added |
| A symlinked entry was followed by the rebuild's `chmod`/`swap` | Refused; `_discard` refuses symlinks |
| `_sweep` races; nested cleanup in `release`; `ELAN_*` over-refusal; imprecise swap-wait test | Fixed |

## Round 3: one should-fix

A multi-hop symlink chain to `lean` through a directory others can write was
accepted. Fixed by `_secure_executable`, which walks every hop under the path
policy. The reviewer confirmed relative hops, symlinked hop directories and
loops are all refused.

## Round 4: one nit

A `..` after a symlink in the `--lean` string resolved differently from the
vetted lexical path. Fixed by refusing `..` in the executable path, the fix
the reviewer proposed. The test now has 108 checks.

## Verified correct by the reviewer (cumulative)

- Descriptor-based validation with `O_NOFOLLOW` and `dir_fd`. The exact-names
  rule blocks stray or shadowing packages.
- Lean loads the private clone, which is exactly the file whose digest was
  checked. The clone is reachable only by the verifier's account.
- Lock ordering, swaps under the exclusive lock, kill-safety of builds, and
  `rmtree` symlink safety.
- Builds compile exactly the hashed bytes with the identified binary.
- Receipt changes are additive. No historical receipt changed.
- The docs disclaim the compromised-account threat (C) and state the
  remaining limits: same-account edits to a per-check clone are not detected,
  POSIX ACLs on other systems are not inspected, and absence of a record
  cannot tell historical receipts from stripped ones.
