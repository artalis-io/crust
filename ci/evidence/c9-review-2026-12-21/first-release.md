# C9 release, 2026-12-21: FAILED, 125 passed, 1 failed, 0 blocked

The failing check is `platform/standalone-native-route`. All 67 sandboxed invocations were refused: `unsupported: cannot create a private scratch directory` (the dependency-corruption controls report their compiler-identity reasons, as designed).

## Diagnosis: the host environment, not the C9 change

1. The same check passed in the C9 focused gate at 11:36 on 2026-12-21, with the same sources and binaries (`gate-c9/run.txt`).
2. It is reproducible after the release against both the release's build and the gate's build (`standalone.rerun-*.json`). So it is not specific to the release snapshot.
3. `crust` clears its whole environment by design (`fixEnvironment`, including `TMPDIR`). LLVM's `createUniqueDirectory` then resolves the temporary directory through `confstr(_CS_DARWIN_USER_TEMP_DIR)`.
4. In this session that lookup returns `/var/tmp/` once the environment is cleared (`env -i /usr/bin/getconf DARWIN_USER_TEMP_DIR` → `/var/tmp/`), instead of the per-user `/var/folders/…/T/`. The standalone harness's sandbox profile allows the per-user directory, not `/var/tmp`, so the scratch `mkdir` is denied: `Operation not permitted`, reproduced with a minimal LLVM program under the same profile.
5. Supporting observations from the session: `launchctl print gui/501/com.apple.dirhelper` → "Bad request" / service not found; `pgrep` → "Cannot get process list"; "sysmond service not found". The user-directory service appears unavailable to processes started from this session.

No source, binary, toolchain or LLVM file changed. The libclang-cpp digest recorded at build time equals the installed library's.

## Status

Not counted as a pass. The release must be repeated once `env -i /usr/bin/getconf DARWIN_USER_TEMP_DIR` again returns the per-user directory. No infrastructure, harness or permission mechanism was altered to work around it.

**Latent robustness issue (not changed):** the standalone harness assumes the per-user temporary directory. A future hardening could allow, or create, the exact scratch location `crust` will use. That is a separate, reviewed infrastructure change.
