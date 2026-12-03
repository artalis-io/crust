# Independent review: Linux cache portability

A reviewer agent made a read-only review on 2026-12-03, with probes run in an
x86-64 Ubuntu 24.04 container as an unprivileged user (uid 2000, umask 002) on
ext4. It made no repository edits.

**Round 1: no blocking issue for other local users.**

Should-fix findings, all resolved:
1. **Fail-open outside the qualified filesystems.** Linux reports an empty
   attribute list for filesystems without attribute support, and the
   checker's list of ACL attribute names was incomplete (CIFS, ZFS NFSv4).
   Fixed: a filesystem allowlist via `fstatfs`, and any unknown `system.*`
   attribute counts as an ACL.
2. **First use failed under umask 002**, because intermediate directories
   came out group-writable, and the test's fixed umask hid this. Fixed:
   creation under umask 077, plus a test under umask 002.
3. **The descriptor-based ACL path was never decided by a test.** Fixed:
   decisive tests on artifacts.
4. **The clone identity check was untested.** Fixed with a test.

Nits resolved:
- the entry mode is now asserted after a failed exchange;
- stricter ACL tags;
- versioned shared libraries are hashed;
- `LD_AUDIT` and `GLIBC_TUNABLES` are refused.

Accepted unchanged: macOS clone identity by name lookup, because the
directory is private and this is only a same-account concern.

**Round 2:** all fixes confirmed and no security regressions. Remaining:
stale documentation and a note for the baseline evidence script (both
addressed), plus nits:
- `f_type` is now read as an exact C `long`;
- the umask test checks every created directory;
- hosts on overlay, ZFS, ecryptfs or squashfs are refused by design
  (documented).

Verified correct:
- From validation to the clone Lean loads there is no check-then-use race
  exploitable by another uid, and production code never uses `/proc/self/fd`.
- ACL parsing is correct, and the checks cover every ancestor, descriptor,
  lock file, log, control directory and toolchain file.
- `renameat2(RENAME_EXCHANGE)` works across directories. Failure keeps the
  entry, and crash windows are safe.
- `flock` usage is correct.
- There is no macOS regression.
