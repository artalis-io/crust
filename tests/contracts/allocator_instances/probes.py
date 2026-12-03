"""Kernel regression for the allocator instance profile on hand-written graphs.

Each graph isolates one rule: designation transport by copy, removal by a
descriptor write, the evaluated acquisition check, release against the captured
instance, captured extent and base, and the profile's structural restrictions.
"""
import subprocess
import sys

kernel = sys.argv[1]
HEAD = """crust-ir 1
scalar_function int 32
allocator_instance 0
{extra_head}size_bits 64
extent_literal 4 16
extent_literal 5 32
slot 0 allocator
slot 1 allocator
slot 2 owner
slot 3 owner
slot 4 symbol
slot 5 symbol
"""
OK_RELEASE = ("  define_int 32 @14\n  define_int 0 @14\n  release_sized 3 0 5 0 5 1 @14\n"
              "  define_int 16 @15\n  define_int 0 @15\n  release_sized 2 1 5 3 5 4 @15\n")
FAIL_RELEASE = "  define_int 16 @11\n  define_int 0 @11\n  release_sized 2 1 6 0 6 1 @11\n"


def program(b2pre="", acq2="  allocator_require 1 0 @9\n  try_alloc_sized 3 0 5 @9 4 4\n",
            ok_release=OK_RELEASE, fail_release=FAIL_RELEASE, extra_head="", copy="  allocator_copy 0 1 @8\n"):
    return HEAD.format(extra_head=extra_head) + f"""block 0
  allocator_require 0 0 @5
  try_alloc_sized 2 0 4 @5 1 1
block 1
  present 2 @6 2 3
block 2
{copy}{b2pre}{acq2}block 3
  return_int 1
block 4
  present 3 @10 5 6
block 5
{ok_release}  return_int 0
block 6
{fail_release}  return_int 2
"""


ok = program()
second = "  allocator_require 1 1 @9\n  try_alloc_sized 3 1 5 @9 4 4\n"
cases = {
    "copy transports the designation": (ok, None),
    "write before acquisition": (program(b2pre="  allocator_invalidate 1 @8\n"), "CR006"),
    "write before release": (ok.replace("  release_sized 2 1 5 3 5 4 @15",
                                        "  allocator_invalidate 1 @15\n  release_sized 2 1 5 3 5 4 @15"), "CR006"),
    "release size": (ok.replace("define_int 32 @14", "define_int 16 @14"), "CR008"),
    "interior base": (ok.replace("  define_int 0 @14", "  define_int 8 @14"), "CR006"),
    "double release": (ok.replace("  return_int 0", "  define_int 16 @16\n  define_int 0 @16\n"
                                  "  release_sized 2 1 5 6 5 7 @16\n  return_int 0"), "CR001"),
    "failure leak": (program(fail_release=""), "CR004"),
    "distinct declared instance": (program(acq2=second, extra_head="allocator_instance 1\n", copy=""), "CR006"),
    "acquisition names another instance": (program(acq2=second, extra_head="allocator_instance 1\n"), "CR006"),
    "undeclared descriptor names itself": (program(acq2=second, copy=""), "CR900"),
    "acquisition without descriptor check": (ok.replace("  allocator_require 1 0 @9\n", ""), "CR900"),
    "owner presence test requires declared instances": (ok.replace("allocator_instance 0\n", "")
        .replace("  allocator_require 0 0 @5\n", "").replace("  allocator_copy 0 1 @8\n", "")
        .replace("  allocator_require 1 0 @9\n", ""), "CR900"),
    "legacy sized release in profile": (ok.replace("  release_sized 3 0 5 0 5 1 @14",
                                                   "  destroy_sized_value 3 0 5 0 @14"), "CR900"),
}
failed = []
for name, (text, expected) in cases.items():
    run = subprocess.run([kernel], input=text, capture_output=True, text=True, timeout=30)
    verdict = "accepted" if run.returncode == 0 else (run.stderr.split() or ["error"])[0]
    if verdict != (expected or "accepted"):
        failed.append(f"{name}: expected {expected or 'accepted'}, got {run.stdout}{run.stderr}")
if failed:
    raise SystemExit("\n".join(failed))
print(f"{len(cases)} allocator instance graphs judged as expected")
