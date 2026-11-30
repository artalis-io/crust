"""Correlated ownership and loan targets across forward and backward edges."""
import itertools
import subprocess
import sys


def check(ir, expected):
    run = subprocess.run([sys.argv[1]], input=ir, text=True, capture_output=True)
    if run.returncode != expected:
        raise AssertionError((ir, expected, run.returncode, run.stdout, run.stderr))


for a, b, tmp in itertools.permutations(range(3)):
    prefix = f"""crust-ir 1
slot 0 owner
slot 1 owner
slot 2 owner
slot 3 loan
slot 4 loan
block 0
  alloc {a} @1
  alloc {b} @2
  edges 1
block 1
  edges 2 3
block 2
  exclusive {a} 3 @3
  shared {b} 4 @4
  edges 4
block 3
  shared {a} 4 @5
  exclusive {b} 3 @6
  edges 4
block 4
  write 3 @7
  read 4 @8
"""
    suffix = f"""  end 4 @9
  end 3 @10
  move {a} {tmp} @11
  move {b} {a} @12
  move {tmp} {b} @13
  destroy {b} @14
  alloc {b} @15
  edges 1 5
block 5
  destroy {a} @16
  destroy {b} @17
  return
"""
    check(prefix + suffix, 0)
    for op in [f"read {a}", f"read {b}", f"destroy {a}", f"destroy {b}",
               f"move {a} {tmp}", f"move {b} {tmp}", "write 4"]:
        check(prefix + f"  {op} @99\n" + suffix, 1)
