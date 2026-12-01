"""Public IR boundary checks for definite byte initialization and ownership transfer."""
from pathlib import Path
import subprocess
import sys

KERNEL = Path(sys.argv[1]).resolve()

# The successful and failed allocation edges return separately. Changes below
# must be rejected on the first invalid path, even when another path is safe.
HEADER = """crust-ir 1
size_bits 32
extent_literal 3 4
view_range 4 0 1 exclusive
view_range 5 0 1 shared
slot 0 owner
slot 1 owner
slot 2 allocator
slot 3 symbol
slot 4 view
slot 5 view
slot 6 loan
block 0
try_alloc_sized 0 2 3 @1 1 2
block 1
"""
WRITE = "view_bind 0 4 @2\ninit_bytes 4 @2\nend 4 @2\n"
MOVE = "move 0 1 @3\n"
READ = "view_bind 1 5 @4\nread 5 @4\nend 5 @4\n"
EXIT = "destroy_with 1 2 @5\nreturn\nblock 2\nreturn\n"
BASE = HEADER + WRITE + MOVE + READ + EXIT

def cases():
    yield "moves transport the prefix", BASE, True
    yield "no write on the success edge", BASE.replace(WRITE, ""), False
    yield "owner read without a byte interval", BASE.replace(WRITE, "read 0 @2\n"), False
    yield "derived whole loan read without a byte interval", BASE.replace(
        WRITE, "shared 0 6 @2\nread 6 @2\nend 6 @2\n"), False
    yield "one initialized byte does not initialize its neighbor", BASE.replace("5 0 1 shared", "5 1 1 shared"), False
    yield "write extending past allocation", BASE.replace("4 0 1 exclusive", "4 3 2 exclusive"), False
    yield "source owner after move", BASE.replace("view_bind 1 5", "view_bind 0 5"), False
    yield "init through shared view", BASE.replace("4 0 1 exclusive", "4 0 1 shared"), False
    yield "read null on failure", BASE.replace("block 2\nreturn", "block 2\nview_bind 0 5 @6\nread 5 @6\nreturn"), False
    yield "conditional initialization", HEADER + "edges 3 4\nblock 2\nreturn\nblock 3\n" + WRITE + "edges 4\nblock 4\n" + MOVE + READ + EXIT.split("block 2")[0], False
    # Allocate again into the same slot with the same allocator and extent.
    yield "fresh lifetime has empty prefix", HEADER + WRITE + "destroy_with 0 2 @3\ntry_alloc_sized 0 2 3 @3 3 2\nblock 2\nreturn\nblock 3\n" + MOVE + READ + EXIT.split("block 2")[0], False

for label, graph, safe in cases():
    result = subprocess.run([KERNEL], input=graph, text=True, capture_output=True)
    expected = 0 if safe else 1
    if result.returncode != expected:
        raise AssertionError((label, result.returncode, result.stdout, result.stderr))
print(f"{sum(1 for _ in cases())} initialization and lifetime boundary checks")
