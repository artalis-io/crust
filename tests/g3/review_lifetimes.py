"""Private-state-independent behavioral review of joins, extent checks, and lifetime reuse."""
import json
from pathlib import Path
import subprocess
import sys

HEADER = """crust-ir 1
aggregate_mut 0 2 1 9
extent_relation 1 4 5
extent_relation 9 10 5
size_bits 32
extent_literal 5 16
extent_literal 6 16
view_range 7 12 4 shared
view_range 8 12 4 exclusive
slot 0 owner
slot 1 owner
slot 2 allocator
slot 3 owner
slot 4 extent
slot 5 symbol
slot 6 symbol
slot 7 view
slot 8 view
slot 9 owner
slot 10 extent
slot 11 loan
"""
CLOSE = "export_aggregate 0 @9\nreturn"
REPLACE = "try_replace 1 3 2 6 @2 1 2"
INSTALL = "move 3 1 @3\nextent_set 6 4 @3"
BIND = "view_bind 1 7 @1"
PARK = "view_park 7 @1"
RESUME = "view_resume 7 @4"
END = "end 7 @5"


def graph(*blocks, header=HEADER):
    return header + "".join(f"block {i}\n" + "\n".join(b) + "\n" for i, b in enumerate(blocks))


def trials():
    yield "baseline", graph([BIND, "read 7 @1", END, CLOSE]), True
    yield "write through shared", graph([BIND, "write 7 @1", END, CLOSE]), False
    yield "write through exclusive", graph(["view_bind 1 8 @1", "write 8 @1", "end 8 @1", CLOSE]), True
    yield "pinned across replacement", graph([BIND, REPLACE], [INSTALL, END, CLOSE], [END, CLOSE]), False
    yield "plain loan also pins", graph(["shared 1 11 @1", BIND, PARK, REPLACE],
            [INSTALL, "end 11 @3", CLOSE], [RESUME, END, "end 11 @3", CLOSE]), False
    yield "resume on failure and bind fresh on success", graph([BIND, PARK, REPLACE],
            [INSTALL, BIND, "read 7 @3", END, CLOSE], [RESUME, "read 7 @4", END, CLOSE]), True
    yield "zero replacement cannot guarantee failure preservation", graph([BIND, PARK, REPLACE],
            [INSTALL, CLOSE], [RESUME, "read 7 @4", END, CLOSE],
            header=HEADER.replace("extent_literal 6 16", "extent_literal 6 0")), False
    yield "parked view follows moved owner", graph([BIND, PARK, "move 1 3 @2",
            RESUME, "read 7 @4", END, "move 3 1 @6", CLOSE]), True
    yield "pinned owner cannot move", graph([BIND, "move 1 3 @2", END, "move 3 1 @6", CLOSE]), False
    drop = HEADER.replace("aggregate_mut", "aggregate_drop")
    release = ["destroy_with 1 2 @3", "destroy_with 9 2 @3", "destroy_with 0 2 @3", "return"]
    yield "park then destroy drops unused snapshot", graph([BIND, PARK, *release], header=drop), True
    yield "resume after destruction", graph([BIND, PARK, release[0], RESUME, END, *release[1:]], header=drop), False
    yield "destroy during active view", graph([BIND, release[0], END, *release[1:]], header=drop), False
    yield "same extent same canonical owner new lifetime", graph([BIND, PARK, REPLACE],
            [INSTALL, RESUME, "read 7 @3", END, CLOSE], [RESUME, END, CLOSE]), False
    yield "repeated success followed by failure", graph([BIND, PARK, REPLACE],
            [INSTALL, "try_replace 1 3 2 6 @4 3 4"], [RESUME, END, CLOSE],
            [INSTALL, CLOSE], [RESUME, END, CLOSE]), False
    yield "success and failure reconverge", graph([BIND, PARK, REPLACE],
            [INSTALL, "edges 3"], ["edges 3"], [RESUME, END, CLOSE]), False
    yield "same offset and size on distinct live objects", graph([BIND, "view_bind 9 8 @1",
            "write 8 @1", "read 7 @1", "end 8 @1", END, CLOSE]), True
    yield "reacquiring conflicts with intervening exclusive", graph([BIND, PARK,
            "view_bind 1 8 @1", RESUME, "end 8 @2", END, CLOSE]), False
    yield "parked view read", graph([BIND, PARK, "read 7 @2", RESUME, END, CLOSE]), False
    yield "export with active view", graph([BIND, CLOSE]), False
    # Prevent a parser rejecting the entire descriptor family from passing these
    # cases: baseline is exactly adjacent to the end of the allocation.
    simple = graph([BIND, "read 7 @1", END, CLOSE])
    for name, interval in [
            ("one byte beyond end", "13 4"),
            ("overflow even if wrapped sum fits", "4294967294 4"),
            ("unrepresentable input", "4294967296 1"),
            ("empty view cannot be read", "16 0"),
            ("negative offset", "-1 1")]:
        yield name, simple.replace("7 12 4 shared", f"7 {interval} shared"), False
    wide = simple.replace("size_bits 32", "size_bits 64").replace(
        "extent_literal 5 16", "extent_literal 5 18446744073709551615").replace(
        "7 12 4 shared", "7 18446744073709551614 1 shared")
    yield "64-bit last representable byte", wide, True
    yield "64-bit overflow rejected", wide.replace("14 1 shared", "14 2 shared"), False
    yield "duplicate conflicting permission descriptors", simple.replace(
        "view_range 8", "view_range 7 12 4 exclusive\nview_range 8"), False
    yield "unproved backing size", simple.replace("extent_literal 5 16\n", ""), False
    yield "target width retained", simple.replace("size_bits 32", "size_bits 16"), False


def main():
    kernel = Path(sys.argv[1]).resolve()
    outcomes = {}
    for label, src, valid in trials():
        result = subprocess.run([kernel], input=src, text=True, capture_output=True, timeout=5)
        if valid:
            expected = result.returncode == 0 and result.stdout.strip() == "verified"
        else:
            expected = result.returncode in (1, 2) and result.stderr.startswith("CR")
        if not expected:
            raise RuntimeError(f"{label}: {result.returncode} {result.stdout} {result.stderr}\n{src}")
        outcomes[label] = "verified" if valid else result.stderr.split()[0]
    print(json.dumps(outcomes, sort_keys=True))


if __name__ == "__main__":
    main()
