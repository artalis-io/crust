"""Ownership-bearing returns must discharge the exact required field inventory."""
from itertools import chain
import subprocess
import sys

slots = ["aggregate_result 0 2 1", "slot 0 owner", "slot 1 owner", "slot 2 allocator",
         "slot 3 allocator", "slot 4 loan", "slot 5 owner"]
baseline = [["try_alloc_with 0 2 @1 1 4"], ["try_alloc_with 1 2 @2 2 3"],
            ["export_aggregate 0 @3", "return"], ["destroy_with 0 2 @4", "export_null @4", "return"],
            ["export_null @5", "return"]]


def check(expected, *, prefix=slots, blocks=baseline):
    rows = chain.from_iterable([f"block {i}", *ops] for i, ops in enumerate(blocks))
    program = "\n".join(["crust-ir 1", *prefix, *rows, ""])
    run = subprocess.run([sys.argv[1]], input=program, text=True, capture_output=True)
    actual = run.stderr.split(" ")[0] if run.returncode else "verified"
    if actual != expected:
        raise AssertionError((expected, actual, program, run.stderr))


def replace(index, *ops):
    return [list(ops) if i == index else row for i, row in enumerate(baseline)]


check("verified")
check("CR004", blocks=replace(3, "export_null @4", "return"))
check("CR007", blocks=replace(3, "export_aggregate 0 @4", "return"))
check("CR006", blocks=replace(1, "try_alloc_with 1 3 @2 2 3"))
check("CR003", blocks=replace(2, "destroy_with 0 2 @2", "export_aggregate 0 @3", "return"))
check("CR003", blocks=replace(2, "shared 1 4 @2", "export_aggregate 0 @3", "return"))
check("CR001", blocks=replace(0, "try_alloc_with 1 2 @1 2 4"))
check("CR003", blocks=replace(1, "shared 0 4 @1", "try_alloc_with 1 2 @2 2 3"))
check("CR007", blocks=replace(2, "move 1 5 @2", "export_aggregate 0 @3", "return"))
check("CR900", prefix=["aggregate_result 0 2 1 1", *slots[1:]])
check("CR900", prefix=["aggregate_result 0 2 0", *slots[1:]])
check("CR900", blocks=replace(2, "export_aggregate 1 @3", "return"))
check("CR900", blocks=replace(2, "export_with 0 2 @3", "return"))
check("CR900", blocks=replace(2, "export_aggregate 0 @3", "edges 4"))
check("CR007", blocks=replace(4, "return"))
check("verified", blocks=replace(2, "move 1 5 @3", "move 5 1 @3", "export_aggregate 0 @3", "return"))
print("16 aggregate CFG obligations checked")

# The result owns two children of the same family. Only the receiver's byte
# allocation may be lent with live children. Every failure arm still closes.
tree = ["aggregate_result 0 3 1 2", "size_bits 64", "extent_literal 6 16",
        "slot 0 owner", "slot 1 owner", "slot 2 owner", "slot 3 allocator",
        "slot 4 loan", "slot 5 loan", "slot 6 symbol"]
def branch(ops):
    return [["try_alloc_sized 0 3 6 @1 1 6"], ["try_alloc_with 1 3 @2 2 5"],
            ["try_alloc_with 2 3 @3 3 4"], [*ops, "export_aggregate 0 @4", "return"],
            ["destroy_with 1 3 @5", "edges 5"], ["destroy_with 0 3 @6", "edges 6"],
            ["export_null @7", "return"]]

for mode in ("exclusive", "shared"):
    parent = mode+" 0 4 @4"
    check("verified", prefix=tree, blocks=branch([parent, "end 4 @4"]))
    for unauthorized in (["shared 2 5 @4", parent], [parent, "shared 2 5 @4"],
                         [parent, "destroy_with 1 3 @4"]):
        check("CR003", prefix=tree, blocks=branch(unauthorized))
    check("CR008", prefix=tree, blocks=branch([parent, "read 4 @4"]))

# A member and a tag can have the same spelling in C. The origin and
# projected interface remain distinct tags. The witness binds the tuple.
for origin, member, interface in [("Box","Box","Handle"),("Box","Handle","Handle")]:
    projection = f"first_member {origin} {member} {interface} 0"
    prefix = [slots[0], projection, *slots[1:]]
    check("verified",prefix=prefix)
    rows = chain.from_iterable([f"block {i}", *ops] for i, ops in enumerate(baseline))
    program = "\n".join(["crust-ir 1", *prefix, *rows, ""])
    proof = subprocess.run([sys.argv[1],"--witness"],input=program,text=True,capture_output=True,check=True)
    assert proof.stdout.splitlines()[1] == projection
for invalid in ("first_member Box base Box 0","first_member Box base Handle 1",
                "first_member Box base Handle 00","first_member Box bad-name Handle 0"):
    check("CR900",prefix=[slots[0],invalid,*slots[1:]])
print("6 first-member namespace and layout obligations checked")

# Carry the active parent loan across a block boundary in the witness.
live_loan = branch([])
live_loan[3] = ["exclusive 0 4 @4", "edges 7"]
live_loan.append(["end 4 @8","export_aggregate 0 @8","return"])
check("verified", prefix=tree, blocks=live_loan)
