"""Canonical projected allocation and its closed slot-only witness boundary."""
from pathlib import Path
import subprocess
import sys

source = Path(__file__).with_name("projected.ir").read_text()

def run(graph, *options):
    return subprocess.run([sys.argv[1], *options], input=graph, capture_output=True, text=True)

dump = run(source, "--dump")
assert dump.returncode == 0 and dump.stdout == source, dump
assert run(source).returncode == 0
assert run(source, "--witness").returncode == 2

for old, new in [
    ("field 0 4 2 ", ""), ("field 0 4 7", "field 1 4 7"),
    ("field 0 4 2", "field 0 4 7"), ("field 0 4 2", "field 0 8 2"),
    ("field 0 4 2", "field 0 4"), ("field 0 4 2", "field 0 4 2 3"),
    ("@2 2 5", "@2 1 5"), ("try_alloc_sized 0 3 4", "try_alloc_with 0 3"),
]:
    assert old in source
    result = run(source.replace(old, new), "--dump")
    assert result.returncode == 2, (old, new, result)

# Swapping through a temporary preserves slot occupancy and allocator provenance.
moved = source.replace("block 0", "slot 5 owner\nblock 0").replace(
    "  export_aggregate", "  move 1 5 @4\n  move 2 1 @4\n  move 5 2 @4\n  export_aggregate")
assert run(moved).returncode == 2
