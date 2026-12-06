"""Checked provider composition: hand-written producer/consumer graph controls.

Each case is a (producer, consumer) graph pair judged by Lean `compose-run`:
the producer is checked and, at each successful exit, its actual exit state is
transported into the consumer's slot space and the consumer is checked from it.
`unsupported` means the pair is outside the composition (declarations that do not
match, or a consumer outside the admitted profile); `rejected` means a producer
exit or the consumer from a transported exit fails. Not production evidence.
"""
import argparse
import subprocess
import sys
import tempfile
from pathlib import Path


# Producer: a 56-byte record (two callbacks, desc 16, own 24, len 32, cap 40, max 48)
# whose child is acquired literal-sized (1024) when the input limit is zero and
# token-sized otherwise; both paths relate `cap` to the child.
PRODUCER = """crust-ir 1
scalar_function pointer 64
typed_record 0 56 8 64 fn:64:0:8 fn:64:8:8 desc:64:16:8 own:64:24:8 ulong:64:32:8 ulong:64:40:8 ulong:64:48:8
aggregate_result 1 0 3
owned_field 3 0 3
exit_record 1 0 2 8
exit_descriptor 2 0
exit_child 3 5
owned_extent 3 0 5
token 5 64
allocator_alignment 0 16
allocator_instance 0
size_bits 64
extent_literal 2 56
extent_literal 4 1024
slot 0 allocator
slot 1 owner
slot 2 symbol
slot 3 owner
slot 4 symbol
slot 5 symbol
slot 6 extent
slot 7 extent
block 0
  allocator_require 0 0 @1
  try_alloc_sized 1 0 2 @1 1 1
block 1
  present 1 @2 3 2
block 2
  export_null @2
  return
block 3
  store_descriptor 1 0 2 128 0 @3
  value_input 6 5 @3
  compare_branch gt v:6 c:0 @4 4 5
block 4
  value_set 7 6 @5
  allocator_require 0 0 @5
  try_alloc_sized 3 0 7 field 1 0 3 @5 6 6
block 5
  value_set 7 4 @6
  allocator_require 0 0 @6
  try_alloc_sized 3 0 4 field 1 0 3 @6 6 6
block 6
  present 3 @7 8 7
block 7
  define_int 56 @8
  define_int 0 @8
  release_sized 1 0 7 0 7 1 @8
  export_null @8
  return
block 8
  store_value 1 0 5 320 7 @9
  export_record 1 @9
  return
"""

# Consumer: the matching consumed-record provider (base unmodeled; desc 0, own 1,
# len 2, cap 3, max 4), with its own slot numbering.
CONSUMER = """crust-ir 1
scalar_function void 32
typed_record 0 56 8 64 desc:64:16:8 own:64:24:8 ulong:64:32:8 ulong:64:40:8 ulong:64:48:8
aggregate_drop 4 2 1
owned_field 1 0 1
entry_record 4 2 3 8
entry_descriptor 0 2
entry_child 1 3 nullable
allocator_instance 2
size_bits 64
extent_literal 3 56
slot 0 loan
slot 1 owner
slot 2 allocator
slot 3 symbol
slot 4 owner
slot 5 loan
block 0
  present 1 @1 1 2
block 1
  shared 4 0 @2
  load_descriptor 0 0 0 128 2 @2
  end 0 @2
  define_int 0 @2
  release_sized 1 2 member 0 3 ulong 64 320 1 3 @2
  edges 3
block 2
  edges 3
block 3
  shared 4 5 @3
  load_descriptor 5 0 0 128 2 @3
  end 5 @3
  define_int 56 @3
  define_int 0 @3
  release_sized 4 2 3 3 3 4 @3
  return
"""


def variant(text, *replacements):
    for before, after in replacements:
        assert before in text, before
        text = text.replace(before, after, 1)
    return text


LITERAL_ONLY = variant(PRODUCER, ("compare_branch gt v:6 c:0 @4 4 5", "edges 5"),
                       ("  value_input 6 5 @3\n", ""), ("token 5 64\n", ""))
LITERAL_CHILD_RELEASE = variant(CONSUMER, ("  define_int 0 @2\n  release_sized 1 2 member 0 3 ulong 64 320 1 3 @2",
                                           "  define_int 1024 @2\n  define_int 0 @2\n  release_sized 1 2 1 3 1 4 @2"))
# A retired temporary acquired and released before the record (history the consumer
# cannot observe: a retired identity and an advanced name supply).
WITH_RETIRED = """crust-ir 1
scalar_function pointer 64
typed_record 0 56 8 64 fn:64:0:8 fn:64:8:8 desc:64:16:8 own:64:24:8 ulong:64:32:8 ulong:64:40:8 ulong:64:48:8
aggregate_result 1 0 3
owned_field 3 0 3
exit_record 1 0 2 8
exit_descriptor 2 0
exit_child 3 5
owned_extent 3 0 5
token 5 64
allocator_alignment 0 16
allocator_instance 0
size_bits 64
extent_literal 2 56
extent_literal 4 1024
extent_literal 9 8
slot 0 allocator
slot 1 owner
slot 2 symbol
slot 3 owner
slot 4 symbol
slot 5 symbol
slot 6 extent
slot 7 extent
slot 8 owner
slot 9 symbol
block 0
  allocator_require 0 0 @1
  try_alloc_sized 8 0 9 @1 1 1
block 1
  present 8 @1 2 3
block 2
  define_int 8 @1
  define_int 0 @1
  release_sized 8 0 2 0 2 1 @1
  edges 4
block 3
  export_null @1
  return
block 4
  allocator_require 0 0 @1
  try_alloc_sized 1 0 2 @1 5 5
block 5
  present 1 @2 7 6
block 6
  export_null @2
  return
block 7
  store_descriptor 1 0 2 128 0 @3
  value_input 6 5 @3
  compare_branch gt v:6 c:0 @4 8 9
block 8
  value_set 7 6 @5
  allocator_require 0 0 @5
  try_alloc_sized 3 0 7 field 1 0 3 @5 10 10
block 9
  value_set 7 4 @6
  allocator_require 0 0 @6
  try_alloc_sized 3 0 4 field 1 0 3 @6 10 10
block 10
  present 3 @7 12 11
block 11
  define_int 56 @8
  define_int 0 @8
  release_sized 1 0 11 0 11 1 @8
  export_null @8
  return
block 12
  store_value 1 0 5 320 7 @9
  export_record 1 @9
  return
"""

cases = {
    # Accepted: different slot numbering and member ordinals on the two sides; both exits.
    "producer to consumer, every exit": (PRODUCER, CONSUMER, "accepted"),
    "literal-sized exits only": (LITERAL_ONLY, CONSUMER, "accepted"),
    "retired temporary in the producer history": (WITH_RETIRED, CONSUMER, "accepted"),
    # A consumer that observes the child's captured extent evidence: compatible with the
    # literal-sized exit only. Composition checks each actual exit.
    "consumer needs extent evidence, one exit lacks it": (PRODUCER, LITERAL_CHILD_RELEASE, "rejected"),
    "consumer needs extent evidence, every exit has it": (LITERAL_ONLY, LITERAL_CHILD_RELEASE, "accepted"),
    # Declarations that do not compose.
    "consumer premises alignment 16": (PRODUCER, variant(CONSUMER, ("entry_record 4 2 3 8", "entry_record 4 2 3 16")), "unsupported"),
    "consumer premises another record size": (PRODUCER, variant(CONSUMER, ("typed_record 0 56", "typed_record 0 64"),
                                                                ("extent_literal 3 56", "extent_literal 3 64"),
                                                                ("define_int 56", "define_int 64")), "unsupported"),
    "consumer premises another extent member": (PRODUCER, variant(CONSUMER, ("entry_child 1 3 nullable", "entry_child 1 2 nullable"),
                                                                  ("member 0 3 ulong 64 320", "member 0 2 ulong 64 256")), "unsupported"),
    "consumer descriptor member at another offset": (PRODUCER, variant(
        CONSUMER, ("desc:64:16:8 own:64:24:8 ulong:64:32:8", "ulong:64:16:8 own:64:24:8 desc:64:32:8"),
        ("entry_descriptor 0 2", "entry_descriptor 2 2"), ("load_descriptor 0 0 0 128 2", "load_descriptor 0 0 2 256 2"),
        ("load_descriptor 5 0 0 128 2", "load_descriptor 5 0 2 256 2")), "unsupported"),
    "consumer outside the composed profile": (PRODUCER, variant(CONSUMER, ("  edges 3\nblock 2\n  edges 3",
        "  edges 3\nblock 2\n  shared 4 5 @9\n  load_member 5 0 2 ulong 64 256 @9\n  end 5 @9\n  edges 3")), "unsupported"),
    # A producer exit that does not establish the consumer's premises.
    "producer cap overwritten after the relation": (variant(PRODUCER, ("  export_record 1 @9", "  define_int 7 @9\n  store_member 1 0 5 ulong 64 320 8 1 @9\n  export_record 1 @9")), CONSUMER, "rejected"),
    "producer exports with a live loan": (variant(PRODUCER, ("slot 7 extent", "slot 7 extent\nslot 8 loan"),
                                                  ("  export_record 1 @9", "  shared 1 8 @9\n  export_record 1 @9")), CONSUMER, "rejected"),
    "producer descriptor storage invalidated": (variant(PRODUCER, ("  export_record 1 @9", "  allocator_invalidate 0 @9\n  export_record 1 @9")), CONSUMER, "rejected"),
    "producer descriptor cell names other storage": (variant(PRODUCER, ("allocator_instance 0", "allocator_instance 0\nallocator_instance 8"),
        ("slot 7 extent", "slot 7 extent\nslot 8 allocator"), ("store_descriptor 1 0 2 128 0", "store_descriptor 1 0 2 128 8")), CONSUMER, "rejected"),
    "producer child from another instance": (variant(PRODUCER, ("allocator_instance 0", "allocator_instance 0\nallocator_instance 8"),
        ("slot 7 extent", "slot 7 extent\nslot 8 allocator"), ("  allocator_require 0 0 @6\n  try_alloc_sized 3 0 4",
         "  allocator_require 8 8 @6\n  try_alloc_sized 3 8 4")), CONSUMER, "rejected"),
    # Consumers that fail from a transported exit.
    "consumer releases the record with a wrong size": (PRODUCER, variant(CONSUMER, ("define_int 56 @3", "define_int 48 @3")), "rejected"),
    "consumer releases the child twice": (PRODUCER, variant(CONSUMER, ("  edges 3\nblock 2", "  define_int 0 @2\n  release_sized 1 2 member 0 3 ulong 64 320 1 5 @2\n  edges 3\nblock 2")), "rejected"),
    "consumer leaks the child": (PRODUCER, variant(CONSUMER, ("  define_int 0 @2\n  release_sized 1 2 member 0 3 ulong 64 320 1 3 @2\n", "")), "rejected"),
}
# An extra live allocation at export: acquire a second record into slot 8 and keep it.
EXTRA = variant(PRODUCER, ("slot 7 extent", "slot 7 extent\nslot 8 owner\nslot 9 symbol"),
                ("extent_literal 4 1024", "extent_literal 4 1024\nextent_literal 9 8"),
                ("block 8\n  store_value 1 0 5 320 7 @9\n  export_record 1 @9\n  return\n",
                 "block 8\n  store_value 1 0 5 320 7 @9\n  allocator_require 0 0 @9\n  try_alloc_sized 8 0 9 @9 9 9\n"
                 "block 9\n  export_record 1 @9\n  return\n"))
cases["producer exports with an extra live allocation"] = (EXTRA, CONSUMER, "rejected")



def main():
    cli = argparse.ArgumentParser(description=__doc__)
    cli.add_argument("--lean", required=True)
    cli.add_argument("--modules", required=True, type=Path)
    opts = cli.parse_args()
    with tempfile.TemporaryDirectory() as work:
        (Path(work) / "Run.lean").write_text("import ResourceCFG\n")
        env = {"PATH": "/usr/bin:/bin", "LC_ALL": "C", "LEAN_PATH": str(opts.modules)}
        failed = []
        for name, (producer, consumer, expected) in cases.items():
            a, b = Path(work) / "p.ir", Path(work) / "c.ir"
            a.write_text(producer)
            b.write_text(consumer)
            run = subprocess.run([opts.lean, "--run", Path(work) / "Run.lean", "compose-run", a, b], cwd=work, env=env,
                                 capture_output=True, text=True, timeout=600)
            got = run.stdout.strip() or "error: " + run.stderr.strip()[:200]
            ok = got == expected
            print(f"{'ok  ' if ok else 'FAIL'} {name}: {got}")
            if not ok:
                failed.append(name)
        if failed:
            raise SystemExit(f"{len(failed)} composition graph checks failed: " + ", ".join(failed))
        print(f"{len(cases)} composition graph pairs judged as expected")


if __name__ == "__main__":
    main()
