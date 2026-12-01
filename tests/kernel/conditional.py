"""Check nullable byte-owner effects, exact initialized prefixes, and witness binding."""
import argparse
import os
from pathlib import Path
import subprocess
import tempfile

ROOT = Path(__file__).resolve().parents[2]

# Slot 0 starts uninitialized. Establish null explicitly, obtain a two-byte
# allocation, write both bytes, then request five bytes with a parked pointer.
PROGRAM = """crust-ir 1
size_bits 32
extent_literal 3 2
extent_literal 4 5
view_range 5 0 2 exclusive
view_range 6 0 1 shared
view_range 7 2 1 shared
slot 0 owner
slot 1 owner
slot 2 allocator
slot 3 symbol
slot 4 symbol
slot 5 view
slot 6 view
slot 7 view
slot 8 allocator
block 0
set_null 0 @1
try_resize 0 1 2 3 preserve @2 1 2
block 1
move 1 0 @3
view_bind 0 5 @4
init_bytes 5 @5
end 5 @6
view_bind 0 6 @7
view_park 6 @8
try_resize 0 1 2 4 preserve @9 3 4
block 2
return
block 3
move 1 0 @10
view_bind 0 6 @11
read 6 @12
end 6 @13
destroy_with 0 2 @14
return
block 4
view_resume 6 @15
read 6 @16
end 6 @17
destroy_with 0 2 @18
return
"""
FAILURE = PROGRAM[PROGRAM.index("block 4\n"):]
CONSUME = PROGRAM.replace("4 preserve @9", "4 consume @9").replace(FAILURE, "block 4\nreturn\n")


def graphs():
    yield "preserving", PROGRAM, True
    # Resource limits are a wire-format obligation even for unreachable metadata
    # consumers. Distinct well-typed headers avoid hitting the duplicate check.
    for count in (128,129):
        blocks = range(1,count+1)
        graph = (
            "crust-ir 1\nsize_bits 32\nextent_literal 3 1\n"
            + "".join(f"resize_size {pc} 4\n" for pc in blocks)
            + "slot 0 owner\nslot 1 owner\nslot 2 allocator\nslot 3 symbol\nslot 4 extent\nblock 0\nreturn\n"
            + "".join(f"block {pc}\ntry_resize 0 1 2 3 preserve @1 0 0\n" for pc in blocks)
        )
        yield f"{count}-resize-bindings", graph, count == 128
    request = PROGRAM.replace("size_bits 32", "resize_size 1 9\nsize_bits 32").replace(
        "slot 8 allocator", "slot 8 allocator\nslot 9 extent").replace(
        "view_park 6 @8", "view_park 6 @8\nextent_set 4 9 @8")
    yield "field-request", request, True
    yield "wrong-request-at-use", request.replace("extent_set 4 9", "extent_set 3 9"), False
    yield "uninitialized-request", request.replace("extent_set 4 9 @8\n", ""), False
    yield "stale-request", request.replace("extent_set 4 9 @8", "extent_set 4 9 @8\nextent_set 3 9 @8"), False
    yield "unrelated-block", request.replace("resize_size 1 9", "resize_size 2 9"), False
    yield "consuming", CONSUME, True
    yield "null-destructive", CONSUME.replace("3 preserve @2", "3 consume @2"), True
    yield "shrink", PROGRAM.replace("extent_literal 4 5", "extent_literal 4 1"), True
    yield "null-reassignment", PROGRAM.replace("set_null 0 @1", "set_null 0 @1\nset_null 0 @1"), True
    for name, old, new in (
        ("uninitialized-input", "set_null 0 @1\n", ""),
        ("drop-result", "move 1 0 @3", "set_null 1 @3"),
        ("null-failure-use", "block 2\nreturn", "block 2\ndestroy_with 1 2 @3\nreturn"),
        ("wrong-allocator", "0 1 2 4 preserve", "0 1 8 4 preserve"),
        ("same-slot", "0 1 2 4 preserve", "0 0 2 4 preserve"),
        ("occupied-result", "view_park 6 @8", "view_park 6 @8\nalloc 1 @8"),
        ("active-loan", "view_park 6 @8\n", ""),
        ("zero-size", "extent_literal 4 5", "extent_literal 4 0"),
        ("overflow-size", "extent_literal 4 5", "extent_literal 4 4294967296"),
        ("unbound-size", "extent_literal 4 5\n", ""),
        ("uninitialized-growth", "view_bind 0 6 @11\nread 6 @12", "view_bind 0 7 @11\nread 7 @12"),
        ("stale-after-move-back", "view_bind 0 6 @11", "view_resume 6 @11"),
        ("preserve-failure-leak", FAILURE, "block 4\nreturn\n"),
        ("destructive-failure-use", "4 preserve @9", "4 consume @9"),
        ("retired-old-owner", "move 1 0 @10", "destroy_with 0 2 @10\nmove 1 0 @10"),
        ("missing-write", "init_bytes 5 @5\n", ""),
        ("unknown-policy", "4 preserve @9", "4 reset @9"),
    ):
        assert old in PROGRAM
        yield name, PROGRAM.replace(old, new), False


def main():
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("--kernel", required=True, type=Path)
    parser.add_argument("--lean", type=Path)
    args = parser.parse_args()
    kernel = args.kernel.resolve()
    with tempfile.TemporaryDirectory() as work:
        tmp = Path(work)
        pairs, expected = [], []
        statuses = []
        for name, source, allowed in graphs():
            graph = tmp / (name + ".ir")
            graph.write_text(source)
            run = subprocess.run([kernel, "--witness"], input=source, text=True, capture_output=True)
            assert run.returncode in (0, 1, 2) and (run.returncode == 0) == allowed, (name,run)
            statuses.append((graph,allowed))
            if not allowed:
                continue
            def check(proof, verdict):
                path = tmp / f"witness-{len(expected)}"
                path.write_text(proof)
                pairs.extend((graph, path))
                expected.append(verdict)
            check(run.stdout, "accepted")
            if name == "field-request":
                assert "resize_size 1 9" in run.stdout
                check(run.stdout.replace("resize_size 1 9\n", ""), "rejected")
            if name == "preserving":
                for old,new in (
                    ("at 2 n n", "at 2 n a2:3:0"),
                    ("at 1 n a2:3:0", "at 1 n n"),
                    ("at 4 a2:3:2 n", "at 4 - n"),
                    ("at 3 - a2:4:2", "at 3 a2:3:2 a2:4:2"),
                    ("at 3 - a2:4:2", "at 3 - a8:4:2"),
                    ("at 3 - a2:4:2", "at 3 - a2:3:2"),
                    ("at 3 - a2:4:2", "at 3 - a2:4:5"),
                    ("3 preserve 1 2", "3 consume 1 2"),
                    ("4 preserve 3 4", "4 consume 3 4"),
                    ("4 preserve 3 4", "4 preserve 4 3"),
                ):
                    assert run.stdout.count(old) == 1, (old,run.stdout)
                    check(run.stdout.replace(old,new),"rejected")
            if name == "shrink":
                assert "at 3 - a2:4:1" in run.stdout
            if name == "consuming":
                assert "at 4 - n" in run.stdout
        print(f"{len(statuses)} native decisions matched; {len(expected)} witnesses prepared", flush=True)
        if args.lean:
            lean = args.lean.resolve()
            formal = ROOT / "formal/lean"
            env = dict(os.environ, LEAN_PATH=str(tmp))
            for module in ("Ownership","ResourceCFG"):
                subprocess.run([lean,"-o",tmp/(module+".olean"),formal/(module+".lean")],
                               cwd=formal,env=env,check=True)
            runner = tmp/"Run.lean"
            runner.write_text("import ResourceCFG\n")
            def replay(mode, inputs):
                return subprocess.check_output([lean,"--run",runner,mode,*inputs], cwd=tmp,env=env,text=True).splitlines()
            verdicts = replay("decisions", [p for p,_ in statuses])
            assert len(verdicts) == len(statuses)
            assert [v == "accepted" for v in verdicts] == [v for _,v in statuses], list(zip(statuses,verdicts))
            assert replay("batch",pairs) == expected
            for i, verdict in enumerate(expected):
                if verdict == "accepted":
                    assert replay("admit-complete", pairs[2*i:2*i+2]) == ["accepted"]
            print(f"{len(statuses)} Lean decisions matched; {expected.count('accepted')} complete replays and "
                  f"{expected.count('rejected')} corrupted witnesses checked")

if __name__ == "__main__":
    main()
