"""Exercise the uniform CFG transfer and independently replay its block-entry facts."""
import argparse
import os
from pathlib import Path
import subprocess
import tempfile

root = Path(__file__).resolve().parents[2]
constructor = (Path(__file__).parent / "cfg/initialize.ir").read_text()


def programs():
    yield "constructor", constructor, "accepted"
    yield "alternative-extent", constructor.replace("extent_literal 3 8", "extent_literal 3 8\nextent_literal 5 16").replace(
        "slot 4 view","slot 4 view\nslot 5 symbol"), "accepted"
    yield "no-write", constructor.replace("init_bytes 4 @5\n", ""), "rejected"
    yield "read-before-write", constructor.replace("init_bytes 4 @5", "read 4 @5\ninit_bytes 4 @5"), "rejected"
    yield "read-after-write", constructor.replace("init_bytes 4 @5", "init_bytes 4 @5\nread 4 @5"), "accepted"
    yield "gap", constructor.replace("4 0 1 exclusive", "4 1 1 exclusive"), "rejected"
    yield "wrong-permission", constructor.replace("exclusive", "shared"), "rejected"
    yield "out-of-bounds", constructor.replace("4 0 1 exclusive", "4 8 1 exclusive"), "rejected"
    yield "wide-write", constructor.replace("4 0 1 exclusive", "4 0 3 exclusive").replace("1 3 1", "1 3 3"), "accepted"
    yield "overclaim", constructor.replace("prefix_result 1 3 1", "prefix_result 1 3 2"), "rejected"
    yield "wrong-backing", constructor.replace("view_bind 1 4", "view_bind 0 4"), "rejected"
    yield "missing-cleanup", constructor.replace("destroy_with 0 2 @7\n", ""), "rejected"
    yield "retired-result", constructor.replace("edges 5", "destroy_with 1 2 @6\nedges 5"), "rejected"
    yield "wrong-extent", constructor.replace("extent_literal 3 8", "extent_literal 3 8\nextent_literal 5 7").replace(
        "slot 4 view", "slot 4 view\nslot 5 symbol").replace("prefix_result 1 3 1", "prefix_result 1 5 1"), "rejected"
    yield "nullable-handling", constructor.replace("try_alloc_sized 1 2 3 @2 3 4", "try_alloc_sized 1 2 3 @2 3 3"), "rejected"
    fork = constructor.replace("init_bytes 4 @5\nend 4 @6\nedges 5", "edges 6 7")
    fork += "block 6\ninit_bytes 4 @5\nend 4 @6\nedges 5\nblock 7\ninit_bytes 4 @5\nend 4 @6\nedges 5\n"
    yield "both-branches-write", fork, "accepted"
    yield "one-branch-writes", fork.replace("block 7\ninit_bytes 4 @5\n", "block 7\n"), "rejected"
    # Moving from a local into the child must transport the established bytes.
    moved = constructor.replace("slot 4 view", "slot 4 view\nslot 5 owner").replace(
        "try_alloc_sized 1", "try_alloc_sized 5").replace("view_bind 1 4", "view_bind 5 4").replace(
        "end 4 @6", "end 4 @6\nmove 5 1 @6")
    yield "move-initialized", moved, "accepted"
    yield "copy-as-move", moved.replace("move 5 1 @6", "move 5 1 @6\nmove 5 1 @6"), "rejected"
    yield "unrestricted-read", constructor.replace("view_bind 1 4", "read 1 @4\nview_bind 1 4"), "rejected"
    yield "laundered-read", constructor.replace("slot 4 view", "slot 4 view\nslot 5 loan\nslot 6 loan").replace(
        "view_bind 1 4", "shared 1 5 @4\nshared 5 6 @4\nread 6 @4\nend 6 @4\nend 5 @4\nview_bind 1 4"), "rejected"
    yield "overflow-size", constructor.replace("extent_literal 3 8", "extent_literal 3 4294967296"), "unsupported"
    scalar = constructor.replace("prefix_result 1 3 1", "prefix_result 1 3 1\nextent_relation 1 5 3").replace(
        "slot 4 view", "slot 4 view\nslot 5 extent").replace("view_bind 1 4", "extent_set 3 5 @4\nview_bind 1 4")
    yield "established-metadata", scalar, "accepted"
    yield "missing-metadata", scalar.replace("extent_set 3 5 @4\n", ""), "rejected"
    yield "wrong-metadata", scalar.replace("slot 5 extent", "slot 5 extent\nslot 6 symbol").replace(
        "extent_set 3 5 @4", "extent_set 6 5 @4"), "rejected"
    stale = scalar.replace("extent_set 3 5 @4\n", "").replace("block 1\n", "block 1\nextent_set 3 5 @4\n"
        "destroy_with 0 2 @5\ntry_alloc_with 0 2 @6 6 2\nblock 6\n", 1)
    # Keep block numbering in source order while inserting the second lifetime.
    stale = stale.replace("block 6\ntry_alloc_sized 1 2 3 @2 3 4\n", "") + "block 6\ntry_alloc_sized 1 2 3 @2 3 4\n"
    yield "root-lifetime-changed", stale, "rejected"
    yield "zero-size", constructor.replace("extent_literal 3 8", "extent_literal 3 0"), "unsupported"


def main():
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("--lean", type=Path)
    parser.add_argument("--kernel", required=True, type=Path)
    args = parser.parse_args()
    kernel = args.kernel.resolve()
    with tempfile.TemporaryDirectory() as work:
        tmp = Path(work)
        decisions, paths, pairs, verdicts = [], [], [], []

        def trial(graph, proof, expected):
            path = tmp / f"witness-{len(verdicts)}"
            path.write_text(proof)
            pairs.extend((graph, path))
            verdicts.append(expected)

        for name, source, expected in programs():
            graph = tmp / (name + ".ir")
            graph.write_text(source)
            paths.append(graph)
            decisions.append(expected)
            run = subprocess.run([kernel, "--witness"], input=source, text=True, capture_output=True)
            assert run.returncode == {"accepted": 0, "rejected": 1, "unsupported": 2}[expected], (name, run)
            if expected != "accepted":
                continue
            trial(graph, run.stdout, "accepted")
            if name == "alternative-extent":
                # Both tokens are valid declared sizes. The allocation instruction
                # selects one, so even a coherent invented extent must fail replay.
                assert "a2:3:0" in run.stdout
                trial(graph, run.stdout.replace("a2:3:0", "a2:5:0"), "rejected")
            if name == "constructor":
                for old, new in (("a2:3:0", "a2:3:1"), ("a2:3:1", "a2:3:8"),
                                 ("a2:3:1", "a2:2:1"), ("a2 a2:3:1", "a2:3:1 a2"),
                                 ("a2:3:1", "-")):
                    assert old in run.stdout
                    trial(graph, run.stdout.replace(old, new, 1), "rejected")
                missing_failure = [row for row in run.stdout.splitlines() if not row.startswith("at 4 ")]
                assert len(missing_failure) + 1 == len(run.stdout.splitlines())
                trial(graph, "\n".join(missing_failure) + "\n", "rejected")
                forged = tmp / "omitted-store.ir"
                forged.write_text(source.replace("init_bytes 4 @5\n", ""))
                trial(forged, run.stdout, "rejected")
        if args.lean:
            lean = args.lean.resolve()
            subprocess.run([lean, "-o", tmp / "Ownership.olean", root / "formal/lean/Ownership.lean"], check=True, cwd=root)
            env = dict(os.environ, LEAN_PATH=str(tmp))
            module = root / "formal/lean/ResourceCFG.lean"
            for mode, inputs, expected in [("decisions", paths, decisions), ("batch", pairs, verdicts)]:
                result = subprocess.check_output([lean, "--run", module, mode, *inputs], text=True, env=env)
                assert result.splitlines() == expected, list(zip(expected, result.splitlines()))
            print(f"{len(paths)} matching graph decisions, {verdicts.count('accepted')} real witnesses and "
                  f"{verdicts.count('rejected')} corrupted witnesses or graphs independently checked")
        else:
            print(f"{len(paths)} C++ graph decisions checked")


if __name__ == "__main__":
    main()
