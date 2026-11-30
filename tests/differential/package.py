"""Bounded exhaustive comparison of per-instruction opaque client observations."""
import argparse
import itertools
import subprocess
import tempfile
from pathlib import Path

TOKENS = ("m01", "m10", "b0", "b1", "end", "d0", "d1", "r0", "r1")


def concrete(ops):
    """Fresh object identities and an independent ghost heap for one package."""
    parent, child = object(), object()
    heap = {parent: (7, 128), child: (7, 1024)}
    owners = [parent, None]
    reader = None
    history = []
    for op in ops:
        if op == "end":
            if reader is None:
                return history + ["reject"]
            reader = None
        else:
            src = int(op[1])
            obj = owners[src]
            if obj is None or obj not in heap:
                return history + ["reject"]
            if op.startswith("m"):
                dst = int(op[2])
                if reader is not None or owners[dst] is not None:
                    return history + ["reject"]
                owners[dst], owners[src] = obj, None
            elif op.startswith("b"):
                if reader is not None:
                    return history + ["reject"]
                reader = obj
            elif op.startswith("d"):
                if reader is not None:
                    return history + ["reject"]
                assert heap.pop(child) == (7, 1024)
                assert heap.pop(parent) == (7, 128)
                owners[src] = None
        # Canonicalize dynamic identities by occupied owner slot. Never use
        # an allocation site's identity to compare a moved handle with a loan.
        reader_slot = owners.index(reader) if reader is not None else -1
        history.append(f"{int(owners[0] is not None)} {int(owners[1] is not None)} {reader_slot}")
    return history


def main():
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("lean")
    parser.add_argument("package_trace")
    parser.add_argument("--depth", type=int, choices=range(1, 6), default=4)
    args = parser.parse_args()
    here = Path(__file__).resolve().parent
    model = here.parents[1] / "formal" / "lean" / "Package.lean"
    histories = [ops for length in range(args.depth + 1)
                 for ops in itertools.product(TOKENS, repeat=length)]
    inputs = "".join(" ".join(ops) + "\n" for ops in histories)

    def run(program):
        output = subprocess.run(program, input=inputs, text=True,
                                stdout=subprocess.PIPE, check=True).stdout.splitlines()
        if len(output) != len(histories):
            raise SystemExit(f"{program} returned {len(output)} rows for {len(histories)} traces")
        return output

    with tempfile.TemporaryDirectory() as temp:
        executable = Path(temp) / "Traces.lean"
        executable.write_text(model.read_text() + "\n" + (here / "package_trace.lean").read_text())
        reference = run([args.lean, "--run", executable])
    observed = run([args.package_trace, "--batch"])
    states = set()
    completed = rejected = 0
    for ops, lean, cpp in zip(histories, reference, observed):
        oracle = concrete(ops)
        expected = ";".join(oracle)
        if (lean, cpp) != (expected, expected):
            raise SystemExit(f"shortest differing prefix {ops}: concrete={expected!r}, "
                             f"Lean={lean!r}, C++={cpp!r}")
        states.update(s for s in oracle if s != "reject")
        if oracle and oracle[-1] == "reject":
            rejected += 1
        else:
            completed += 1
    print(f"{len(histories)} traces through depth {args.depth}: {completed} completed, "
          f"{rejected} rejected, {len(states)} distinct canonical observations")


if __name__ == "__main__":
    main()
