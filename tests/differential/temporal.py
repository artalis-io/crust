"""Compare executable Lean against a concrete allocation/lease object interpreter."""
from itertools import product
import os
from pathlib import Path
import subprocess
import sys
import tempfile

ROOT = Path(__file__).resolve().parents[2]
sys.path.insert(0, str(Path(__file__).resolve().parents[2] / "src/contracts"))
from lean_model import model_directory  # noqa: E402
OPS = ("data", "other", "bad-span", "aliased", "save", "read", "read-saved",
       "end", "copy", "read-copy", "advance", "deliver", "replace", "overwrite",
       "destroy", "stable", "unstable")


def execute(program):
    # Physical storage can have the same address every time. Identity of a
    # publication is represented here by a fresh Python object at each output.
    storage = bytearray(b"abc")
    lease = saved = copied = None
    names = {}
    gen = epoch = 0
    states = []
    for op in program:
        if op == "read-copy" and copied is not None:
            pass
        elif storage is None:
            break
        elif op in ("data", "other") and lease is None:
            epoch += 1
            if op == "data":
                lease = object()
                names[lease] = f"{gen},{epoch},1,2"
        elif op == "read" and lease is not None:
            pass
        elif op == "save" and lease is not None:
            saved = lease
        elif op == "read-saved" and saved is not None and saved is lease:
            pass
        elif op == "copy" and lease is not None:
            copied = bytes(storage[1:3])
        elif op == "end" and lease is not None:
            lease = None
        elif op == "stable":
            pass
        elif op in ("advance", "deliver", "replace", "overwrite", "destroy") and lease is None:
            epoch += 1
            if op == "replace":
                gen += 1
                storage = bytearray(storage)
            elif op == "destroy":
                storage = None
        else:
            break
        states.append("/".join((str(storage is not None).lower(), str(gen), str(epoch),
                                names.get(lease, "-"), names.get(saved, "-"),
                                str(copied is not None).lower())))
    else:
        return states
    return states + ["reject"]


def main():
    cases = {
        "data save end deliver advance data read-saved": False,
        "data save end replace data read-saved": False,
        "data copy end replace advance destroy read-copy": True,
        "data save stable read-saved read end advance data end deliver": True,
        "data unstable": False,
        "data destroy": False,
        "data advance": False,
        "other read": False,
        "data save end other read-saved": False,
        "aliased": False,
        "bad-span": False,
        "data end deliver deliver advance advance data read end destroy": True,
    }
    for program, ok in cases.items():
        assert (execute(program.split())[-1] != "reject") == ok, program
    programs = [p for length in range(1, 4) for p in product(OPS, repeat=length)]
    programs += [tuple(p.split()) for p in cases]
    with tempfile.TemporaryDirectory() as work:
        runner = Path(work) / "Run.lean"
        runner.write_text("import Temporal\n")
        env = dict(os.environ, LEAN_PATH=str(model_directory(sys.argv[1], ("Temporal",), scratch=work)))
        observed = subprocess.run([sys.argv[1], "--run", runner],
                                  input="".join(" ".join(p) + "\n" for p in programs), env=env,
                                  capture_output=True, text=True, check=True).stdout.splitlines()
    assert len(programs) == len(observed)
    rejected = 0
    for program, row in zip(programs, observed):
        expected = execute(program)
        assert row.split(";") == expected, (program, expected, row)
        rejected += expected[-1] == "reject"
    print(f"{len(programs)} traces, {rejected} rejected, {len(cases)} explicit outcomes")


if __name__ == "__main__":
    main()
