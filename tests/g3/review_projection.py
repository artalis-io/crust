"""Check source-level origins of first-member owning projections with a real C frontend."""
import json
from pathlib import Path
import subprocess
import sys
import tempfile


def trials():
    source = (Path(__file__).parents[1] / "frontend/interface_return.c").read_text()
    yield "baseline", source, True
    yield "renamed private representation", source.replace("base", "api").replace("Wrapper", "Container"), True
    original = "return &wrapper->base;"
    yield "nonzero offset", source.replace("CR_INTERFACE struct Interface base; int state;",
                                          "int state; CR_INTERFACE struct Interface base;"), False
    yield "address-compatible foreign parent", source.replace("struct Allocator;",
          "struct Other { CR_INTERFACE struct Interface base; };\nstruct Allocator;").replace(
          original, "return &((struct Other *)(void *)wrapper)->base;"), False
    yield "project after moving owner", source.replace(original,
          "CR_OWN struct Wrapper *other = CR_MOVE(wrapper); return &wrapper->base;"), False
    yield "project while pinned", source.replace(original,
          "CR_MUT struct Interface *pin = &wrapper->base; return &wrapper->base;"), False
    yield "project away owned child", source.replace("int state;", "CR_OWN struct Child *state;"), False
    yield "nested interface carrying private pointer", source.replace("int tag;", "void *tag;"), False
    yield "alias hidden in return expression", source.replace("struct Allocator;",
          "static struct Wrapper *retained;\nstruct Allocator;").replace(original,
          "return (retained = wrapper, &wrapper->base);"), False
    yield "projection through unselected conditional base", source.replace(original,
          "return &(wrapper->state ? wrapper : (struct Wrapper *)0)->base;"), False


def main():
    frontend = Path(sys.argv[1]).resolve()
    statuses = {}
    with tempfile.TemporaryDirectory() as work:
        path = Path(work) / "projection.c"
        for label, src, valid in trials():
            path.write_text(src)
            result = subprocess.run([frontend, "check", path], capture_output=True, text=True, timeout=30)
            rows = json.loads(result.stdout)
            row, = rows
            status = row["status"]
            if valid:
                expected = result.returncode == 0 and status == "verified_with_trust"
            else:
                expected = result.returncode == 1 and status in {"unsupported", "rejected"}
            if not expected:
                raise RuntimeError(f"{label}: {result.returncode} {row}")
            statuses[label] = status
    print(json.dumps(statuses, sort_keys=True))


if __name__ == "__main__":
    main()
