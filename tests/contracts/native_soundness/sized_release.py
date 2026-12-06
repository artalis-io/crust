"""Native soundness correction: symbolic allocation extent is never zero-sized evidence.

Defect (native kernel only; fixed 2026-12-06). An allocation whose captured
extent is symbolic (an input token, or a consumed-record provider's entry child)
is recorded natively with a numeric `extent` of 0 beside the symbolic marker.
`release_sized` and `destroy_sized_value` compared the executed literal size
with that numeric field and ignored the token marker. A token-sized child, whose
size is at least 1, was therefore accepted for a literal release of 0 bytes. Lean
has no extent evidence for such an allocation and rejected it. This was a defect
of the verifier, not of any verified C code: no fixture or production function
releases a token-sized child by a literal size.

Each graph in sized_release/ is judged by the native kernel and by independent
Lean replay (`invocation`). Both must give the expected verdict.
`scalar_local_literal_release` is a pinned precision difference, not an
agreement case. A child acquired through a scalar local that denotes a literal
has its literal byte count recorded natively, which is sound, but Lean records
no evidence for it. Native accepts an exact literal release; Lean rejects it.

With --unfixed-kernel, the reproducers must also be accepted by that binary,
which shows that the controls detect the defect.
"""
import argparse
import subprocess
import tempfile
from pathlib import Path

cli = argparse.ArgumentParser(description=__doc__)
cli.add_argument("--kernel", required=True)
cli.add_argument("--lean", required=True)
cli.add_argument("--modules", required=True, type=Path)
cli.add_argument("--unfixed-kernel", help="a kernel built without the correction (demonstration only)")
opts = cli.parse_args()
here = Path(__file__).resolve().parent / "sized_release"

AGREE = {
    "token_export": "accepted",                       # positive control: token-sized child exported
    "token_release_zero": "rejected",                 # the reproducer
    "token_release_nonzero": "rejected",
    "confined_token_path_zero": "rejected",           # defect confined to one successful path
    "confined_both_exact_paths_export": "accepted",
    "literal_release_exact": "accepted",              # concrete literal extent evidence
    "literal_release_zero": "rejected",
    "mixed_release_literal_size": "rejected",         # literal path exact, token path not
    "mixed_release_zero": "rejected",
    "entry_child_related_member_release": "accepted", # the supported member-related release
    "entry_child_literal_release": "rejected",        # missing extent evidence
    "entry_child_zero_release": "rejected",
    "factory_destroy_sized_value": "unsupported",     # not admitted with typed instances
    "sized_destroy_exact": "accepted",                # destroy_sized_value with literal evidence
    "sized_destroy_zero": "rejected",
}
PINNED = {"scalar_local_literal_release": ("accepted", "rejected")}
REPRODUCERS = ("token_release_zero", "confined_token_path_zero")


def native(binary, text):
    run = subprocess.run([binary], input=text, capture_output=True, text=True, timeout=60)
    out = (run.stdout + run.stderr).strip().splitlines()
    first = out[0] if out else ""
    if first in ("native-invocation-checked", "verified"):
        return "accepted", first
    if first.startswith("CR9"):
        return "unsupported", first
    return ("rejected" if first.startswith("CR") else "error"), first


failed = []
with tempfile.TemporaryDirectory() as work:
    (Path(work) / "Run.lean").write_text("import ResourceCFG\n")
    env = {"PATH": "/usr/bin:/bin", "LC_ALL": "C", "LEAN_PATH": str(opts.modules)}

    def lean(path):
        run = subprocess.run([opts.lean, "--run", Path(work) / "Run.lean", "invocation", path], cwd=work, env=env,
                             capture_output=True, text=True, timeout=600)
        return (run.stdout.strip().splitlines() or ["error"])[0]

    for name in list(AGREE) + list(PINNED):
        path = here / (name + ".ir")
        text = path.read_text()
        n, detail = native(opts.kernel, text)
        l = lean(path)
        expected = (AGREE[name], AGREE[name]) if name in AGREE else PINNED[name]
        ok = (n, l) == expected
        print(f"{'ok  ' if ok else 'FAIL'} {name}: native {n}, Lean {l}"
              f"{'' if name in AGREE else ' (pinned precision difference)'}  [{detail[:70]}]")
        if not ok:
            failed.append(name)
    if opts.unfixed_kernel:
        for name in REPRODUCERS:
            n, detail = native(opts.unfixed_kernel, (here / (name + ".ir")).read_text())
            ok = n == "accepted"
            print(f"{'ok  ' if ok else 'FAIL'} unfixed kernel accepts {name} (defect detected): {n}")
            if not ok:
                failed.append("unfixed " + name)

if failed:
    raise SystemExit(f"{len(failed)} sized-release controls failed: " + ", ".join(failed))
print(f"{len(AGREE)} sized-release controls agree; {len(PINNED)} pinned precision difference unchanged")
