"""Verify matching character declarations and target-specific store ranges on both Clang char ABIs."""
import argparse
from pathlib import Path
import tempfile
import sys
from unittest.mock import patch

here = Path(__file__).resolve().parent
sys.path.insert(0,str(here.parents[2] / "src/contracts"))
from check import Translation, check

ap = argparse.ArgumentParser(description=__doc__)
for name in ("clang", "kernel", "audit"):
    ap.add_argument("--"+name, required=True,type=Path)
args = ap.parse_args()
args.clang, args.kernel, args.audit = args.clang.resolve(), args.kernel.resolve(), args.audit.resolve()
args.include, args.system, args.lean, args.dump_dir = [], [], None, None
args.contracts = here / "effects.json"
producer = (here / "provider.c").read_text()
public = (here / "client.c").read_text()

# Exercise real target flag, AST, native auditing and preprocessing together.
# The ordinary verifier command line continues to use its fixed native profile.
normal_init = Translation.__init__
def with_target(self, *a, **kw):
    normal_init(self, *a, **kw)
    self.profile["flags"].append(flag)

trials = 0
with tempfile.TemporaryDirectory() as work, patch.object(Translation, "__init__", with_target):
    args.source = Path(work) / "provider.c"
    args.client = Path(work) / "client.c"
    for flag in ("-fsigned-char", "-funsigned-char"):
        cases = [
            ("char", 255, flag == "-funsigned-char"),
            ("char", -1, flag == "-fsigned-char"),
            ("signed char", -128, True),
            ("signed char", 128, False),
            ("unsigned char", 255, True),
            ("unsigned char", -1, False),
        ]
        for ctype, number, accepted in cases:
            args.source.write_text(producer.replace("unsigned char",ctype).replace("= 65;",f"= {number};"))
            args.client.write_text(public.replace("unsigned char",ctype))
            try:
                result = check(args)
            except ValueError as exc:
                assert not accepted, (flag, ctype, number, str(exc))
            else:
                assert accepted and result["status"] == "verified_with_trust", (flag, ctype, number, result["status"])
                meta = result["established"]["constructor"]["character_storage"]
                assert meta["field_types"]["data"] == ctype+" *"
                assert meta["plain_char_range"] == ((0,255) if flag == "-funsigned-char" else (-128,127))
            trials += 1
        args.source.write_text(producer.replace("unsigned char","char"))
        args.client.write_text(public.replace("unsigned char","signed char"))
        try:
            check(args)
        except ValueError as exc:
            assert "ABI mismatch" in str(exc), exc
        else:
            raise AssertionError("different character declarations across translation units were accepted")
        trials += 1
print(f"{trials} character ABI and cross-TU judgments matched")
