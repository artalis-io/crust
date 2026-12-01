"""Cross-check frozen dependencies and supported driver semantics against real Clang."""
import sys
import tempfile
from pathlib import Path

sys.path.insert(0, str(Path(__file__).resolve().parents[2] / "src/admission"))
from translation import Translation, configuration_flags, sha


def main():
    clang, audit = sys.argv[1:]
    with tempfile.TemporaryDirectory() as tmp:
        directory = Path(tmp).resolve()
        source = directory / "check.c"
        header = directory / "one$ two#'s.h"
        header.write_text("#define VALUE 11\n")
        alternate = directory / header.name.replace("$", "$$")
        alternate.write_text("#define VALUE 22\n")
        source.write_text(f'#include "{header.name}"\n'
                          '_Static_assert(VALUE == CONFIG_VALUE, "configured definition");\n'
                          '_Static_assert((char)-1 > 0, "configured character ABI");\n'
                          'int check(void) { return VALUE; }\n')
        frozen = {str(f): sha(f.read_bytes()) for f in (source, header)}
        tx = Translation(clang, [source], [directory], [], [],
                         defines=["CONFIG_VALUE=11"], flags=["-funsigned-char"])
        try:
            header.write_text("#error snapshot changed\n")
            _, deps = tx.parse(source, audit, ["check"])
            assert deps == frozen, deps
            assert tx.integer_profile()["char"] == (0, 255)
            assert "-DCONFIG_VALUE=11" in tx.profile["flags"]
            assert "-funsigned-char" in tx.profile["flags"]
        finally:
            tx.close()
    for defines, target, flags in [
            (["__SIZE_TYPE__=1"], None, []),
            (["CRUST_ANALYSIS=1"], None, []),
            (["CR_BORROW=1"], None, []),
            (["X=1", "X=2"], None, []),
            (["X\n#undef X"], None, []),
            ([], "unbound-target", []),
            ([], None, ["-fwrapv"]),
            ([], None, ["-include", "unmodeled.h"]),
            ([], None, ["-funsigned-char", "-fsigned-char"])]:
        try:
            configuration_flags(defines, target, flags, "native")
        except ValueError:
            continue
        raise AssertionError((defines, target, flags))
    print("Configured AST and target agree; exact frozen dependency identities checked; nine invalid profiles refused.")


if __name__ == "__main__":
    main()
