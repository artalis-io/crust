"""Independently exercise declaration binding and discarded-argument evaluation."""
import argparse
import json
from pathlib import Path
import subprocess
import sys
import tempfile


def contract(name, evidence, ordinal):
    return {"function": name, "linkage": "external", "effect": "consume",
            "parameter": ordinal, "evidence": evidence}


def main():
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("--driver", type=Path, required=True)
    parser.add_argument("--lean", type=Path, required=True)
    parser.add_argument("--clang", type=Path, help="independently mutate a supplied graph against the same source")
    args = parser.parse_args()
    base = "void release_leaf(void *p);\n"
    signature = "void provider(void *ctx, void *owner, int count)"
    clean = "(void)ctx; (void)count; release_leaf(owner);"
    rows = [contract("release_leaf", "assumed", 0), contract("provider", "definition", 1)]
    with tempfile.TemporaryDirectory() as work:
        unit = Path(work) / "provider.c"
        overlay = Path(work) / "overlay.json"

        def run(label, source, contracts, accepted=False):
            unit.write_text(source)
            overlay.write_text(json.dumps(contracts))
            result = subprocess.run([args.driver.resolve(), "--source", unit, "--contracts", overlay,
                                     "--admit-function", "provider", "--lean", args.lean.resolve(),
                                     "-I", str(Path(__file__).resolve().parents[3] / "include"),
                                     "-I", str(Path(work))],
                                    text=True, capture_output=True)
            data = json.loads(result.stdout)
            if accepted:
                assert result.returncode == 0 and data["status"] == "verified_with_trust", (label, data)
                assert data["ownership"] == "checked"
                assert data["witness"]["functions"]["provider"]["verdict"] == "accepted"
                assert data["lowering"]["consumes"] == [1]
                if args.clang:
                    sys.path.insert(0, str(Path(__file__).resolve().parents[3] / "src/contracts"))
                    from standalone_correspondence import check
                    from schema import Unsupported
                    ast = json.loads(subprocess.check_output([args.clang, "--no-default-config",
                        "-std=c11", "-Xclang", "-ast-dump=json", "-fsyntax-only", unit]))
                    graph = data["lowering"]["ir"]
                    assert check(ast, "provider", contracts, graph).startswith("straight-line")
                    erased = "\n".join(line for line in graph.splitlines()
                                       if not line.startswith(("  alloc ", "  destroy "))) + "\n"
                    for fault in (erased, graph.replace("destroy 0", "destroy 1")):
                        assert fault != graph
                        try:
                            check(ast, "provider", contracts, fault)
                        except Unsupported:
                            continue
                        raise AssertionError("independent source comparison accepted altered CFG")
            else:
                assert result.returncode in (1, 2), (label, data)
                if label in ("double-release", "lost-branch-obligation", "repeated-consumed-argument"):
                    assert data["status"] == "rejected", (label, data)
            print(label, data["status"])

        def unit_with(body, decls=base, sig=signature):
            return decls + sig + " { " + body + " }\n"

        run("consumes-middle-parameter", unit_with(clean), rows, True)
        char_owner = signature.replace("void *owner","char *owner")
        run("erased-object-base",unit_with(clean,sig=char_owner),rows,True)
        run("erased-interior",unit_with(clean.replace("release_leaf(owner)","release_leaf(owner+1)"),sig=char_owner),rows)
        run("explicit-erasure",unit_with(clean.replace("release_leaf(owner)","release_leaf((void *)owner)"),sig=char_owner),rows)
        run("consumes-untracked-context", unit_with(clean.replace("release_leaf(owner)",
                                                                  "release_leaf(ctx)")), rows)
        run("wrong-declared-ordinal", unit_with(clean), [rows[0], contract("provider","definition",0)])
        run("scalar-designated-owner", unit_with(clean), [rows[0], contract("provider","definition",2)])
        run("invalid-ordinal", unit_with(clean), [rows[0], contract("provider","definition",3)])
        run("double-release", unit_with(clean + "release_leaf(owner);"), rows)
        run("interior-pointer", unit_with("release_leaf((char *)owner + 1);"), rows)
        run("hidden-void-cast-call", unit_with("(void)(hidden(owner),ctx); release_leaf(owner);",
                                               base + "void hidden(void *);\n"), rows)
        run("volatile-discard", unit_with(clean, sig=signature.replace("*ctx", "*volatile ctx")), rows)
        run("lost-branch-obligation", unit_with("if (count) return; release_leaf(owner);"), rows)
        run("callback-target-substitution", unit_with("void (*slot)(void *) = release_leaf; slot(owner);"), rows)
        run("redirected-external", unit_with(clean, 'void release_leaf(void *) __asm__("_other");\n'), rows)
        run("adjusted-array-contract", unit_with(clean, 'int hidden(void);\n'
            'void release_leaf(char p[static hidden()]);\n'), rows)
        run("hidden-automatic-cleanup", unit_with("void *slot __attribute__((cleanup(teardown))) = owner; "
            "release_leaf(owner);", base + "void teardown(void **);\n"), rows)
        multi = "void release_leaf(int mode, void *p);\nvoid hidden(void *);\n"
        run("ignored-argument-with-effect", unit_with("release_leaf((hidden(owner), 1),owner);", multi),
            [contract("release_leaf", "assumed", 1), rows[1]])
        run("repeated-consumed-argument", unit_with("release_leaf(owner,owner);",
            "void release_leaf(void *,void *);\n"),
            [contract("release_leaf","assumed",[0,1]), rows[1]])
        # Production erases the written contract. A conflicting external
        # declaration must not convert a failing inline function into success.
        run("conflicting-erased-inline-contract", '#include "crust.h"\n' + base +
            "CR_VERIFIED void provider(CR_OWN void *first, void *second) { release_leaf(second); }\n", rows)
        header = Path(work) / "mode.h"
        header.write_text("#ifdef CRUST_ANALYSIS\n#define ACTION(x) ((void)0)\n"
                          "#else\n#define ACTION(x) release_leaf(x)\n#endif\n")
        run("analysis-only-change-in-included-body", '#include "mode.h"\n' +
            unit_with("ACTION(owner);"), rows)


if __name__ == "__main__":
    main()
