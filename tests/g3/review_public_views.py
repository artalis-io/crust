"""Boundary tests against an unchanged upstream getter and replacement helper."""
import argparse
import json
from pathlib import Path
import subprocess
import tempfile

FIXTURE = Path(__file__).parent / "hts"


def variants(source):
    mark = "    ks_free(owner);"
    assert source.count(mark) == 1
    short = source[:source.index("    int status")] + source[source.index(mark):]
    yield "no-op success preserves old view before growth", source.replace("    int status =",
        "    int noop = ks_resize(owner, 8);\n    (void)noop;\n    (void)*before;\n    int status ="), True
    yield "joined status used as unconditional proof", source.replace(mark, "    (void)*before;\n"+mark), False
    yield "retired pointer evaluated without loading a byte", source.replace("(void)*after;", "(void)before;"), False
    yield "view copied into untracked spelling", short.replace(mark,
        "    char *alias = before;\n    (void)*alias;\n"+mark), False
    yield "compare stale pointer with fresh address", source.replace("(void)*after;",
        "if (before == after) (void)*after;"), False
    yield "read after backing release", short.replace(
        "ks_free(owner);", "ks_free(owner);\n    (void)*before;"), False


def main():
    parser = argparse.ArgumentParser()
    parser.add_argument("--driver",required=True,type=Path)
    parser.add_argument("--system",required=True,type=Path)
    args = parser.parse_args()
    outcomes = {}
    with tempfile.TemporaryDirectory() as work:
        cli = Path(work)/"client.c"
        for name,src,valid in variants((FIXTURE/"client.c").read_text()):
            cli.write_text(src)
            run = subprocess.run([args.driver.resolve(),"--source",FIXTURE/"upstream/kstring.h",
                 "--client",cli,"--contracts",FIXTURE/"contract.json","-I",FIXTURE/"upstream",
                 "--system",args.system],text=True,capture_output=True,timeout=90)
            receipt = json.loads(run.stdout)
            status = receipt["status"]
            good = (run.returncode == 0 and status == "verified_with_trust") if valid else (
                    run.returncode != 0 and status in {"unsupported","rejected"})
            if not good:
                raise RuntimeError(f"{name}: {status} {receipt.get('reason')}")
            outcomes[name] = status
    print(json.dumps(outcomes,sort_keys=True))


if __name__ == "__main__":
    main()
