"""Recompile the actual upstream header and independent caller for each trial."""
import argparse
from pathlib import Path
import json
import re
import shutil
import subprocess
import tempfile

here = Path(__file__).parent / "hts"

def trials(client, header, contract):
    yield "upstream", True, client, header, contract
    yield "rename local", True, re.sub(r"\bbefore\b", "first_view", client), header, contract
    yield "rename accessor", True, client.replace("ks_str(", "peek("), header.replace("ks_str(", "peek("), contract.replace('"ks_str"', '"peek"')
    yield "equivalent parentheses", True, client, header.replace("return s->s;", "return (s->s);"), contract
    yield "rename private count", True, client, re.sub(r"\bm\b","space_available",header), contract.replace('"m"', '"space_available"')
    helper = "\nstatic inline int reserve_more(kstring_t *obj, size_t n) { int status = ks_resize(obj, n); return status; }\n"
    yield "extract resizing call", True, client.replace("ks_resize(", "reserve_more("), header + helper, contract
    yield "equivalent branch", True, client.replace("status < 0", "0 > status"), header, contract
    yield "stale after successful retry", False, client.replace("(void)*again;", "(void)*before;"), header, contract
    yield "stale after success", False, client.replace("(void)*after;", "(void)*before;"), header, contract
    write=client.replace("(void)*before;", "*before = *before;", 1)
    yield "write exclusive view", True, write, header, contract.replace('"permission":"shared"', '"permission":"exclusive"')
    yield "no write permission", False, write, header, contract
    yield "write shared view", False, client.replace("(void)*before;", "*before = 0;", 1), header, contract
    yield "escape shared view", False, "static char *escaped;\n"+client.replace("(void)*before;", "escaped = before;", 1), header, contract
    external = 'extern void dispose(void *) __asm__("_unrelated");\n'
    yield "redirected release symbol", False, external + re.sub(r"\bfree\(owner\);","dispose(owner);",client), re.sub(
        r"\bfree\(", "dispose(", header), contract.replace('"free":', '"dispose":')
    yield "wrong backing field", False, client, header.replace("return s->s;", "return (char *)&s->m;"), contract
    yield "view beyond extent", False, client, header, contract.replace('"length":1', '"length":9')
    yield "no initialized bytes", False, client, header, contract.replace('"initialized_prefix":1', '"initialized_prefix":0')

def main():
    parser = argparse.ArgumentParser()
    parser.add_argument("--driver", required=True, type=Path)
    parser.add_argument("--system", required=True, type=Path)
    args = parser.parse_args()
    original = ((here / "client.c").read_text(), (here / "upstream/kstring.h").read_text(),
                (here / "contract.json").read_text())
    for name, valid, client, header, contract in trials(*original):
        if name != "upstream" and (client, header, contract) == original:
            raise RuntimeError(f"mutation did not change inputs: {name}")
        with tempfile.TemporaryDirectory() as folder:
            root = Path(folder)
            shutil.copytree(here/"upstream",root/"upstream")
            source = root/"upstream/kstring.h"
            source.write_text(header)
            (root/"client.c").write_text(client)
            (root/"contract.json").write_text(contract)
            cmd=[args.driver.resolve(),"--source",source,"--client",root/"client.c","--contracts",root/"contract.json",
                 "-I",source.parent,"--system",args.system]
            run=subprocess.run(cmd,text=True,capture_output=True,timeout=90)
            receipt=json.loads(run.stdout)
            print(name,receipt["status"],receipt.get("reason",""),flush=True)
            if name == "redirected release symbol" and not any(message in receipt.get("reason","")
                    for message in ("unsupported linkage: dispose", "unsupported declaration effect: dispose")):
                raise AssertionError(("missing linker-symbol diagnostic", receipt.get("reason")))
            if (run.returncode==0)!=valid or (not valid and receipt["status"] not in {"unsupported","rejected"}):
                raise AssertionError((name,run.returncode,receipt.get("reason"),run.stderr))

if __name__=="__main__":
    main()
