"""Origin attribution and C-call operands in an acquired-owner qualification."""
import argparse
import json
import re
from pathlib import Path
import shutil
import subprocess
import tempfile

FIXTURE = Path(__file__).parent / "hts"


def variants(client,header):
    yield "baseline",client,header,True
    for name,declaration,valid in [
            ("external release with ordinary linkage","extern void dispose(void *);",True),
            ("external release with substituted link name",'extern void dispose(void *) __asm__("_unrelated");',False)]:
        src=header.replace("static inline void ks_free", declaration+"\nstatic inline void ks_free")
        yield name,re.sub(r"\bfree\(", "dispose(", client),re.sub(r"\bfree\(", "dispose(",src),valid
    mark = "static inline char *ks_str(kstring_t *s)"
    assert header.count(mark) == 1
    # A correct private replacement helper can verify under its actual origin.
    # An otherwise identical accessor in the client cannot certify this header.
    alternative = "static inline char *ks_str(kstring_t *s) { return s->s; }\n"
    yield "client provides missing getter", client.replace('#include "kstring.h"',
        '#include "kstring.h"\n' + alternative), header.replace(mark,mark.replace("ks_str","old_getter")), False
    yield "replacement uses a smaller constant than published capacity", client, header.replace(
        "realloc(s->s, size);","realloc(s->s, size - 1);"), False
    yield "signed narrowing changes requested size", client.replace(
        "int status = ks_resize(owner, 32);","int status = ks_resize(owner, (size_t)(unsigned int)-1);"
        ).replace("(void)*after;", "(void)*before;"),header,False
    yield "unexpected call inside scalar argument", client.replace("/* Entry",
        "extern size_t obtain_size(void);\n/* Entry").replace("ks_resize(owner, 32)",
        "ks_resize(owner, obtain_size())"),header,False
    yield "root type via pointer to child bytes", client.replace("ks_resize(owner, 32)",
        "ks_resize((kstring_t *)(void *)before, 32)"),header,False


if __name__ == "__main__":
    parser=argparse.ArgumentParser()
    parser.add_argument("--driver",type=Path,required=True)
    parser.add_argument("--system",type=Path,required=True)
    args=parser.parse_args()
    outcomes={}
    initial = (FIXTURE/"client.c").read_text(),(FIXTURE/"upstream/kstring.h").read_text()
    for name,client,header,valid in variants(*initial):
        if not valid and (client,header)==initial:
            raise RuntimeError(f"unchanged trial {name}")
        with tempfile.TemporaryDirectory() as work:
            folder=Path(work)
            shutil.copytree(FIXTURE/"upstream",folder/"upstream")
            source=folder/"upstream/kstring.h"
            source.write_text(header)
            cli=folder/"client.c"
            cli.write_text(client)
            contract=folder/"contract.json"
            overlay=(FIXTURE/"contract.json").read_text()
            if name.startswith("external release"):
                overlay=overlay.replace('"free"','"dispose"')
            contract.write_text(overlay)
            run=subprocess.run([args.driver.resolve(),"--source",source,"--client",cli,"--contracts",
                contract,"-I",source.parent,"--system",args.system],
                text=True,capture_output=True,timeout=90)
            receipt=json.loads(run.stdout)
            status=receipt["status"]
            wanted=(run.returncode==0 and status=="verified_with_trust") if valid else (
                run.returncode!=0 and status in {"unsupported","rejected"})
            if not wanted:
                raise RuntimeError(f"{name}: {status} {receipt.get('reason')}")
            outcomes[name]=(status,receipt.get("reason"))
    print(json.dumps(outcomes,sort_keys=True))
