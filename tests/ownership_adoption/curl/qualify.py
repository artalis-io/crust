"""Read-only curl 8.11.1 native and frozen-engine experiment on LP64 macOS."""
import argparse
import hashlib
import json
from pathlib import Path
import subprocess
import tempfile
import time

FIXTURES = Path(__file__).resolve().parent
REPO = FIXTURES.parents[2]
FILES = {
    "lib/dynbuf.h":"8a2ccb551cee7fb3b70856e09ebb3b5192d024bfaee5156ef32cbccc39f56eb0",
    "lib/dynbuf.c":"595fb4e1a649b5b3d80fb4d99f4c02a9ca27a03a2e756cd912eff694afb13166",
}

def digest(p):
    return hashlib.sha256(p.read_bytes()).hexdigest()

def manifest(build):
    paths = [build/"src/contracts/crust-contracts",build/"src/kernel/crust-ir",
             build/"src/admission/libcrust-admission-audit.so",
             REPO/"src/admission/translation.py",*sorted((REPO/"src/contracts").glob("*.py"))]
    return {p.name:digest(p) for p in paths}

def probe(args, client):
    command = [args.build/"src/contracts/crust-contracts","--source",args.curl/"lib/dynbuf.c",
               "--client",client,"--contracts",FIXTURES/"effects.json","-I",args.curl/"lib",
               "-I",args.curl/"include","-I",FIXTURES,"--system",args.system]
    start = time.monotonic()
    run = subprocess.run(command,text=True,capture_output=True,timeout=120)
    report = json.loads(run.stdout)
    if run.returncode != 2 or report.get("status") != "unsupported":
        raise RuntimeError(("unexpected adoption verdict",run.returncode,report.get("reason")))
    return {"status":report["status"],"reason":report["reason"],
            "milliseconds":round(1000*(time.monotonic()-start)),"client_sha256":digest(client)}

def main():
    parser = argparse.ArgumentParser(description=__doc__)
    for name in ("build","curl","clang","system"):
        parser.add_argument("--"+name,required=True,type=Path)
    args = parser.parse_args()
    args.curl,args.build = args.curl.resolve(),args.build.resolve()
    for name,expected in FILES.items():
        if digest(args.curl/name) != expected: raise ValueError(f"Unqualified source: {name}")
    before = manifest(args.build)
    client = FIXTURES/"public_client.c"
    flags = [args.clang,"-std=c11","-pedantic-errors","-Werror","-I",args.curl/"include",
             "-I",args.curl/"lib","-I",FIXTURES]
    with tempfile.TemporaryDirectory() as temp:
        native = Path(temp)/"native"
        subprocess.run([*flags,"-O1","-g","-fsanitize=address,undefined","-ffunction-sections",
                        "-Wl,-dead_strip",FIXTURES/"native.c",client,"-o",native],check=True)
        subprocess.run([native],check=True,timeout=15)
        inline = Path(temp)/"visible.c"
        inline.write_text(client.read_text().replace('#include "dynbuf.h"','#include "dynbuf.c"'))
        subprocess.run([*flags,"-fsyntax-only",inline],check=True)
        results = {"external_declarations":probe(args,client),"visible_bodies":probe(args,inline)}
    if manifest(args.build) != before: raise RuntimeError("engine changed during qualification")
    print(json.dumps({"frozen":before,"source":FILES,"overlay_sha256":digest(FIXTURES/"effects.json"),
                      "clang":subprocess.check_output([args.clang,"--version"],text=True).splitlines()[0],
                      "profile_sha256":digest(FIXTURES/"profile.h"), "trials":results,
                      "native":"four outcome/address combinations in the observation harness and four in the separate public client"},sort_keys=True,indent=2))

if __name__ == "__main__":
    main()
