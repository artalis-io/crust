"""Rebind private representation; compare each client's actual serialized CFG."""
import argparse
import hashlib
import json
from pathlib import Path
import subprocess
import sys
import tempfile

import qualification as q


def main():
    parser = argparse.ArgumentParser(description=__doc__)
    for name in ("clang","kernel","audit"):
        parser.add_argument("--"+name,required=True,type=Path)
    parser.add_argument("--system",action="append",default=[])
    args=parser.parse_args()
    graphs=[]
    for label,valid,source in q.cases(q.base):
        if label not in ("upstream","alternate-field-layout-names"):
            continue
        if not valid:
            raise ValueError("invalid test case")
        with tempfile.TemporaryDirectory() as work:
            folder=Path(work)
            source.write(folder)
            command=[sys.executable,"-B",q.g1.ROOT/"src/contracts/check.py",
                     "--clang",args.clang,"--kernel",args.kernel,"--audit",args.audit,
                     "--source",folder/"arraylist.c","--client",folder/"client.c",
                     "--contracts",folder/"contracts.json","--dump-dir",folder/"graphs","-I",folder]
            for system in args.system:
                command.extend(["--system",system])
            result=subprocess.run(command,capture_output=True,text=True,timeout=90)
            receipt=json.loads(result.stdout)
            if result.returncode or receipt["status"]!="verified_with_trust":
                raise ValueError(f"{label}: {receipt.get('reason')}")
            graphs.append((folder/"graphs/client.ir").read_bytes())
    if len(graphs)!=2 or graphs[0]!=graphs[1]:
        raise ValueError("private representation affected unchanged opaque client CFG")
    print("Both implementations accepted; opaque client CFG SHA-256",hashlib.sha256(graphs[0]).hexdigest())


if __name__=="__main__":
    main()
