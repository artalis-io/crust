"""Rebuild the observation plugin and check the frozen R1 sample in a new directory."""
import json
import os
from pathlib import Path
import subprocess
import sys
import tempfile
import time

base=Path(__file__).resolve().parent
env=dict(os.environ,PYTHONDONTWRITEBYTECODE='1',
         PYTHONPATH='/opt/homebrew/Cellar/llvm/22.1.8/lib/python3.14/site-packages')
lean=Path.home()/'.local/share/crust/toolchains/lean-4.19.0-darwin_aarch64/bin/lean'
durations={}
def run(name,*cmd):
    start=time.monotonic()
    output=subprocess.check_output(cmd,env=env,timeout=600)
    durations[name]=time.monotonic()-start
    return output

def main(out):
    if out.exists():
        raise FileExistsError(out)
    with tempfile.TemporaryDirectory() as td:
        plugin=Path(td)/'inventory.so'
        run('build','sh',base/'build.sh',plugin)
        boundary=run('lean',lean,base/'Boundary.lean')
        inventory=run('ingest','sh',base/'run.sh',plugin,out)
        controls=run('controls',sys.executable,base/'controls.py',plugin,out)
        replay=Path(td)/'replay'
        run('reingest','sh',base/'run.sh',plugin,replay)
        compared=[]
        for path in sorted(out.iterdir()):
            if path.name=='run.json':
                continue
            if (replay/path.name).read_bytes()!=path.read_bytes():
                raise ValueError(path)
            compared.append(path.name)
        (out/'controls.json').write_bytes(controls)
        (out/'lean.txt').write_bytes(boundary)
        (out/'timing.json').write_text(json.dumps(dict(wall_seconds=durations,matched=compared,
                                    ingestion=inventory.decode()),indent=2)+'\n')
        print(inventory.decode(),len(compared),'matching files',durations)

if __name__=='__main__':
    main(Path(sys.argv[1]).resolve())
