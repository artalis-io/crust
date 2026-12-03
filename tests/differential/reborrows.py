"""Nested loan transitions, branch joins and replay of real C++ witness facts."""
import argparse
import os
from pathlib import Path
import subprocess
import tempfile

root=Path(__file__).resolve().parents[2]
import sys
sys.path.insert(0, str(Path(__file__).resolve().parents[2] / "src/contracts"))
from lean_model import model_directory  # noqa: E402
parser=argparse.ArgumentParser()
parser.add_argument("--kernel",type=Path,required=True)
parser.add_argument("--lean",type=Path)
args=parser.parse_args()
kernel=args.kernel.resolve()
prefix="crust-ir 1\nslot 0 owner\nslot 1 loan\nslot 2 loan\nslot 3 loan\nblock 0\nalloc 0 @1\n"
forbidden=[("exclusive 0 1","shared 1 2","end 1"),("exclusive 0 1","shared 1 2","write 1"),
           ("shared 0 1","exclusive 1 2"),("exclusive 0 1","exclusive 1 2","read 1"),
           ("exclusive 0 1","exclusive 1 2","shared 2 3","end 2"),
           ("exclusive 0 1","shared 1 2","destroy 0")]
valid=[("exclusive 0 1","exclusive 1 2","shared 2 3","read 3","end 3","write 2","end 2","write 1","end 1"),
       ("shared 0 1","shared 1 2","shared 1 3","read 1","end 2","end 3","end 1")]
cases=[(prefix+"".join(x+" @2\n" for x in ops)+"destroy 0 @3\nreturn\n",ok)
       for ok,group in ((True,valid),(False,forbidden)) for ops in group]
for ends in (True,False):
    cases.append((prefix+"exclusive 0 1 @2\nshared 1 2 @2\nedges 1 2\nblock 1\nend 2 @3\nedges 3\nblock 2\n"+
        ("end 2 @4\n" if ends else "")+"edges 3\nblock 3\nend 1 @5\ndestroy 0 @6\nreturn\n",ends))
with tempfile.TemporaryDirectory() as tmp:
    out=Path(tmp); model=out/"Run.lean"; pairs=[]; verdicts=[]; paths=[]; expected=[]
    env=dict(os.environ)
    if args.lean:
        env["LEAN_PATH"]=str(model_directory(args.lean,scratch=out))
        model.write_text("import ResourceCFG\n")
    for i,(graph,ok) in enumerate(cases):
        if ok and "block 1" not in graph:
            pos=graph.index("\n",graph.index(" 1 2 @2"))+1
            graph=graph[:pos]+"edges 1\nblock 1\n"+graph[pos:]
        run=subprocess.run([kernel,"--witness"],input=graph,capture_output=True,text=True)
        assert run.returncode==(0 if ok else 1),(i,run.stderr)
        path=out/f"{i}.ir"; path.write_text(graph)
        paths.append(path); expected.append("accepted" if ok else "rejected")
        if ok:
            proof=out/f"{i}.proof";proof.write_text(run.stdout);pairs.extend((path,proof));verdicts.append("accepted")
            altered=out/f"{i}-bad.proof";altered.write_text(run.stdout.replace("s1","s0").replace("x1","x0"))
            assert altered.read_text()!=run.stdout
            pairs.extend((path,altered));verdicts.append("rejected")
    if args.lean:
        decisions=subprocess.run([args.lean,"--run",model,"decisions",*paths],env=env,capture_output=True,text=True,check=True)
        assert decisions.stdout.splitlines()==expected,decisions.stdout
        replay=subprocess.run([args.lean,"--run",model,"batch",*pairs],env=env,capture_output=True,text=True,check=True)
        assert replay.stdout.splitlines()==verdicts,replay.stdout
print(f"{len(cases)} loan graphs agreed; {len(verdicts)//2} canonical and altered witness pairs generated")
