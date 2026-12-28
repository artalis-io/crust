"""Orchestrate the unmodified suites and re-invoke the trial in a fresh directory."""
import hashlib, json, os, shutil, subprocess as sp, sys, tempfile, time
from pathlib import Path
src=Path(__file__).resolve().parent
r4=src.parent
base=r4.parent
root=base.parents[1]
env=dict(os.environ)
workspace=Path(env['W'])
out=Path(sys.argv[1]).resolve()
out.mkdir()
commit='79e1918f40f0a44d25f536360d70ed49ceb1fdb8'
times={}
def invoke(tag,cmd,cwd=root):
    start=time.monotonic()
    with (out/(tag+'.log')).open('wb') as log:
        sp.run(cmd,env=env,cwd=cwd,check=True,stdout=log,stderr=sp.STDOUT)
    times[tag]=time.monotonic()-start
    print(tag,times[tag],flush=True)
def same(p,q):
    if p.read_bytes()!=q.read_bytes():raise ValueError((p,q))
def load(p):return json.loads(p.read_bytes())
def check(which):
    invoke(which+'-tracked',['git','diff','--exit-code',commit,'--','.'])
    invoke(which+'-pins',['shasum','-c',*sorted((r4/'freeze').glob('*.sha256'))])
def clean(x):
    return {k:v for k,v in x.items() if k not in ['ns','seconds']}
def require(v):
    if not v:raise ValueError('replay discrepancy')
t=time.monotonic()
check('start')
invoke('R1',[sys.executable,base/'qualify.py',out/'R1'])
r1=out/'R1'
matched=load(r1/'timing.json')['matched']
require(len(matched)==12)
for name in matched+['controls.json']:same(r1/name,base/'evidence'/name)
invoke('R3',['sh',base/'r3/test.sh',out/'R3'])
r3=out/'R3'
old=base/'r3/evidence/final'
same(r3/'statements.txt',old/'statements.txt')
same(r3/'r2/statements.txt',old/'r2/statements.txt')
require(clean(load(r3/'summary.json'))==clean(load(old/'summary.json')))
for i in range(1,6):
    a=load(r3/f'{i:02}.json')
    b=load(old/f'{i:02}.json')
    for record in [a,b]:
        for key in ['python','lean']:record[key]=clean(record[key])
    require(a==b)
    same(r3/'r2'/f'{i:02}.vc.json',old/'r2'/f'{i:02}.vc.json')
tmp=Path(tempfile.mkdtemp(dir=workspace))
env['W']=str(tmp)
(tmp/'model').symlink_to(workspace/'model')
invoke('R4-ingest',['sh',base/'run.sh',workspace/'model/inventory.so',tmp/'replay'])
for name in matched:same(tmp/'replay'/name,base/'evidence'/name)
shutil.copyfile(tmp/'replay/run.json',out/'R4-ingest.json')
with tempfile.TemporaryDirectory(dir=r4) as td:
    dest=Path(td)
    (dest/'evidence').mkdir()
    for name in ['invoke.py','contracts.py','contract.json','provider.json','reference.sh','Replay.lean','Evidence.lean','check_receipts.py']:
        shutil.copyfile(src/name,dest/name)
    invoke('R4-python',[sys.executable,'invoke.py'],dest)
    invoke('R4-reference',['sh','reference.sh'],dest)
    invoke('R4-check',[sys.executable,'check_receipts.py'],dest)
    for name in ['Cases.lean','Packets.lean','evidence/statements.txt','evidence/07.vc.json','evidence/r2-lean.json']:
        same(src/name,dest/name)
    for name in ['python.json','lean.json','controls.json','crosscheck.json']:
        a=clean(load(src/'evidence'/name))
        b=clean(load(dest/'evidence'/name))
        a.pop('lean_ns',None);b.pop('lean_ns',None)
        require(a==b)
    shutil.copytree(dest/'evidence',out/'R4')
check('end')
same(out/'start-pins.log',out/'end-pins.log')
summary=dict(parent=commit,seconds=times,wall=time.monotonic()-t,matched=matched,
             R1=load(r1/'controls.json')['controls'],R2=sum(len(x['refused']) for x in load(r3/'r2/qualification.json')['cases']),
             R3=sum(len(load(r3/f'{i:02}.json')['corruptions']) for i in range(1,6)),R3semantic=len(load(r3/'summary.json')['semantic_refusals']),
             R4=load(out/'R4/crosscheck.json'))
(out/'summary.json').write_text(json.dumps(summary,indent=2)+'\n')
