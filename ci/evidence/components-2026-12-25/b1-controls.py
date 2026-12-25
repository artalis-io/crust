"""Run against the isolated B1 smoke snapshot only."""
import json,subprocess,sys
from pathlib import Path
base,lean,sdk=map(Path,sys.argv[1:])
bin=base/'build/src'
objects=base/'tests/contracts/components'
out=base/'controls'
out.mkdir(exist_ok=True)
src=(objects/'loan.c').read_text()
cfg=(objects/'observe.contract').read_text()
results={}
for key,text,spec in [
 ('implied ownership',src,cfg.replace('owned 0','owned 1')),
 ('mutation',src.replace('x) {}','x) { ((Item *)x)->count=2; }'),cfg),
 ('exclusive const',src,cfg.replace('shared','exclusive')),
 ('missing frame',src,cfg.replace(' unchanged','')),
 ('acquire',src,cfg.replace('effects none','effects acquire')),
 ('null domain',src,cfg.replace('live','nullable'))]:
    source=out/(key.replace(' ','-')+'.c')
    contract=source.with_suffix('.contract')
    source.write_text(text)
    contract.write_text(spec)
    args=['--contracts',contract,'--system',sdk]
    pair=[]
    for cmd in [[bin/'frontend/crust','verify','--function','observe',*args,source],
                [bin/'contracts/crust-contracts','--admit-function','observe',*args,'--source',source,'--lean',lean]]:
        p=subprocess.run(cmd,capture_output=True,timeout=120)
        j=json.loads(p.stdout)
        assert p.returncode==2 and j['status']=='unsupported' and not j.get('failure'), (key,j)
        pair.append(j['reason'])
    results[key]=pair
    (out/'results.json').write_text(json.dumps(results,indent=2)+'\n')
