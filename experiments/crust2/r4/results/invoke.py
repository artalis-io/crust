"""Invoke the published R2 and R3 APIs with a separate binding table."""
import os,sys,subprocess,json,time
from pathlib import Path
import contracts
from contracts import base,here,packet
sys.path.insert(1,str(here))
from drive import lower,generate,canonical,explore,digest,changes,save,cost,require
from certify import header,cert,inventories
from qualify import corruptions,control_inputs,pin_model
from generate import agrees
w=Path(os.environ['W'])
e=base/'evidence'
t=time.monotonic()
for name in ['drive','execute','project','certify','generate','qualify']:
    print(name,sys.modules[name].__file__,flush=True)
model=pin_model()
for f in sorted((w/'replay').iterdir()):
    if f.name!='run.json':
        require(f.read_bytes()==(here.parent/'evidence'/f.name).read_bytes(),f.name)
i,c=next(iter(contracts.contracts.items()))
doc=json.loads((w/'replay'/f'{i:02}.json').read_text())
unit=w/'replay'/(Path(doc['registered']['file']).stem+'.unit.json')
require(digest(unit.read_bytes())==doc['unitDigest'])
layouts=json.loads(unit.read_bytes())['layouts']
p=json.loads((base/'provider.json').read_bytes())
effect,=[x for x in doc['effects'] if 'roles' in x]
for key in ('operation','callee','arguments','roles'):require(effect[key]==p[key],key)
start=time.monotonic()
vc=generate(doc)
emit=time.monotonic()-start
save(e/f'{i:02}.vc.json',vc)
require(vc==packet(i) and vc['conditions'][effect['node']]['facts']['target'].endswith('/'+p['declaration']))
start=time.monotonic()
code,static=lower(vc,c)
projection=time.monotonic()-start
start=time.monotonic()
result={'paths':explore(code,c)}
elapsed=time.monotonic()-start
save(e/'python.json',dict(result=result,code=code,unevaluated=static,registration=doc['registered'],
     seconds=dict(generate=emit,lower=projection,verify=elapsed),cost=cost(vc['conditions'],result,static)))
print(result,flush=True)
(base/'Cases.lean').write_text(header+cert(i,code,c)+'\n')
(base/'Packets.lean').write_text(inventories())
original=dict(source=doc,vc=vc,layouts=layouts,receipt=result)
edits=list(changes(original))
candidates=[original]+[v for k,v in edits]
(w/'trial.json').write_text(canonical({**original,'variants':candidates}))
decisions=[canonical(x)==canonical(original) for x in candidates]
require(decisions==[True]+[False]*len(edits))
r2=list(corruptions(vc))+list(control_inputs(doc))
tests=[vc]+[v for _,v in r2]
flags=[agrees(doc,x) for x in tests]
require(flags==[True]+[False]*len(r2))
req=w/'requests'
req.mkdir(exist_ok=True)
(req/'request.json').write_text(canonical(dict(packet=doc,candidates=tests)))
save(e/'controls.json',dict(model=model,vc=[k for k,_ in r2],agreement=flags,claims=[k for k,_ in edits],accepted=decisions,
    contract=digest((base/'contract.json').read_bytes()),provider=digest((base/'provider.json').read_bytes()),
    vc_sha256=digest(canonical(vc).encode()),seconds=time.monotonic()-t))
