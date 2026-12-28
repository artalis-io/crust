"""Supply the ordinary R3 contracts module interface to the frozen generators."""
from pathlib import Path
import json
base=Path(__file__).resolve().parent
here=base.parents[1]/'r3'
def packet(i):
    return json.loads((base/'evidence'/f'{i:02}.vc.json').read_text())
def cells(xs):
    return list(map(tuple,xs))
def bindings(p):
    data=json.loads(p.read_bytes())
    data['cases']=[(domain,args,cells(fields),[(events,value,n,cells(fs)) for events,value,n,fs in outs])
                   for domain,args,fields,outs in data['cases']]
    return data
contracts={7:bindings(base/'contract.json')}
