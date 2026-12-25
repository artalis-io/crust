"""Both configured routes, closed graph replay, and the unchanged WS contracts."""
import argparse
from copy import deepcopy
from pathlib import Path
import json
import subprocess
import sys
import time

here = Path(__file__).resolve().parent
repo = here.parents[2]
sys.path.insert(0,str(repo/'src/contracts'))
from components import digest, replay

cli = argparse.ArgumentParser()
for key in ('crust','driver','lean','system','keel','results'):
    cli.add_argument('--'+key,type=Path,required=True)
o = cli.parse_args()
out = o.results.resolve()
out.mkdir(parents=True,exist_ok=True)
report = {}
reg = repo/'tests/ownership_adoption/websocket-server'
frozen = json.loads((reg/'registration.json').read_text())
schedule = json.loads((reg/'schedule.json').read_text())
k = o.keel.resolve()
unit = k/frozen['unit']


def save(name,data):
    (out/name).write_text(json.dumps(data,sort_keys=True,indent=2)+'\n')


def check(label, good, **info):
    report[label] = dict(passed=bool(good),**info)
    save('qualification.json',report)
    print(label,bool(good),flush=True)
    if not good:
        raise ValueError((label,info))


def invoke(label,source,spec,name,success,graph=None):
    flags = ['--contracts',spec,'--system',o.system]
    if source==unit:
        flags += [v for i in frozen['flags'][5::2] for v in ['-I',k/i]]
    native = [o.crust,'verify','--function',name,*flags,source]
    if graph is not None:
        path = out/(label+'.ir')
        path.write_text(graph)
        native[2:2] = ['--graph',path]
    ref = [o.driver,'--source',source,'--admit-function',name,'--lean',o.lean,*flags]
    pair = {}
    timings = {}
    for route,cmd in [('native',native),('reference',ref)]:
        start = time.monotonic()
        p = subprocess.run(cmd,capture_output=True,timeout=3600 if route=='native' else 7200)
        timings[route] = time.monotonic()-start
        (out/(label+'.'+route+'.json')).write_bytes(p.stdout)
        if p.stderr:
            (out/(label+'.'+route+'.err')).write_bytes(p.stderr)
        receipt = json.loads(p.stdout)
        if (p.returncode != (0 if success else 2) or receipt.get('failure') in ['infrastructure','internal']
                or receipt['status'] != ('components_'+route+'_verified' if success else 'unsupported')):
            raise ValueError((label,route,p.returncode,receipt.get('reason')))
        pair[route] = receipt
    a,b = pair.values()
    if not success:
        check(label,a.get('reason') and b.get('reason'),native=a['reason'],reference=b['reason'])
        return
    def deps(r):
        files = {Path(p).resolve(strict=True):h for p,h in r['dependencies'].items()}
        if len(files)!=len(r['dependencies']) or any(digest(p.read_bytes())!=h for p,h in files.items()):
            raise ValueError('inconsistent dependencies')
        return files
    keys = ('graph','graph_sha256','source_sha256','contracts_sha256','contract','function',
            'production_analysis_tokens_sha256','evidence_class')
    check(label,all(a[x]==b[x] for x in keys) and deps(a)==deps(b) and
          a['contract']==json.loads(spec.read_bytes())[0] and a['function']==name and
          a['source_sha256']==digest(source.read_bytes()) and a['contracts_sha256']==digest(spec.read_bytes()),
          graph=a['graph'],wall_seconds=timings,dependencies=len(a['dependencies']))
    return a['graph']


subprocess.run(['make','-C',k,'alloc-alignment'],capture_output=True,check=True,timeout=600)
check('registration',len(frozen['functions'])==len(schedule)==33 and
      subprocess.check_output(['git','-C',k,'rev-parse','HEAD'],text=True).strip()==frozen['keel_revision']
      and digest(unit.read_bytes())==frozen['unit_sha256'] and
      all(digest((k/n).read_bytes())==h for n,h in frozen['headers'].items()))
for name in ['observe','reserve']:
    invoke(name,here/'loan.c',here/(name+'.contract'),name,True)
for item in schedule:
    if item['row'] not in (2,3,4):
        continue
    f = frozen['functions'][item['row']-1]
    name = f['function']
    check('target '+name,item['function']==name and item['permitted_B']==[] and
          digest(f['property'].encode())==item['property_sha256'],property=f['property'])
    invoke(name,unit,here/(name+'.contract'),name,True)

# Independent fixtures use a different name, ordinal, layout and fallback.
src = out/'probe.c'
text = '''typedef struct Box { int other; int item; } Box;
static int pick(const Box *p) { return p->item ? p->item : 17; }
'''
src.write_text(text)
spec = out/'probe.json'
original = json.loads((here/'ws_close_timeout.contract').read_text().replace('ws_close_timeout','pick')
                     .replace('KlWsServerConfig','Box').replace('close_timeout_ms','item').replace('5000','17'))
def store(row):
    spec.write_text(json.dumps(row))
store(original)
packet = invoke('projection',src,spec,'pick',True)
mutations = {
    'claim child':('entry','owned',['other']),
    'permission':('permissions',None,[dict(parameter=0,permission='exclusive')]),
    'signedness':('result','type','u64'),
    'width':('result','type','i16'),
    'wrong result':('result','else',18),
    'overflow contract':('result','else',2147483648),
    'mutation':('effects',None,[dict(write='item')]),
    'missing validity':('entry','initialized',None),
    'weaker frame':('entry','ensures',['identity']),
    'hidden effect':('entry','calls',[]),
    'nullability':('entry','nullable',True),
}
for label,(key,sub,value) in mutations.items():
    data = deepcopy(original)
    if sub is None:
        data[0][key]=value
    else:
        data[0][key][sub]=value
    store(data)
    invoke(label,src,spec,'pick',False)
store([dict(function='pick',linkage='internal',evidence='definition',effect='borrowed_record',
            parameter=dict(receiver=0,mode='shared',**original[0]['entry']))])
invoke('normalized bypass',src,spec,'pick',False)
store(original)
for label,change in {
    'second load':('p->item :','p->other :'),
    'unauthorized write':('return','((Box*)p)->item=1; return'),
    'volatile':('int item','volatile int item'),
    'atomic':('int item','_Atomic int item'),
    'bad cast':('17;', '(unsigned int)17;'),
    'overflow expression':('17;', '(65536 * 65536 + 17);'),
    'different width':('int item','short item'),
    'forged fallback':('17;', '18;'),
    'coordinated':('p->item','p->other'),
}.items():
    src.write_text(text.replace(*change))
    wire = packet.replace(' 1 4 17',' 0 0 17') if label=='coordinated' else packet
    invoke(label,src,spec,'pick',False,wire)
src.write_text(text)
bad = {
    'ownership':packet.replace('borrow','acquire'),
    'extra write':packet+'store 0\n',
    'wrong mode':packet.replace('shared','exclusive'),
    'extent':packet.replace(' 1 4 17',' 1 8 17'),
    'wrong finish':packet.replace('finish 1','finish 0'),
    'stale frame':packet.replace('frame 0','frame 1'),
    'unchecked':packet.replace('checked_int','int'),
    'changed edge':packet.replace('nz','zero'),
    'bad default':packet.replace('17','2147483648'),
    'untyped':packet.replace('i32','i64'),
}
wrong = out/'wrong-result.ir'
wrong.write_text(packet.replace(' 17\n',' 18\n'))
p = subprocess.run([o.crust,'verify','--function','pick','--contracts',spec,'--graph',wrong,
                    '--system',o.system,src],capture_output=True,timeout=60)
check('graph result',p.returncode==2 and json.loads(p.stdout)['reason']=='independent component correspondence refused'
      and wrong.read_text()!=packet)
answers,proof = replay(o.lean.resolve(),[packet,*bad.values()],out/'statements.txt')
check('audit',answers[0] and (out/'statements.txt').read_bytes()==(here/'statements.txt').read_bytes()
      and len([l for l in (out/'statements.txt').read_text().splitlines() if 'depends on axioms' in l
               and l.endswith(('[propext, Quot.sound]','[propext]'))])==21,proof=proof)
for (label,wire),accepted in zip(bad.items(),answers[1:]):
    path = out/(label+'.ir')
    path.write_text(wire)
    proc = subprocess.run([o.crust,'check-components',path],timeout=60)
    check('graph '+label,wire!=packet and proc.returncode==2 and not accepted)
