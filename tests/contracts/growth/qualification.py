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
from components import digest
from growth import replay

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
            'production_analysis_tokens_sha256','evidence_class','projected_provider')
    check(label,all(a[x]==b[x] for x in keys) and deps(a)==deps(b) and
          a['contract']==json.loads(spec.read_bytes())[0] and a['function']==name and
          a['source_sha256']==digest(source.read_bytes()) and a['contracts_sha256']==digest(spec.read_bytes()),
          graph=a['graph'],wall_seconds=timings,dependencies=len(a['dependencies']))
    return a


subprocess.run(['make','-C',k,'alloc-alignment'],capture_output=True,check=True,timeout=600)
check('registration',len(frozen['functions'])==len(schedule)==33 and
      subprocess.check_output(['git','-C',k,'rev-parse','HEAD'],text=True).strip()==frozen['keel_revision']
      and digest(unit.read_bytes())==frozen['unit_sha256'] and
      all(digest((k/n).read_bytes())==h for n,h in frozen['headers'].items()))
row, = [s for s in schedule if s['row']==18]
spec = here/'grow.contract'
contract, = json.loads(spec.read_bytes())
name = contract['function']
check('qualified-boundary',contract['effects'][1]==dict(resize='kl_realloc',allocator='KlAllocator',headers={
    'include/keel/allocator.h':'dfeb9c7d3f42ac1dc827ae02712b6a911a62ce45e1fb4dde79513c027582d34c',
    'build/alloc_config/8/keel/alloc_config.h':'1dfa4738e8b92fb99d56981794e1c7c0e945a9796226732a7d296308828c8a04'}))
check('track-B',row['function']==name and row['permitted_B']==['B2'] and
      row['property_sha256']=='b7186d5bdba070a732267d9433b41c200ffc976f1eb80e4bbc23e3430afdeb1c')
receipt = invoke(name,unit,spec,name,True)
g = receipt['graph']
provider = receipt['projected_provider']['graph']
reader = contract['effects'][0]['provider']
prior = repo/'ci/evidence/components-2026-12-25/release/components'
bindings = []
for route in ('native','reference'):
    path = prior/(reader['function']+'.'+route+'.json')
    r = json.loads(path.read_bytes())
    bindings.append(digest(path.read_bytes()))
    check('projected-'+route,r['contract']==reader and r['graph']==provider and
          all(r[key]==receipt[key] for key in ('source_sha256','production_analysis_tokens_sha256'))
          and r['graph_sha256']==digest(provider.encode()))
check('reviewed-identities',bindings==['2bffd93bf47e9babe21151fa2fdeab26a8efa908552dee0eeb5aae02d8f815ce',
     '280f7a0ed4091edb37dc88275814e8efe5816ca991618533769f0cadb0c24180'],receipts=bindings)
cases={'positive':g}
for a,b in [('exclusive 2','shared 2'),('put 0 0','put 0 1'),('put 0 0 2 1',''),('put','return put'),('put','give put'),('put','loan put'),('put','put put'),('store 0 2 6','store 0 2 5'),('R5',''),('initialized-prefix',''),('live-nonnegative','positive'),('align8','align16'),('allocator456','allocator448'),('stable compatible','stable'),('request>MAX/2 fail','request>MAX/2 continue'),('reread',''),('resize 1','resize 2'),('acquire 2 3','acquire 2 4'),('frame no-export','export'),('failure unchanged','failure free')]:
 assert a in g
 cases[a+'='+b]=g.replace(a,b)
cases.update(wrong_result=g.replace('1048576','1048577'),missing_permission=g.replace('shared initialized','initialized'),
             stale=g.replace('resize 1 2','resize 1 1'),tail=g.replace('prefix R5','tail R5'),
             escape=g+'export 2\n',unbound=g.replace('initialized-pointer','pointer'))
answers, proof = replay(o.lean.resolve(),[(x,provider) for x in cases.values()])
save('audit.json',proof)
for i, ((label,packet),answer) in enumerate(zip(cases.items(),answers,strict=True)):
    path = out/f'packet-{i}.ir'
    path.write_text(packet)
    proc = subprocess.run([o.crust,'check-components',path],timeout=60)
    # A standalone graph can encode another valid fallback. Only source
    # correspondence or a separately supplied provider binds that value.
    check('graph-'+label,answer==(i==0) and proc.returncode==(0 if i==0 or label=='wrong_result' else 2),
          packet=path.name,native=proc.returncode,reference=answer)

text = unit.read_text()
begin = text.index('static int '+name+'(')
end = text.index('\n}',begin)
for label,old,new,bad in [
    ('abandon','ws->msg_buf = new_buf;', 'return 0;',g.replace('put 0 0 2 1','return')),
    ('capacity','ws->msg_cap = new_cap;', 'ws->msg_cap = needed;',g.replace('store 0 2 6','store 0 2 5')),
    ('wrong-old','ws->msg_cap, new_cap);','needed, new_cap);',g.replace('3 11 7','3 7 7')),
    ('missing-guard','new_cap > SIZE_MAX / 2','new_cap < SIZE_MAX / 2',g.replace('request>','request<')),
    ('failure','if (!new_buf) return -1;', 'if (!new_buf) return 0;',g.replace('unchanged -1','unchanged 0')),
    ('loan','ws->msg_buf = new_buf;', 'char *alias = new_buf; ws->msg_buf = alias;',None),
    ('mutation','ws->msg_cap = new_cap;', 'ws->msg_cap = new_cap; ws->msg_len = 0;',None),
    ('provider-substitution','needed > ws_max_message','needed > ws_max_frame',None)]:
    assert text[begin:end].count(old)==1
    source = out/(label+'.c')
    source.write_text(text[:begin]+text[begin:end].replace(old,new)+text[end:])
    invoke(label,source,spec,name,False,bad)
for label in ['R5','initialized-u64','valid-allocator','provider-result','destination','headers','digest','external']:
    c = deepcopy(contract)
    if label=='provider-result':
        c['effects'][0]['provider']['result']['else']+=1
    elif label=='destination':
        c['entry']['owned']=['config']
    elif label=='digest':
        c['effects'][1]['headers']['include/keel/allocator.h']='0'*64
    elif label=='external':
        c['effects'][1]['resize']='unbound_resize'
    elif label=='headers':
        c['effects'][1]['headers']={}
    else:
        (c['effects'][0] if label=='initialized-u64' else c['entry'])['requires'].remove(label)
    path=out/(label+'.contract')
    save(path.name,[c])
    invoke('missing-'+label,unit,path,name,False)

# Synthetic reuse. Bind a different qualified reader, field, offset and
# fallback on an isolated translation. This is never production credit.
other = deepcopy(contract)
other['function']='grow_again'
other['effects'][0]['provider'], = json.loads((here.parent/'components/ws_max_frame.contract').read_bytes())
save('reuse.contract',[other])
clone = out/'reuse.c'
clone.write_text((unit.read_text().replace('ws_max_message(ws->config)', 'ws_max_frame(ws->config)')
                  .replace(name,other['function']).replace('new_buf','temporary_child')))
alt = invoke('reuse',clone,out/'reuse.contract',other['function'],True)
check('distinct-query',alt['projected_provider']['graph']!=provider and
      alt['graph']==g.replace(provider,alt['projected_provider']['graph']))
print(len(report),'checks passed',flush=True)
