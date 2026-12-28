"""Experimental comparison driver. Must follow the frozen replay in test.sh."""
from pathlib import Path
import copy, json, os, time, subprocess, collections, sys, re, hashlib
from contracts import here,contracts,packet
from project import require, lower
from execute import explore
from certify import cert,header
sys.path.insert(0,str(here.parent/'r2'))
from generate import generate,canonical

def digest(data):
    return hashlib.sha256(data).hexdigest()

def changes(base):
    def edit(key,func):
        v=copy.deepcopy(base)
        func(v)
        require(v!=base,key)
        return key,v
    yield edit('source',lambda v:v['source']['registered'].update(sha256='0'*64))
    yield edit('type',lambda v:v['vc']['conditions'][1]['facts']['type'].update(bits=7))
    yield edit('delete',lambda v:v['vc']['conditions'].pop())
    yield edit('goal',lambda v:v['vc']['conditions'][0]['goals'].pop())
    yield edit('false discharge',lambda v:v['vc'].update(discharged=[0]))
    yield edit('role',lambda v:v['source']['effects'][0].update(operation='unknown'))
    yield edit('layout',lambda v:v['layouts'].clear())
    if 'paths' in base['receipt']:
        yield edit('lost exit',lambda v:v['receipt']['paths'].pop())
        yield edit('wrong result',lambda v:v['receipt']['paths'][-1][-1].append(99))
        yield edit('lost visit',lambda v:v['receipt']['paths'][0][1].pop())
    else:
        yield edit('claimed verified',lambda v:v.update(receipt={'paths':[]}))
    def coordinated(v):
        tree=v['source']['graph']['tree']
        tree['children'][0]['type']['bits']=17
        v['vc']=generate(v['source'])
        v['receipt']={'paths':[]}
    yield edit('coordinated type + VC + discharge',coordinated)
    def edge(v):
        g=v['source']['graph']
        k=next(iter(g['edges']))
        g['edges'][k]=[-2]
        v['vc']=generate(v['source'])
        v['receipt']={'paths':[]}
    yield edit('coordinated edge + VC + discharge',edge)

def save(p,obj):
    p.write_text(json.dumps(obj,indent=2,sort_keys=True)+'\n')

def cost(rows,result,static):
    counts=collections.Counter()
    by_node=[]
    paths=result.get('paths',[])
    for r in rows:
        i=r['id']
        status=('unsupported' if r['status']=='blocked' else 'refused') if not paths else (
            'unevaluated' if i in static else 'covered')
        visits=sum(int(i in trace) for _,trace,_ in paths)
        if paths:require(visits or i in static,'uncovered occurrence')
        external=(r['predicate'] in ['acquire','release'])
        by_node.append(dict(id=i,status=status,visits=visits,external=external,labels=r['goals']))
        counts[status]+=len(r['goals'])
        counts['pathInstances']+=visits*len(r['goals'])
        counts['externalSiteEntries']+=int(external)*len(r['goals'])
    unique={(n['id'],k) for n in by_node for k in n['labels']}
    groups=collections.Counter(k for n in by_node for k in n['labels'])
    return dict(counts=counts,keys=len(unique),entries=sum(groups.values()),categories=groups,ledger=by_node)

def run(work,out):
    evidence={}
    runner=['import Reference','import Paths','open Crust2.Flow','#eval show IO Unit from do']
    generated=header
    for i,c in contracts.items():
        generated+=cert(i,lower(packet(i),c)[0],c)
    require(generated+'\n'==(here/'Cases.lean').read_text(),'changed proof binding')
    for i in range(1,6):
        doc=json.loads((here.parent/'evidence'/f'{i:02}.json').read_text())
        vc=packet(i)
        require(canonical(vc)==canonical(generate(doc)),'replay')
        unit=here.parent/'evidence'/(Path(vc['registered']['file']).stem+'.unit.json')
        require(digest(unit.read_bytes())==vc['unitDigest'],'unit')
        layouts=json.loads(unit.read_text())['layouts']
        t=time.perf_counter_ns()
        blockers=[r['id'] for r in vc['conditions'] if r['status']=='blocked']
        static=[];code=[];arguments='[] []'
        if blockers:
            result={'blocked':blockers}
        else:
            c=contracts[i]
            code,static=lower(vc,c)
            result={'paths':explore(code,c)}
            arguments=f'p{i} ['+','.join(f'(s{i}_{j},q{i}_{j})' for j in range(len(c['cases'])))+']'
        ns=time.perf_counter_ns()-t
        original=dict(source=doc,vc=vc,layouts=layouts,receipt=result)
        edits=list(changes(original))
        candidates=[original]+[v for k,v in edits]
        decisions=[canonical(x)==canonical(original) for x in candidates]
        require(decisions==[True]+[False]*len(edits))
        req=work/f'input{i}.json'
        req.write_text(canonical({**original,'variants':candidates}))
        runner.append(f'  replay {json.dumps(str(req))} {arguments}')
        evidence[i]=dict(source=vc['registered'],vc_sha256=digest(canonical(vc).encode()),
            contract=contracts.get(i),code=code,static=static,python=dict(result=result,ns=ns,accepted=decisions),
            corruptions=[k for k,_ in edits],cost=cost(vc['conditions'],result,static))
    (work/'Run3.lean').write_text('\n'.join(runner)+'\n')
    raw=subprocess.check_output(['lean','-s','65536',str(work/'Run3.lean')],text=True)
    require(len(raw.splitlines())==5)
    for (i,e),line in zip(evidence.items(),raw.splitlines()):
        e['lean']=json.loads(line)
        for key in ['result','accepted']:require(e['lean'][key]==e['python'][key],key)
        save(out/f'{i:02}.json',e)
        print(i,e['cost']['counts'],e['python']['ns'],e['lean']['ns'],len(e['corruptions']))
if __name__=='__main__':run(Path(sys.argv[1]),Path(sys.argv[2]))
