"""Dual R2 checks. Production claims are never accepted here."""
import collections, copy, json, os, re, subprocess, sys, tempfile, time
from pathlib import Path
from generate import generate, agrees, canonical
from source import checked_inputs, require, HERE, R1, r1

LEAN=Path.home()/'.local/share/crust/toolchains/lean-4.19.0-darwin_aarch64/bin/lean'
MODEL=Path(os.environ['CRUST2_RELEASE_MODEL']).resolve()
MODULES=['Link','Witness','Meaning','Memory','Values','Conditions','BridgeTests','Emit']


def frozen(path):
    return subprocess.check_output(['git','show','062251d:'+path],cwd=r1.ROOT)


def pin_model():
    files=frozen('ci/evidence/growth-2026-12-27/release/raw.sha256').decode()
    bindings={}
    for name in ('Ownership','ResourceCFG'):
        filename=name+'.olean'
        key='results/lean_reference/work/lean-model.fifivwsn/'+filename
        h,=[line.split()[0] for line in files.splitlines() if line.endswith('  '+key)]
        require(r1.digest((MODEL/filename).read_bytes())==h,'release artifact mismatch',filename)
        source='formal/lean/'+name+'.lean'
        require(frozen(source)==(r1.ROOT/source).read_bytes(),'historical source drift')
        bindings[name]=dict(olean=h,source=r1.digest(frozen(source)))
    return bindings


def audit(work,out,env):
    names=[]
    for mod in MODULES:
        raw=(HERE/(mod+'.lean')).read_text()
        require(not re.search(r'\b(sorry|axiom|admit|native_decide|unsafe)\b',raw),mod)
        subprocess.run([LEAN,'-o',work/(mod+'.olean'),mod+'.lean'],cwd=HERE,
                       env=env,check=True,timeout=600)
        ns='Crust2.Link.'+('Tests.' if mod in ['Witness','BridgeTests'] else '')
        names.extend(ns+s for s in re.findall(r'^theorem (\w+)',raw,re.M))
    auditfile=work/'Audit.lean'
    auditfile.write_text('import BridgeTests\nimport Emit\n'+
                         ''.join(f'#check {n}\n#print axioms {n}\n' for n in names))
    log=subprocess.check_output([LEAN,auditfile],env=env,cwd=HERE,timeout=600).decode()
    (out/'statements.txt').write_text(log)
    require('sorryAx' not in log and log.count('axiom')==len(names),'audit',log[-300:])
    used=set()
    for deps in re.findall(r'depends on axioms: \[(.*?)\]',log,re.S):
        used.update(a.strip() for a in deps.split(','))
    require(used<={'propext','Quot.sound','Classical.choice'},used)
    return dict(count=len(names),axioms=sorted(used))


def corruptions(vc):
    def edit(label, fn):
        changed=copy.deepcopy(vc)
        fn(changed)
        require(changed!=vc,label)
        return label,changed
    def first(r, name):
        return next(x for x in r['conditions'] if x['rule']==name)
    yield edit('source',lambda r:r['registered'].update(sha256='0'*64))
    yield edit('configuration',lambda r:r.update(unitDigest='0'*64))
    yield edit('property',lambda r:r['registered'].update(claim='true'))
    yield edit('omit node',lambda r:r['conditions'].pop())
    yield edit('drop edge',lambda r:next(x for x in r['conditions'] if x['edges'])['edges'].pop())
    yield edit('width',lambda r:r['conditions'][1]['facts']['type'].update(bits=7))
    yield edit('false discharge',lambda r:r.update(discharged=[0]))
    yield edit('false local proof',lambda r:r['conditions'][0].update(status='proved'))
    yield edit('remove obligation',lambda r:r['conditions'][0]['goals'].pop())
    yield edit('wrong parent',lambda r:r['conditions'][1].update(when=[0,999]))
    def call(r):
        return next(x for x in r['conditions'] if x['predicate'] in ('acquire','release'))
    yield edit('allocator identity',lambda r:call(r)['facts'].update(target='other'))
    yield edit('resource effect',lambda r:call(r)['effect'].update(operation='read'))
    yield edit('lifetime alias',lambda r:call(r)['effect'].update(lifetime='reuse-old'))
    yield edit('wrong argument order',lambda r:call(r)['effect']['arguments'].reverse())
    yield edit('erase resource predicate',lambda r:call(r).update(predicate='pending'))
    if any(x['rule']=='blocked' for x in vc['conditions']):
        yield edit('pretend pure',lambda r:first(r,'blocked').update(status='open',goals=['pure']))
    if any(x['predicate']=='compare-i32' for x in vc['conditions']):
        yield edit('signedness',lambda r:next(x for x in r['conditions'] if x['predicate']=='compare-i32')['facts']['type'].update(signed=False))
        yield edit('wrong comparison',lambda r:first(r,'compare').update(op='>='))
    if any(x['rule']=='conversion' for x in vc['conditions']):
        yield edit('changed conversion',lambda r:first(r,'conversion')['facts'].update(cast='IntegralCastInvalid'))
    if any(len(x['edges'])==2 for x in vc['conditions']):
        yield edit('reversed branch',lambda r:next(x for x in r['conditions'] if len(x['edges'])==2)['edges'].reverse())


def control_inputs(packet):
    def mutate(name,fn):
        altered=copy.deepcopy(packet)
        fn(altered)
        forged=generate(altered)
        require(agrees(altered,forged) and not agrees(packet,forged),name)
        return 'coordinated '+name,forged
    yield mutate('identity',lambda p:p['registered'].update(sha256='x'))
    yield mutate('flow',lambda p:p['graph']['edges'].pop(str(p['graph']['entry'])))
    yield mutate('call',lambda p:next(e for e in p['effects'] if 'roles' in e).update(operation='unknown-call',status='top'))
    yield mutate('type',lambda p:p['graph']['tree']['children'][0]['type'].update(bits=16))


def check_witnesses(packets):
    cases={'allocation':(3,32),'free':(4,13),'foreign':(1,16),'branch':(3,13),'lower':(3,14),'upper':(3,22)}
    text=(HERE/'Witness.lean').read_text()
    for name,(i,j) in cases.items():
        row=packets[i]['conditions'][j]
        desc=[j,row['kind'],row['op'],(row['effect'] or {}).get('operation',''),row['inputs'],row['edges'],row['domain'],row['facts']['decl'] or '',row['facts']['literal'] or '']
        found=re.search('def '+name+' : Site := ⟨(.*)⟩',text).group(1)
        require(desc==json.loads('['+found+']'),name,desc,found)
    rows=packets[3]['conditions']
    require([rows[j]['facts']['literal'] for j in (17,20,25,28)]==['1','1','9','9'],'limits')
    require([rows[j]['edges'] for j in (13,21)]==[[18,21],[26,29]],'order')
    require(len({rows[j]['facts']['decl'] for j in (1,16,19,24,27,56)})==1,'reaching variable')
    return cases

def qualify(out):
    start=time.monotonic()
    out.mkdir()
    with tempfile.TemporaryDirectory() as tmp:
        work=Path(tmp)
        req=work/'requests'
        req.mkdir()
        env=dict(os.environ,LEAN_PATH=str(work)+':'+str(MODEL),CRUST2_REQUESTS=str(req))
        result=dict(model=pin_model(),r1=R1,source=[],cases=[])
        result['audit']=audit(work,out,env)
        t1=time.monotonic()
        checked=list(checked_inputs(work,result['source']))
        t2=time.monotonic()
        packets={}
        for p in checked:
            i=p['registered']['id']
            t=time.monotonic()
            vc=generate(p)
            duration=time.monotonic()-t
            packets[i]=vc
            negative=list(corruptions(vc))+list(control_inputs(p))
            candidates=[vc]+[v for _,v in negative]
            require([agrees(p,c) for c in candidates]==[True]+[False]*len(negative),'Python disagreement')
            (req/f'{i:02}.json').write_text(canonical(dict(packet=p,candidates=candidates)))
            (out/f'{i:02}.vc.json').write_text(json.dumps(vc,indent=2,sort_keys=True)+'\n')
            result['cases'].append(dict(id=i,python_seconds=duration,refused=[k for k,_ in negative],
                sites=len(vc['conditions']),predicates=dict(collections.Counter(x['predicate'] for x in vc['conditions'])),
                goals=sum(len(x['goals']) for x in vc['conditions']),discharged=0,
                obligations_sha256=r1.digest(canonical(vc).encode())))
        result['fixture_bindings']=check_witnesses(packets)
        t3=time.monotonic()
        raw=subprocess.check_output([LEAN,'Run.lean'],env=env,cwd=HERE,timeout=600)
        t4=time.monotonic()
        replays=[json.loads(line) for line in raw.splitlines()]
        require(len(replays)==len(packets),'missing Lean replay')
        for case,replay in zip(result['cases'],replays):
            vc=packets[case['id']]
            require(canonical(vc)==canonical(replay['output']),'Lean mismatch')
            require(replay['agreement']==[True]+[False]*len(case['refused']),'Lean corruption')
            expected=[]
            for row in vc['conditions']:
                if row['predicate'] in ('acquire','release'):
                    amount=vc['conditions'][row['inputs'][-1]]
                    if amount['rule']=='sizeof':
                        operand=vc['conditions'][amount['inputs'][0]]
                        expected.append([row['id'],operand['facts']['type']['bits']//8,1])
            require(expected==replay['probes'],'resource probes')
            case.update(engine_probes=expected,lean_agreement=replay['agreement'])
        require(pin_model()==result['model'],'model changed')
        result['seconds']=dict(pins_and_lean=t1-start,source=t2-t1,python_and_mutations=t3-t2,lean_replay=t4-t3,total=time.monotonic()-start)
        r1.save(out/'qualification.json',result)
        print(result['audit'],result['seconds'])
        print(len(packets),'paired',sum(len(r['refused']) for r in result['cases']),'negative pairs')


if __name__=='__main__':
    qualify(Path(sys.argv[1]).resolve())

