"""Invoke the unchanged R1, R2 and R3 components on the signed schedule."""
from pathlib import Path
import subprocess as sp,sys,time,json,collections,resource,os,gzip,traceback
here=Path(__file__).resolve().parent
b=here.parents[1]
sys.path[:0]=[str(b),str(b/'r2'),str(b/'r3')]
import inventory as r,check
from check import require
from generate import generate,canonical
from project import lower
from execute import explore
W=Path(os.environ['W'])
plugin=Path('/private/tmp/crust2-r4/model/inventory.so')
plan=r.pin('9b559e1',here.parent/'registration/plan.json')
reg=r.pin('5abe63e',r.REG/'schedule.json')['proposed']
require(plan['original']==reg,'registration drift')
pop=r.pin('5abe63e',r.REG/'population.json')
cfg=r.pin('fc1239d',r.OLD/'config.json')
cohort=sys.argv[1]
dest=here/cohort
dest.mkdir()
def dump(p,v):
    p.write_text(canonical(v)+'\n')
def utc():return time.strftime('%FT%TZ',time.gmtime())
def command(folder,tag,args,**kw):
    before=resource.getrusage(resource.RUSAGE_CHILDREN)
    start=time.monotonic()
    res=sp.run(args,capture_output=True,timeout=600,**kw)
    end=resource.getrusage(resource.RUSAGE_CHILDREN)
    result=dict(argv=list(map(str,args)),seconds=time.monotonic()-start,status=res.returncode,
        cpu_s=end.ru_utime+end.ru_stime-before.ru_utime-before.ru_stime,child_peak_rss_bytes=end.ru_maxrss,
        stdout_sha256=r.digest(res.stdout),stderr=res.stderr.decode(errors='replace'))
    dump(folder/(tag+'.json'),result)
    (folder/(tag+'.stdout.gz')).write_bytes(gzip.compress(res.stdout,compresslevel=2,mtime=0))
    res.check_returncode()
    return res.stdout
def diagnostic(log,stage,f,*args):
    try:
        f(*args)
        log[stage]=None
    except Exception as ex:
        log[stage]=dict(exception=type(ex).__name__,reason=str(ex),stack=traceback.format_exc())
def setup(unit):
    stem=Path(unit).stem
    folder=dest/stem
    folder.mkdir()
    cmd=r.pin('fc1239d',r.OLD/(stem+'-syntax.run.json'))['command']
    path=Path(cmd[-2]);root=path.parents[len(Path(unit).parts)-1]
    require(path==root/unit and cmd[-1]=='-fsyntax-only',unit)
    require(sp.check_output(['git','-C',root,'rev-parse','HEAD']).decode().strip()==pop['pin'],root)
    data=path.read_bytes()
    require(r.digest(data)==pop['files'][unit],unit)
    def snap(key):
        require(r.digest(Path(cmd[0]).read_bytes())==cfg['tools'][cmd[0]],'driver')
        deps=command(folder,key+'deps',cmd[:-1]+['-M','-MT','unit']).decode().replace(chr(92)+'\n',' ').split()[1:]
        require({p:r.digest(Path(p).read_bytes()) for p in deps}==cfg[unit]['headers'],'dependency drift')
        return r.digest(command(folder,key+'pp',cmd[:-1]+['-E']))
    pre=snap('pre')
    target=command(folder,'triple',cmd[:-2]+['-print-effective-triple']).decode().strip()
    defs=json.loads(command(folder,'plugin',cmd+['-Xclang','-load','-Xclang',str(plugin),'-Xclang','-plugin','-Xclang','typed-inventory']))
    ast=json.loads(command(folder,'ast',cmd+['-Xclang','-ast-dump=json']))
    text=command(folder,'layouts',cmd+['-Xclang','-fdump-record-layouts-complete','-Xclang','-fdump-record-layouts-simple']).decode()
    types=check.abi_index(cmd)
    require(snap('post')==pre,'preprocessing drift')
    decls=check.declarations(ast)
    gates={}
    diagnostic(gates,'layoutABI',check.abi,defs['layouts'],types)
    diagnostic(gates,'layoutCorrespondence',check.layouts,text,defs['layouts'],decls)
    meta=folder/(stem+'.unit.json')
    r.save(meta,dict(schema='crust2.unit.1',argv=cmd,headerDigests=cfg[unit]['headers'],source=unit,
        keel=pop['pin'],preprocessed=pre,target=target,layouts=defs['layouts']))
    providers={}
    header=str(root/'include/keel/allocator.h')
    for rule in json.loads((b/'operations.json').read_text()):
        found=[key for key,v in decls.values() if key.startswith(header+':') and
               v['kind']=='FunctionDecl' and v.get('name')==rule['name'] and v['type']['qualType']==rule['type']]
        require(len(found)==1,rule)
        providers[found[0]]=rule
    dump(folder/'gate.json',dict(gates=gates,providers=providers))
    return data,defs,ast,decls,types,meta,cmd,providers,header,gates
def attempt(row,u,folder):
    data,defs,ast,decls,types,meta,cmd,providers,header,gates=u
    i=row['id'];unit=row['file']
    stages=gates.copy()
    start=sum(map(len,data.splitlines(keepends=True)[:row['start']-1]))
    body=b'\n'.join(data.split(b'\n')[row['start']-1:row['end']])
    require(r.digest(body)==row['sha256'],i)
    graph,=[g for g in defs['definitions'] if g['tree']['begin']==start]
    tree=graph['tree']
    require(tree['name']==row['function'] and tree['end']==start+len(body)-1,'source identity')
    ref,=[n for n in ast['inner'] if n['kind']=='FunctionDecl' and n.get('name')==row['function']
          and n.get('inner') and n['inner'][-1]['kind']=='CompoundStmt']
    diagnostic(stages,'treeAndCFG',check.verify,graph,ref,decls,data)
    effects=r.classify(tree,providers)
    diagnostic(stages,'types',check.abi,tree,types)
    diagnostic(stages,'effects',check.effects,ref,effects,decls,header,data)
    calls=[x for x in effects if 'roles' in x]
    diagnostic(stages,'sites',require,[[x['line'],x['callee'][3:]] for x in calls]==row['sites'],'site correspondence',i)
    doc=dict(schema='crust2.function.1',unit=meta.name,unitDigest=r.digest(meta.read_bytes()),registered=row,
             graph=graph,effects=effects,verification='not attempted')
    diagnostic(stages,'binding',check.binding,doc,row,meta.read_bytes(),cmd,cfg[unit]['headers'])
    r.save(folder/'source.json',doc)
    if i<=8:
        require((folder/'source.json').read_bytes()==(b/'evidence'/f'{i:02}.json').read_bytes(),'R1 mismatch')
    dump(folder/'stages.json',stages)
    t=time.perf_counter_ns()
    vc=generate(doc)
    generate_ns=time.perf_counter_ns()-t
    dump(folder/'vc.json',vc)
    t=time.perf_counter_ns()
    blocked=[x['id'] for x in vc['conditions'] if x['status']=='blocked']
    scan_ns=time.perf_counter_ns()-t
    payload=W/f'input-{i}.json'
    dump(payload,dict(source=doc,vc=vc,layouts=defs['layouts']))
    res=json.loads(command(folder,'lean',['lean','-s','65536',str(here/'Observe.lean')],env=dict(os.environ,ROW_INPUT=str(payload))))
    same=canonical(res['vc'])==canonical(vc) and res['agreement']
    outcome=dict(id=i,track='A',registered=row,stages=stages,admitted=not any(stages.values()),
        conditions=len(vc['conditions']),entries=sum(len(x['goals']) for x in vc['conditions']),
        effects=effects,blocked=blocked,generate_ns=generate_ns,scan_ns=scan_ns,
        agreement=same,reference=res['reference'],lean_emit_ns=res['generation_ns'],lean_decision_ns=res['decision_ns'])
    dump(folder/'outcome.json',outcome)
    require(same,'investigate packet disagreement')
    if blocked:require(res['reference']==dict(blocked=blocked),'investigate refusal disagreement')
    return outcome
units={}
for i in plan['schedule'][cohort]:
    row=reg[i-1];unit=row['file']
    folder=dest/f'{i:02}';folder.mkdir()
    start=time.monotonic()
    print(utc(),'start',i,flush=True)
    if unit not in units:
        units[unit]=setup(unit)
    setup_s=time.monotonic()-start
    t=time.monotonic()
    outcome=attempt(row,units[unit],folder)
    dump(folder/'timing.json',dict(shared_unit_s=setup_s,attempt_s=time.monotonic()-t,finished=utc()))
    print(utc(),i,[k for k,v in outcome['stages'].items() if v],len(outcome['blocked']),outcome['reference'],flush=True)
    if not outcome['blocked'] and outcome['admitted']:break
