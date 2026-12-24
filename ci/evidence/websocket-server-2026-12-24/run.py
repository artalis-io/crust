"""Run only the signed WS registration. No changes to the verifier."""
from pathlib import Path
import datetime,subprocess,sys,json,hashlib,time,resource,os
root,build,lean,sdk,out=map(lambda p:Path(p).resolve(),sys.argv[1:6])
reg=Path('tests/ownership_adoption/websocket-server')
frozen=json.loads((reg/'registration.json').read_text())
schedule=json.loads((reg/'schedule.json').read_text())
unit=root/frozen['unit']
allocs=json.loads(Path('ci/evidence/scalar-fields-2026-12-22/begun.contract.json').read_text())[:3]
assert hashlib.sha256(unit.read_bytes()).hexdigest()==frozen['unit_sha256']
assert subprocess.check_output(['git','rev-parse','HEAD'],text=True).strip()=='04a19e5e5d5082194a564d1038515da66f054ada'
assert subprocess.check_output(['git','-C',root,'rev-parse','HEAD'],text=True).strip()==frozen['keel_revision']
for f,h in frozen['headers'].items():
    assert hashlib.sha256((root/f).read_bytes()).hexdigest()==h
inc=[v for arg in frozen['flags'][5::2] for v in ('-I',root/arg)]+['--system',sdk]
assert len(inc)==16
def stamp():
    return datetime.datetime.now(datetime.timezone.utc).isoformat()

def write(p,x):
    p.write_text(json.dumps(x,indent=2,ensure_ascii=False)+'\n')

def contract(i,r,track):
    # No dummy descriptor or owned field for configs, connections or servers.
    shared=i in (2,3,4,7,15,24,27,28,29)
    idx={6:2,32:1}.get(i,0)
    perm=[] if i==31 else [dict(parameter=idx,permission='shared' if shared else 'exclusive')]
    eff=[] if shared or not perm else [dict(write=idx)]
    c=dict(function=r['function'],linkage=r['linkage'],evidence='definition',permissions=perm,
           effects=eff,result={'void' if r['signature'].startswith('void ') else 'scalar':True})
    if i==18 or track=='B':
        entry=dict(designation='direct',container='KlWsServerConn',alignment=8,descriptor='alloc',
            owned='msg_buf',nullable=True,extent='msg_cap',scalars=['msg_len','msg_cap'],
            relations=[dict(le=['msg_len','msg_cap'])],initialized='msg_len',
            exit_relations=[dict(le=['msg_len','msg_cap'])])
        c.update(entry=entry,effects=[])
        if i in (8,18):
            c['inputs']=[dict(parameter=1,kind='size')]
        elif i in (11,12,13,19,20):
            c['inputs']=[dict(parameter=1,kind='byte_source',region=dict(length=2),disjoint=True,unshared=True),
                         dict(parameter=2,kind='size')]
        # For peer credential output, opcode and close code there is no
        # corresponding provider input kind. Leave the mismatch visible.
    return allocs+[c]

def run(cmd,stem,limit):
    wall=time.monotonic()
    t=stamp()
    load=os.getloadavg()
    with Path(str(stem)+'.stdout').open('xb') as stdout,Path(str(stem)+'.stderr').open('xb') as stderr:
        p=subprocess.Popen(cmd,stdout=stdout,stderr=stderr,start_new_session=True)
        while True:
            pid,s,u=os.wait4(p.pid,os.WNOHANG)
            if pid:break
            if time.monotonic()-wall>=limit:
                os.killpg(p.pid,9)
                pid,s,u=os.wait4(p.pid,0)
                break
            time.sleep(.02)
        p.returncode=os.waitstatus_to_exitcode(s)
    elapsed=time.monotonic()-wall
    raw=Path(str(stem)+'.stdout').read_text()
    try: result=json.loads(raw)
    except ValueError:
        try: result=json.loads(raw.strip().splitlines()[-1])
        except (ValueError,IndexError): result={}
    return dict(command=list(map(str,cmd)),start=t,end=stamp(),load=load,wall=elapsed,user=u.ru_utime,
        system=u.ru_stime,peak_rss_bytes=u.ru_maxrss,code=p.returncode,status=result.get('status'),
        reason=result.get('reason') or result.get('refusal'),failure=result.get('failure'),phases=result.get('phases'))

start=time.monotonic()
for item in schedule:
    i=item['row']
    r=frozen['functions'][i-1]
    assert r['function']==item['function'] and hashlib.sha256(r['property'].encode()).hexdigest()==item['property_sha256']
    d=out/('%02d-'%item['order']+r['function'])
    if (d/'done.json').exists():continue
    if item['order']>int(sys.argv[6]):break
    if time.monotonic()-start>24*3600:sys.exit('conservative wall stop')
    d.mkdir()
    runs={}
    for track in ['A','B'] if 'B1' in item['permitted_B'] else ['A']:
        now=time.monotonic()
        spec=d/(track+'.json')
        write(spec,contract(i,r,track))
        result=dict(preparation_machine_s=time.monotonic()-now)
        name=r['function']
        result['native']=run([build/'src/frontend/crust','verify','--function',name,'--contracts',spec,*inc,unit],d/(track+'.native'),3600)
        result['reference']=run([build/'src/contracts/crust-contracts','--source',unit,'--admit-function',name,
            '--contracts',spec,'--lean',lean,*inc],d/(track+'.reference'),7200)
        when=time.monotonic()
        runs[track]=result
        print(item['order'],track,name,*[str(result[k]['status']) for k in ('native','reference')],str(result['native']['reason'])[:110],flush=True)
        hold=any(result[k]['status']!='unsupported' or result[k]['failure'] in ('infrastructure','internal') for k in ('native','reference'))
        result['screen_machine_s']=time.monotonic()-when
        write(d/(track+'.run.json'),result)
        if hold:sys.exit('review outcome before continuing')
    write(d/'done.json',dict(**item,runs=list(runs)))
