"""Rebuild the WS refusal ledger from retained inputs and raw outputs, without running a verifier."""
from pathlib import Path
import collections,hashlib,itertools,json,math,re,statistics

here=Path(__file__).resolve().parent
repo=here.parents[2]
reg=repo/'tests/ownership_adoption/websocket-server'
read=lambda p:json.loads(p.read_bytes())
pop=read(reg/'registration.json')['functions']
order=read(reg/'schedule.json')
assert len(order)==len(pop)==33 and sorted(x['row'] for x in order)==list(range(1,34))
notes={int(i):(tags.split(),text) for i,tags,text in
       (line.split('\t') for line in (here/'review.tsv').read_text().splitlines())}
routes=('native','reference')
premises={
 'B1':'Caller loan and stable record identity, shared for readers and exclusive for mutation',
 'B2':'Live stable descriptor, operations and context',
 'B3':'Nullable unique live child at recorded extent under that descriptor',
 'B4':'Initialized length and capacity, ordered and initialized logical prefix',
 'B5':'Readable initialized supplied payload on actual nonempty read arms',
 'B6':'Payload separation from record and child on those arms',
 'B7':'No interfering payload writes during that loan'}
def why(s):
    m=re.search(r'CR\d+: ([^\n]+)',s)
    return m[1] if m else s

def blocker(s):
    for text,key in [('no allocator-instance','route'),('unsupported result or outgoing','shared result'),
        ('unsupported outgoing owner','void frame'),('contract declaration binding failed','binding'),
        ('array declarator','array audit'),('adjusted or variably modified','adjusted parameter'),('provider signature differs','signature'),
        ('provider formal ','formal use'),('unsupported scalar comparison operand','comparison'),
        ('unsupported scalar initializer','scalar initializer'),('unsupported size_t local initializer','size initializer'),
        ('unsupported call effect','call')]:
        if s.startswith(text):return key
    raise ValueError(s)

def gates(key,i):
    # The signature checks precede canonical receiver binding. Count only evidenced passes.
    body=key in ('call','comparison','scalar initializer','size initializer')
    form=body or key in ('formal use','signature')
    return dict(form=form,receiver=None if i in (5,15,31) else body,signature=body,
        layout=None if i in (5,15,31) else body,lowering=False,resource='not reached')

def metric(values):
    return dict(total=sum(values),median=statistics.median(values),p90=sorted(values)[math.ceil(len(values)*.9)-1])

rows=[]
timeline=[]
for item in order:
    i=item['row']
    r=pop[i-1]
    d=here/'attempts'/('%02d-'%item['order']+r['function'])
    assert hashlib.sha256(r['property'].encode()).hexdigest()==item['property_sha256']
    assert read(d/'done.json')==dict(**item,runs=['A','B'] if 'B1' in item['permitted_B'] else ['A'])
    tags,note=notes[i]
    out=dict(**item,property=r['property'],source_lines=r['lines'],review=r['review'],
        additional=[],analysis=note,source_features=tags,attempts={},classification='X-cap',
        A_verified=False,B_verified=False,partial=False,meaningful=False,trivial=False,verified_premises=[],
        provider_receipts=[],allocator_declarations='Reused assumed acquire, release and R5 resize from scalar-fields-2026-12-22/begun.contract.json. No accepted dependency.',
        A_basis='Registration property, source review, common access and safety obligations in README. See A.json for submitted subset.',
        evidence=str(d.relative_to(here)))
    for p in item['permitted_B']:
        status='offered in live-arm direct projection'
        if i==18:status='descriptor stability has no additional standalone encoding beyond A'
        if p in ('B5','B6','B7'):
            status='unexpressed behind unsupported leading argument' if i in (10,14) else 'region clause offered; required null and empty arms remain open'
        out['additional'].append(dict(id=p,obligation=premises[p],status=status,
           provenance='registered caller profile, not a production proof',discharged=False))
    for t in read(d/'done.json')['runs']:
        data=read(d/(t+'.run.json'))
        spec=d/(t+'.json')
        assert read(spec)[:-1]==read(repo/'ci/evidence/scalar-fields-2026-12-22/begun.contract.json')[:3]
        assert read(spec)[-1]['function']==r['function']
        q=dict(contract_bytes=spec.stat().st_size,contract_sha256=hashlib.sha256(spec.read_bytes()).hexdigest(),
               prepare_machine_s=data['preparation_machine_s'],diagnosis_screen_s=data['screen_machine_s'])
        for route in routes:
            call=data[route]
            raw=(d/f'{t}.{route}.stdout').read_text()
            try:reply=json.loads(raw)
            except ValueError:reply=json.loads(raw.strip().splitlines()[-1])
            assert call['status']==reply['status']=='unsupported' and call['code']==2
            assert call['reason']==(reply.get('reason') or reply.get('refusal'))
            assert call['start']>= '2026-12-24T18:13:37' and (not timeline or timeline[-1]['end']<=call['start'])
            timeline.append(call)
            why1=why(call['reason'])
            cause=blocker(why1)
            q[route]=dict(**{k:call[k] for k in ('reason','start','end','wall','user','system','peak_rss_bytes','code','status')},
                first=why1,cause=cause,gates=gates(cause,i))
        q['same_first']=q['native']['first']==q['reference']['first']
        q['joint']=q['native']['gates']
        assert q['joint']==q['reference']['gates']
        out['attempts'][t]=q
    out['B_evidence']='revision' if 'B' in out['attempts'] else 'reuse A only'
    last=out['attempts'].get('B',out['attempts']['A'])
    out['furthest']=last['joint']
    out['blocker']=last['native']['cause']
    out['machine_wall_s']=sum(q[k]['wall'] for q in out['attempts'].values() for k in routes)
    rows.append(out)
assert len(timeline)==88
def group(rs):
    return dict(n=len(rs),revisions=sum('B' in r['attempts'] for r in rs),
        A_form=sum(r['attempts']['A']['joint']['form'] for r in rs),
        best={k:sum(r['furthest'][k] is True for r in rs) for k in ('form','receiver','signature','layout','lowering')},
        verified_A=0,verified_B=0,union=0,partial=0,resource_accepted=0,
        blockers=collections.Counter(r['blocker'] for r in rs),
        machine=metric([r['machine_wall_s'] for r in rs]))
variants=[x for r in rows for x in r['attempts'].values()]
summary=dict(population=group(rows),attempted=group(rows),
    categories={k:group([r for r in rows if r['category']==k]) for k in 'ROSBI'},
    revisions=group([r for r in rows if 'B' in r['attempts']]),
    start=timeline[0]['start'],end=timeline[-1]['end'],same_first=sum(q['same_first'] for q in variants),
    A_causes=collections.Counter(r['attempts']['A']['native']['cause'] for r in rows),
    B_additions=collections.Counter(x['id'] for r in rows for x in r['additional']),
    features=collections.Counter(k for r in rows for k in r['source_features']),
    routes={k:{m:metric([q[k][m] for q in variants]) for m in ['wall','user','system']} for k in routes},
    peak=max(c['peak_rss_bytes'] for c in timeline),
    contract_bytes=metric([q['contract_bytes'] for q in variants]),
    machine_prepare=sum(q['prepare_machine_s'] for q in variants),machine_screen=sum(q['diagnosis_screen_s'] for q in variants))
for k in ('bytes','nullable','calls','drain','loop','callback','wide','read','ownership'):
    match=[r for r in rows if k in r['source_features']]
    print(k,len(match),'calls',sum('calls' in r['source_features'] for r in match),'rows',[r['row'] for r in match])
for f,data in [('results',rows),('summary',summary)]:
    (here/(f+'.json')).write_text(json.dumps(data,indent=2,ensure_ascii=False)+'\n')

# Shared active work is allocated, never represented as individual stopwatch observations.
# Separate the general registration and final write-up from row preparation and review.
for r in rows:
    n=len(r['attempts'])
    r['engineering_seconds_estimate']=dict(preparation=55*n/44,diagnosis=27/33+60*n/44)
    r['B_projection']=r['attempts'].get('B',r['attempts']['A'])['joint']
    r['first_route_agreement']={t:q['same_first'] for t,q in r['attempts'].items()}
    assert all(not q['joint']['lowering'] for q in r['attempts'].values())
(here/'results.json').write_text(json.dumps(rows,indent=2,ensure_ascii=False)+'\n')
table=['# WebSocket attempt ledger','',
       'Every row ended X-cap on both tracks. No graph, checker verdict, full or partial verification, trivial verification or verified premise set was produced. A dash in B means reuse of A. Times sum all distinct attempts in seconds. The function links to the unabridged evidence. Row numbers identify the unchanged [registered properties](../../../tests/ownership_adoption/websocket-server/properties.md).',
       '', 'Order | Row | Function | Class | A refusal | B refusal | Native | Reference | B classes allowed',
       '---:|---:|---|---|---|---|---:|---:|---']
for r in rows:
    a=r['attempts']
    times=[sum(q[k]['wall'] for q in a.values()) for k in routes]
    table.append(f"{r['order']} | {r['row']} | [{r['function']}]({r['evidence']}/) | {r['category']} | {a['A']['native']['cause']} | {r['blocker'] if 'B' in a else '—'} | {times[0]:.3f} | {times[1]:.3f} | {', '.join(r['permitted_B']) or '—'}")
table+=['','The [full ledger](results.json) includes exact first and full reasons, both route measurements, source lines, gate evidence, permitted versus offered premises, diagnostics and effort estimates. See the [analysis](../../../docs/production/websocket-generality-results.md) for the diagnostic convention and limitations.']
(here/'ledger.md').write_text('\n'.join(table)+'\n')
