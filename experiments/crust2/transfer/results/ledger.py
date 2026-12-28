"""Summarize preserved receipts without rerunning or extending verification."""
import json, csv, gzip, hashlib, collections as co
from pathlib import Path
from statistics import median
base=Path('../../')
def load(p):return json.loads(Path(p).read_bytes())
def sha(x):return hashlib.sha256(x).hexdigest()
def save(p,v):Path(p).write_text(json.dumps(v,indent=2,sort_keys=True)+'\n')
def table(p,rows):
    with open(p,'w') as f:
        writer=csv.DictWriter(f,fieldnames=rows[0].keys())
        writer.writeheader();writer.writerows(rows)
plan=load('../registration/plan.json')
hist=load(base/'r4/results/evidence/inventory.json')['rows']
rows=[];sites=[];effects=[];headers=[];groups={};by_kind=co.Counter()
for phase,order in plan['schedule'].items():
    assert [int(line.split()[-1]) for line in Path(phase+'.log').read_text().splitlines() if ' start ' in line]==order
    for i in order:
        d=Path(phase)/f'{i:02}'
        item=load(d/'outcome.json');reg=item['registered']
        assert reg==plan['original'][i-1] and item['agreement'] and item['blocked']
        source=load(d/'source.json')
        packet=load(d/'vc.json')
        assert packet['registered']==reg==source['registered'] and packet['discharged']==[]
        raw=gzip.decompress((d/'lean.stdout.gz').read_bytes())
        lean=load(d/'lean.json')
        assert lean['status']==0 and sha(raw)==lean['stdout_sha256']
        reply=json.loads(raw)
        assert reply['vc']==packet and reply['reference']=={'blocked':item['blocked']}
        assert all(next(y for y in packet['conditions'] if y['id']==x)['status']=='blocked' for x in item['blocked'])
        kinds=co.Counter();bad=[]
        for x in packet['conditions']:
            if x['status']!='blocked':continue
            ef=x['effect'];call=ef.get('callee')
            desc=call or x['kind']+(' '+x['op'] if x['op'] else '')
            effects.append(dict(id=i,node=x['id'],line=ef['line'],operation=ef['operation'],detail=desc))
            kinds[ef['operation']]+=1;bad.append(desc)
        assert len(bad)==len(item['blocked'])
        problems=[k for k,v in item['stages'].items() if v]
        reasons=' | '.join(k+' '+item['stages'][k]['reason'] for k in problems)
        assert item['admitted']==(not problems)
        t=load(d/'timing.json')
        rows.append(dict(id=i,cohort=phase,file=reg['file'],function=reg['function'],category=reg['category'],
            source=reg['sha256'],claim=reg['claim'],claim_sha256=reg['claim_sha256'],sites=len(reg['sites']),
            Track_A='refused',eligible_B=' '.join(reg['B']),Track_B='no applicable remedy',partial=0,
            source_admitted=int(item['admitted']),primary='effect' if not problems else 'correspondence',
            issues=','.join(problems),reasons=reasons,nodes=item['conditions'],packet_entries=item['entries'],
            valid_entries=item['entries'] if item['admitted'] else 0,paired=1,unknown_call=kinds['unknown-call'],
            unsupported=kinds['unknown'],loops=kinds['loop'],effect_detail=' | '.join(dict.fromkeys(bad)),
            resource_check='not reached',discharged=0,contract_bytes=0,new_provider_bytes=0,revisions=0,
            python_emit_ns=item['generate_ns'],python_scan_ns=item['scan_ns'],lean_emit_ns=item['lean_emit_ns'],
            lean_decision_ns=item['lean_decision_ns'],lean_process_s=lean['seconds'],shared_unit_s=t['shared_unit_s'],
            row_machine_s=t['attempt_s'],evidence=str(d)))
        groups[i]=item
for i,reg in enumerate(plan['original'],1):
    if i<=8:
        assert hist[i-1]['registration']==reg
    if i in groups:
        effects_i=groups[i]['effects']
        observed=[(x['line'],x['callee'][3:],x['node'],x['operation']) for x in effects_i if (x.get('callee') or '').startswith('kl_') and x.get('callee') in ('kl_free','kl_malloc','kl_realloc','kl_calloc')]
    else:
        observed=[(x['line'],x['operation'][3:],x['node'],x['operation']) for x in hist[i-1]['sites']]
    assert [[v[0],v[1]] for v in observed]==reg['sites'],(i,observed)
    for line,op,node,role in observed:
        ok=i in [2,3,4,7]
        sites.append(dict(id=i,file=reg['file'],function=reg['function'],line=line,operation='kl_'+op,node=node,
            frozen_role=role,covered_under_A=int(ok),status='conditional Track A' if ok else 'unproved',
            evidence=next((x['evidence']+'/outcome.json' for x in rows if x['id']==i),'../../r4/results/evidence/inventory.json')))
assert len(rows)==37 and len(sites)==128
table('functions.csv',rows);table('sites.csv',sites);table('effects.csv',effects)
def stats(a):
    s={key:sum(x[key] for x in a) for key in ['sites','nodes','packet_entries','valid_entries','source_admitted','paired','unknown_call','unsupported','loops','shared_unit_s','row_machine_s','lean_process_s','python_emit_ns','python_scan_ns','lean_emit_ns','lean_decision_ns']}
    s.update(definitions=len(a),bodies=len(set(x['source'] for x in a)),by_gate=co.Counter(k for x in a for k in x['issues'].split(',') if k),
             affected={k:sum(bool(x[k]) for x in a) for k in ['unknown_call','unsupported','loops']},
             admitted=[x['id'] for x in a if x['source_admitted']],admitted_nodes=sum(x['nodes'] for x in a if x['source_admitted']),
             admitted_sites=sum(x['sites'] for x in a if x['source_admitted']),median_attempt_s=median(x['row_machine_s'] for x in a),
             builtin_rows=sum('__builtin_' in x['effect_detail'] for x in a))
    return s
totals={k:stats([x for x in rows if lo<=x['id']<=hi]) for k,lo,hi in
        [('completion',1,8),('independent',9,43),('nghttp2',9,24),('mbedTLS',25,33),('OpenSSL',34,43),('all_new',1,43)]}
totals.update({k:stats([x for x in rows if x['cohort']==k]) for k in ['open','sealed']})
save('totals.json',totals)
for key,x in totals.items():print(key,x['definitions'],x['bodies'],x['sites'],x['source_admitted'],x['packet_entries'],x['valid_entries'])
print(totals['independent'])
