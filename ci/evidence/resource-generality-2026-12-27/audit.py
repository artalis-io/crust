"""Recompute the resource exercise tables from preserved submissions and receipts only."""
from pathlib import Path
import collections,csv,hashlib,json,statistics,datetime
base=Path(__file__).resolve().parent
reg=base.parents[2]/'docs/production/resource-generality-proposal'
def read(p):return json.loads(p.read_bytes())
def sha(p):return hashlib.sha256(p.read_bytes()).hexdigest()
def save(p,v):p.write_text(json.dumps(v,indent=2,sort_keys=True)+'\n')
def rows(name,data):
 fields=(reg/name).read_text().strip().split(',')
 with (base/name).open('w',newline='') as f:
  w=csv.DictWriter(f,fieldnames=fields,lineterminator='\n')
  w.writeheader();w.writerows(data)
def refusal(reason):
 for text,kind in [('macro: _FORTIFY_SOURCE','fortify'),('macro: _DEFAULT_SOURCE','default_source'),
                   ('outside the native configured route','route'),('provider signature differs','signature'),
                   ('contract declaration binding failed','descriptor'),('unsupported scalar condition operands','guard'),
                   ('unsupported call effect','effect'),('expected plain automatic owner handle','handle')]:
  if text in reason:return kind
 raise ValueError(reason)
def timer():
 marks=[s.split('\t') for s in (base/'clock.tsv').read_text().splitlines()]
 times=collections.Counter()
 # Earliest recorded workspace time through the first formal task marker.
 times['setup']=(datetime.datetime.fromisoformat(marks[0][0])-datetime.datetime.fromisoformat('2026-12-27T10:40:37+00:00')).total_seconds()
 for (_,a,kind),(_,b,_) in zip(marks,marks[1:]): times[kind]+=float(b)-float(a)
 times['contract-preparation']+=times.pop('runner',0)
 times['revision']=0
 return {k:round(v,3) for k,v in times.items()}
for line in (reg/'review.sha256').read_text().splitlines():
 h,f=line.split('  ');assert sha(reg/f)==h
schedule=read(reg/'schedule.json')
pop=read(reg/'population.json')
config=base/'configuration/config.json'
conf=read(config)
prov=read(base/'bindings.json')['allocator']
review=(base/'review.txt').read_text().splitlines()
assert len(review)==43
machine=collections.Counter()
t=timer()
log=[dict(id='shared',setup_minutes=t['setup']/60,contract_minutes=t['contract-preparation']/60,binding_minutes=t['binding']/60,
          revision_minutes=0,diagnosis_minutes=t['diagnosis']/60,report_minutes=t.get('reporting',0)/60)]
premises=[];data=[];last='';sites=collections.Counter()
md=['# Per-definition results','','All entries are Track A submissions. Full claims and allowed extra premises are preserved in the linked intent files. Both commands for every row exited 2 with unsupported status. The two reason columns link to the raw route receipts. Related source requirements are observations from review, without assuming later gates were reached.','','| Order | ID | Definition | Native | Reference | Seconds N / R | Further requirements |','|---:|---:|---|---|---|---:|---|']
def subject(i):
 if i<=8:return 'miniz'
 if i<=24:return 'nghttp2'
 if i<=33:return 'mbedTLS'
 return 'OpenSSL'
for n,d in enumerate(sorted((base/'attempts').iterdir()),1):
 a=read(d/'intent.json');r=a['registered'];i=r['id'];f=r['file']
 assert i==schedule['order'][n-1] and r==schedule['proposed'][i-1] and r['order']==n
 assert a['registration']=='5abe63e1c029b10e427ebd9a7f4259bf80ecdc97' and not a['extra'] and a['track']=='A'
 assert r['claim_sha256']==hashlib.sha256((reg/'claims.txt').read_text().splitlines()[i-1].encode()).hexdigest()
 assert sha(d/'A.json')==a['contract_digest'] and sha(config)==a['config_digest']
 assert conf[f]['syntax']==0 and read(d/'A.json')[:-1]==prov and read(d/'A.json')[-1]['function']==r['function']
 assert any(p.endswith('/'+f) and h==pop['files'][f] for p,h in conf[f]['headers'].items())
 decision=read(d/'decisions.json')
 e=dict(id=i,order=n,adapter=subject(i),name=r['function'],role=a['role'],category=r['category'],body=r['sha256'],direct_sites=r['sites'],
        intent=str(d.relative_to(base)/'intent.json'),source_requirements=review[i-1],contract_machine_s=a['contract_machine_s'],binding_machine_s=a['binding_machine_s'])
 logrow=dict(id=i,order=n,claim_sha256=r['claim_sha256'],track='A',revision=0,attempt_status='paired submission',
    configuration_digest=sha(config),input_digest=pop['files'][f],contract_digest=a['contract_digest'],
    provider_ids='kl_malloc kl_free kl_realloc',provider_provenance='bindings.json external only',full_property='unproved',
    partial_claim='none',other_blockers=review[i-1],artifacts=str(d.relative_to(base)),revision_minutes=0)
 for k in ('setup','contract','binding','diagnosis','report'):logrow[k+'_minutes']='shared'
 for route in ['native','reference']:
  m=read(d/(route+'.run.json'));out=read(d/(route+'.stdout'))
  assert last<=m['start']<=m['end'];last=m['end']
  assert m['code']==2 and not m['timeout'] and out['status']=='unsupported' and out['reason']==decision[route]['reason']
  assert m['command'][-len(conf[f]['flags'])-(route=='native'):][:len(conf[f]['flags'])]==conf[f]['flags']
  assert r['function'] in m['command'] and any(x.endswith('/'+f) for x in m['command'])
  if route=='native':assert out['contracts_sha256']==a['contract_digest']
  e[route]=refusal(out['reason']);e[route+'_reason']=out['reason']
  e[route+'_alignment']=bool(out.get('alignment_binding'))
  for k,key in [('wall','wall_s'),('cpu','cpu_s'),('peak_bytes','peak_bytes')]:
   logrow[route+'_'+key]=e[route+'_'+key]=m[k]
   if k!='peak_bytes':machine[route+'_'+key]+=m[k]
  logrow[route+'_resource']='unreached'
 nr,rr=e['native'],e['reference']
 group='setup' if rr in ('fortify','default_source') else 'route' if nr=='route' else 'binding' if nr in ('descriptor','signature') else 'lowering'
 e['outcome']=group;e['track_A']=False;e['track_B']='not attempted';e['partial']=False
 e['stages']={'native_route':nr!='route','paired_form':rr not in ('fortify','default_source') and nr!='route',
     'paired_signature':group=='lowering','lowered':False,'resource_checked':False}
 logrow.update(form='admitted projection' if e['stages']['paired_form'] else 'native route refused' if nr=='route' else 'unknown',
    receiver='accepted' if group=='lowering' else 'unknown',
    signature='accepted' if group=='lowering' else 'refused' if group=='binding' else 'unknown',
    layout='bound projection only' if group=='lowering' else 'unknown',lowering='refused' if group=='lowering' else 'unreached',
    correspondence='unreached',outcome=group,first_refusal='N '+nr+' / R '+rr)
 for k in ['ownership','lifetime','extent','initialization','frame','failure','logical_bytes','allocation','sized_release']:
  logrow[k]='unproved' # No positive subclaim is inferred from rejection.
 # Allocation and release columns cover direct lexical sites. Transitive
 # requirements remain part of the full property, including helper calls.
 kinds={kind for _,kind in r['sites']}
 if not kinds.intersection({'malloc','realloc'}):logrow['allocation']='inapplicable'
 if 'free' not in kinds:logrow['sized_release']='inapplicable'
 if r['category']=='destroy' or i==11:logrow['failure']='inapplicable'
 if i not in (1,5,6,8,9,12,13,16,17,19,20,21,25,28,30,34,36,38,40):
  logrow['logical_bytes']='inapplicable'
 log.append(logrow)
 def premise(cls,claim,owner,obj,when,where,ref):
  premises.append(dict(id=i,track='A',revision=0,obligation_id=f'{i}-{len(premises)+1}',exact_claim=claim,
       owner=owner,argument_or_member=obj,trigger=when,scope=where,substitution=a['signature'],source_identity=r['sha256'],
       provider_identity=ref,evidence='registration domain only' if cls=='domain' else 'bindings.json and pinned allocator contract',
       production_discharge='not established',**{'class':cls}))
 for line,kind in r['sites']:
  sites[kind]+=1
  obj=f'{f}:{line}'
  def ext(msg):premise('external',msg,'allocator',obj,'on reached operation','allocator operation','kl_'+kind)
  premise('domain','Valid same-instance descriptor and applicable operations','caller',obj,'on use','access','Keel allocator')
  if kind=='free':
   ext('NULL is a no-op, otherwise consume the live allocation once')
  else:
   ext('On success provide fresh caller ownership on the same instance')
   ext('On success provide the requested usable extent')
   ext('On success meet alignment 8')
   ext('On failure return NULL without a new allocation')
   if kind=='realloc':
    ext('With NULL and old size zero apply acquisition semantics')
    ext('Live failure retains the old allocation and bytes')
    ext('Live success ends the previous lifetime even on address reuse')
    ext('R5 preserves min(old,new) bytes on live success')
 for arg in a['signature'].split('(',1)[1].rstrip(')').split(','):
  if '*' not in arg:continue
  for claim in ['Valid lifetime for required access','Configured type and alignment','Permission for required access','Initialization of bytes actually read','Required separation and non-interference']:
   premise('domain',claim,'caller',arg.strip(),'only if applicable on the reached arm','access','signed Track A domain')
 if i in (10,11,14):premise('domain','Client string extent equals first terminator index plus one','caller','active strings','when released','entry','client destructor domain')
 if i in (9,12,16,20):premise('domain','Each copied string length permits an added terminator','caller','lengths','on duplication','entry','string domain')
 if i in (12,19,20):premise('domain','Reachable bounded table with initialized active entries','caller','header table','on use','entry','table domain')
 if i in (21,22):
  premise('domain','HTTP status in 100..599','caller','status','submission','entry','response domain')
  premise('domain','Nonnegative representable stream ID','caller','stream_id','submission','entry','response domain')
 if i==21:premise('domain','First response with no existing response body','caller','stream','on found stream','entry','response domain')
 if i in (25,34):premise('domain','Absent buffer or live buffer at recorded capacity through 262144 including zero','caller','buf, cap','on entry','entry','buffer domain')
 data.append(e)
 md.append(f"| {n} | {i} | [`{r['function']}`]({e['intent']}) | [{nr}]({d.relative_to(base)}/native.stdout) | [{rr}]({d.relative_to(base)}/reference.stdout) | {e['native_wall_s']:.2f} / {e['reference_wall_s']:.2f} | {review[i-1]} |")
assert len(data)==43 and len({x['body'] for x in data})==41 and sum(sites.values())==128
def counts(ds):
 return {k:dict(collections.Counter(e[k] for e in ds)) for k in ('outcome','native','reference','role','adapter','category')}
distinct=list({e['body']:e for e in data}.values())
for x in data:
 for y in data:
  if x['body']==y['body']:assert (x['native'],x['reference'])==(y['native'],y['reference'])
summary=dict(definitions=counts(data),distinct=counts(distinct),machine=dict(machine),clock=t,sites=dict(sites),
    by_adapter={s:counts([x for x in data if x['adapter']==s]) for s in set(e['adapter'] for e in data)},
    leaf_rows=len(premises),alignments={k:sum(x[k+'_alignment'] for x in data) for k in ['native','reference']},
    elapsed_by_stage={k:sum(x[k] for x in data) for k in ['contract_machine_s','binding_machine_s']},
    registered_successes=0,additional_B=0,B_attempts=0,partial=0,verified_sites=0,
    paired={k:sum(x['stages'][k] for x in data) for k in data[0]['stages']})
del summary['distinct']['adapter'] # Identical bodies span adapters.
summary['by_action']={c:counts([x for x in data if x['category']==c])['outcome'] for c in summary['definitions']['category']}
summary['checklist']=dict(collections.Counter(p['class'] for p in premises))
with (base/'sites.csv').open('w',newline='') as stream:
 w=csv.writer(stream,lineterminator='\n')
 w.writerow(['id','file','body_sha256','site_ordinal','line','operation','checker','verified'])
 for e in data:
  for j,(ln,k) in enumerate(e['direct_sites'],1):
   w.writerow([e['id'],schedule['proposed'][e['id']-1]['file'],e['body'],j,ln,'kl_'+k,'unreached','no'])
rows('ledger.csv',log);rows('premises.csv',premises)
save(base/'results.json',data);save(base/'summary.json',summary)
(base/'ledger.md').write_text('\n'.join(md)+'\n')
print(json.dumps({k:v for k,v in summary.items() if k!='by_adapter'},indent=1))
