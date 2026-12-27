from setup import *
from contract import prepare
import sys
pop=check()
config=read(A/'configuration/config.json')
for k,h in config['tools'].items():assert sha(k)==h
for f in pop['files']:
 for k,h in config[f]['headers'].items():assert sha(k)==h,k
sched=read(P/'schedule.json')
assert len(sched['order'])==43
for n,i in enumerate(sched['order'],1):
 if n>int(sys.argv[1]):break
 r=sched['proposed'][i-1]
 assert r['order']==n and r['id']==i
 assert '|'.join([r['category'],''.join(r['B']),r['claim']])==(P/'claims.txt').read_text().splitlines()[i-1]
 d=A/'attempts'/('%02d-%02d-%s'%(n,i,r['function']))
 if (d/'decisions.json').is_file():continue
 assert sha(K/r['file'])==pop['files'][r['file']]
 d.mkdir(parents=True)
 prepare(r,d)
 flags=['--contracts',d/'A.json',*config[r['file']]['flags']]
 unit=K/r['file']
 pair={}
 for route,cmd,limit in [('native',[X,'verify','--function',r['function'],*flags,unit],3600),
    ('reference',[C,'--source',unit,'--admit-function',r['function'],'--lean',L,*flags],7200)]:
  m=run(cmd,d/route,limit)
  raw=(d/(route+'.stdout')).read_text()
  try:res=json.loads(raw)
  except ValueError:res={}
  pair[route]=dict(code=m['code'],status=res.get('status'),failure=res.get('failure'),reason=res.get('reason'),timeout=m['timeout'])
 save(d/'decisions.json',pair)
 print(n,i,*[str(x['reason'])[:93] for x in pair.values()],flush=True)
 if any(x['code']!=2 or x['status']!='unsupported' or x['failure'] in ('infrastructure','internal') for x in pair.values()):
  sys.exit('review outcome before continuing')
check()
