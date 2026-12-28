"""Cross-check recorded attempts. No verification code or eligibility decisions."""
import gzip,json,csv,hashlib,time
from pathlib import Path
from collections import Counter
t=time.monotonic()
def read(p):return json.loads(Path(p).read_bytes())
def sha(b):return hashlib.sha256(b).hexdigest()
plan=read('../registration/plan.json')
rows=list(csv.DictReader(open('functions.csv')))
sites=list(csv.DictReader(open('sites.csv')))
assert len(rows)==37 and len(sites)==128
assert [int(x['id']) for x in rows]==sum(plan['schedule'].values(),[])
assert [int(x['id']) for x in rows if x['source_admitted']=='1']==[6,8,15,24,17,19]
assert Counter(x['operation'] for x in sites)=={'kl_malloc':31,'kl_realloc':4,'kl_free':93}
assert [int(x['id']) for x in sites if x['covered_under_A']=='1']==[2,3,4,7]
assert all(x['resource_check']=='not reached' and x['Track_A']=='refused' for x in rows)
assert sha(Path('preceding.sha256').read_bytes())=='7a6e9e3e6e8514c4f0a415841698aba4146560989e05f5537671e2709d06e25f'
for line in Path('preceding.sha256').read_text().splitlines():
 h,p=line.split('  ',1)
 assert sha(Path(p).read_bytes())==h
counts=Counter()
for p in Path('.').glob('*/**/*.stdout.gz'):
 meta=read(p.with_name(p.name.split('.')[0]+'.json'))
 assert sha(gzip.decompress(p.read_bytes()))==meta['stdout_sha256'] and meta['status']==0
 counts[p.name]+=1
for row in rows:
 folder=Path(row['evidence'])
 doc=read(folder/'source.json')
 unit=folder.parent/Path(row['file']).stem/doc['unit']
 assert sha(unit.read_bytes())==doc['unitDigest']
 assert doc['registered']==plan['original'][int(row['id'])-1]
 assert doc['registered']['claim_sha256']==row['claim_sha256']
 assert read(folder/'vc.json')==json.loads(gzip.decompress((folder/'lean.stdout.gz').read_bytes()))['vc']
for group in plan['schedule']:
 for when in ['before','after']:
  lines=Path(when+'-'+group+'.log').read_text().splitlines()
  assert len(lines)==348 and all(k.endswith(': OK') for k in lines)
assert len({r['source'] for r in rows if int(r['id'])>8})==33
assert len({r['sha256'] for r in plan['original']})==41
print(dict(counts),len(rows),'paired receipts checked',len(sites),'sites checked',time.monotonic()-t,'seconds')
