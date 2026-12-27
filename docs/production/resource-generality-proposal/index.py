"""Generate proposed identities, order, and review table. No attempts."""
from pathlib import Path
import collections,hashlib,json
base=Path(__file__).parent
population=json.loads((base/'population.json').read_text())
claims=(base/'claims.txt').read_text().splitlines()
rows=population['rows']
assert len(rows)==len(claims)==43
tickets=collections.defaultdict(list)
def sha(text):return hashlib.sha256(text.encode()).hexdigest()
for i,(r,s) in enumerate(zip(rows,claims),1):
    category,extra,claim=s.split('|')
    r.update(id=i,category=category,B=list(extra),claim=claim,claim_sha256=sha(s))
    tickets[r['file']].append(r)
# Round-robin across files. Within each, rotate purpose, then source order.
purposes=['resize','create','destroy','copy','install','cleanup','transfer']
order=[]
files=list(tickets)
while any(tickets.values()):
    for f in files:
        if not tickets[f]:continue
        pos=len(order)%len(purposes)
        choice=min(tickets[f],key=lambda r:((purposes.index(r['category'])-pos)%len(purposes),r['id']))
        tickets[f].remove(choice)
        order.append(choice['id'])
        choice['order']=len(order)
assert sorted(order)==list(range(1,44))
(base/'schedule.json').write_text(json.dumps(dict(order=order,proposed=rows),indent=2)+'\n')
lines=['# Proposed resource properties','',
       'Each definition uses the common obligations and row domains in [the protocol](README.md). B lists the only optional additional caller obligations. IDs follow manifest and source order. Attempt numbers give the proposed execution order.','']
for f in files:
    lines.extend(['## '+f.split('/')[-1],'','| ID | Attempt | Definition | B | Required result |','|---:|---:|---|---|---|'])
    for r in rows:
        if r['file']!=f:continue
        url='https://github.com/artalis-io/keel/blob/'+population['pin']+'/'+f+'#L'+str(r['start'])+'-L'+str(r['end'])
        lines.append('| {id} | {order} | [`{function}`]({url}) | {extras} | {claim} |'.format(**r,url=url,extras=', '.join(r['B'])))
    lines.append('')
(base/'properties.md').write_text('\n'.join(lines))
print(order)
print(collections.Counter(r['category'] for r in rows))
