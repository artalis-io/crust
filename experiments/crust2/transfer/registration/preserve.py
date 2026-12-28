"""Preserve bytes from signed inventories. No rebuilt artifacts and no change of runtime paths."""
from pathlib import Path
import subprocess as sp,sys,hashlib,shutil,json
pin='79e1918f40f0a44d25f536360d70ed49ceb1fdb8'
freeze='experiments/crust2/r4/freeze/'
dest=Path.home()/'.local/share/crust/archives'/pin
create=sys.argv[1:] == ['create']
def sha(p):
    with p.open('rb') as f:return hashlib.file_digest(f,'sha256').hexdigest()
if create:dest.mkdir(parents=True,mode=0o700,exist_ok=True)
items=[]
for name in ['tree','runtime','configured']:
    fn=name+'.sha256'
    raw=sp.check_output(['git','show',pin+':'+freeze+fn])
    if create and not (dest/fn).exists():(dest/fn).write_bytes(raw)
    if raw!=(dest/fn).read_bytes():raise ValueError(fn)
    for row in raw.decode().splitlines():
        h,path=row.split('  ',1)
        p=Path(path)
        q=dest/('absolute' if p.is_absolute() else 'repository')/path.lstrip('/')
        if create:
            if sha(p)!=h:raise ValueError(path)
            q.parent.mkdir(parents=True,exist_ok=True)
            if not q.exists():shutil.copyfile(p,q);q.chmod(p.stat().st_mode & 0o777)
        if sha(q)!=h:raise ValueError(q)
        items.append(dict(original=path,stored=str(q.relative_to(dest)),sha256=h,bytes=q.stat().st_size))
if len(items)!=348:raise ValueError(len(items))
record=dict(freeze=pin,archive=str(dest),entries=items)
if create:(dest/'inventory.json').write_text(json.dumps(record,indent=2)+'\n')
if json.loads((dest/'inventory.json').read_text())!=record:raise ValueError('inventory')
print(dest,len(items),sum(x['bytes'] for x in items),sha(dest/'inventory.json'))
