"""Screen the frozen CRust tree and its tracked compressed evidence for prior targets."""
import json,re,subprocess,sys,tarfile,zipfile,gzip,lzma
from pathlib import Path
tip='062251db4b29dd555f057933ce3be1b9dcee2ba7'
def git(*a):return subprocess.check_output(['git',*a])
assert git('rev-parse','HEAD').decode().strip()==tip
data=json.loads(Path(sys.argv[1]).read_text())
names=sorted({r['function'] for r in data['rows']})
files=[Path(p).name for p in data['files']]
pattern=re.compile(rb'\b(?:'+b'|'.join(re.escape(s.encode()) for s in names+files)+rb')\b')
hits={}
def scan(path,blob):
 for match in set(pattern.findall(blob)):
  hits.setdefault(match.decode(),[]).append(str(path))
archives=0
paths=git('ls-files','-z').decode().split('\0')[:-1]
for p in paths:
 f=Path(p)
 if f.suffix not in ('.gz','.xz','.tgz','.zip'):scan(p,f.read_bytes());continue
 archives+=1
 if tarfile.is_tarfile(f):
  with tarfile.open(f) as t:
   for m in t:
    if m.isfile():scan(p+'/'+m.name,m.name.encode()+b'\n'+t.extractfile(m).read())
 elif zipfile.is_zipfile(f):
  with zipfile.ZipFile(f) as z:
   for n in z.namelist():scan(p+'/'+n,n.encode()+b'\n'+z.read(n))
 else:scan(p,(lzma if f.suffix=='.xz' else gzip).open(f).read())
history=git('log',tip,'--format=%H','-G','|'.join(re.escape(s) for s in files),'--','tests','docs','ci').decode().splitlines()
print(json.dumps(dict(tip=tip,tracked=len(paths),archives=archives,files=files,names=names,matches=hits,history=history),indent=2,sort_keys=True))
