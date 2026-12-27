from pathlib import Path
import os,json,hashlib,time,subprocess,resource,datetime
A=Path(__file__).resolve().parent
G=A.parent
P=Path('docs/production/resource-generality-proposal')
K=G/'replay-keel'
R=G/'release3/build'
H=Path('/opt/homebrew/Cellar')
U=H/'llvm/22.1.8/bin/clang'
sdk=Path('/Library/Developer/CommandLineTools/SDKs/MacOSX26.2.sdk')
L=Path.home()/'.local/share/crust/toolchains/lean-4.19.0-darwin_aarch64/bin/lean'
X=R/'src/frontend/crust'
C=R/'src/contracts/crust-contracts'
tip='5abe63e1c029b10e427ebd9a7f4259bf80ecdc97'
def sha(p):return hashlib.sha256(Path(p).read_bytes()).hexdigest()
def save(p,v):p.write_text(json.dumps(v,indent=2,sort_keys=True)+'\n')
def read(p):return json.loads(Path(p).read_bytes())
def git(p,*a):return subprocess.check_output(['git','-C',p,*a],text=True).strip()
def stamp():return datetime.datetime.now(datetime.timezone.utc).isoformat()
def run(cmd,root,limit):
 import signal
 cmd=list(map(str,cmd))
 wall=time.monotonic()
 t=stamp()
 with Path(str(root)+'.stdout').open('xb') as stdout,Path(str(root)+'.stderr').open('xb') as stderr:
  p=subprocess.Popen(cmd,stdout=stdout,stderr=stderr,start_new_session=True)
  timeout=False
  while True:
   pid,s,u=os.wait4(p.pid,os.WNOHANG)
   if pid:break
   if time.monotonic()-wall>=limit:
    timeout=True;os.killpg(p.pid,signal.SIGKILL);pid,s,u=os.wait4(p.pid,0);break
   time.sleep(.02)
  p.returncode=os.waitstatus_to_exitcode(s)
 v=dict(command=cmd,start=t,end=stamp(),code=p.returncode,timeout=timeout,wall=time.monotonic()-wall,cpu=u.ru_utime+u.ru_stime,peak_bytes=u.ru_maxrss)
 save(Path(str(root)+'.run.json'),v)
 return v
def check():
 assert git('.','rev-parse','HEAD')==tip and not git('.','diff','062251d','--','src','formal','ci','tests')
 pop=read(P/'population.json')
 assert git(K,'rev-parse','HEAD')==pop['pin'] and not git(K,'status','--porcelain')
 for f,h in pop['files'].items():assert sha(K/f)==h
 for line in (P/'review.sha256').read_text().splitlines():
  h,f=line.split('  ');assert sha(P/f)==h
 for line in Path('ci/evidence/growth-2026-12-27/release/artifacts.before.sha256').read_text().splitlines():
  h,f=line.split('  ');assert sha(R/f)==h
 return pop
if __name__=='__main__':
 pop=check()
 b=A/'configuration';b.mkdir()
 cfg={}
 for file in pop['files']:
  source=K/file
  inc=[K/'build/alloc_config/8',K/'include']
  defs=['KL_ALLOC_ALIGNMENT=8']
  extra=[]
  if '/tls/' in file:inc.append(K/'src')
  if '/codec/' in file:inc.append(K/'vendor/llhttp')
  inc.append(source.parent)
  if '/codec/' in file:
   inc.append(A/'miniz');defs=['MINIZ_NO_ARCHIVE_APIS','MINIZ_NO_STDIO','_FORTIFY_SOURCE=3',*defs];extra=['-U_FORTIFY_SOURCE','-fPIE']
  if '/http2/' in file:inc.append(H/'libnghttp2/1.71.0/include');defs.insert(0,'_DEFAULT_SOURCE')
  if '/mbedtls/' in file:inc += [H/'mbedtls/3.6.2/include',H/'mbedtls/3.6.2/library']
  if '/openssl/' in file:inc.append(H/'openssl@3/3.6.3/include')
  flags=[str(x) for path in inc for x in ('-I',path)]+[v for d in defs for v in ('-D',d)]
  cmd=[U,'--no-default-config','-isysroot',sdk,'-std=c11','-O2','-Wall','-Wextra','-Wpedantic','-Wshadow','-Wformat=2','-Werror','-fstack-protector-strong',*extra,*flags,source]
  key=b/source.stem
  pre=run(cmd+['-M','-MT','unit'],key,600)
  assert not pre['code'],file
  paths=Path(str(key)+'.stdout').read_text().replace(chr(92)+'\n',' ').split()[1:]
  deps={p:sha(p) for p in paths}
  syntax=run(cmd+['-fsyntax-only'],b/(source.stem+'-syntax'),600)
  cfg[file]=dict(flags=flags+['--system',str(sdk/'usr/include')],headers=deps,absent=[str(x) for x in inc if not x.exists()],syntax=syntax['code'])
  print(file,len(deps),syntax['code'],flush=True)
 cfg['tools']={str(p):sha(p) for p in [U,L,X,C,R/'src/kernel/crust-ir',R/'src/admission/libcrust-admission-audit.so',A/'miniz.zip',P/'schedule.json']}
 save(b/'config.json',cfg)
