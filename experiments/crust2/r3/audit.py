"""One clean snapshot replay including the R2 gate."""
from drive import *
from attacks import controls
import tempfile
from certify import inventories
from qualify import audit, pin_model, MODEL, LEAN

base=here.parent
r2=base/'r2'
out=Path(sys.argv[1]).resolve()
out.mkdir()
begin=time.monotonic()
def inputs():
    return {f.name:digest(f.read_bytes()) for f in here.iterdir() if f.suffix in ['.py','.lean','.sh']}
def pins():
    for path,commit in [(base,'f48b5d7'),(r2,'2d7cee4')]:
        manifest=subprocess.check_output(['git','show',commit+':experiments/crust2/'+
            ('r2/' if path==r2 else '')+'manifest.sha256'])
        require((path/'manifest.sha256').read_bytes()==manifest)
        subprocess.run(['shasum','-c','manifest.sha256'],cwd=path,check=True,stdout=subprocess.DEVNULL)
    return pin_model()

summary=dict(inputs=inputs(),model=pins(),seconds={})
require((here/'Packets.lean').read_text()==inventories())
def stage(name,start):
    now=time.monotonic()
    summary['seconds'][name]=now-start
    print(name,now-start,flush=True)
    return now

subprocess.run(['sh',r2/'test.sh',out/'r2'],check=True)
for path in (out/'r2').iterdir():
    if path.name!='qualification.json':
        require(path.read_bytes()==(r2/'evidence'/path.name).read_bytes(),path)
start=stage('full R2 and source',begin)
with tempfile.TemporaryDirectory() as tmp:
    work=Path(tmp)
    os.environ['LEAN_PATH']=str(work)+':'+str(MODEL)
    summary['previous']=audit(work,work,os.environ)
    require((work/'statements.txt').read_bytes()==(r2/'evidence/statements.txt').read_bytes())
    start=stage('rebuild dependencies',start)
    names=[]
    for mod in ['Flow','Cases','Paths','Coverage','Packets','Controls','Handoff','Reference']:
        path=here/(mod+'.lean')
        raw=path.read_text()
        require(not re.search(r'\b(sorry|axiom|admit|native_decide|unsafe)\b',raw),mod)
        subprocess.run([LEAN,'-s','65536','-o',work/(mod+'.olean'),path.name],cwd=here,check=True)
        names+=['Crust2.Flow.'+s for s in re.findall(r'^theorem (\w+)',raw,re.M)]
        start=stage(mod,start)
    script=work/'Report.lean'
    script.write_text('import Controls\nimport Handoff\nimport Reference\n'+''.join(
        f'#check {n}\n#print axioms {n}\n' for n in names))
    log=subprocess.check_output([LEAN,script],text=True)
    (out/'statements.txt').write_text(log)
    require(log.count('axiom')==len(names))
    deps=set()
    for block in re.findall(r'depends on axioms: \[(.*?)\]',log,re.S):
        deps.update(item.strip() for item in block.split(','))
    require(deps<={'propext','Quot.sound'},deps)
    summary.update(statements=len(names),axioms=sorted(deps))
    start=stage('audit',start)
    run(work,out)
    summary["semantic_refusals"]=controls()
    require(summary['inputs']==inputs() and summary['model']==pins(),'drift')
    stage('paired execution and pins',start)
summary['seconds']['wall']=time.monotonic()-begin
save(out/'summary.json',summary)
print(summary)
