"""Development-only input gate. Recheck the accepted R1 inputs from configured C."""
import json
from pathlib import Path
import subprocess
import sys
import time

HERE = Path(__file__).resolve().parent
BASE = HERE.parent
sys.path.insert(0,str(BASE))
import check
import inventory as r1
from check import require

R1='f48b5d779596b69a82298ed8554a620c9b104508'
# Population selection is external to rule generation. Do not select the holdout TU.
DEVELOPMENT = sorted({1,2,3,4,5})


def anchor(path):
    return r1.pin(R1,path)


def checked_inputs(work,log):
    def execute(args):
        start=time.monotonic()
        result=subprocess.run(args,capture_output=True,check=True,timeout=600)
        log.append(dict(argv=list(map(str,args)),seconds=time.monotonic()-start,
                        digest=r1.digest(result.stdout),stderr=result.stderr.decode()))
        return result.stdout
    for f in ('check.py','inventory.py','extract.cpp','build.sh','operations.json'):
        require(subprocess.check_output(['git','show',R1+':experiments/crust2/'+f],
                cwd=r1.ROOT)==(BASE/f).read_bytes(),'R1 changed',f)
    plugin=work/'inventory.so'
    execute(['sh',BASE/'build.sh',plugin])
    reg=r1.pin('5abe63e',r1.REG/'schedule.json')['proposed']
    rows=[reg[i-1] for i in DEVELOPMENT]
    config=r1.pin('fc1239d',r1.OLD/'config.json')
    for unit in sorted({r['file'] for r in rows}):
        stem=Path(unit).stem
        meta=BASE/'evidence'/(stem+'.unit.json')
        packet=anchor(meta)
        cmd=r1.pin('fc1239d',r1.OLD/(stem+'-syntax.run.json'))['command']
        cfg=config[unit]
        require(packet['argv']==cmd and packet['headerDigests']==cfg['headers'],'configuration')
        path=Path(cmd[-2])
        root=path.parents[len(Path(unit).parts)-1]
        require(path==root/unit and subprocess.check_output(['git','-C',root,'rev-parse','HEAD']).decode().strip()==packet['keel'],'Keel identity')
        def check_files():
            require(r1.digest(Path(cmd[0]).read_bytes())==config['tools'][cmd[0]],'driver')
            deps=execute(cmd[:-1]+['-M','-MT','unit']).decode().replace(chr(92)+'\n',' ').split()[1:]
            require({p:r1.digest(Path(p).read_bytes()) for p in deps}==cfg['headers'],'dependencies')
            require(r1.digest(execute(cmd[:-1]+['-E']))==packet['preprocessed'],'expanded program')
        check_files()
        data=path.read_bytes()
        ast=json.loads(execute(cmd+['-Xclang','-ast-dump=json']))
        dump=execute(cmd+['-Xclang','-fdump-record-layouts-complete','-Xclang','-fdump-record-layouts-simple']).decode()
        native=json.loads(execute(cmd+['-Xclang','-load','-Xclang',str(plugin),
                                       '-Xclang','-plugin','-Xclang','typed-inventory']))
        table=check.declarations(ast)
        abi=check.abi_index(cmd)
        require(native['layouts']==packet['layouts'],'layout drift')
        check.layouts(dump,packet['layouts'],table)
        check.abi(packet['layouts'],abi)
        check_files()
        for row in (r for r in rows if r['file']==unit):
            i=row['id']
            doc=anchor(BASE/'evidence'/f'{i:02}.json')
            check.binding(doc,row,meta.read_bytes(),cmd,cfg['headers'])
            tree=doc['graph']['tree']
            require(r1.digest(data[tree['begin']:tree['end']+1])==row['sha256'],'definition')
            graph,=[g for g in native['definitions'] if g['tree']['begin']==tree['begin']]
            require(graph==doc['graph'],'plugin disagreement')
            ref,=[n for n in ast['inner'] if n['kind']=='FunctionDecl' and n.get('name')==row['function']
                  and n.get('inner') and n['inner'][-1]['kind']=='CompoundStmt']
            check.verify(graph,ref,table,data)
            check.abi(tree,abi)
            check.effects(ref,doc['effects'],table,str(root/'include/keel/allocator.h'),data)
            yield doc
