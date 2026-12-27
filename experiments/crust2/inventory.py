"""Re-ingest a reviewed configuration. No contract or verifier dependency."""
import csv
import hashlib
import json
from pathlib import Path
import subprocess
import sys
import time

import check
from check import require

ROOT = Path(__file__).resolve().parents[2]
REG = ROOT/'docs/production/resource-generality-proposal'
OLD = ROOT/'ci/evidence/resource-generality-2026-12-27/configuration'
def digest(b):
    return hashlib.sha256(b).hexdigest()

def save(path,value):
    path.write_text(json.dumps(value,sort_keys=True,indent=2)+'\n')

def pin(commit, path):
    raw = subprocess.check_output(['git','show',commit+':'+str(path.relative_to(ROOT))],cwd=ROOT)
    require(path.read_bytes()==raw, 'baseline drift',path)
    return json.loads(raw)

def visit(n):
    yield n
    for c in n['children']:
        if c:
            yield from visit(c)

def classify(tree, providers):
    effects=[]
    for n in visit(tree):
        k=n['kind']
        info=dict(node=n['id'],line=n['line'])
        if k=='CallExpr':
            name=n.get('callee')
            op=providers.get(n.get('target'))
            info.update(callee=name,arguments=[c['id'] for c in n['children'][1:]])
            if op:
                require(name==op['name'] and len(info['arguments'])==len(op['roles']), 'resource declaration')
                info.update(operation=op['op'],roles=op['roles'],status='unproved')
            else:
                info.update(operation='unknown-call',status='top')
        elif k in ('ForStmt','DoStmt'):
            info.update(operation='loop',status='top')
        elif k=='BinaryOperator' and n['op'] in ('&&','||'):
            info.update(operation='lazy',rhsWhen=n['op']=='&&',status='unproved')
        elif k=='CompoundAssignOperator' or (k=='BinaryOperator' and n['op']=='='):
            info.update(operation='write' if k=='BinaryOperator' else 'read-modify-write',status='unproved')
        elif n.get('cast')=='LValueToRValue':
            info.update(operation='read',status='unproved')
        elif k=='MemberExpr':
            info.update(operation='project',status='unproved')
        elif k=='UnaryOperator' and n['op'] in ('*','&'):
            info.update(operation='designate',status='unproved')
        elif k=='UnaryExprOrTypeTraitExpr' and n['trait']=='sizeof':
            info.update(operation='sizeof',status='unproved')
        elif k in ('DeclStmt','ParmVarDecl','VarDecl','CompoundStmt','FunctionDecl','ReturnStmt',
                    'ContinueStmt','BreakStmt','IfStmt','IntegerLiteral','ParenExpr','DeclRefExpr',
                    'ImplicitCastExpr','CStyleCastExpr','BinaryOperator'):
            continue
        elif k=='UnaryOperator' and n['op'] in ('-','+','~','!'):
            continue
        else:
            info.update(operation='unknown',status='top')
        effects.append(info)
    return effects

def run(plugin,out):
    require(not out.exists(),'use a new destination')
    out.mkdir(parents=True)
    schedule=pin('5abe63e',REG/'schedule.json')
    config=pin('fc1239d',OLD/'config.json')
    population=pin('5abe63e',REG/'population.json')
    rows=[r for r in schedule['proposed'] if r['file'].startswith('integrations/codec/miniz/')]
    require(len(rows)==8,'registration')
    report=[]
    sites=[]
    timings=[]
    def command(cmd):
        t=time.monotonic()
        result=subprocess.run(cmd,capture_output=True,timeout=600,check=True)
        timings.append(dict(argv=cmd,seconds=time.monotonic()-t,stdout_sha256=digest(result.stdout),
                            stderr=result.stderr.decode()))
        return result.stdout
    for unit in sorted({r['file'] for r in rows}):
        stem=Path(unit).stem
        cfg=config[unit]
        cmd=pin('fc1239d', OLD/(stem+'-syntax.run.json'))['command']
        path=Path(cmd[-2])
        root=path.parents[len(Path(unit).parts)-1]
        require(path==root/unit and cmd[-1]=='-fsyntax-only',unit)
        require(subprocess.check_output(['git','-C',root,'rev-parse','HEAD']).decode().strip()==population['pin'],root)
        data=path.read_bytes()
        require(digest(data)==population['files'][unit],unit)
        def snapshot():
            require(digest(Path(cmd[0]).read_bytes())==config['tools'][cmd[0]],'driver')
            deps=command(cmd[:-1]+['-M','-MT','unit']).decode().replace(chr(92)+'\n',' ').split()[1:]
            require({p:digest(Path(p).read_bytes()) for p in deps}==cfg['headers'],'dependency drift')
            return digest(command(cmd[:-1]+['-E']))
        pre=snapshot()
        target=command(cmd[:-2]+['-print-effective-triple']).decode().strip()
        defs=json.loads(command(cmd+['-Xclang','-load','-Xclang',str(plugin),
                                     '-Xclang','-plugin','-Xclang','typed-inventory']))
        ast=json.loads(command(cmd+['-Xclang','-ast-dump=json']))
        dump=command(cmd+['-Xclang','-fdump-record-layouts-complete','-Xclang','-fdump-record-layouts-simple']).decode()
        t=time.monotonic()
        types=check.abi_index(cmd)
        timings.append(dict(abi_parse_seconds=time.monotonic()-t))
        require(snapshot()==pre,'preprocessing drift')
        check.abi(defs['layouts'],types)
        decls=check.declarations(ast)
        check.layouts(dump,defs['layouts'],decls)
        save(out/(stem+'.unit.json'),dict(schema='crust2.unit.1',argv=cmd,headerDigests=cfg['headers'],
              source=unit,keel=population['pin'],preprocessed=pre,target=target,layouts=defs['layouts']))
        provider={}
        header=str(root/'include/keel/allocator.h')
        for rule in json.loads(Path(__file__).with_name('operations.json').read_text()):
            found=[key for key,v in decls.values() if key.startswith(header+':') and
                   v['kind']=='FunctionDecl' and v.get('name')==rule['name'] and v['type']['qualType']==rule['type']]
            require(len(found)==1,rule)
            provider[found[0]]=rule
        for r in (r for r in rows if r['file']==unit):
            t=time.monotonic()
            start=sum(map(len,data.splitlines(keepends=True)[:r['start']-1]))
            body=b'\n'.join(data.split(b'\n')[r['start']-1:r['end']])
            require(digest(body)==r['sha256'],r['id'])
            g,=[g for g in defs['definitions'] if g['tree']['begin']==start]
            tree=g['tree']
            require(tree['name']==r['function'] and tree['end']==start+len(body)-1, 'source identity')
            ref,=[n for n in ast['inner'] if n['kind']=='FunctionDecl' and n.get('name')==r['function']
                  and n.get('inner') and n['inner'][-1]['kind']=='CompoundStmt']
            count=check.verify(g,ref,decls,data)
            effects=classify(tree,provider)
            check.abi(tree,types)
            check.effects(ref,effects,decls,header,data)
            calls=[e for e in effects if 'roles' in e]
            require([[e['line'],e['callee'][3:]] for e in calls]==r['sites'],'site correspondence',r['id'])
            for e in calls:
                sites.append([r['id'],unit,e['line'],e['node'],e['callee'],' '.join(map(str,e['arguments'])), 'unproved'])
            filename=f"{r['id']:02d}.json"
            save(out/filename,dict(schema='crust2.function.1',unit=stem+'.unit.json',
                 unitDigest=digest((out/(stem+'.unit.json')).read_bytes()),registered=r,
                 graph=g,effects=effects,verification='not attempted'))
            report.append(dict(id=r['id'],function=r['function'],signature=tree['type']['spelling'],
                  nodes=count,blocks=len(g['edges']),sites=len(calls),top=sum(e['status']=='top' for e in effects),
                  edges=sum(map(len,g['edges'].values())),file=filename))
            timings.append(dict(id=r['id'],check_and_write_seconds=time.monotonic()-t))
    require(len(sites)==26,'site count')
    with (out/'sites.csv').open('w',newline='') as stream:
        w=csv.writer(stream,lineterminator='\n')
        w.writerow(['id','unit','line','node','operation','argument_nodes','proof'])
        w.writerows(sites)
    save(out/'index.json',report)
    save(out/'run.json',dict(plugin=digest(plugin.read_bytes()),driver=config['tools'][cmd[0]],events=timings))
    print(len(report),'definitions,',len(sites),'allocator occurrences. No verification.')

if __name__=='__main__':
    run(Path(sys.argv[1]).resolve(), Path(sys.argv[2]))
