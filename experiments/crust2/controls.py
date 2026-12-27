"""Mutation checks against a separate compiler parse. No verification or holdout adoption."""
from copy import deepcopy
import json
from pathlib import Path
import subprocess
import sys
import tempfile
import check
import inventory


def main(plugin, out):
    graphs=[json.loads(path.read_bytes()) for path in sorted(out.glob('0?.json'))]
    units={}
    schedule=inventory.pin('5abe63e',inventory.REG/'schedule.json')['proposed']
    configs=inventory.pin('fc1239d',inventory.OLD/'config.json')
    check.require(len(graphs)==8,'incomplete sample')
    passed=[]
    def refuses(label, action):
        try:
            action()
        except (ValueError, KeyError, IndexError):
            passed.append(label)
            return
        raise RuntimeError('missed corruption '+label)

    for path in sorted(out.glob('*.unit.json')):
        packet=json.loads(path.read_bytes())
        stem=Path(packet['source']).stem
        check.require(packet['source'] in configs and path.name==stem+'.unit.json','unit')
        cmd=inventory.pin('fc1239d',inventory.OLD/(stem+'-syntax.run.json'))['command']
        check.require(packet['argv']==cmd and inventory.digest(Path(cmd[0]).read_bytes())==
                      configs['tools'][cmd[0]],'untrusted invocation')
        src=Path(cmd[-2])
        root=src.parents[len(Path(packet['source']).parts)-1]
        tree=json.loads(subprocess.check_output(cmd+['-Xclang','-ast-dump=json']))
        dump=subprocess.check_output(cmd+['-Xclang','-fdump-record-layouts-complete',
                                          '-Xclang','-fdump-record-layouts-simple']).decode()
        table=check.declarations(tree)
        types=check.abi_index(cmd)
        check.layouts(dump,packet['layouts'],table)
        check.abi(packet['layouts'],types)
        for label in ('offsetBits','decl'):
            bad=deepcopy(packet['layouts'])
            field=next(r['fields'][0] for r in bad.values() if r['fields'])
            field[label]=None
            refuses(path.stem+'/'+label, lambda:check.layouts(dump,bad,table))
        units[path.name]=(src.read_bytes(),tree,table,types,str(root/'include/keel/allocator.h'))

    for pos,packet in enumerate(graphs):
        original_row=schedule[pos]
        raw=(out/packet['unit']).read_bytes()
        stem=Path(original_row['file']).stem
        expected=inventory.pin('fc1239d',inventory.OLD/(stem+'-syntax.run.json'))['command']
        def bound(p,u):
            check.binding(p,original_row,u,expected,configs[original_row['file']]['headers'])
        bound(packet,raw)
        altered=deepcopy(packet)
        altered['registered']['claim']='true'
        refuses(str(pos+1)+'/claim substitution',lambda:bound(altered,raw))
        altered=deepcopy(packet)
        change=json.loads(raw)
        change['argv'].remove('-U_FORTIFY_SOURCE')
        forged=json.dumps(change).encode()
        altered['unitDigest']=inventory.digest(forged)
        refuses(str(pos+1)+'/coordinated configuration change',lambda:bound(altered,forged))
        source,ast,decls,types,header=units[packet['unit']]
        original=packet['graph']
        root,=[n for n in ast['inner'] if n['kind']=='FunctionDecl' and
              n.get('name')==packet['registered']['function'] and n['inner'][-1]['kind']=='CompoundStmt']
        def validate(g,e):
            check.verify(g,root,decls,source)
            check.abi(g['tree'],types)
            check.effects(root,e,decls,header,source)
        validate(original,packet['effects'])
        def mutate(label,change):
            g,e=deepcopy((original,packet['effects']))
            nodes=list(inventory.visit(g['tree']))
            change(g,e,nodes)
            refuses(str(packet['registered']['id'])+'/'+label,lambda:validate(g,e))
        mutate('entry',lambda g,e,n:g.update(entry=-1))
        mutate('lost edge',lambda g,e,n:g['edges'].pop(str(g['entry'])))
        mutate('lost statement',lambda g,e,n:n[0]['children'][-1]['children'].pop())
        mutate('formal width',lambda g,e,n:n[1]['type'].update(bits=1))
        mutate('result',lambda g,e,n:n[0]['result'].update(spelling='invalid'))
        mutate('call identity',lambda g,e,n:next(x for x in n if 'target' in x).update(target='wrong'))
        mutate('arguments',lambda g,e,n:next(x for x in e if 'roles' in x)['arguments'].reverse())
        mutate('lost operation',lambda g,e,n:e.pop())
        mutate('wrong role',lambda g,e,n:next(x for x in e if 'roles' in x)['roles'].reverse())
        if any(x['status']=='top' for x in packet['effects']):
            mutate('erase uncertainty',lambda g,e,n:next(x for x in e if x['status']=='top').update(status='pure'))
        if any(len(x)==2 for x in original['edges'].values()):
            mutate('swapped branch',lambda g,e,n:next(x for x in g['edges'].values() if len(x)==2).reverse())
        if any(x['operation']=='lazy' for x in packet['effects']):
            mutate('eager operand',lambda g,e,n:next(x for x in e if x['operation']=='lazy').update(rhsWhen=None))

    # Additional names, signatures, same-spelled foreign allocator and indirect effects.
    with tempfile.TemporaryDirectory() as td:
        src=Path(td)/'foreign.c'
        src.write_text('void *kl_malloc(void *, unsigned long);\n'
                       'void *example(void *p, unsigned long n) { return kl_malloc(p,n); }\n'
                       'int invoke(int (*f)(long), long x) { return f(x); }\n')
        cmd=[cmd[0],'--no-default-config','-std=c11',str(src),'-fsyntax-only']
        obj=json.loads(subprocess.check_output(cmd+['-Xclang','-load','-Xclang',str(plugin),
                                                    '-Xclang','-plugin','-Xclang','typed-inventory']))
        ast=json.loads(subprocess.check_output(cmd+['-Xclang','-ast-dump=json']))
        check.require(len(obj['definitions'])==2,'missing synthetic function')
        for g in obj['definitions']:
            n,=[n for n in ast['inner'] if n.get('name')==g['tree']['name']]
            d=check.declarations(ast)
            check.verify(g,n,d,src.read_bytes())
            providers={key:rule for rule in json.loads(Path(__file__).with_name('operations.json').read_text())
                       for key,v in decls.values() if key.startswith(header+':') and v.get('name')==rule['name']}
            e=inventory.classify(g['tree'],providers)
            check.effects(n,e,d,header,src.read_bytes())
            check.require([x['status'] for x in e if 'arguments' in x]==['top'],'foreign call')
            passed.append('synthetic/'+n['name'])
    print(json.dumps(dict(positive_replays=len(graphs),controls=len(passed),passed=passed),indent=2))


if __name__=='__main__':
    main(Path(sys.argv[1]).resolve(), Path(sys.argv[2]))
