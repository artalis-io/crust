"""Checked translations for a single childless loan. No allocator declaration."""
import hashlib
import os
from pathlib import Path
import re
import subprocess
import tempfile
from lean_model import model_directory
from schema import need

ROOT = Path(__file__).resolve().parents[2]


def digest(raw):
    return hashlib.sha256(raw).hexdigest()


def correspondence(ast, layouts, profile, name, spec):
    record, mode, member, ty, default = spec
    fn, = [x for x in ast['inner'] if x.get('name') == name and x['kind']=='FunctionDecl']
    obj, = [x for x in ast['inner'] if x.get('name') == record and x['kind']=='RecordDecl'
            and x.get('completeDefinition')]
    aliases = [x for x in ast['inner'] if x['kind']=='TypedefDecl' and x.get('name')==record]
    need(aliases and all(x['type']['qualType']=='struct '+record for x in aliases), 'record identity')
    need(fn.get('storageClass')=='static' and 'includedFrom' not in fn['loc'] and
         not fn.get('variadic') and obj.get('tagUsed')=='struct', 'function or struct binding')
    fields = [x for x in obj['inner'] if x['kind'] == 'FieldDecl']
    need(all(x['kind'] in ('FieldDecl','FullComment') for x in obj['inner']) and
         all(x.get('name') and not x.get('isBitfield') and '[]' not in x['type']['qualType']
             and all(c['kind']=='FullComment' for c in x.get('inner',[])) for x in fields), 'member layout')
    (bits,alignment,offsets), = layouts['struct '+record]
    need(len(offsets)==len(fields) and all(z%8==0 for z in [bits,alignment,*offsets]), 'layout')
    param, body = [x for x in fn['inner'] if x['kind']!='FullComment']
    pointer = ('const ' if mode=='shared' else '') + record + ' *'
    result = {'void':'void','i32':'int','u64':'size_t'}[ty]
    need(fn['type']['qualType']==f'{result} ({pointer})' and param['kind']=='ParmVarDecl' and
         not param.get('inner') and param['type']['qualType']==pointer and body['kind']=='CompoundStmt',
         'receiver or signature')
    index = offset = 0
    op = 'skip'
    if member is None:
        need(not body.get('inner'), 'outside loan body')
    else:
        need(profile['int']==(-2**31,2**31-1) and profile['size_type']=='unsigned long'
             and profile['unsigned long']==(0,2**64-1), 'configured integer model')
        index, = [i for i,f in enumerate(fields) if f['name']==member]
        decl = fields[index]
        offset = offsets[index]//8
        need(decl['type']['qualType']==result and decl['type'].get('desugaredQualType',result)==
             ('unsigned long' if ty=='u64' else 'int'), 'scalar representation')

        def children(node, kind, count, spelling=None):
            kids = node.get('inner',[])
            need(node['kind']==kind and len(kids)==count and
                 (spelling is None or node['type']['qualType']==spelling), 'expected '+kind)
            return kids

        ret, = children(body,'CompoundStmt',1)
        choice, = children(ret,'ReturnStmt',1)
        test, yes, no = children(choice,'ConditionalOperator',3,result)
        for use in (test,yes):
            access, = children(use,'ImplicitCastExpr',1,result)
            load, = children(access,'MemberExpr',1,'const '+result)
            root, = children(load,'ImplicitCastExpr',1,pointer)
            children(root,'DeclRefExpr',0,pointer)
            need(use['castKind']==load['castKind']=='LValueToRValue' and access['isArrow'] and
                 access['referencedMemberDecl']==decl['id'] and root['referencedDecl']['id']==param['id'],
                 'load identity')
        if ty=='u64':
            need(no.get('castKind')=='IntegralCast','missing conversion')
            no, = children(no,'ImplicitCastExpr',1,result)
        while no['kind']=='ParenExpr':
            no, = children(no,'ParenExpr',1,'int')

        def literal(n):
            children(n,'IntegerLiteral',0,'int')
            v = int(n['value'])
            need(0<=v<2**31,'literal range')
            return v

        if no['kind']=='BinaryOperator':
            left,right = children(no,'BinaryOperator',2,'int')
            need(no['opcode']=='*','constant operation')
            z = literal(left)*literal(right)
        else:
            z = literal(no)
        need(z < 2**31 and z==default,'overflow or unexpected fallback')
        op = 'read nz reread else checked_int'
    return (f'loan1 {mode} {ty} {bits//8} {alignment//8} {index} {offset} {default}\n'
            f'borrow 0 1 {op} finish 1 frame 0\n')


def replay(lean, graphs, audit=None):
    with tempfile.TemporaryDirectory() as tmp:
        work = Path(tmp).resolve()
        model = model_directory(lean, ('L0Accept',), scratch=work)
        env = dict(PATH='/usr/bin:/bin', LC_ALL='C', TMPDIR=str(work),
                   LEAN_PATH=os.pathsep.join([str(model.path),str(work)]))
        src = (ROOT/'formal/lean/Components.lean').read_bytes()
        (work/'Components.lean').write_bytes(src)
        def run(*cmd):
            p = subprocess.run([lean,*cmd],cwd=work,env=env,capture_output=True,timeout=120)
            need(not p.returncode and not p.stderr, 'component replay failed '+(p.stdout+p.stderr)[-500:].decode())
            return p.stdout
        need(not run('-o','Components.olean','Components.lean'), 'unexpected compiler output')
        names = ['CRust.ResourceCFG.Components.'+s for s in re.findall(r'^theorem (\w+)',src.decode(),re.M)]
        (work/'Audit.lean').write_text('import Components\n'+''.join(f'#check {n}\n#print axioms {n}\n' for n in names))
        statements = run('Audit.lean')
        if audit:
            audit.write_bytes(statements)
        need(statements == (ROOT/'tests/contracts/components/statements.txt').read_bytes(), 'formal audit drift')
        need(all('\0' not in g for g in graphs), 'invalid wire')
        (work/'graphs').write_bytes('\0'.join(graphs).encode('ascii'))
        (work/'Replay.lean').write_text('''import Components
#eval show IO Unit from do
  for s in (← IO.FS.readFile "graphs").splitOn "\\x00" do
    IO.println (CRust.ResourceCFG.Components.accept s)
''')
        answers = run('Replay.lean').decode().splitlines()
        need(len(answers)==len(graphs) and set(answers)<={'true','false'}, 'missing decision')
        return [s=='true' for s in answers], dict(base_model=model.receipt(),source=digest(src),
            artifact=digest((work/'Components.olean').read_bytes()),audit=digest(statements),
            theorem='CRust.ResourceCFG.Components.integrated')


def verify(tx, args, source, raw, tokens, row):
    if row["entry"]["owned"]:
        import growth
        return growth.verify(tx,args,source,raw,tokens,row)
    need(not (args.target or args.define or args.cflag or args.provider or args.expect_return is not None),
         'unsupported component configuration')
    name = args.admit_function
    need(name==row["function"],"contract identity")
    entry, result = row["entry"], row["result"]
    spec = (entry["container"],row["permissions"][0]["permission"],result.get("nonzero"),
            result.get("type","void"),result.get("else",0))
    ast, deps = tx.parse(source,args.audit,[name])
    graph = correspondence(ast,tx.record_layouts(source),tx.integer_profile(),name,spec)
    answers, proof = replay(args.lean.resolve(strict=True),[graph])
    need(answers==[True], 'loan graph refused')
    return dict(status='components_reference_verified',function=name,contract=row,
                contracts_sha256=digest(raw),graph=graph,graph_sha256=digest(graph.encode()),
                dependencies=deps,source_sha256=deps[str(source)],production_analysis_tokens_sha256=tokens,
                proof=proof,evidence_class='conditional finite normal returns')
