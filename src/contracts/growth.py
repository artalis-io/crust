"""One checked acquisition or replacement window on a direct loan."""
import json
import os
from pathlib import Path
import re
import subprocess
import tempfile

from schema import ident, need
import components
from components import digest
from lean_model import model_directory

ROOT = Path(__file__).resolve().parents[2]
HEAD = """loan2 exclusive u64 rank4 i32 root576 align8 config0 child216 len224 cap232 allocator456
requires live aligned exclusive stable separate descriptor ops ctx unique optional empty-zero live-nonnegative initialized-prefix R5
project initialized-pointer live aligned stable compatible shared initialized u64
"""
OPS = """checked remaining MAX-len additional>remaining fail
checked needed len+additional needed>query fail needed<=cap unchanged
cap? unsigned-double-mod64 :4096 raise needed clamp query reread request>MAX/2 fail
null? acquire 2 3 7 :resize 1 2 3 11 7 failure unchanged -1
success exclusive 2 put 0 0 2 1 store 0 2 6 finish
return 0 current monotone enough length same prefix R5 frame no-export
"""


def normalize(row):
    from function_effects import normalize as canonical
    e = row['entry']
    need(len(e['owned'])==1 and isinstance(row.get('effects'),list) and len(row['effects'])==2
         and all(isinstance(x,dict) for x in row['effects']), 'one child and two effects required')
    child, = e['owned']
    projection, alloc = row['effects']
    b = projection['provider']
    need(isinstance(b,dict) and isinstance(b.get('entry'),dict) and isinstance(b.get('result'),dict)
         and b['entry'].get('owned') == [] and
         b.get('result',{}).get('type')=='u64', 'shared typed provider required')
    b = canonical(b)
    names = [ident(x) for x in (projection['read'],child,e['length'],e['capacity'],e['descriptor'])]
    need(len(set(names))==5 and ident(row['function'])!=b['function'], 'role alias or recursion')
    entry = dict(designation='direct',container=ident(e['container']),owned=[child],descriptor=e['descriptor'],
                 length=e['length'],capacity=e['capacity'],
                 requires=['live','aligned','exclusive','stable','separate','initialized-sizes',
                           'null-empty-or-unique-live','nonnegative-extent','initialized-prefix','valid-allocator','R5'])
    query = dict(when='query-reached',read=projection['read'],provider=b,
                 requires=['initialized-projection','live','aligned','stable','compatible','shared','initialized-u64'])
    pins = alloc.get('headers')
    need(isinstance(pins,dict) and len(pins)==2 and all(
        re.fullmatch(r'[A-Za-z0-9_][A-Za-z0-9_.-]*(/[A-Za-z0-9_][A-Za-z0-9_.-]*)*\.h',p)
        and '..' not in p and isinstance(h,str) and re.fullmatch('[a-f0-9]{64}',h)
        for p,h in pins.items()),'required allocator and configuration pins')
    external = dict(resize=ident(alloc['resize']),allocator=ident(alloc['allocator']),headers=pins)
    need(external['resize'] not in (b['function'],row['function']), 'recursive allocation')
    post = dict(type='i32',success='zero-monotone-enough-fresh-on-growth',
                failure='minus-one-preserve-owner-capacity',both='identity-length-content')
    expected = dict(function=row['function'],linkage='internal',evidence='definition',entry=entry,
                    permissions=[dict(parameter=0,permission='exclusive')],inputs=[dict(parameter=1,type='u64')],
                    effects=[query,external],result=post)
    need(json.dumps(row,sort_keys=True)==json.dumps(expected,sort_keys=True),'unsupported growth components')
    return expected


def lower(ast,layouts,profile,row):
    e = row['entry']
    q, alloc = row['effects']
    b = q['provider']
    cfg, t = b['entry']['container'], e['container']
    provider = components.correspondence(ast,layouts,profile,b['function'],
                (cfg,'shared',b['result']['nonzero'],'u64',b['result']['else']))
    def decl(kind,name):
        node, = [x for x in ast['inner'] if x.get('name')==name and x['kind']==kind
                 and (kind!='RecordDecl' or x.get('completeDefinition'))]
        return node
    f = decl('FunctionDecl',row['function'])
    reader = decl('FunctionDecl',b['function'])
    external = decl('FunctionDecl',alloc['resize'])
    # Clang omits repeated file names in its serialized source locations.
    path = ''
    for node in ast['inner']:
        path = node.get('loc',{}).get('file',path)
        if node is external:
            break
    need('includedFrom' in external['loc'] and 'spellingLoc' not in external['loc']
         and sum(path.endswith('/'+p) for p in alloc['headers'])==1,'allocator source binding')
    allocator = alloc['allocator']
    need(f.get('storageClass')=='static' and 'includedFrom' not in f['loc'] and not f.get('variadic') and
         f['type']['qualType']==f'int ({t} *, size_t)', 'exclusive receiver signature')
    need(not external.get('storageClass') and not external.get('variadic') and
         external['type']['qualType']==f'void *({allocator} *, void *, size_t, size_t)' and
         [x['kind'] for x in external['inner'] if x['kind']!='FullComment']==['ParmVarDecl']*4,'allocator boundary')
    record = decl('RecordDecl',t)
    aliases = [x for x in ast['inner'] if x.get('name')==t and x['kind']=='TypedefDecl']
    need(record.get('tagUsed')=='struct' and aliases and all(x['type']['qualType']=='struct '+t for x in aliases),
         'record identity')
    fields = [x for x in record['inner'] if x['kind']!='FullComment']
    offsets = [0,8,80,208,216,224,232,240,244,248,252,256,264,272,276,280,288,296,304,432,440,448,456,464,568]
    need(layouts['struct '+t]==[(4608,64,[8*i for i in offsets])] and len(fields)==len(offsets)
         and all(x['kind']=='FieldDecl' and x.get('name') and not x.get('isBitfield') and
                 all(a['kind']=='FullComment' for a in x.get('inner',[])) for x in fields),'record footprint')
    ids = {reader['id']:'query',external['id']:'resize'}
    roles = {}
    for i,name,ty,role in [(0,q['read'],cfg+' *','config'),(4,e['owned'][0],'char *','child'),
            (5,e['length'],'size_t','length'),(6,e['capacity'],'size_t','capacity'),
            (22,e['descriptor'],allocator+' *','descriptor')]:
        x = fields[i]
        need(x['name']==name and x['type']['qualType']==ty,'member binding')
        roles[x['id']] = role

    def children(x,kind,n,ty=None):
        xs = x.get('inner',[])
        need(x['kind']==kind and len(xs)==n and (ty is None or x['type']['qualType']==ty),
             'expected '+kind+' '+str(ty))
        if ty=='size_t':
            need(x['type']['desugaredQualType']=='unsigned long','size representation')
        return xs

    root,add,body = [x for x in f['inner'] if x['kind']!='FullComment']
    children(root,'ParmVarDecl',0,t+' *')
    children(add,'ParmVarDecl',0,'size_t')
    ids.update({root['id']:'root',add['id']:'additional'})
    def bind(stmt,role,ty):
        x, = children(stmt,'DeclStmt',1)
        rhs, = children(x,'VarDecl',1,ty)
        need('storageClass' not in x and not x.get('tls') and x.get('init')=='c','automatic')
        ids[x['id']] = role
        return rhs

    # Build a typed expression tree using declaration identities. Casts
    # are explicit even when they have no bit-level effect.
    def expr(x):
        k = x['kind']
        need('type' in x, 'expected expression, found '+k)
        ty = x['type']['qualType']
        if ty=='size_t':
            need(x['type'].get('desugaredQualType')=='unsigned long','size_t conversion')
        if k=='DeclRefExpr':
            children(x,k,0)
            identity = x['referencedDecl']['id']
            need(identity in ids,'unbound declaration in growth expression')
            return ids[identity]
        if k=='MemberExpr':
            base, = children(x,k,1)
            need(x['isArrow'] and expr(base)=='root','member receiver')
            need(x['referencedMemberDecl'] in roles,'unbound member in growth expression')
            return roles[x['referencedMemberDecl']]
        if k=='IntegerLiteral':
            children(x,k,0)
            return ty+':'+x['value']
        if k=='ImplicitCastExpr':
            sub, = children(x,k,1)
            v = expr(sub)
            cast = x['castKind']
            if cast=='LValueToRValue':
                need(ty==sub['type']['qualType'] and sub['kind'] in ('MemberExpr','DeclRefExpr'),'load')
                return v if v=='root' else ('read',v)
            if cast=='FunctionToPointerDecay':
                need(v in ('query','resize'),'callee identity')
                return v
            return (cast,ty,v)
        if k=='CallExpr':
            callee,*args = x['inner']
            need(callee.get('castKind')=='FunctionToPointerDecay','direct call')
            return (expr(callee),ty,*map(expr,args))
        need(k in ('BinaryOperator','UnaryOperator','ConditionalOperator'),'unsupported expression '+k)
        return (x.get('opcode','?:'),ty,*map(expr,x['inner']))

    def guard(x,test,action):
        a,b = children(x,'IfStmt',2)
        need(expr(a)==test,'guard')
        action(b)
    def fail(x):
        v, = children(x,'ReturnStmt',1)
        need(expr(v)==('-','int','int:1'),'failure result')
    def equal(x,want):
        need(expr(x)==want,'operation or conversion mismatch')
    sz='size_t'
    u='unsigned long'
    maxval=u+':18446744073709551615'
    amount,length,capacity,needed,new,ptr = [('read',x) for x in
        ('additional','length','capacity','needed','requested','temporary')]
    query=('query',sz,('NoOp','const '+cfg+' *',('read','config')))
    first,total,check,growth,ret=children(body,'CompoundStmt',5)
    guard(first,('>','int',amount,('-',u,maxval,length)),fail)
    equal(bind(total,'needed',sz),('+',sz,length,amount))
    guard(check,('>','int',needed,query),fail)
    def window(block):
        d,raiseN,clamp,limit,call,miss,put,store=children(block,'CompoundStmt',8)
        equal(bind(d,'requested',sz),('?:',sz,capacity,('*',sz,capacity,('IntegralCast',sz,'int:2')),
                                      ('IntegralCast',sz,'int:4096')))
        guard(raiseN,('<','int',new,needed),lambda x: equal(x,('=',sz,'requested',needed)))
        guard(clamp,('>','int',new,query),lambda x: equal(x,('=',sz,'requested',query)))
        guard(limit,('>','int',new,('/',u,maxval,('IntegralCast',u,'int:2'))),fail)
        equal(bind(call,'temporary','char *'),('BitCast','char *',('resize','void *',('read','descriptor'),
              ('BitCast','void *',('read','child')),capacity,new)))
        guard(miss,('!','int',ptr),fail)
        equal(put,('=','char *','child',ptr))
        equal(store,('=',sz,'capacity',new))
    guard(growth,('>','int',needed,capacity),window)
    success, = children(ret,'ReturnStmt',1)
    equal(success,'int:0')
    return HEAD+provider+OPS,provider


def replay(lean, packets):
    """Compile the accepted proof sequence in a private extension environment."""
    formal = ROOT/'formal/lean'
    docs = ROOT/'docs/production'
    first = docs/'first-install-2026-12-25'
    sym = docs/'symbolic-install-2026-12-25'
    prior = docs/'feasibility-2026-12-25'
    hashes = {}
    with tempfile.TemporaryDirectory() as tmp:
        work = Path(tmp).resolve()
        model = model_directory(lean, ('L0Accept',), scratch=work)
        env = dict(PATH='/usr/bin:/bin', LC_ALL='C', TMPDIR=str(work),
                   LEAN_PATH=os.pathsep.join([str(model.path),str(work)]))

        def run(*cmd):
            p = subprocess.run([lean,*cmd],cwd=work,env=env,capture_output=True,timeout=3600)
            need(not p.returncode and not p.stderr,'growth proof failed '+(p.stdout+p.stderr)[-500:].decode())
            return p.stdout

        for folder,names in ((formal,'Components'),(ROOT/'ci/evidence/l1-feasibility-2026-12-23','L1'),
                (prior/'growth','Growth'),(first,'Install Inventory Next Exits Arithmetic Composition Content Domain'),
                (sym,'Symbolic Window Path Policy Provider Link Boundary'),(formal,'GrowthInstall GrowthAccept')):
            for mod in names.split():
                src = mod+'.lean'
                data = (folder/src).read_bytes()
                need(not re.search(rb'\b(axiom|admit|sorry|native_decide|unsafe)\b',data),'proof construct')
                hashes[src] = digest(data)
                (work/src).write_bytes(data)
                need(not run('-o',mod+'.olean',src),'unexpected proof output')
                hashes[mod+'.olean'] = digest((work/(mod+'.olean')).read_bytes())
        for folder,name,expected in ((prior/'growth','AuditGrowth','Growth.txt'),(first,'Audit','statements.txt'),
                                     (sym,'AuditSymbolic','symbolic.txt')):
            code = (folder/(name+'.lean')).read_bytes()
            (work/(name+'.lean')).write_bytes(code)
            need(run(name+'.lean')==(folder/expected).read_bytes(),'historical statement drift')
        audit = 'import GrowthAccept\n'
        for mod in ('GrowthInstall','GrowthAccept'):
            for decl in re.findall(r'^theorem (\w+)',(work/(mod+'.lean')).read_text(),re.M):
                key = 'CRust.ResourceCFG.'+mod+'.'+decl
                audit += f'#check {key}\n#print axioms {key}\n'
        (work/'AuditNew.lean').write_text(audit)
        out = run('AuditNew.lean')
        need(out==(ROOT/'tests/contracts/growth/statements.txt').read_bytes(),'new audit drift')
        inputs = [x for pair in packets for x in pair]
        need(all('\0' not in x and len(x)<=4096 for x in inputs),'invalid packet')
        (work/'graphs').write_bytes('\0'.join(inputs).encode('ascii'))
        (work/'Check.lean').write_text('''import GrowthAccept
#eval show IO Unit from do
  let a := ((← IO.FS.readFile "graphs").splitOn "\\x00").toArray
  for i in [0:a.size/2] do
    IO.println (CRust.ResourceCFG.GrowthAccept.accepts a[2*i]! a[2*i+1]!)
''')
        ans = run('Check.lean').decode().splitlines()
        need(len(ans)==len(packets) and set(ans)<={'true','false'}, 'missing growth decision')
        return [s=='true' for s in ans],dict(base_model=model.receipt(),extension=hashes,audit=digest(out),
            theorems=['CRust.ResourceCFG.GrowthAccept.'+s for s in
                      ('decode','branches','overflow','providerCall','projectedRead','untouched','refusedAddition','firstGrowth','liveGrowth','liveEdges')])


def verify(tx,args,source,raw,tokens,row):
    need(not (args.target or args.define or args.cflag or args.provider or args.expect_return is not None)
         and args.admit_function==row['function'],'unsupported growth configuration')
    b = row['effects'][0]['provider']
    ast,deps=tx.parse(source,args.audit,[row['function'],b['function']])
    for path,h in row['effects'][1]['headers'].items():
        need([v for k,v in deps.items() if k.endswith('/'+path)]==[h],'allocator header '+path)
    graph,provider = lower(ast,tx.record_layouts(source),tx.integer_profile(),row)
    answers,proof = replay(args.lean.resolve(strict=True),[(graph,provider)])
    need(answers==[True],'growth graph refused')
    return dict(status='components_reference_verified',function=row['function'],contract=row,
        contracts_sha256=digest(raw),graph=graph,graph_sha256=digest(graph.encode()),dependencies=deps,
        source_sha256=deps[str(source)],production_analysis_tokens_sha256=tokens,proof=proof,
        projected_provider=dict(function=b['function'],graph=provider,graph_sha256=digest(provider.encode()),
            evidence='same frozen translation, rechecked definition and component contract'),
        evidence_class='conditional finite normal returns, caller and external allocator obligations undischarged')
