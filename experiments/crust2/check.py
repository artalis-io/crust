"""Fresh Clang JSON and record-layout traversal. Never consumes producer IDs as evidence."""
import re


def require(test, *detail):
    if not test:
        raise ValueError(detail)


def loc(x):
    return x.get('expansionLoc', x)


def walk(n):
    yield n
    for sub in n.get('inner', []):
        if sub:
            yield from walk(sub)


def declarations(ast):
    # The JSON printer suppresses repeated filenames across source locations.
    table = {}
    current = None
    def visit(x):
        nonlocal current
        if isinstance(x, list):
            for value in x:
                visit(value)
        if not isinstance(x, dict):
            return
        if 'offset' in x:
            current = x.get('file', current)
            return
        for k, v in x.items():
            visit(v)
            if k == 'loc' and 'offset' in loc(v):
                table[x['id']] = (str(current) + ':' + str(loc(v)['offset']), x)
    visit(ast)
    return table


def layouts(text, records, table):
    by_key = dict(table.values())
    for key, r in records.items():
        decl = by_key[key]
        fields = [f for f in decl['inner'] if f['kind'] == 'FieldDecl']
        require(len(fields) == len(r['fields']) and r['name'] == decl.get('name', ''), key)
        tag = 'union' if r['union'] else 'struct'
        name = r['name'] or f"(unnamed at {key.rsplit(':',1)[0]}:{r['line']}:{r['column']})"
        pattern = (r'Type: ' + re.escape(tag+' '+name) + r'\n\s*Layout: <ASTRecordLayout\s*'
                   r'Size:(\d+)\s*DataSize:\d+\s*Alignment:(\d+)\s*FieldOffsets: \[([^\]]*)\]>')
        hits = re.findall(pattern, text)
        require(len(hits) == 1, 'layout', name)
        size, align, offsets = hits[0]
        require([r['bits'], r['alignBits']] == [int(size), int(align)], name)
        require([f['offsetBits'] for f in r['fields']] == [int(i) for i in offsets.split(',') if i], name)
        for f, g in zip(r['fields'], fields):
            require((f['decl'],f['name'],f['type']['spelling'],f['bitfield']) ==
                    (table[g['id']][0],g.get('name',''),g['type']['qualType'],g.get('isBitfield',False)), f)


def binding(packet, original, unit_bytes, expected_argv, expected_headers):
    import hashlib
    import json
    require(packet['registered']==original,'registered claim')
    require(packet['verification']=='not attempted','unexpected proof claim')
    require(packet['unitDigest']==hashlib.sha256(unit_bytes).hexdigest(),'unit binding')
    unit=json.loads(unit_bytes)
    require(unit['source']==original['file'] and unit['argv']==expected_argv and
            unit['headerDigests']==expected_headers,'configuration')
    require(packet['graph']['tree']['name']==original['function'],'wrong definition')


def verify(graph, root, table, source):
    nodes = list(walk(root))
    number = {id(n): i for i, n in enumerate(nodes)}
    def compare(n, got):
        if not n:
            require(got is None, 'missing operand')
            return
        i = number[id(n)]
        k = n['kind']
        start = loc(n['range']['begin'])['offset']
        end = loc(n['range']['end'])['offset']
        fields = dict(id=i, kind=k, begin=start, end=end, line=source.count(b'\n',0,start)+1)
        if 'type' in n:
            require(got['type']['spelling'] == n['type']['qualType'], i, got['type'], n['type'])
        for key, alt in [('valueCategory','category'), ('opcode','op'), ('castKind','cast'),
                         ('isArrow','arrow'), ('isPostfix','postfix'), ('value','literal')]:
            if key in n:
                fields[alt] = n[key]
        if k in ('FunctionDecl','ParmVarDecl','VarDecl','MemberExpr','DeclRefExpr'):
            ref = n.get('referencedDecl', n)
            fields.update(name=ref['name'], decl=table[n.get('referencedMemberDecl',ref['id'])][0])
        if k == 'FunctionDecl':
            fields.update(internal=n.get('storageClass')=='static', variadic=n.get('variadic',False))
            # The bounded result grammar excludes function-pointer returns.
            require(got['result']['spelling']==n['type']['qualType'].split('(',1)[0].strip(), 'result',i)
        if k == 'CompoundAssignOperator':
            for key, alt in [('computeLeft','computeLHSType'),('computeResult','computeResultType')]:
                require(got[key]['spelling']==n[alt]['qualType'],i,key)
        if k == 'UnaryExprOrTypeTraitExpr':
            fields['trait'] = n['name']
            if 'argType' in n:
                require(got['argumentType']['spelling']==n['argType']['qualType'],i)
        if k == 'CallExpr':
            fn = n['inner'][0]
            while fn['kind'] in ('ImplicitCastExpr','ParenExpr'):
                fn = fn['inner'][0]
            ref = fn.get('referencedDecl',{})
            if ref.get('kind') == 'FunctionDecl':
                fields.update(callee=ref['name'],target=table[ref['id']][0])
            else:
                require('callee' not in got, 'indirect call',i)
        for key, value in fields.items():
            require(got.get(key)==value, i, key, got.get(key), value)
        children=n.get('inner',[])
        require(len(children)==len(got['children']), i, k, len(children),len(got['children']))
        for a,b in zip(children,got['children']):
            compare(a,b)
    compare(root, graph['tree'])

    # Derive edges by walking up through lexical parents to the next sibling
    # or enclosing loop. Independent of the native reverse continuation builder.
    parents={}
    blocks={}
    def block(n,parent):
        k=n['kind']
        inner=n.get('inner',[])
        ix=number[id(n)]
        blocks[ix]=n
        parents[ix]=parent
        if k=='CompoundStmt':
            children=inner
        elif k=='IfStmt':
            require(len(inner)==2+int(n.get('hasElse',False)), 'if')
            children=inner[1:]
        elif k=='DoStmt':
            children=inner[:1]
        elif k=='ForStmt':
            require(len(inner)==5 and not any(inner[:4]), 'unsupported for header')
            children=inner[4:]
        else:
            require(k in ('BreakStmt','ContinueStmt','ReturnStmt','DeclStmt') or 'valueCategory' in n,k)
            children=[]
        for c in children:
            block(c,ix)
    body=root['inner'][-1]
    block(body,None)
    def entry(n):
        return number[id(n['inner'][0] if n['kind']=='DoStmt' else n)]
    def after(i):
        while parents[i] is not None:
            p=parents[i]
            n=blocks[p]
            if n['kind'] in ('DoStmt','ForStmt'):
                return p
            if n['kind']=='CompoundStmt':
                siblings=[number[id(v)] for v in n['inner']]
                pos=siblings.index(i)+1
                if pos<len(siblings):
                    return entry(blocks[siblings[pos]])
            i=p
        return -1
    expected={}
    for i,n in blocks.items():
        k=n['kind']
        children=n.get('inner',[])
        links=[after(i)]
        if k=='IfStmt':
            links=[entry(children[1]),entry(children[2]) if len(children)==3 else after(i)]
        elif k=='CompoundStmt' and children:
            links=[entry(children[0])]
        elif k=='ReturnStmt':
            links=[-1]
        elif k=='DoStmt':
            links=[entry(children[0]),after(i)]
        elif k=='ForStmt':
            links=[entry(children[4])]
        elif k in ('BreakStmt','ContinueStmt'):
            p=parents[i]
            while blocks[p]['kind'] not in ('ForStmt','DoStmt'):
                p=parents[p]
            links=[after(p) if k=='BreakStmt' else p]
        expected[str(i)]=links
    require(graph['entry']==entry(body) and graph['edges']==expected,'flow',root['name'])
    return len(nodes)


def effects(root, observed, table, header, source):
    """Reconstruct operation inventory from second parse, including argument positions."""
    nodes=list(walk(root))
    number={id(n):i for i,n in enumerate(nodes)}
    actual={e['node']:dict(e) for e in observed}
    require(len(actual)==len(observed),'duplicate effects')
    for i,n in enumerate(nodes):
        k=n['kind']
        op=n.get('opcode')
        extra={}
        status='unproved'
        if k=='CallExpr':
            fn,*args=n['inner']
            while fn['kind'] in ('ImplicitCastExpr','ParenExpr'):
                fn=fn['inner'][0]
            ref=fn.get('referencedDecl',{})
            name=ref.get('name') if ref.get('kind')=='FunctionDecl' else None
            extra=dict(callee=name,arguments=[number[id(arg)] for arg in args])
            if name in ('kl_free','kl_malloc') and table[ref['id']][0].rsplit(':',1)[0]==header:
                if name=='kl_free':
                    kind='release'
                    extra['roles']=['instance','owner','extent']
                else:
                    kind='acquire'
                    extra['roles']=['instance','extent']
            else:
                status='top'
                kind='unknown-call'
        elif k in ('DoStmt','ForStmt'):
            kind='loop'
            status='top'
        elif op in ('||','&&'):
            kind='lazy'
            extra['rhsWhen']=op=='&&'
        elif op=='=':
            kind='write'
        elif k=='CompoundAssignOperator':
            kind='read-modify-write'
        elif n.get('castKind')=='LValueToRValue':
            kind='read'
        elif k=='MemberExpr':
            kind='project'
        elif k=='UnaryOperator' and op in ('&','*'):
            kind='designate'
        elif k=='UnaryExprOrTypeTraitExpr' and n.get('name')=='sizeof':
            kind='sizeof'
        elif k in ('DeclStmt','ParmVarDecl','VarDecl','CompoundStmt','FunctionDecl','ReturnStmt',
                    'ContinueStmt','BreakStmt','IfStmt','IntegerLiteral','ParenExpr','DeclRefExpr',
                    'ImplicitCastExpr','CStyleCastExpr','BinaryOperator') or (k=='UnaryOperator' and op in '+-!~'):
            continue
        else:
            status='top'
            kind='unknown'
        e=actual.pop(i)
        require(e.pop('line')==source.count(b'\n',0,loc(n['range']['begin'])['offset'])+1,'effect line',i)
        require(e==dict(node=i,operation=kind,status=status,**extra),'effect',i)
    require(not actual,'extra effects')


def abi_index(cmd):
    # Independent parse through the C interface. No generated types from the plugin.
    from clang import cindex as c
    if not c.Config.loaded:
        c.Config.set_library_file('/opt/homebrew/Cellar/llvm/22.1.8/lib/libclang.dylib')
    unit=c.Index.create().parse(cmd[-2],args=cmd[2:-2]+[
        '-resource-dir','/opt/homebrew/Cellar/llvm/22.1.8/lib/clang/22'])
    require(not list(unit.diagnostics),list(unit.diagnostics))
    index={}
    def add(t):
        if not t.spelling or t.spelling in index:
            return
        index[t.spelling]=t
        if t.kind==c.TypeKind.POINTER:
            add(t.get_pointee())
    for d in unit.cursor.walk_preorder():
        add(d.type)
        if d.kind==c.CursorKind.TYPEDEF_DECL:
            add(d.underlying_typedef_type)
        if d.kind==c.CursorKind.FUNCTION_DECL:
            add(d.result_type)
    return index


def abi(data,index):
    from clang import cindex as c
    if isinstance(data,list):
        for v in data:
            abi(v,index)
    if not isinstance(data,dict):
        return
    if 'spelling' in data:
        t=index[data['spelling']]
        ct=t.get_canonical()
        require(ct.spelling==data['canonical'],'canonical',data)
        k=ct.kind
        if k==c.TypeKind.POINTER:
            pt=t.get_pointee()
            if not pt.spelling:
                pt=t.get_declaration().underlying_typedef_type.get_pointee()
            require(pt.spelling==data['pointee']['spelling'],'pointee',data)
        if k==c.TypeKind.RECORD:
            d=ct.get_declaration()
            loc=(d.get_definition() or d).location
            require(data['record']==str(loc.file)+':'+str(loc.offset),'record',data)
        if k==c.TypeKind.ENUM:
            k=ct.get_declaration().enum_type.kind
        if k.name in ('CHAR_S','SCHAR','SHORT','INT','LONG','LONGLONG','CHAR_U','UCHAR','USHORT','UINT','ULONG','ULONGLONG'):
            require(data['signed']==(k.name in ('CHAR_S','SCHAR','SHORT','INT','LONG','LONGLONG')),'sign',data)
        if k.name not in ('VOID','FUNCTIONPROTO','FUNCTIONNOPROTO','UNEXPOSED') and t.get_size()>0:
            require((data.get('bits'),data.get('alignBits'))==(8*t.get_size(),8*t.get_align()),'width',data)
    for v in data.values():
        abi(v,index)
