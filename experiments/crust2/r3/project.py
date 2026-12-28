"""Translate pinned, independently replayed packets. No standalone input authority."""
import json
from contracts import here

def require(ok, reason='projection'):
    if not ok: raise ValueError(reason)

def suffix(s):
    return int(s.rsplit(':',1)[1])

def lower(packet,c):
    xs=packet['conditions']
    unit=json.loads((here.parent/'evidence'/(packet['registered']['file'].split('/')[-1][:-2]+'.unit.json')).read_text())
    layouts=unit['layouts']
    src=xs[0]['facts']['decl'].rsplit(':',1)[0]
    rid=src+':'+str(c['record'])
    layout=layouts[rid]
    require(layout['bits']==8*c['extent'] and layout['alignBits']==64)
    typ=lambda i:xs[i]['facts']['type']
    if c.get('first_member'):
        first=layout['fields'][0]
        require(first['offsetBits']==0 and first['type']['canonical']==typ(1)['pointee']['canonical'])
    fields={f['decl']:f for f in layout['fields'] if not f['bitfield']}
    params=xs[0]['inputs'][:-1]
    require(all(len(row[1])==len(params) for row in c['cases']))
    ids={x['facts']['decl']:x['id'] for x in xs if x['kind'] in ('VarDecl','ParmVarDecl')}
    require(len(ids)==len(params)+sum(x['kind']=='VarDecl' for x in xs))
    api={x['facts']['target']:x['effect']['operation'] for x in xs if x['kind']=='CallExpr'}
    static=[]
    def visit(i,end=None):
        x=xs[i];f=x['facts'];k=x['kind'];a=x['inputs'];op=x['op']
        def emit(*v):return [(i,*v)]
        if k=='FunctionDecl':
            require(i==0 and xs[a[-1]]['kind']=='CompoundStmt')
            return emit('nop')+sum((visit(b) for b in params),[])+visit(a[-1],-1)
        if k=='CompoundStmt':
            require(a and x['edges']==[a[0]])
            return emit('nop')+sum((visit(b,n) for b,n in zip(a,a[1:]+[end])),[])
        if k=='IfStmt':
            cond,yes=a
            require(x['edges']==[yes,end])
            body=visit(yes,end)
            return visit(cond)+emit('test',len(body))+body
        require(x['edges']==([] if end is None else [-1] if k=='ReturnStmt' else [end]),'flow')
        if k=='UnaryExprOrTypeTraitExpr':
            require(f['trait']=='sizeof' and typ(a[0])['record']==rid and typ(a[0])['bits']==layout['bits'])
            def uneval(j):
                require(xs[j]['kind'] in ('ParenExpr','UnaryOperator','ImplicitCastExpr','DeclRefExpr'))
                static.append(j)
                for b in xs[j]['inputs']:uneval(b)
            uneval(a[0])
            return emit('bytes',layout['bits']//8)
        children=sum((visit(b) for b in a),[])
        if k in ('ParmVarDecl','DeclStmt','ParenExpr'):v=('nop',)
        elif k=='ReturnStmt':v=('exit',bool(a))
        elif k=='VarDecl':v=('bind',i)
        elif k=='DeclRefExpr':
            d=f['decl']
            v=('provider',suffix(d)) if d in api else ('ref',ids[d])
        elif k=='IntegerLiteral':
            require(x['domain']=='i32' and 0<=int(f['literal'])<2**31)
            v=('num',int(f['literal']))
        elif k=='UnaryOperator' and op=='!':v=('invert',)
        elif k=='BinaryOperator' and op in ('<','>') and x['domain']=='i32':v=('cmp',op=='<')
        elif k=='BinaryOperator' and op=='=':
            require(end is not None and typ(a[0])['canonical']==typ(a[1])['canonical'])
            v=('put',)
        elif k in ('ImplicitCastExpr','CStyleCastExpr'):
            cast=f['cast']
            if cast=='LValueToRValue':
                require(typ(i)['canonical']==typ(a[0])['canonical'])
                v=('read',)
            elif cast=='NullToPointer':v=('nullCast',)
            elif cast in ('BitCast','FunctionToPointerDecay'):
                require(typ(i)['bits']==64 and 'pointee' in typ(i))
                if cast=='BitCast':require(typ(a[0])['bits']==64 and 'pointee' in typ(a[0]))
                v=('nop',)
            else:raise ValueError(cast)
        elif k=='MemberExpr':
            field=fields[f['decl']]
            require(f['arrow'] and typ(a[0])['pointee']['record']==rid and field['type']==typ(i))
            v=('project',field['offsetBits']//8,typ(i)['bits']//8)
        elif k=='CallExpr':
            eff=x['effect']
            require(eff['arguments']==a[1:] and xs[xs[a[0]]['inputs'][0]]['facts']['decl']==f['target'])
            v=({'acquire':'obtainBytes','release':'dropBytes'}[eff['operation']],suffix(f['target']))
        else:raise ValueError(k)
        return children+emit(*v)
    code=visit(0)
    require(sorted(static+[i[0] for i in code])==list(range(len(xs))))
    if xs[0]['facts']['result']['canonical']=='void':code.append((0,'exit',False))
    return code,static
