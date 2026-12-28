"""Reify the independently compared instructions and ground Track A tables."""
def fmt(x):
    if isinstance(x,bool):return str(x).lower()
    return str(x) if x>=0 else f'({x})'
def val(x):
    if x=='root':return '.root 0'
    return '.'+x if isinstance(x,str) else '.num '+fmt(x)
def seq(xs):return '['+','.join(xs)+']'
def cells(xs):return seq(f'({a},{b},{val(v)})' for a,b,v in xs)
def op(i):
    n,k,*args=i
    v='.'+k+''.join(' '+fmt(a) for a in args)
    if k in ['provider','bytes','num']:v='.val ('+v+')'
    return f'⟨{n},{v}⟩'
def cert(i,code,c):
    out=[f'def p{i} : List Inst := '+seq(map(op,code))]
    names=[]
    for j,((lo,hi),args,fields,outs) in enumerate(c['cases']):
        key=f'{i}_{j}'
        names.append(key)
        local=seq(f'({n},{val(a)})' for n,a in enumerate(args,1))
        size=c['extent'] if 'root' in args else 0
        out.append(f'def s{key} : State := {{band := ⟨{fmt(lo)},{fmt(hi)}⟩, locals := {local}, extent := {size}, gen := 0, fields := {cells(fields)}}}')
        out.append(f'def q{key} : List Outcome := '+seq(f'⟨{events},{val(v)},{sz},{cells(fs)}⟩' for events,v,sz,fs in outs))
        out.append(f'theorem check{key} : accepts p{i} s{key} q{key} = true := by decide +kernel')
        out.append(f'theorem sound{key} := allReturns check{key}'.replace('theorem sound','def sound'))
    return '\n'.join(out)+'\n'
header='''import Flow
namespace Crust2.Flow
set_option maxHeartbeats 16000000
set_option maxRecDepth 32000
'''
if __name__=='__main__':
    from contracts import *
    from project import lower
    print(header+''.join(cert(i,lower(packet(i),c)[0],c) for i,c in contracts.items()))

def inventories():
    from contracts import packet,contracts
    from project import lower
    import json
    lines=['import Coverage','import Cases','namespace Crust2.Flow','set_option maxHeartbeats 16000000',
           'set_option maxRecDepth 32000']
    for i,c in contracts.items():
        doc=packet(i)
        static=lower(doc,c)[1]
        rows=[]
        for r in doc['conditions']:
            f=r['facts']
            args=[r['id'],r['kind'],r['op'],(r['effect'] or {}).get('operation',''),r['inputs'],
                  r['edges'],r['domain'],f['decl'] or '',f['literal'] or '']
            rows.append('⟨⟨'+','.join(map(json.dumps,args))+'⟩,'+json.dumps(r['goals'])+'⟩')
        lines.append(f'def rows{i} : List Row := [\n  '+',\n  '.join(rows)+']')
        lines.append(f'theorem inventory{i} : exactRows rows{i} p{i} {static} = true := by decide +kernel')
        for k in range(len(c['cases'])):
            lines.append(f'theorem accepted{i}_{k} : discharge rows{i} p{i} {static} s{i}_{k} q{i}_{k} = true := attached inventory{i} check{i}_{k}')
    return '\n'.join(lines)+'\n'
