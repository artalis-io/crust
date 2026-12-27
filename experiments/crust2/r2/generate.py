"""One-way R1 to open verification conditions. Never a production proof."""
import json

# All variables are scoped by the packet and node. The same occurrence can
# be instantiated for many visits and different reaching valuations.
COMMON = ['origin', 'typed-operands', 'evaluation-context']
BLOCK = ['unresolved-effect']
BY_KIND = {
    'FunctionDecl': ['domain','parameter-binding','nonvacuity'],
    'ParmVarDecl': ['adjusted-type'],
    'VarDecl': ['local-lifetime','initializer'],
    'ReturnStmt': ['result','ownership-balance','frame','postcondition'],
    'IfStmt': ['truth','branch-coverage'],
    'MemberExpr': ['designation','live','layout','footprint'],
    'DeclRefExpr': ['declaration'],
    'IntegerLiteral': ['representable'],
    'CompoundAssignOperator': ['load','promotion','defined-operation','conversion','store','frame'],
}
BY_EFFECT = {
    'acquire': ['instance','size','alignment','success-fresh','failure-frame','exclusive-owner'],
    'release': ['instance','base','current-owner','exact-size','no-loan','retirement','null-arm'],
    'read': ['live','permission','initialized','read-type','noninterference'],
    'write': ['destination','exclusive','conversion','store','frame'],
    'lazy': ['truth','lazy-coverage'],
    'designate': ['designation','bounds','lifetime'],
    'sizeof': ['static-size','unevaluated']
}
FACTS = ('type cast literal decl target result trait begin end category arrow '
         'computeLeft computeResult name postfix argumentType').split()


def classify(n, effect):
    k = n['kind']
    if effect.get('status') == 'top':
        return 'blocked', BLOCK
    op = effect.get('operation')
    if k == 'CallExpr':
        rule = {'acquire':'forkVC', 'release':'releaseVC'}.get(op)
        if not rule:
            return 'blocked', BLOCK
        return rule, BY_EFFECT[op]
    if op in BY_EFFECT:
        return {'lazy':'expression','designate':'expression','write':'assign'}.get(op,op), BY_EFFECT[op]
    if k in BY_KIND:
        return {'IfStmt':'branchVC','ReturnStmt':'exit','MemberExpr':'project'}.get(k,'structural'), BY_KIND[k]
    if k in ('ImplicitCastExpr','CStyleCastExpr'):
        return 'conversion', ['conversion','provenance']
    if k == 'BinaryOperator':
        return ('compare' if n['op'] in ('<','>') else 'expression'), ['promotion','defined-operation','result-type']
    if k == 'UnaryOperator':
        return 'expression', ['promotion','defined-operation']
    if k in ('CompoundStmt','DeclStmt','ParenExpr','BreakStmt','ContinueStmt'):
        return 'structural', ['sequencing']
    return 'blocked', BLOCK


def domain(n):
    types=[(c or {}).get('type',{}) for c in [n]+n['children']]
    if all(t.get('canonical')=='int' and t.get('bits')==32 and t.get('signed') is True for t in types):
        return 'i32'
    return 'integer' if all('signed' in t for t in types) else 'other'


def predicate(n, rule):
    if rule=='blocked':
        return 'blocked'
    shapes={'DeclRefExpr':'reference','VarDecl':'binding','ParmVarDecl':'binding',
            'IntegerLiteral':'literal','ReturnStmt':'return-value','ParenExpr':'sequence',
            'CompoundStmt':'sequence','DeclStmt':'sequence'}
    if n['kind'] in shapes:
        return shapes[n['kind']]
    if rule=='sizeof':
        return 'static-size'
    if n['kind']=='UnaryOperator' and n['op'] in ('!','*'):
        return 'logical-not' if n['op']=='!' else 'dereference'
    if n['kind']=='BinaryOperator' and n['op'] in ('&&','||'):
        return 'short-circuit'
    if rule == 'conversion' and domain(n)=='other':
        return 'pointer-conversion'
    if rule in ('read','assign','project'):
        return {'read':'read-cell','assign':'write-cell','project':'project-member'}[rule]
    if rule=='compare' and domain(n)!='i32':
        return 'pending'
    if rule=='expression' and domain(n)=='other':
        return 'pending'
    if rule == 'expression' and n['kind']=='BinaryOperator' and n.get('op') in ('+','-','*'):
        return 'integer-binary'
    return {'blocked':'blocked','forkVC':'acquire','releaseVC':'release',
            'conversion':'integer-conversion','compare':'compare-i32',
            'branchVC':'scalar-branch'}.get(rule,'pending')


def generate(packet):
    g = packet['graph']
    inventory = {e['node']:e for e in packet['effects']}
    if len(inventory) != len(packet['effects']):
        raise ValueError('duplicate effect')
    out = []
    stack = [(g['tree'], g['entry'], -1)]
    while stack:
        n,block,parent = stack.pop()
        i = n['id']
        if i != len(out):
            raise ValueError('missing or duplicated occurrence')
        children = [c for c in n['children'] if c]
        edges = g['edges'].get(str(i), [])
        if edges:
            block = i
        event = inventory.pop(i,None)
        rule, obligations = classify(n,event or {})
        goals = COMMON + (['successors'] if edges else []) + obligations
        out.append(dict(domain=domain(n),predicate=predicate(n,rule),id=i, kind=n['kind'], op=n.get('op',''), effect=event,
                        inputs=[x['id'] for x in children], edges=edges,
                        when=[block,parent], rule=rule, facts={k:n.get(k) for k in FACTS},
                        goals=goals, status='blocked' if rule=='blocked' else 'open'))
        stack.extend((c,block,i) for c in reversed(children))
    if inventory:
        raise ValueError('effect outside function')
    return dict(schema='crust2.vc.1',registered=packet['registered'],entry=g['entry'],
                unitDigest=packet['unitDigest'],conditions=out,discharged=[])


def canonical(x):
    return json.dumps(x,sort_keys=True,allow_nan=False,separators=(',',':'))


def agrees(checked_packet,candidate):
    # Reject even extra fields, booleans disguised as numbers and changed outcomes.
    return canonical(generate(checked_packet))==canonical(candidate)
