"""Experimental, independent, non-native evaluation of a projected operation list."""
from project import require

def explore(code,contract):
    receipts=[]
    for case,(bounds,args,initial,allowed) in enumerate(contract['cases']):
        lo,hi=bounds
        require(-2**31<=lo<=hi<2**31,'empty or invalid scalar domain')
        tasks=[(0,dict(enumerate(args,1)),list(initial),contract['extent'] if 'root' in args else 0,
                0,[],[],[])]
        while tasks:
            pc,env,fields,n,g,stk,events,path=tasks.pop()
            def valid_root(v):
                return v==('owner',g) and n>0
            def place(v):
                if v[0]=='var':
                    require(v[1] in env,'undefined local')
                    return None
                require(v[0]=='loc' and valid_root(v[1]),'invalid access')
                return v[2:]
            while pc<len(code):
                i,op,*a=code[pc];pc+=1
                path.append(i)
                if op=='nop':continue
                if op=='ref':stk.append(('var',a[0]))
                elif op=='num':stk.append(a[0])
                elif op in ('provider','bytes'):stk.append((op,a[0]))
                elif op=='read':
                    loc=stk.pop();key=place(loc)
                    if key is None:
                        val=env[loc[1]]
                        stk.append(('owner',0) if val=='root' else val)
                    else:
                        matches=[v for p,w,v in fields if (p,w)==key]
                        require(len(matches)==1,'missing or ambiguous field')
                        value,=matches
                        stk.append(value)
                elif op=='bind':
                    require(a[0] not in env)
                    env[a[0]]=stk.pop()
                elif op=='project':
                    ptr=stk.pop();offset,width=a
                    require(valid_root(ptr) and width in [4,8] and 0<=offset<=n-width and offset%width==0,'invalid footprint')
                    stk.append(('loc',ptr,offset,width))
                elif op=='put':
                    v=stk.pop();loc=stk.pop();key=place(loc)
                    if key is None:env[loc[1]]=v
                    else:
                        o,w=key
                        require(all(p+k<=o or o+w<=p for p,k,_ in fields),'field overlap')
                        fields.insert(0,(o,w,v))
                elif op=='invert':
                    x=stk.pop()
                    require(x in ['nil','instanceRef'] or valid_root(x))
                    stk.append(int(x=='nil'))
                elif op=='nullCast':
                    require(stk.pop() in [0,'nil'])
                    stk.append('nil')
                elif op=='cmp':
                    y=stk.pop();x=stk.pop()
                    left,right=bounds if x=='input' else (x,x)
                    require(-2**31<=left<=right<2**31 and -2**31<=y<2**31)
                    # Strictly separate interval and threshold, or refuse to join.
                    if a[0]:
                        require(right<y or left>=y,'not uniform')
                        stk.append(int(right<y))
                    else:
                        require(left>y or right<=y)
                        stk.append(int(left>y))
                elif op=='test':
                    cond,=stk;stk=[]
                    require(type(cond)==int)
                    if not cond:pc+=a[0]
                elif op in ('obtainBytes','dropBytes'):
                    kind,amount=stk.pop()
                    require(kind=='bytes' and 0<amount<2**64)
                    if op=='dropBytes':
                        require(valid_root(stk.pop()) and amount==n,'incorrect live root or release size')
                    require(stk==[('provider',a[0]),'instanceRef'],'provider identity or descriptor')
                    stk=[]
                    if op=='obtainBytes':
                        require(n==0,'occupied owner')
                        tasks.append((pc,env.copy(),fields.copy(),0,g,['nil'],events+[0],path.copy()))
                        n=amount;events.append(1);stk.append(('owner',g))
                    else:
                        fields=[];n=0;g+=1;events.append(2)
                elif op=='exit':
                    ret=stk.pop() if a[0] else 'void'
                    require(not stk and (valid_root(ret) or (n==0 and not fields and ret in ['void','nil'])),'return imbalance')
                    out=(events,'root' if ret==('owner',0) else ret,n,fields)
                    require(out in allowed,'postcondition')
                    receipts.append([case,path,events])
                    break
                else:raise ValueError('unknown effect')
            else:raise ValueError('missing return')
    return receipts
