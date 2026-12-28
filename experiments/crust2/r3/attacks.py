"""Semantic controls independent of the trusted-input comparison."""
import copy
from contracts import contracts,packet
from project import lower
from execute import explore

def controls():
    refused={}
    def challenge(i,name,mutation):
        c=copy.deepcopy(contracts[i])
        code=lower(packet(i),c)[0]
        mutation(code,c['cases'])
        try:
            explore(code,c)
        except (ValueError,IndexError) as ex:
            refused[name]=str(ex)
        else:
            raise RuntimeError(name)
    def replace(node,*op):
        def patch(p,_):
            j,=[k for k,v in enumerate(p) if v[0]==node]
            p[j]=(node,*op)
        return patch
    challenge(3,'missing failure',lambda _,a:a[2][3].pop(1))
    challenge(3,'missing success',lambda _,a:a[1][3].pop(0))
    challenge(3,'inverted comparison',replace(14,'cmp',False))
    challenge(3,'unjustified join',lambda _,a:a[1][3].__setitem__(0,a[3][3][0]))
    challenge(3,'incompatible guard',lambda _,a:a[2][0].__setitem__(0,0))
    challenge(3,'empty domain',lambda _,a:a[2][0].__setitem__(0,10))
    challenge(3,'overflowing domain',lambda _,a:a[2][0].__setitem__(1,2**31))
    challenge(3,'incorrect null arm skip',replace(42,'test',0))
    challenge(3,'lost ownership',replace(63,'exit',False))
    challenge(3,'overlapping write',replace(58,'project',0,8))
    challenge(3,'unaligned storage',replace(52,'project',3,4))
    challenge(3,'undersized object',replace(37,'bytes',8))
    challenge(3,'unsupported effect',replace(51,'unknown'))
    challenge(3,'duplicate acquisition',lambda p,_:p.__setitem__(slice(-16,-16),[(90,'provider',1),(91,'ref',2),(92,'read'),(93,'bytes',16),(94,'obtainBytes',1)]))
    challenge(2,'missing destruction',replace(14,'nop'))
    challenge(2,'different allocator symbol',replace(14,'dropBytes',0))
    challenge(2,'wrong session extent',replace(22,'bytes',16))
    challenge(4,'missing null return',replace(7,'nop'))
    challenge(4,'uninitialized descriptor',lambda _,a:a[1][2].clear())
    challenge(4,'unbound descriptor',lambda _,a:a[1][2].__setitem__(0,(8,8,'nil')))
    challenge(4,'stale lifetime',lambda p,_:p.__setitem__(slice(-1,-1),p[next(j for j,v in enumerate(p) if v[0]==15):-1]))
    return refused
