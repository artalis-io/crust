"""Small independent integer oracle for the native scalar proof domain."""
from itertools import product
from pathlib import Path
import sys
sys.path.insert(0,str(Path(__file__).resolve().parents[2]/"src/contracts"))
from arithmetic import Scalars, impossible
from lower import PathState, Value

# Exercise the conservative intervals that may temporarily cross zero before
# a path-specific affine bound proves an unsigned operation representable.
domain=Scalars({"unsigned int":(0,(1<<32)-1),"unsigned long":(0,(1<<64)-1)})
left=Value(("parameter",0),"unsigned int")
right=Value(("parameter",1),"unsigned int")
pairs=[(a,b) for a in range(-2,3) for b in range(a,3)]
for (a,b),(c,d) in product(pairs,repeat=2):
    state=PathState(0,bounds={left.term:(a,b),right.term:(c,d)})
    actual=domain.interval(state,Value(("product",left,right),"unsigned int"))
    products=[i*j for i in range(a,b+1) for j in range(c,d+1)]
    assert actual==(min(products),max(products))
cast=Value(("cast",left,"unsigned int"),"unsigned long")
assert domain.interval(PathState(0,bounds={left.term:(-1,2)}),cast)==(0,(1<<32)-1)

# Enumerate the finite box directly; rational elimination may conservatively
# leave a conjunction open but may never declare an integer witness impossible.
terms=[{"x":a,"y":b,None:c} for a,b,c in product(range(-1,2),repeat=3)]
bounds=[{"x":1,None:-2},{"x":-1,None:-2},{"y":1,None:-2},{"y":-1,None:-2}]
points=list(product(range(-2,3),repeat=2))
for p,q in product(terms,repeat=2):
    witness=any(all(r["x"]*x+r["y"]*y+r[None]<=0 for r in (p,q)) for x,y in points)
    assert not(witness and impossible([*bounds,p,q]))
print(f"{len(pairs)**2} product intervals and {len(terms)**2} affine systems checked")

# Distinguish original signed binding, intermediate modulo and exact widening.
# Replaying the same box as if the intermediate modulus were 2^64 is invalid.
from arithmetic import Decision
u32,u64,s32 = "unsigned int","unsigned long","int"
domain=Scalars({s32:(-(1<<31),(1<<31)-1),u32:(0,(1<<32)-1),u64:(0,(1<<64)-1)})
x=Value(("parameter",0),s32)
state=PathState(0,bounds={x.term:(-1,2)})
u=domain.convert(state,x,u32)
v=domain.convert(state,u,u64)
assert domain.box_witness(state,"fit:u64r4",v)["postfix"] == (
    "var:s32r3:0:-1:2 cast:u32r3:0:4294967295 cast:u64r4:0:4294967295 math_fit:u64r4")
traces=[]
assert domain.decide(state,x,domain.integer(3,s32),True,
                     box=lambda op,*args: traces.append(domain.box_witness(state,op,*args))) == Decision.ESTABLISHED
assert traces[0]["postfix"] == "var:s32r3:0:-1:2 lit:s32r3:3 math_lt"
