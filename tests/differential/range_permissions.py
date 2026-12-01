"""Independent finite byte-set oracle for the six-byte initialized range fixture."""
from itertools import product
from pathlib import Path
import subprocess
import sys

binary = Path(sys.argv[1]).resolve()
spans = [(start, length) for start in range(7) for length in range(7-start)]

def bytes_in(span):
    start, count = span
    return set(range(start,start+count))

def lend(span, exclusive):
    return f"{'exclusive' if exclusive else 'share'},{span[0]},{span[1]}"

def check(rows):
    run = subprocess.run([binary],input="".join(ops+"\n" for ops,_,_ in rows),text=True,
                         capture_output=True,check=True)
    observations = run.stdout.splitlines()
    assert len(observations) == len(rows)
    for (ops,expected,prefix),trace in zip(rows,observations):
        parts=trace.split(";")
        assert (parts[-1]!="reject")==expected,(ops,trace,expected)
        # A reject must occur on the tested operation, after the admitted prefix.
        assert len(parts)==prefix+1,(ops,trace)

rows=[]
for a,b in product(spans,repeat=2):
    overlap=bool(bytes_in(a) & bytes_in(b))
    for x,y in product([False,True],repeat=2):
        rows.append((lend(a,x)+" "+lend(b,y),not (overlap and (x or y)),1))
    for x in (False,True):
        rows.append((lend(a,x)+f" write,{b[0]},{b[1]}",not overlap,1))
        rows.append((lend(a,x)+f" enter,{b[0]},{b[1]}",not (x and overlap),1))
for (start,count),skip,x in product(spans,range(7),[False,True]):
    span=(start,count)
    new_used=6-skip
    source=set(range(skip,6))
    dest=set(range(new_used))
    covered=bytes_in(span)
    allowed=(skip==0 or (start+count<=new_used and not (covered & dest)
                         and not (x and covered & source)))
    rows.append((lend(span,x)+f" compact,{skip}",allowed,1))
for a,b in product(spans,repeat=2):
    if bytes_in(a) & bytes_in(b): continue
    prefix=lend(a,True)+f" enter,{b[0]},{b[1]}"
    rows.extend([(prefix+" read,0,0,0",False,2),
                 (prefix+" read,1,0,0 exit read,0,0,0",True,4),
                 (prefix+" exit read,1,0,0",False,3)])
check(rows)
print(f"{len(rows)} byte-set, compaction and scoped-ticket judgments agreed")
