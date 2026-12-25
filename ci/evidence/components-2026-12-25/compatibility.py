"""Compare the published and current standalone adapters. No new contract input."""
import copy,hashlib,json,sys,subprocess
from collections import Counter
from pathlib import Path
sys.path.insert(0,'src/contracts')
from function_effects import normalize
from schema import Unsupported
baseline = subprocess.check_output(['git','show','98ca598:src/contracts/function_effects.py'])
scope = {}
exec(compile(baseline,'98ca598:function_effects.py','exec'),scope)
def checked(fn,r):
    try:return 'normalized',fn(copy.deepcopy(r))
    except (ValueError,TypeError,KeyError) as e:return 'refused',str(e)
def digest(value):
    return hashlib.sha256(json.dumps(value,sort_keys=True,separators=(',',':')).encode()).hexdigest()
files = sorted(Path('tests/contracts').rglob('*.json'))
files += sorted(Path('ci/evidence/scalar-fields-2026-12-22').glob('*.contract.json'))
files += sorted(Path('tests/ownership_adoption/generality/attempts').glob('*/prep-*.contract.json'))
files += sorted(Path('ci/evidence/websocket-server-2026-12-24/attempts').glob('*/[AB].json'))
audit=[]
for path in files:
    try: rows=json.loads(path.read_bytes())
    except (ValueError,UnicodeError):continue
    if not isinstance(rows,list):continue
    for i,r in enumerate(rows):
        if not isinstance(r,dict) or 'function' not in r or 'evidence' not in r:continue
        outcome,x=checked(scope['normalize'],r)
        assert checked(normalize,r)==(outcome,x), (path,i)
        kind=x.get('effect','unbound') if isinstance(x,dict) else outcome
        audit.append(dict(path=str(path),row=i,effect=kind,original=digest(r),normalized=digest(x)))
result = dict(baseline=hashlib.sha256(baseline).hexdigest(),rows=len(audit),by_effect=Counter(r['effect'] for r in audit))
print(result)
Path(sys.argv[1]).write_text(json.dumps(dict(**result,audit=audit),indent=1)+'\n')
