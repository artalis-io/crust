"""Cross-check both frozen executable outputs and replay invalid data fixtures."""
from pathlib import Path
import copy,json,re,sys
import contracts
sys.path.insert(1,str(contracts.here))
from drive import digest,canonical,explore,require,save
e=Path("evidence")
def read(name):return json.loads((e/(name+'.json')).read_bytes())
r2=read('r2-lean')
r3=read('lean')
trial=read('python')
c=read('controls')
require(canonical(r2['output'])==canonical(read('07.vc')))
require(digest(canonical(r2['output']).encode())==c['vc_sha256'])
require(r2['agreement']==c['agreement']==[True]+[False]*len(c['vc']))
require(r3['accepted']==c['accepted']==[True]+[False]*len(c['claims']))
require(r3['result']==trial['result'])
log=(e/'statements.txt').read_text()
names=re.findall(r"'Crust2.Flow\.(\w+)' (?:depends on axioms|does not depend on any axioms)",log)
require(len(names)==14 and not re.search('sorryAx|Classical.choice',log))
code=trial['code']
contract,=contracts.contracts.values()
def edit(name,fn):
    data=copy.deepcopy(contract)
    prog=copy.deepcopy(code)
    fn(prog,data)
    try:explore(prog,data)
    except ValueError as ex:return name,str(ex)
    raise RuntimeError(name)
bad=dict([
    edit('noDescriptor',lambda p,d:d['cases'][0][2].clear()),
    edit('wrongInstance',lambda p,d:d['cases'][0][2].__setitem__(0,(48,8,'nil'))),
    edit('wrongSize',lambda p,d:d.update(extent=d['extent']-1)),
    edit('absentRelease',lambda p,d:p.pop(-2)),
    edit('falseOutcome',lambda p,d:d['cases'][0][3][0][0].clear()),
    edit('wrongLayout',lambda p,d:d['cases'][0][2].__setitem__(0,(56,8,'instanceRef'))),
    edit('wrongProvider',lambda p,d:p[-2].__setitem__(2,0))])
save(e/'crosscheck.json',dict(statements=names,python_adversarial=bad,r2=len(c['vc']),r3=len(c['claims']),
  result=trial['result'],seconds=trial['seconds'],lean_ns=r3['ns'],counts=trial['cost']['counts']))
