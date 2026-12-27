"""Audit preserved attempts and overlay only the reviewed, paired encodings."""
import hashlib
import json
from pathlib import Path
import sys
import statistics
root = Path(__file__).resolve().parent
repo = Path.cwd()
old = repo/'ci/evidence/websocket-server-2026-12-24'
http = repo/'ci/evidence/generality-l1-2026-12-24'
reg = repo/'tests/ownership_adoption/websocket-server'
def read(p):
    return json.loads(p.read_bytes())
def sha(p):
    return hashlib.sha256(p.read_bytes()).hexdigest()
def save(p, data):
    p.write_text(json.dumps(data,indent=2,sort_keys=True)+'\n')

def diagnostic(x):
    # Compare diagnostics from isolated pinned clones. Never modify receipts.
    return json.dumps(x,sort_keys=True).replace('/private/tmp/growth.2PZi2k/replay-keel/src/protocols/',
              '/private/tmp/crust-c9-review.km9Rq3/bench-keel/src/protocols/')

def audit(stage):
    d = root/stage
    h = read(d/'http/rerun.json')
    assert diagnostic(h['rows'])==diagnostic(read(http/'rerun.json')['rows']) and len(h['rows'])==52
    rows = read(old/'results.json')
    assert len(rows)==33 and len(list((d/'ws').glob('*/*.run.json')))==44
    receipts = root/'release/components'
    attempts = []
    roll = []
    for r,slot in zip(rows,read(reg/'schedule.json'),strict=True):
        assert r['function']==slot['function'] and r['property_sha256']==slot['property_sha256']
        f = r['function']
        folder = Path(r['evidence']).name
        for suffix in r['attempts']:
            a = d/'ws'/folder
            b = old/'attempts'/folder
            if not (b/(suffix+'.run.json')).exists():
                continue
            assert sha(a/(suffix+'.json'))==sha(b/(suffix+'.json'))
            m,n=[read(path/(suffix+'.run.json')) for path in (a,b)]
            for route in ['native','reference']:
                assert all(diagnostic(n[route][k])==diagnostic(m[route][k]) for k in ('reason','failure','code','status'))
                assert m[route]['code']==2
                attempts.append(dict(function=f,track=suffix,route=route,wall=m[route]['wall'],
                    input=sha(a/(suffix+'.json')),reason=m[route]['reason']))
        best = dict(r['furthest'])
        first = dict(r['attempts']['A']['joint'])
        passed = slot['row'] in (2,3,4)
        growth = slot['row']==18
        premises = []
        if passed:
            assert slot['permitted_B']==[]
            native,ref=[read(receipts/(f+'.'+z+'.json')) for z in ('native','reference')]
            assert native['status']=='components_native_verified' and ref['status']=='components_reference_verified'
            assert native['graph']==ref['graph'] and native['contract']==ref['contract']
            assert native['contracts_sha256']==sha(repo/'tests/contracts/components'/(f+'.contract'))
            assert read(receipts/'qualification.json')['target '+f]['property']==r['property']
            premises = [native['contract']['permissions'][0],*native['contract']['entry']['requires'],
                        native['contract']['entry']['initialized']]
            best = first = {k: True for k in ('form','receiver','signature','layout','lowering','resource')}
        if growth:
            assert slot['permitted_B']==['B2']
            native,ref=[read(root/'release/growth'/(f+'.'+z+'.json')) for z in ('native','reference')]
            assert native['status']=='components_native_verified' and ref['status']=='components_reference_verified'
            assert native['graph']==ref['graph'] and native['contract']==ref['contract']
            assert native['contracts_sha256']==sha(repo/'tests/contracts/growth/grow.contract')
            assert native['projected_provider']==ref['projected_provider']
            assert all(x['passed'] for x in read(root/'release/growth/qualification.json').values())
            c=native['contract']
            premises=[c['permissions'][0],*c['entry']['requires'],*c['effects'][0]['requires']]
            best={k: True for k in ('form','receiver','signature','layout','lowering','resource')}
        roll.append(dict(function=f,property_sha256=r['property_sha256'],original_submission=r['furthest'],
            A=first,best=best,verified_original_under_registered_access=passed,
            verified_B_including_reuse=passed or growth,incremental_B=growth,partial=False,
            premises=premises,discharged=False,meaningful_transition=growth))
    assert len(attempts)==88
    def totals(track):
        return {k:sum(r[track][k] is True for r in roll) for k in ['form','receiver','signature','layout','lowering','resource']}
    report = dict(stage=stage,http=h['totals'],http_layout=17,http_rows_equal_modulo_clone_path=True,
          ws_A=totals('A'),ws_best=totals('best'),ws_original_reasons_equal_modulo_clone_path=True,
          ws_original_invocations=len(attempts),ws_original_seconds=sum(x['wall'] for x in attempts),
          ws_verified_under_registered_access=sum(r['verified_original_under_registered_access'] for r in roll),
          ws_incremental_B=sum(r['incremental_B'] for r in roll),ws_partial=0,ws_checked_transitions=sum(r['meaningful_transition'] for r in roll),
          ws_rows=roll,ws_invocations=attempts)
    save(d/'measurement.json',report)
    print({k:v for k,v in report.items() if not isinstance(v,list)})

for stage in sys.argv[1:] or ['rerun']:
    audit(stage)
