"""Static cancellation regressions on temporary production source copies."""
import sys
import tempfile
from pathlib import Path
sys.path.insert(0,str(Path(__file__).resolve().parents[2]/"src/production"))
from retirement12 import verify
from translation import Translation

clang,audit,h,*systems=sys.argv[1:]
h=Path(h).resolve()
wrapper=h/"src/hull/cap/body.c"
driver=h/"src/hull/runtime/lua/mod_request.c"
cases=[
    (wrapper,"w->on_resume = NULL;","w->on_resume = fn;"),
    (wrapper,"w->resume_ctx = NULL;","w->resume_ctx = ctx;"),
    (wrapper,"fn(ctx, reason);","fn(w, reason);"),
    (wrapper,"mp_fire_park(w, HL_MP_RESUME_CANCEL);","mp_fire_park(w, HL_MP_RESUME_DONE);"),
    (wrapper,"kl_free(w->alloc, w, sizeof(*w));","kl_free(w->alloc, w, sizeof(w));"),
    (driver,"reason == HL_MP_RESUME_CANCEL","reason != HL_MP_RESUME_CANCEL"),
    (driver,"if (cont->cancel)  cont->cancel(cont);","if (cont->resume) cont->resume(cont, NULL);"),
    (driver,"if (cont->destroy) cont->destroy(cont);","if (cont->destroy) cont->destroy(cont); if (cont->cancel) cont->cancel(cont);")
]
with tempfile.TemporaryDirectory() as tmp:
    files=[]
    for i,(p,old,new) in enumerate(cases):
        s=p.read_text()
        assert old in s
        changed=Path(tmp)/f"cancel{i}.c"
        changed.write_text(s.replace(old,new,1))
        files.append(changed)
    tx=Translation(clang,[wrapper,driver,*files],[h/d for d in ("include","vendor/lua","vendor/keel/include","vendor/sh_arena")]+[driver.parent],
                   [driver.parent],systems)
    try:
        assert verify(tx,wrapper,driver,audit)["physical_retirement"]=="unverified"
        for (src,_,_),trial in zip(cases,files):
            try: verify(tx,trial if src==wrapper else wrapper,trial if src==driver else driver,audit)
            except ValueError as exc:
                if trial == files[3]:
                    assert "HL_MP_RESUME_DONE" in str(exc) or "release order" in str(exc), exc
                    continue
                assert any(t in str(exc) for t in ("registration must","release order","select cancel")),exc
            else: raise AssertionError(trial)
    finally:tx.close()
print(f"{len(cases)} source-level cancellation and release corruptions rejected")
