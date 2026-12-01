"""The public span must cease to be accessible when this callback returns."""
import tempfile
from pathlib import Path
import sys
root=Path(__file__).resolve().parents[2]
sys.path.insert(0,str(root/"src/production"))
from translation import Translation
from view_callback import check_callback

cases=[
    ("if(n>0) return p[n-1]; return 0;", True),
    ("if(n>=2) return p[1]; return 0;", True),
    ("return p[0];",False),
    ("if(n) return p[n]; return 0;",False),
    ("saved=p; return 0;",False),
    ("holder.field=p; return 0;",False),
    ("retain(p); return 0;",False),
    ("cb(p,n); return 0;",False),
    ("destroy(); return 0;",False),
    ("return (int)(unsigned long)p;",False),
    ("((char *)p)[0]=1; return 0;",False),
]
clang,audit=sys.argv[1:]
with tempfile.TemporaryDirectory() as tmp:
    path=Path(tmp)/"callbacks.c"
    for code,ok in cases:
        path.write_text("typedef __SIZE_TYPE__ size_t; const char *saved; struct {const char *field;} holder;"
            "void retain(const char *); void destroy(void); int (*cb)(const char *,size_t);"
            "int use(const char *p,size_t n){"+code+"}")
        t=Translation(clang,[path],[],[],[])
        try:
            ast,_=t.parse(path,audit,["use"])
            try:
                result=check_callback(ast,"use",t.size_width())
            except ValueError:
                assert not ok,code
            else:
                assert ok and result["read_paths"],code
        finally:
            t.close()
print(f"{len(cases)} C span callback cases passed")
