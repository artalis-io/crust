"""Enumerate source definitions only. No compiler or verification attempts."""
import hashlib,json,re,sys,subprocess
from pathlib import Path
pin='ee63966dcffc2f9392d22fb4d2d8f1f1cf8a3278'
def read(p):
    return subprocess.check_output(['git','-C',sys.argv[1],'show',pin+':'+p])
def digest(b):return hashlib.sha256(b).hexdigest()
manifest='integrations/non-test-files.manifest'
paths=[s for s in read(manifest).decode().splitlines() if re.fullmatch('integrations/(?!platform/)[^/]+/[^/]+/[^/]+[.]c',s)]
files={}
rows=[]
for path in paths:
    raw=read(path)
    files[path]=digest(raw)
    src=raw.decode()
    code=re.sub(r"""(?s)/\*.*?\*/|//[^\n]*|"(?:\\.|[^"\\])*"|'(?:\\.|[^'\\])*'""",lambda m:re.sub('[^\n]',' ',m[0]),src)
    calls=list(re.finditer(r'\bkl_(malloc|free|realloc|calloc)\s*\(',code))
    defs=list(re.finditer(r'(?m)^[A-Za-z_][\w \t*]*?[ *](\w+)\s*\([^;{}]*?\)\s*\{',code))
    groups={}
    for c in calls:
        f=next(d for d in reversed(defs) if d.end()<=c.start())
        end=code.index('\n}',f.end())+2
        assert c.end()<end,(path,f[1],code[c.start():c.end()])
        groups.setdefault((f.start(),end,f[1]),[]).append([src.count('\n',0,c.start())+1,c[1]])
    for (a,b,name),sites in groups.items():
        rows.append(dict(file=path,function=name,start=src.count('\n',0,a)+1,end=src.count('\n',0,b)+1,sha256=digest(src[a:b].encode()),sites=sites))
print(json.dumps(dict(pin=pin,manifest_sha256=digest(read(manifest)),files=files,rows=rows),indent=2))
