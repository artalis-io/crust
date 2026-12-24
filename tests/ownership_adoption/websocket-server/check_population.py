"""Read-only registration check. Does not invoke CRust or run adoption attempts."""
import hashlib
import json
from pathlib import Path
import re
import subprocess
import sys
import tempfile

UNIT = "src/protocols/websocket/http_server_ws.c"
PIN = "ee63966dcffc2f9392d22fb4d2d8f1f1cf8a3278"
INCLUDES = ["build/alloc_config/8", "include", "src", "src/protocols/http",
            "src/protocols/http2", "vendor/llhttp", "src/protocols/websocket"]


def sha(raw):
    return hashlib.sha256(raw).hexdigest()


def population(root, compiler):
    def git(*args):
        return subprocess.check_output(["git", "-C", root, *args])
    if git("rev-parse","HEAD").decode().strip() != PIN or git("status","--porcelain","-uno"):
        raise ValueError("requires clean tracked files at the registered revision")
    data = (root / UNIT).read_bytes()
    if data != git("show", PIN + ":" + UNIT):
        raise ValueError("source mismatch")
    with tempfile.TemporaryDirectory() as work:
        dep = Path(work)/"inputs.d"
        args = ["-std=c11","-Xclang","-ast-dump=json","-fsyntax-only"]
        args += [x for i in INCLUDES for x in ("-I",i)]
        env = {"PATH":"/usr/bin:/bin","LC_ALL":"C","TMPDIR":work}
        def clang(*flags):
            return subprocess.check_output([compiler,*flags],cwd=root,env=env)
        ast = json.loads(clang(*args,"-MMD","-MF",dep,UNIT))
        paths = dep.read_text().replace(chr(92)+"\n"," ").split()[1:]
        headers = {}
        for path in sorted(set(paths)-{UNIT}):
            f = (root/path).resolve(strict=True)
            rel = f.relative_to(root).as_posix()
            raw = f.read_bytes()
            if rel != INCLUDES[0]+"/keel/alloc_config.h" and git("show", PIN+":"+rel)!=raw:
                raise ValueError(rel)
            headers[rel] = sha(raw)
        functions = []
        for f in ast["inner"]:
            if f["kind"]!="FunctionDecl" or "includedFrom" in f["loc"]:
                continue
            body = [c for c in f.get("inner",[]) if c["kind"]=="CompoundStmt"]
            if not body:
                continue
            first = f["range"]["begin"]["offset"]
            start = body[0]["range"]["begin"]["offset"]
            end = body[0]["range"]["end"]["offset"]+1
            if data[start:start+1]!=b"{" or data[end-1:end]!=b"}":
                raise ValueError(f["name"])
            functions.append(dict(function=f["name"], signature=f["type"]["qualType"],
                linkage="internal" if f.get("storageClass")=="static" else "external",
                attempt=len(functions)+1, lines=[1+data[:first].count(b"\n"),1+data[:end].count(b"\n")],
                definition_sha256=sha(data[first:end]),body_sha256=sha(data[start:end])))
        return dict(keel_revision=PIN,unit=UNIT,unit_sha256=sha(data),headers=headers,
                    compiler=clang("--version").decode().splitlines()[0],target=clang("-dumpmachine").decode().strip(),
                    flags=args,functions=functions)


if __name__=="__main__":
    actual=population(Path(sys.argv[1]).resolve(), Path(sys.argv[2]).resolve())
    base=Path(__file__).resolve().parent
    expected=json.loads((base/"registration.json").read_text())
    for f in actual["functions"]:
        row=expected["functions"][f["attempt"]-1]
        if not row.get("property") or not row.get("category") or not row.get("review"):
            raise ValueError("missing property review")
        f.update({k:row[k] for k in ("category","property","review")})
    if actual!=expected or len(actual["functions"])!=33:
        raise ValueError("registered source, configuration or population drift")
    print("33 definitions in source order, all identities matched")
