"""Measure admission of two real, unchanged TUs at one frozen engine revision.

The overlay is a probe of the nearest expressible ABI. It deliberately omits
unrepresentable input/output permissions. Acceptance would be a test failure.
"""
import argparse
import hashlib
import json
from pathlib import Path
import subprocess
import sys
import tempfile
import time

HERE = Path(__file__).resolve().parent
ROOT = HERE.parents[1]
TARGETS = {
    "bitnet": {
        "source": "src/backend_session.c",
        "sha256":"50452f644d456221196683b51861d28304a702a2b1d0d1a916c70122235bad06",
        "record":"BnBackendSession", "child":"gpu_lowering_values", "capacity":"cap_gpu_lowering_values",
        "entries":["bn_backend_session_create","bn_backend_session_ensure_gpu_lowering_values","bn_backend_session_free"],
        "primitives":["malloc","realloc","free"],
        "client":"""#include "backend_session.h"
void probe(void) {
    BnBackendSession *p = bn_backend_session_create();
    if (!p) return;
    void *view;
    int count;
    if (bn_backend_session_ensure_gpu_lowering_values(p, 1, 16, &view, &count) == 0)
        (void)view;
    bn_backend_session_free(p);
}
"""},
    "keel": {
        "source":"src/protocols/http/http_body_reader_buffer.c",
        "sha256":"44b4eebf3cb956ec100ca827047fcf19e50c8d7ca1d3cdc2c362e970534ed18b",
        "record":"KlHttpBufReader","child":"data","capacity":"cap",
        "entries":["kl_http_body_reader_buffer","buf_on_data","buf_destroy"],
        "primitives":["kl_malloc","kl_realloc","kl_free"],
        "client":"""#include <keel/http_body_reader.h>
void probe(KlAllocator *a) {
    KlHttpBodyReader *p = kl_http_body_reader_buffer(a, NULL, NULL);
    if (!p) return;
    p->on_data(p, "x", 1);
    p->destroy(p);
}
"""},
}


def digest(path):
    return hashlib.sha256(path.read_bytes()).hexdigest()


def engine_manifest(args):
    files = [args.kernel, args.audit, *sorted((ROOT/"src/contracts").glob("*.py")),
             ROOT/"src/admission/translation.py"]
    return {p.name: digest(p) for p in files}


def run(args, target, checkout):
    spec = TARGETS[target]
    source = checkout/spec["source"]
    if digest(source) != spec["sha256"]:
        raise ValueError(f"{target} source content differs from qualification target")
    sha = subprocess.check_output(["git","-C",checkout,"rev-parse","HEAD"],text=True).strip()
    roles = spec["entries"]
    hooks = spec["primitives"]
    overlay = {
        "version":2,
        "primitives":{k:{"effect":effect,"family":"heap"} for k,effect in zip(
            hooks,("allocate_nullable","replace_positive","release"),strict=True)},
        "resources":{"pkg":{"record":spec["record"],"family":"heap","fields":{
            spec["child"]:{"kind":"owned_array","count":spec["capacity"]},spec["capacity"]:{"kind":"size"}}}},
        "functions":{
            roles[0]:{"effect":"construct","resource":"pkg","parameters":[]},
            roles[1]:{"effect":"mutate","resource":"pkg","parameters":["package","size"]},
            roles[2]:{"effect":"consume","resource":"pkg","evidence":"definition"},
            "probe":{"effect":"client","parameters":[]}}}
    with tempfile.TemporaryDirectory() as work:
        work = Path(work)
        client = work/"client.c"
        client.write_text(spec["client"])
        contract = work/"contracts.json"
        contract.write_text(json.dumps(overlay))
        includes = ["-I",checkout/"include","-I",checkout/"src"]
        subprocess.run([args.clang,"-std=c11","-fsyntax-only",*includes,source,client],check=True)
        cmd = [sys.executable, "-B", ROOT/"src/contracts/check.py", "--contracts",contract,
               "--source",source,"--client",client,"--kernel",args.kernel,"--audit",args.audit,
               "--clang",args.clang,*includes]
        for system in args.system:
            cmd.extend(["--system",system])
        start = time.perf_counter()
        result = subprocess.run(cmd,text=True,capture_output=True,timeout=90)
        elapsed = round(1000*(time.perf_counter()-start))
        report = json.loads(result.stdout)
        if report["status"] != "unsupported" or result.returncode == 0:
            raise ValueError(f"unrepresented {target} obligations escaped admission: {report}")
        return {"target":target,"revision":sha,"source":spec["source"],"sha256":digest(source),
                "syntax":"passed","status":report["status"],"message":report.get("reason"),
                "checked_ms":elapsed, "contract":overlay}


def main():
    parser = argparse.ArgumentParser(description=__doc__)
    for n in ("kernel","audit","clang","bitnet","keel"):
        parser.add_argument("--"+n,type=Path,required=True)
    parser.add_argument("--system",action="append",default=[])
    args=parser.parse_args()
    baseline=engine_manifest(args)
    trials=[run(args,name,getattr(args,name).resolve()) for name in TARGETS]
    if engine_manifest(args) != baseline:
        raise ValueError("verifier changed during frozen experiment")
    print(json.dumps({"frozen":baseline,"trials":trials},indent=2))


if __name__ == "__main__":
    main()
