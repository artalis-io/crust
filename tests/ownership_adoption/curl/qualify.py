"""Read-only curl 8.11.1 native and frozen-engine experiment on LP64 macOS."""
import argparse
import hashlib
import json
from pathlib import Path
import subprocess
import tempfile
import time

FIXTURES = Path(__file__).resolve().parent
REPO = FIXTURES.parents[2]
FILES = {
    "lib/strdup.c":"4306c4f07e9fa9f6aee04938bfa3aa2ea4fb511879311c3b1b52d1eb4143c264",
    "lib/strdup.h":"93e28c173de75c3df282e3cd48757d7d1a13444d2aacde0ef1e56ba276b50c52",
    "lib/dynbuf.h":"8a2ccb551cee7fb3b70856e09ebb3b5192d024bfaee5156ef32cbccc39f56eb0",
    "lib/dynbuf.c":"595fb4e1a649b5b3d80fb4d99f4c02a9ca27a03a2e756cd912eff694afb13166",
    "lib/curl_get_line.c":"aea10d0a21fc6e795db80398c1fb8028b199385a596e2dd7de69a8d0592f6313",
}

def digest(p):
    return hashlib.sha256(p.read_bytes()).hexdigest()

def manifest(build):
    paths = [build/"src/contracts/crust-contracts",build/"src/kernel/crust-ir",
             build/"src/admission/libcrust-admission-audit.so",
             REPO/"formal/lean/ResourceCFG.lean", REPO/"formal/lean/Ownership.lean",
             REPO/"src/admission/translation.py",*sorted((REPO/"src/contracts").glob("*.py"))]
    return {p.name:digest(p) for p in paths}

def probe(args, client, overlay=None):
    overlay = overlay or FIXTURES/"effects.json"
    command = [args.build/"src/contracts/crust-contracts","--source",args.curl/"lib/dynbuf.c",
               "--client",client,"--contracts",overlay,"-I",args.curl/"lib",
               "-I",args.curl/"include","-I",FIXTURES,"--system",args.system]
    start = time.monotonic()
    run = subprocess.run(command,text=True,capture_output=True,timeout=120)
    report = json.loads(run.stdout)
    if run.returncode != 2 or report.get("status") != "unsupported":
        raise RuntimeError(("unexpected adoption verdict",run.returncode,report.get("reason")))
    if report["reason"].startswith("Clang rejected production TU"):
        raise RuntimeError(("qualification TU failed to compile", report["reason"]))
    return {"status":report["status"],"reason":report["reason"],
            "milliseconds":round(1000*(time.monotonic()-start)),"client_sha256":digest(client)}

def resize_client(args, folder, fixture):
    client = REPO / "tests/contracts/conditional/client.c"
    name = "Curl_saferealloc"
    declarations = '#include "profile.h"\n#include "strdup.h"'
    source = (fixture/"provider.c").read_text()
    source = source.replace("void *resize_bytes(void *, size_t);", declarations).replace("resize_bytes(", name+"(")
    assert source.count("        release_bytes(p->data);") == 1
    spec = json.loads((fixture/"effects.json").read_text())
    spec["primitives"][name] = spec["primitives"].pop("resize_bytes")
    result = {}
    for frees_old, policy, want in [(False,"consume","verified_with_trust"),
                                    (False,"preserve","rejected"), (True,"consume","rejected")]:
        producer, overlay = folder/"provider.c", folder/"resize.json"
        producer.write_text(source if frees_old else source.replace("        release_bytes(p->data);\n", ""))
        spec["primitives"][name]["on_live_failure"] = policy
        overlay.write_text(json.dumps(spec))
        command = [args.build/"src/contracts/crust-contracts","--source",producer,"--client",client,
                   "--contracts",overlay,"-I",FIXTURES,"-I",args.curl/"lib","-I",args.curl/"include",
                   "--system",args.system]
        if args.lean:
            command.extend(["--lean",args.lean])
        started = time.monotonic()
        run = subprocess.run(command, capture_output=True,text=True,timeout=240)
        elapsed = round(1000 * (time.monotonic() - started))
        report = json.loads(run.stdout)
        if report["status"] != want or (run.returncode == 0) != (want == "verified_with_trust"):
            raise RuntimeError((policy,frees_old,run.returncode,report))
        record = {"policy":policy,"caller_frees_old_on_failure":frees_old,"status":want,
                  "source_sha256":digest(producer),"overlay_sha256":digest(overlay),
                  "milliseconds":elapsed}
        if run.returncode:
            record["reason"] = report["reason"]
        else:
            assert report["trusted"]["primitives"][name] == spec["primitives"][name]
            assert report["established"]["client"]["initial_inventory"] == []
            record["trusted_primitives"] = report["trusted"]["primitives"]
            record["checked_functions"] = {role: entry["function"] for role,entry in report["established"].items()}
            if fixture.name == "metadata":
                stores = report["established"]["constructor"]["source_call_correspondence"]["byte_stores"]
                assert stores["metadata_index_sites"] == 2 and stores["postincrement_sites"] == 1
                record["metadata_index_sites"] = stores["metadata_index_sites"]
                record["postincrement_sites"] = stores["postincrement_sites"]
            if args.lean:
                proof = report["independent_witness_checking"]
                record["model_sha256"] = proof["model_sha256"]
                record["ownership_witness_bytes"] = {role:len(f["facts"].encode("utf-8"))
                                                     for role,f in proof["functions"].items()}
                record["arithmetic"] = {role:f["graph_arithmetic"]["all_cfg_arithmetic_obligations"]
                                        for role,f in proof["functions"].items()}
        result[f"{policy}_{'free' if frees_old else 'return'}"] = record
    return result

def main():
    parser = argparse.ArgumentParser(description=__doc__)
    for name in ("build","curl","clang","system"):
        parser.add_argument("--"+name,required=True,type=Path)
    parser.add_argument("--lean",type=Path,help="independently replay the constructed wrapper-client CFG")
    args = parser.parse_args()
    if args.lean:
        args.lean=args.lean.resolve()
    args.curl,args.build = args.curl.resolve(),args.build.resolve()
    for name,expected in FILES.items():
        if digest(args.curl/name) != expected: raise ValueError(f"Unqualified source: {name}")
    before = manifest(args.build)
    client = FIXTURES/"public_client.c"
    flags = [args.clang,"-std=c11","-pedantic-errors","-Werror","-I",args.curl/"include",
             "-I",args.curl/"lib","-I",FIXTURES]
    with tempfile.TemporaryDirectory() as temp:
        native = Path(temp)/"native"
        subprocess.run([*flags,"-O1","-g","-fsanitize=address,undefined","-ffunction-sections",
                        "-Wl,-dead_strip",FIXTURES/"native.c",client,"-o",native],check=True)
        subprocess.run([native],check=True,timeout=15)
        conditional = Path(temp)/"saferealloc"
        subprocess.run([*flags,"-O1","-g","-fsanitize=address,undefined","-include",FIXTURES/"profile.h",
                        args.curl/"lib/strdup.c",FIXTURES/"saferealloc_native.c","-o",conditional],check=True)
        subprocess.run([conditional],check=True,timeout=15)
        inline = Path(temp)/"visible.c"
        inline.write_text(client.read_text().replace('#include "dynbuf.h"','#include "dynbuf.c"'))
        subprocess.run([*flags,"-fsyntax-only",inline],check=True)
        # A real caller uses a runtime strlen result, grows the dynbuf across
        # loop iterations and supplies a stack span. Preserve both source files.
        production = Path(temp)/"production.c"
        # Translation admits explicit primary source snapshots and header dependencies.
        # Preserve these two upstream bodies verbatim within the qualification TU.
        production.write_bytes(b'#include "profile.h"\n' +
                               (args.curl/"lib/dynbuf.c").read_bytes() + b"\n" +
                               (args.curl/"lib/curl_get_line.c").read_bytes())
        subprocess.run([*flags,"-fsyntax-only",production],check=True)
        external = json.loads((FIXTURES/"effects.json").read_text())
        external["entry"] = "Curl_get_line"
        overlay = Path(temp)/"production.json"
        overlay.write_text(json.dumps(external))
        results = {"external_declarations":probe(args,client),"visible_bodies":probe(args,inline),
                   "production_get_line":probe(args,production,overlay),
                   "conditional_client":resize_client(args,Path(temp),REPO/"tests/contracts/conditional"),
                   "metadata_client":resize_client(args,Path(temp),REPO/"tests/contracts/metadata")}
    if manifest(args.build) != before: raise RuntimeError("engine changed during qualification")
    print(json.dumps({"frozen":before,"source":FILES,"overlay_sha256":digest(FIXTURES/"effects.json"),
                      "clang":subprocess.check_output([args.clang,"--version"],text=True).splitlines()[0],
                      "profile_sha256":digest(FIXTURES/"profile.h"), "trials":results,
                      "native_saferealloc":"four positive-size null/live input and null/live result combinations",
                      "native":"four outcome/address combinations in the observation harness and four in the separate public client"},sort_keys=True,indent=2))

if __name__ == "__main__":
    main()
