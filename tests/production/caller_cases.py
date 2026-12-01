"""Production forwarding callback and source mutations under an imported buffer method."""
import json
from pathlib import Path
import subprocess
import sys
import tempfile

root = Path(__file__).resolve().parents[2]
sys.path.insert(0,str(root/"src/production"))
from caller import check_forwarder
from translation import Translation

launcher, clang, plugin, checkout, *systems = sys.argv[1:]
keel = Path(checkout).resolve()
path = keel/"src/protocols/http/http1_parser_llhttp.c"
overlay_file = root/"src/production/caller-llhttp.json"
overlay = json.loads(overlay_file.read_text())
provider = keel/"src/protocols/http/http_body_reader_buffer.c"
includes = [keel/"include",keel/"vendor/llhttp"]
args = [launcher,"--provider",provider,root/"src/production/keel.json","--allocator-source",keel/"src/allocator.c",
        "--client",path,"on_body","--method",root/"src/production/keel-mutation.json","positive-limit",
        "--forwarder",overlay_file,"--headers",keel/"src"]
for include in includes:
    args.extend(["-I",include])
for directory in systems:
    args.extend(["--system",directory])
result = subprocess.run(args,capture_output=True,text=True,check=True,timeout=60)
report = json.loads(result.stdout)
assert report["status"]=="verified_with_trust" and len(report["client"]["paths"])==3
assert all(p["escaped_loans"]==0 for p in report["client"]["paths"])
# This callback supplies no historical byte budget for the zero-limit reader.
unbounded = list(args)
unbounded[unbounded.index("positive-limit")] = "representable-append"
bad = subprocess.run(unbounded,capture_output=True,text=True,timeout=60)
assert bad.returncode == 1 and "requires a checked positive-limit method" in json.loads(bad.stdout)["reason"]
contracts = report["public_contracts"]
source = path.read_text().replace('"../../allocator_validate.h"', '"allocator_validate.h"')
prefix,tail = source.split("static int on_body(",1)
entry,suffix = tail.split("static int on_message_complete",1)
call = "req->body_reader->on_data(req->body_reader, at, len)"
mutations = [
    ("unconditional dispatch","if (req->body_reader) {","{","absent reader"),
    ("span offset","at, len) < 0","at + 1, len) < 0","unsupported scoped-callback expression"),
    ("increased count","at, len) < 0","at, len + 1) < 0","unsupported scoped-callback expression"),
    ("wrong length","at, len) < 0","at, 1) < 0","unknown pointer recovery or scalar conversion"),
    ("error swallowed","return -1;","return 0;","exact failure propagation"),
    ("duplicate call","return 0;",f"if (req->body_reader) {{ if ({call} < 0) return -1; }} return 0;","one guarded call"),
    ("global retention","if (req->body_reader) {","static const char *kept; kept = at; if (req->body_reader) {","automatic local"),
    ("field retention","if (req->body_reader) {","lp->hdr_field = at; if (req->body_reader) {","unsupported scoped-callback statement"),
    ("returned pointer encoding","return 0;","return (int)(uintptr_t)at;","unsupported scoped-callback expression"),
    ("reader destruction","if (req->body_reader) {","if (req->body_reader) { req->body_reader->destroy(req->body_reader);","unsupported scoped-callback statement"),
    ("reentry","if (req->body_reader) {","if (req->body_reader) { on_body(p, at, len);","unsupported scoped-callback statement"),
    ("unknown call","if (req->body_reader) {","if (req->body_reader) { llhttp_resume(p);","unsupported scoped-callback statement"),
]
with tempfile.TemporaryDirectory() as tmp:
    trials = []
    for index,(label,old,new,reason) in enumerate(mutations):
        assert entry.count(old)==1,(label,old)
        trial = Path(tmp)/f"trial{index}.c"
        trial.write_text(prefix+"static int on_body("+entry.replace(old,new)+"static int on_message_complete"+suffix)
        trials.append(trial)
    tx = Translation(clang,trials,[*includes,keel/"src"],[keel/"src"],systems)
    try:
        for (label,_,_,reason),trial in zip(mutations,trials):
            ast,_ = tx.parse(trial,plugin,["on_body"])
            try:
                check_forwarder(ast,"on_body",contracts,overlay)
            except ValueError as error:
                assert reason in str(error),(label,reason,error)
            else:
                raise AssertionError(label)
    finally:
        tx.close()
print(f"actual llhttp caller linked on three paths; {len(mutations)} scoped forwarding mutations rejected; missing arithmetic precondition rejected")
