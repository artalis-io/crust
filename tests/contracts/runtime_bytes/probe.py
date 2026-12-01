"""Preserve the requested unknown-capacity C lifecycle and its current v4 admission boundary."""
import json
from pathlib import Path
import subprocess
import sys
import tempfile

here = Path(__file__).resolve().parent
contract = {
    "version":4,
    "primitives":{
        "allocate_bytes":{"effect":"allocate_nullable","family":"heap"},
        "resize_bytes":{"effect":"resize_nullable_positive","family":"heap","on_live_failure":"preserve"},
        "release_bytes":{"effect":"release","family":"heap"}},
    "resources":{"record":{"record":"record","family":"heap","fields":{
        "capacity":{"kind":"size"},"length":{"kind":"scalar"},
        "data":{"kind":"owned_bytes","count":"capacity","initialized_prefix":2,"initialized_through":"length"}}}},
    "functions":{
        "record_new":{"effect":"construct","resource":"record","parameters":["size"]},
        "record_view":{"effect":"borrow_bytes","resource":"record","field":"data"},
        "record_append":{"effect":"mutate","resource":"record","parameters":["package","size","unsigned char"]},
        "record_drop":{"effect":"consume","resource":"record","evidence":"definition"},
        "use_record":{"effect":"client","parameters":["size"]*4}},
}

with tempfile.TemporaryDirectory() as work:
    spec = Path(work) / "probe.json"
    # First ask for the actual field relationship. Then isolate the next schema
    # restriction with a literal control. Neither attempt proves any C operation.
    for extent,reason in [("capacity","invalid initialized byte contract"),
                          (2,"unsupported entry parameter")]:
        contract["resources"]["record"]["fields"]["data"]["extent"] = extent
        spec.write_text(json.dumps(contract))
        result = subprocess.run([sys.argv[1],"--source",here/"provider.c","--client",here/"client.c",
                                 "--contracts",spec,"-I",here],capture_output=True,text=True,timeout=60)
        receipt = json.loads(result.stdout)
        assert (result.returncode,receipt["status"],receipt["reason"]) == (2,"unsupported",reason), receipt
        print(json.dumps({"extent_operand":extent,"status":receipt["status"],"reason":reason}))
