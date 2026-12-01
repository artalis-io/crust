"""Checked C postconditions and linked public-client negative/positive cases."""
import argparse
import json
from pathlib import Path
import subprocess
import tempfile

parser = argparse.ArgumentParser(description=__doc__)
parser.add_argument("driver", type=Path)
parser.add_argument("--nullable-replay", type=Path, help="independently replay the nullable getter lifecycle")
args = parser.parse_args()
here = Path(__file__).resolve().parent
producer = (here / "provider.c").read_text()
consumer = (here / "client.c").read_text()
spec = (here / "effects.json").read_text()


def trial(folder, label, impl, client, contract, expected):
    files = [folder / name for name in ("provider.c","client.c","contract.json")]
    for path, contents in zip(files,(impl,client,contract)):
        path.write_text(contents)
    command = [args.driver.resolve(),"--source",files[0],"--client",files[1],"--contracts",files[2]]
    if args.nullable_replay and label == "nullable verified shared result":
        command.extend(["--lean", args.nullable_replay.resolve()])
    run = subprocess.run(command,
                         capture_output=True,text=True,timeout=60)
    receipt = json.loads(run.stdout)
    assert receipt["status"] in expected, (label,receipt.get("reason"),receipt["status"])
    if run.returncode == 0:
        assert receipt["established"]["client"]["initial_inventory"] == []
        assert receipt["public_contract"]["borrowed_result"]["definition_checked"]
        assert receipt["trusted"]["destructor"] == {}
        assert set(receipt["trusted"]["primitives"]) == {"allocate_bytes","release_bytes"}
        if args.nullable_replay and label == "nullable verified shared result":
            assert receipt["independent_witness_checking"]["functions"]["client"]["verdict"] == "accepted"
            print("nullable public client ownership witness accepted", flush=True)
        return receipt["established"]["client"]["public_operations"]
    return None

good = {"verified_with_trust"}
invalid = {"rejected"}
outside = {"unsupported","rejected"}
cases = [
    ("valid partial initialization",producer,consumer,spec,good),
    ("last promised byte readable",producer,consumer.replace("view[0]","view[1]"),spec,good),
    ("extra bytes do not strengthen client contract",producer.replace("return p;","p->data[2] = 77; return p;"),
     consumer.replace("view[0]","view[2]"),spec,invalid),
    ("public read exceeds prefix",producer,consumer.replace("view[0]","view[2]"),spec,invalid),
    ("missing first write",producer.replace("p->data[0] = 65;",""),consumer,spec,invalid),
    ("missing second write",producer.replace("p->data[1] = 0;",""),consumer,spec,invalid),
    ("outside physical extent",producer.replace("data[1] = 0","data[4] = 0"),consumer,spec,invalid),
    ("only one branch initializes",producer.replace("p->data[1] = 0;",
        "if (p->capacity == 3) p->data[1] = 0;"),consumer,spec,invalid),
    ("both branches initialize",producer.replace("p->data[1] = 0;",
        "if (p->capacity == 3) p->data[1] = 0; else p->data[1] = 1;"),consumer,spec,good),
    ("incorrect metadata",producer.replace("capacity = 4","capacity = 3"),consumer,spec,invalid),
    ("missing scalar init",producer.replace("p->capacity = 4;",""),consumer,spec,invalid),
    ("incorrect actual allocation",producer.replace("allocate_bytes(p->capacity)","allocate_bytes(3)"),consumer,spec,invalid),
    ("stronger postcondition",producer,consumer,spec.replace('"initialized_prefix": 2','"initialized_prefix": 3'),invalid),
    ("failure leak",producer.replace("release_bytes(p);\n        return 0;","return 0;"),consumer,spec,invalid),
    ("destroyed export",producer.replace("return p;","release_bytes(p->data); return p;"),consumer,spec,invalid),
    ("private representation in client",producer,consumer.replace("struct packet;",
        "struct packet { __SIZE_TYPE__ capacity; unsigned char *data; };"),spec,outside),
    ("wrong allocator family",producer.replace("void release_bytes(void *);",
        "void release_bytes(void *); void release_other(void *);").replace("release_bytes(p->data);","release_other(p->data);"),
     consumer,spec.replace('"allocate_bytes":','"release_other": {"effect": "release", "family": "other"}, "allocate_bytes":'),invalid),
    ("missing guard",producer,consumer.replace("if (!p) return;",""),spec,invalid),
    ("live borrow on destruction",producer,consumer.replace("(void)view[0];","(void)view[0]; packet_drop(p);")
     .replace("    packet_drop(p);\n}","}"),spec,invalid),
    ("client leak",producer,consumer.replace("packet_drop(p);",""),spec,invalid),
    ("duplicate ownership",producer,consumer.replace("packet_drop(p);","struct packet *copy = p; packet_drop(p); packet_drop(copy);"),
     spec,outside),
    ("value-changing size conversion",producer.replace("p->capacity = 4;","p->capacity = (unsigned char)260;"),consumer,spec,outside),
    ("getter escapes wrong backing",producer.replace("return p->data;","return (const unsigned char *)p;"),consumer,spec,outside),
    ("renamed representation",producer.replace("capacity","space").replace("data","bytes_"),consumer,
     spec.replace("capacity","space").replace('"data"','"bytes_"'),good),
    ("equivalent nullable branches",producer,consumer.replace("if (!p) return;","if (p) {")
     .replace("packet_drop(p);","packet_drop(p); }"),spec,good),
    ("child moved from local",producer.replace("p->data = allocate_bytes(p->capacity);",
        "unsigned char *bytes = allocate_bytes(p->capacity);\n    if (!bytes) { release_bytes(p); return 0; }\n    p->data = bytes;"),
     consumer,spec,good),
]
# Two equally sized live children make an operand swap observable. A write to
# the first owner cannot establish initialized storage for the second owner.
double = producer.replace("unsigned char *data;", "unsigned char *data; size_t second_count; unsigned char *second;")
double = double.replace("p->data[0] = 65;", """p->second_count = 4;
    p->second = allocate_bytes(p->second_count);
    if (!p->second) { release_bytes(p->data); release_bytes(p); return 0; }
    p->second[0] = 4;
    p->data[0] = 65;""").replace("release_bytes(p->data);\n    release_bytes(p);",
                                   "release_bytes(p->second); release_bytes(p->data);\n    release_bytes(p);")
multiple = json.loads(spec)
fields = multiple["resources"]["packet_resource"]["fields"]
fields["second"] = {"kind":"owned_bytes","count":"second_count","extent":4,"initialized_prefix":1}
fields["second_count"] = {"kind":"size"}
cases.extend([("two distinct child allocations",double,consumer,json.dumps(multiple),good),
              ("writing another allocation",double.replace("p->second[0] = 4","p->data[0] = 4"),
               consumer,json.dumps(multiple),invalid)])

nullable = json.loads(spec)
nullable["functions"]["packet_bytes"].update(nullable=True, parameters=["size"])
nullable["functions"]["run"]["parameters"] = ["size"]
conditional_provider = producer.replace("packet_bytes(struct packet *p)",
    "packet_bytes(struct packet *p, size_t request)").replace("return p->data;", "if (!request) return 0; return p->data;")
conditional_client = ("#include <stddef.h>\n" + consumer).replace("packet_bytes(struct packet *);",
    "packet_bytes(struct packet *, size_t);").replace("run(void)", "run(size_t request)").replace(
    "packet_bytes(p);", "packet_bytes(p, request);").replace("(void)view[0];", "if (view) (void)view[0];")
cases.extend([
    ("nullable verified shared result", conditional_provider, conditional_client, json.dumps(nullable), good),
    ("unchecked nullable result", conditional_provider, conditional_client.replace("if (view) ", ""), json.dumps(nullable), invalid),
    ("null branch read", conditional_provider, conditional_client.replace("if (view)", "if (!view)"), json.dumps(nullable), invalid),
    ("nonnull branch outstanding at destruction", conditional_provider,
     conditional_client.replace("if (view) (void)view[0];", "if (view) packet_drop(p);"), json.dumps(nullable), outside),
    ("provider returned wrong allocation", conditional_provider.replace("return p->data;", "return (const unsigned char *)p;"),
     conditional_client, json.dumps(nullable), outside),
])

with tempfile.TemporaryDirectory() as work:
    operations = None
    for label, impl, client, contract, expected in cases:
        got = trial(Path(work),label,impl,client,contract,expected)
        if label == "valid partial initialization":
            operations = got
        if label == "renamed representation":
            assert got == operations
print(f"{len(cases)} checked C constructor/client cases")
