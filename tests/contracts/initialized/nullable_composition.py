"""Two independent getter calls must retain separate result discriminators and loans."""
import json
from pathlib import Path
import subprocess
import sys
import tempfile

here = Path(__file__).resolve().parent
schema = json.loads((here / "effects.json").read_text())
schema["functions"]["packet_bytes"].update(nullable=True, parameters=["size"])
schema["functions"]["run"]["parameters"] = ["size", "size"]
provider = (here / "provider.c").read_text().replace("packet_bytes(struct packet *p)",
    "packet_bytes(struct packet *p, size_t n)").replace("return p->data;", "if (!n) return 0; return p->data;")
client = ("#include <stddef.h>\n" + (here / "client.c").read_text()).replace(
    "packet_bytes(struct packet *);", "packet_bytes(struct packet *, size_t);").replace(
    "run(void)", "run(size_t a, size_t b)").replace(
    "const unsigned char *view = packet_bytes(p);\n        (void)view[0];",
    """const unsigned char *first = packet_bytes(p, a);
        {
            const unsigned char *second = packet_bytes(p, b);
            if (first) (void)first[0];
            if (second) (void)second[1];
        }
        if (first) (void)first[1];""")

def trial(folder, label, c_source, expected):
    (folder/"client.c").write_text(c_source)
    proc = subprocess.run([sys.argv[1], "--source", folder/"provider.c", "--client", folder/"client.c",
        "--contracts", folder/"effects.json"], capture_output=True, text=True, timeout=60)
    receipt = json.loads(proc.stdout)
    assert receipt["status"] == expected, (label, proc.returncode, receipt)
    if proc.returncode == 0:
        paths = receipt["established"]["client"]["public_operations"]["nonnull"]
        assert len(paths) == 4
        assert sorted(sum(e[0] == "shared_view" for e in events) for events in paths) == [0,1,1,2]
    print(label, expected)

with tempfile.TemporaryDirectory() as work:
    folder = Path(work)
    (folder/"provider.c").write_text(provider)
    (folder/"effects.json").write_text(json.dumps(schema))
    trial(folder, "independent outcomes", client, "verified_with_trust")
    trial(folder, "wrong discriminator", client.replace("if (second) (void)second[1];",
        "if (first) (void)second[1];"), "rejected")
    trial(folder, "outer loan after inner scope", client.replace("if (first) (void)first[1];",
        "if (first) { packet_drop(p); return; }"), "rejected")
