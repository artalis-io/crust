"""Cross-unit projection checks under one unchanged declarative contract."""
import json
from pathlib import Path
import subprocess
import sys
import tempfile

HERE = Path(__file__).parent


def variants(provider, client):
    yield "private implementation", provider, client, True
    yield "use two stale client spellings", provider, client.replace("discard(moved);",
        "discard(moved); discard(h);"), False
    yield "client redefines public layout", provider, client.replace("struct handle;",
        "struct handle { int reserved; void *retained; };"), False
    yield "consumer loses child", provider.replace("release(p->items);", "(void)p;"), client, False
    yield "provider skips address-of projection", provider.replace("return &p->base;",
        "return (struct handle *)(void *)p;"), client, False
    yield "interface has equal numeric address through union", provider.replace("struct owner {",
        "union owner {").replace("struct owner *", "union owner *").replace(
        "sizeof(struct owner)", "sizeof(union owner)"), client, False
    yield "two origins claimed for the same handle", provider.replace("release(p->items);",
        "struct owner *second = (struct owner *)h; release(second->items);"), client, False
    yield "reordered private fields after interface", provider.replace("void **items;\n    size_t count;",
        "size_t count;\n    void **items;"), client, True


def main():
    driver = Path(sys.argv[1]).resolve()
    spec = (HERE / "projected.json").resolve()
    a = (HERE / "projected.c").read_text()
    b = (HERE / "projected_client.c").read_text()
    results = {}
    graphs = set()
    with tempfile.TemporaryDirectory() as work:
        source, opaque = Path(work) / "provider.c", Path(work) / "client.c"
        for label, src, cli, valid in variants(a,b):
            source.write_text(src)
            opaque.write_text(cli)
            run = subprocess.run([driver,"--contracts",spec,"--source",source,"--client",opaque],
                                 text=True,capture_output=True,timeout=60)
            report = json.loads(run.stdout)
            status = report["status"]
            if valid:
                expected = run.returncode == 0 and status == "verified_with_trust"
                if expected:
                    graphs.add(report["established"]["client"]["ir"])
                    assert report["public_contract"]["consumer"]["evidence"] == "verified_definition"
            else:
                expected = run.returncode != 0 and status in {"unsupported","rejected"}
            if not expected:
                raise RuntimeError(f"{label}: {run.returncode} {status} {report.get('reason')}")
            results[label] = status
    if len(graphs) != 1:
        raise RuntimeError("private field order changed the client's CFG")
    print(json.dumps(results,sort_keys=True))


if __name__ == "__main__":
    main()
