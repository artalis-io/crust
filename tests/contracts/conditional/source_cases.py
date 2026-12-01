"""Call-site verification from an empty resource inventory under two allocator contracts."""
import argparse
import json
from pathlib import Path
import subprocess
import tempfile

FIXTURES = Path(__file__).resolve().parent


def main():
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("driver", type=Path)
    args = parser.parse_args()
    provider = (FIXTURES / "provider.c").read_text()
    overlay = json.loads((FIXTURES / "effects.json").read_text())
    cleanup = "        release_bytes(p->data);\n"
    cases = [
        ("preserving", provider, "preserve", "verified_with_trust"),
        ("destructive", provider.replace(cleanup, ""), "consume", "verified_with_trust"),
        ("literal null", provider.replace("resize_bytes(p->data, 2)", "resize_bytes(0, 2)"), "preserve", "verified_with_trust"),
        ("lost owner", provider.replace(cleanup, ""), "preserve", "rejected"),
        ("double release", provider, "consume", "rejected"),
        ("missing write", provider.replace("    p->data[1] = 0;", ""), "preserve", "rejected"),
        ("uninitialized input", provider.replace("    p->data = 0;", ""), "preserve", "rejected"),
        ("wrong result extent", provider.replace("p->capacity = 4;", "p->capacity = 2;"), "preserve", "rejected"),
        ("wrong family", provider.replace("resize_bytes(p->data, 4)", "other_bytes(p->data, 4)"), "preserve", "rejected"),
        ("zero size", provider.replace("p->data, 4", "p->data, 0"), "preserve", "unsupported"),
    ]
    with tempfile.TemporaryDirectory() as work:
        folder = Path(work)
        for name, source, failure, expected in cases:
            primitives = overlay["primitives"]
            primitives["resize_bytes"]["on_live_failure"] = failure
            if name == "wrong family":
                source = "void *other_bytes(void *, __SIZE_TYPE__);\n" + source
                primitives["other_bytes"] = dict(primitives["resize_bytes"], family="another_family")
            else:
                primitives.pop("other_bytes", None)
            (folder/"provider.c").write_text(source)
            (folder/"effects.json").write_text(json.dumps(overlay))
            result = subprocess.run([args.driver.resolve(), "--source", folder/"provider.c",
                "--client", FIXTURES/"client.c", "--contracts", folder/"effects.json"],
                capture_output=True, text=True, timeout=90)
            report = json.loads(result.stdout)
            assert report["status"] == expected, (name, report.get("status"), report.get("reason"))
            if expected == "verified_with_trust":
                assert result.returncode == 0
                assert report["trusted"]["primitives"]["resize_bytes"] == primitives["resize_bytes"]
                assert report["established"]["client"]["initial_inventory"] == []
            else:
                assert result.returncode != 0
    print(f"{len(cases)} conditional-allocation source judgments matched")


if __name__ == "__main__":
    main()
