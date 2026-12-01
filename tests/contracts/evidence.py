"""One consuming effect can have checked or externally assumed evidence."""
import json
from pathlib import Path
import tempfile
import subprocess
import sys

base = Path(__file__).resolve().parents[1]/"g3"
provider = (base/"projected.c").read_text()
overlay = json.loads((base/"projected.json").read_text())

with tempfile.TemporaryDirectory() as tmp:
    folder=Path(tmp)
    for evidence, visible, status in [("definition",True,"verified_with_trust"),
                                      ("assumed",True,"unsupported"),
                                      ("assumed",False,"verified_with_trust"),
                                      ("definition",False,"unsupported")]:
        overlay["functions"]["discard"]["evidence"]=evidence
        (folder/"effects.json").write_text(json.dumps(overlay))
        (folder/"source.c").write_text(provider if visible else provider[:provider.index("void discard")]+"void discard(struct handle *);\n")
        result=subprocess.run([sys.argv[1],"--source",folder/"source.c","--client",base/"projected_client.c",
            "--contracts",folder/"effects.json"],capture_output=True,text=True)
        receipt=json.loads(result.stdout)
        assert receipt["status"]==status, (status,receipt.get("reason"))
        if result.returncode==0:
            assert ("consume" in receipt["established"])==(evidence=="definition")
            assert ("discard" in receipt["trusted"]["destructor"])==(evidence=="assumed")
            assert receipt["public_contract"]["consumer"]["effect"]=="discharge_sealed_owner"

# The upstream configuration snapshot is qualified on LP64 Apple targets.
# Consumer-free builds physically omit the upstream fixture.
g1 = base.parent / "g1"
if sys.platform == "darwin" and (g1 / "json-c-0.18/arraylist.c").is_file():
    upstream = g1 / "json-c-0.18"
    sdk = Path(subprocess.check_output(["xcrun", "--show-sdk-path"], text=True).strip())
    spec = json.loads((g1 / "contracts.json").read_text())
    with tempfile.TemporaryDirectory() as tmp:
        folder = Path(tmp)
        for evidence in ("assumed", "definition"):
            spec["functions"]["array_list_free"]["evidence"] = evidence
            contract = folder / "effects.json"
            contract.write_text(json.dumps(spec))
            result = subprocess.run([sys.argv[1], "--source", upstream / "arraylist.c",
                "--client", g1 / "client.c", "--contracts", contract,
                "-I", upstream, "--system", sdk / "usr/include"], text=True, capture_output=True)
            receipt = json.loads(result.stdout)
            assert result.returncode == 0 and receipt["status"] == "verified_with_trust", receipt
            public = receipt["public_contract"]
            assert public["exclusive_methods"] == []
            assert public["consumer"]["definition_visible"] is True
            assert set(receipt["trusted"]["primitives"]) == {"malloc", "free"}
            assert all("replacement failure" not in assumption for assumption in receipt["trusted"]["environment"])
            if evidence == "definition":
                assert set(receipt["established"]) == {"constructor", "consume", "client"}
                assert receipt["established"]["consume"]["function"] == "array_list_free"
                assert receipt["trusted"]["destructor"] == {}
                assert public["consumer"]["evidence"] == "verified_definition"
            else:
                assert public["consumer"]["evidence"] == "assumed"
                assert set(receipt["established"]) == {"constructor", "client"}
                assert receipt["trusted"]["destructor"]["array_list_free"]["definition_visible"] is True

        # No mutation of the checked-in provider. The same opt-in overlay
        # must expose a dropped child obligation in a temporary provider.
        source = (upstream / "arraylist.c").read_text()
        assert source.count("free(arr->array);") == 1
        broken = folder / "arraylist.c"
        broken.write_text(source.replace("free(arr->array);", ""))
        result = subprocess.run([sys.argv[1], "--source", broken, "--client", g1 / "client.c",
            "--contracts", contract, "-I", upstream, "--system", sdk / "usr/include"],
            text=True, capture_output=True)
        receipt = json.loads(result.stdout)
        assert result.returncode == 1 and receipt["status"] == "rejected", receipt
