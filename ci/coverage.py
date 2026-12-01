"""Check reviewed per-TU verification and trust inventories under the fixed C11 driver."""
import json
import pathlib
import subprocess
import sys

root = pathlib.Path(__file__).resolve().parents[1]
manifest = json.loads((root / "ci/manifest.json").read_text())
for source, expected in manifest["units"].items():
    run = subprocess.run([sys.argv[1], "coverage", root / source],
                         capture_output=True, text=True, check=True)
    inventory = json.loads(run.stdout)
    rows = inventory["functions"]
    if inventory["annotation_header_sha256"] != manifest["annotation_header_sha256"]:
        raise SystemExit(f"{source}: bundled annotation header changed")
    if [inventory["profile"], inventory["llvm"]] != manifest["required_profile"]:
        raise SystemExit(f"{source}: analysis profile changed")
    if inventory["trusted_declarations"] != expected["declarations"]:
        raise SystemExit(f"{source}: declared trust surface changed")

    if inventory["project_headers"] != expected["headers"]:
        raise SystemExit(f"{source}: project header snapshot changed")
    if inventory["verified_interface_returns"] != expected["returns"]:
        raise SystemExit(f"{source}: exported ownership contract changed")
    for relationship in ("verified_borrowed_returns", "trusted_borrowed_returns"):
        if inventory[relationship] != expected.get(relationship, {}):
            raise SystemExit(f"{source}: {relationship} changed")
    actual = {row["function"]: [row["status"], sorted(row.get("trust", []))]
              for row in rows}
    if len(actual) != len(rows) or actual != expected["functions"]:
        raise SystemExit(f"{source}: coverage or trust changed\n{actual}")
