"""Run declaration-bound inspection against the survey's actual compilation profiles."""
import argparse
import gzip
import hashlib
import json
from pathlib import Path
import subprocess
import tempfile

ROOT = Path(__file__).resolve().parents[4]
CASES = [
    ("keel", "src/protocols/http/http_client_pool.c", "kl_http_client_pool_idle_count", "active"),
    ("hull", "src/hull/cap/smtp_transport.c", "hl_smtp_transport_dop_expired", "dop_expired"),
    ("bitnet.c", "src/moe_cache.c", "bn_moe_cache_capacity_internal", "n_slots"),
    ("inkleberry", "src/inkling.c", "ifn_inkling_checkpoint_count", "count"),
    ("otto", "shared/src/sh_worker_pool.c", "sh_worker_pool_size", "num_workers"),
]
parser = argparse.ArgumentParser(description=__doc__)
parser.add_argument("driver", type=Path)
parser.add_argument("lean", type=Path)
parser.add_argument("sdk", type=Path)
args = parser.parse_args()
results = []
with tempfile.TemporaryDirectory() as work:
    for project, source, name, field in CASES:
        root = ROOT.parent / project
        data = json.loads(gzip.decompress((ROOT / "docs/core-c11/data" /
                                          (project + "-commands.json.gz")).read_bytes()))
        tu = next(x for x in data["tus"] if x["source"] == source and x["profile"] == "native-survey")
        flags = iter(data["flags"][tu["config"]])
        row = dict(function=name, linkage="external", effect="inspect_shared", evidence="definition",
                   parameter=dict(source=0, member=field, on_null=0))
        overlay = Path(work) / "contract.json"
        if project == "keel":
            stored, = json.loads(Path(__file__).with_name("keel.contracts.json").read_text())
            if stored != row:
                raise ValueError("production overlay differs from the evaluated contract")
        overlay.write_text(json.dumps([row]))
        cmd = [args.driver.resolve(), "--admit-function", name, "--source", root / source,
               "--system", args.sdk / "usr/include", "--contracts", overlay, "--lean", args.lean.resolve()]
        for f in flags:
            if f.startswith("-D"):
                cmd.extend(["-D", f[2:]])
            elif f.startswith("-I"):
                cmd.extend(["-I", root / f[2:]])
            elif f == "-target":
                cmd.extend(["--target", next(flags)])
            elif f != "-std=c11":
                cmd.append("--cflag=" + f)
        run = subprocess.run(cmd, capture_output=True, text=True, timeout=300)
        result = json.loads(run.stdout)
        results.append(dict(project=project, source=source, function=name, config=tu["config"],
                            revision=subprocess.check_output(["git", "-C", root, "rev-parse", "HEAD"], text=True).strip(),
                            source_sha256=hashlib.sha256((root / source).read_bytes()).hexdigest(),
                            contract=row, exit_code=run.returncode,
                            result={k:v for k,v in result.items() if k in {"status", "reason", "bound_inspection",
                                    "source_correspondence", "ownership", "witness", "lowering", "contract_binding",
                                    "requires", "ensures", "caller_discharge", "production_analysis_tokens_sha256",
                                    "contracts_sha256", "profile", "audit_sha256", "arithmetic"}}))
print(json.dumps(results, indent=2))
