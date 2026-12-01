"""Measure the sealed cohort through the configured frontend without inventing contracts."""
import argparse
from collections import Counter
from concurrent.futures import ThreadPoolExecutor
import hashlib
import json
from pathlib import Path
import subprocess
import time

HERE = Path(__file__).resolve().parent
SEAL = "c81ba61ee860e9bb6d0b3aacc8d11133016afde084d953ab733a53d1eda7c46a"


def sha(path):
    return hashlib.sha256(path.read_bytes()).hexdigest()


def classify(reason):
    if "Assertion failed:" in reason or "Stack dump:" in reason:
        raise RuntimeError("frontend crash is a tool defect: " + reason[:400])
    for text, category in [
            ("file not found", "header discovery"), ("undeclared", "unavailable declaration"),
            ("gnu-zero-variadic", "preprocessing extension"),
            ("variadic expansion", "macro dependency closure"),
            ("unsupported attribute", "declaration attribute"),
            ("unsupported declaration attribute", "declaration attribute"),
            ("unsupported type spelling", "type lowering"),
            ("array declarator", "array declarator"),
            ("adjusted or variably", "parameter declarator"),
            ("wide enumerator", "enum dependency closure"),
            ("unsupported source operand", "operand admission"),
            ("[-W", "configured C dialect"),
            ("budget", "admission budget"), ("missing selected definition", "inactive definition")]:
        if text in reason:
            return category
    return "other source admission"


def main():
    parser = argparse.ArgumentParser(description=__doc__)
    for name in ("driver", "clang", "sdk", "keel", "output"):
        parser.add_argument("--" + name, type=Path, required=True)
    parser.add_argument("--jobs", type=int, default=3)
    args = parser.parse_args()
    root = args.keel.resolve()
    manifest = HERE / "manifest.json"
    if sha(manifest) != SEAL:
        raise ValueError("sealed selection changed")
    cases = json.loads(manifest.read_text())["cases"]
    head = subprocess.check_output(["git", "-C", root, "rev-parse", "HEAD"], text=True).strip()
    if any(c["revision"] != head for c in cases):
        raise ValueError("checkout does not match cohort")
    if len(cases) != 100 or len({(c["source"], c["function"]) for c in cases}) != 100:
        raise ValueError("invalid cohort denominator")

    reviews = {row["function"]:row for row in json.loads((HERE / "obligations.json").read_text())}
    if set(reviews) != {case["function"] for case in cases}:
        raise ValueError("intended-effect reviews do not cover the sealed set")
    if any(row["standalone_contract"] != "inexpressible_full_effect" for row in reviews.values()):
        raise ValueError("eligible contract needs a real lowering and witness attempt")
    def candidate():
        repo = HERE.parents[3]
        files = [p for d in ("src/frontend", "src/contracts", "src/admission", "src/kernel", "formal/lean")
                 for p in (repo / d).rglob("*") if p.suffix in (".hpp", ".cpp", ".py", ".lean")]
        stamp = {str(p.relative_to(repo)):sha(p) for p in files}
        binary = args.driver.resolve().parents[1]
        stamp["configured_launcher"] = sha(args.driver.resolve())
        stamp["configured_audit"] = sha(binary / "admission/libcrust-admission-audit.so")
        stamp["ownership_kernel"] = sha(binary / "kernel/crust-ir")
        return hashlib.sha256(json.dumps(stamp, sort_keys=True).encode()).hexdigest()
    before = candidate()
    def trial(c):
        source = root / c["source"]
        if sha(source) != c["source_sha256"]:
            raise ValueError(f"source mismatch: {source}")
        native = subprocess.run([args.clang.resolve(), "--no-default-config", *c["flags"],
                                 "-isysroot", args.sdk.resolve(), "-fsyntax-only", source],
                                cwd=root, capture_output=True, text=True)
        cmd = [args.driver.resolve(), "--admit-function", c["function"], "--source", source,
               "--system", args.sdk.resolve() / "usr/include"]
        for flag in c["flags"]:
            if flag.startswith("-I"):
                cmd.extend(["-I", root / flag[2:]])
            elif flag.startswith("-D"):
                cmd.extend(["-D", flag[2:]])
            elif flag != "-std=c11":
                raise ValueError("untranslated production flag " + flag)
        start = time.monotonic()
        p = subprocess.run(cmd, capture_output=True, text=True)
        if p.returncode not in (0, 1, 2):
            raise RuntimeError(p.stderr)
        receipt = json.loads(p.stdout)
        passed = receipt["status"] == "source_audited"
        reason = receipt.get("reason", "")
        return dict(function=c["function"], source=c["source"], stratum=c["stratum"],
                    native=native.returncode == 0, native_diagnostic=native.stderr[:1024] if native.returncode else "",
                    frontend=receipt["status"], source_sha256=c["source_sha256"],
                    intended_effect=reviews[c["function"]]["capability"],
                    contract_eligibility=reviews[c["function"]]["standalone_contract"],
                    admission_category="passed" if passed else classify(reason), reason=reason,
                    profile=receipt.get("profile", {}).get("namespace_sha256"),
                    admission_compiler=receipt.get("profile", {}).get("driver_sha256"),
                    lowering="not_run", ownership="not_run", lean="not_run", caller_discharge="not_run",
                    seconds=round(time.monotonic()-start, 3))

    with ThreadPoolExecutor(max_workers=args.jobs) as executor:
        rows = list(executor.map(trial, cases))
    if candidate() != before:
        raise RuntimeError("candidate changed during measurement")
    args.output.write_text(json.dumps(dict(manifest_sha256=SEAL, revision=head, candidate_sha256=before,
        compiler_sha256=sha(args.clang.resolve()), categories=dict(Counter(r["admission_category"] for r in rows)),
        rows=rows), indent=2) + "\n")


if __name__ == "__main__":
    main()
