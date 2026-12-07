"""Destructive-removal experiment in a disposable copy. The input tree is read-only."""
import argparse
import json
from pathlib import Path
import shutil
import subprocess
import tempfile

ROOT = Path(__file__).resolve().parents[2]


def main():
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("--llvm", type=Path, required=True)
    parser.add_argument("--lean", type=Path)
    args = parser.parse_args()
    with tempfile.TemporaryDirectory() as tmp:
        base = Path(tmp)
        stage = base / "source"
        for name in ("cmake", "examples", "include", "src/frontend", "src/correspondence", "src/kernel", "src/package", "src/admission", "src/contracts",
                     "tests/adversarial", "tests/contracts", "tests/database", "tests/frontend", "tests/kernel",
                     "tests/package", "tests/review"):
            shutil.copytree(ROOT / name, stage / name, ignore=shutil.ignore_patterns("__pycache__"))
        for name in ("CMakeLists.txt", "tests/g3/CMakeLists.txt", "tests/g3/projected_cases.py", "tests/g3/projection_fault.py",
                     "tests/g3/projected.c", "tests/g3/projected_client.c", "tests/g3/projected.json",
                     "tests/g3/review_lifetimes.py", "tests/g3/review_projection.py", "tests/g3/review_link.py",
                     "ci/coverage.py", "ci/manifest.json",
                     "tests/differential/c_integer_arithmetic.py",
                     "tests/differential/initialization.py", "tests/differential/cfg/initialize.ir", "tests/differential/reborrows.py", "tests/differential/resource_mutation.py", "tests/differential/package_seal.cpp", "tests/differential/range_permissions.py",
                     "tests/differential/package_witness.py", "formal/lean/Package.lean",
                     "formal/lean/PackageWitness.lean", "formal/lean/Ownership.lean", "formal/lean/ResourceCFG.lean"):
            dest = stage / name
            dest.parent.mkdir(parents=True, exist_ok=True)
            shutil.copyfile(ROOT / name, dest)
        configure = ["cmake", "-S", stage, f"-DCMAKE_PREFIX_PATH={args.llvm}",
                     f"-DCMAKE_C_COMPILER={args.llvm}/bin/clang",
                     f"-DCMAKE_CXX_COMPILER={args.llvm}/bin/clang++", "-DCRUST_SANITIZE=ON"]
        build = base / "build"
        subprocess.run([*configure, "-B", build], check=True)
        subprocess.run(["cmake", "--build", build, "--parallel", "6"], check=True)
        subprocess.run(["ctest", "--test-dir", build, "--parallel", "4", "--output-on-failure"], check=True)
        if not args.lean:
            return
        app = stage / "tests/contracts"
        output = subprocess.check_output([build / "src/contracts/crust-contracts",
            "--source", app/"provider.c", "--client", app/"client.c", "--contracts", app/"effects.json",
            "--lean", args.lean.resolve()], text=True)
        proof = json.loads(output)["independent_witness_checking"]["functions"]
        if {role:item["verdict"] for role,item in proof.items()} != {"constructor":"accepted","client":"accepted"}:
            raise RuntimeError("standalone typed CFG witness replay failed")
        print("Isolated constructor and opaque-client CFGs independently checked", flush=True)
        fixture = app / "initialized"
        result = subprocess.check_output([build / "src/contracts/crust-contracts",
            "--source", fixture / "provider.c", "--client", fixture / "client.c",
            "--contracts", fixture / "effects.json", "--lean", args.lean.resolve()], text=True)
        construction = json.loads(result)
        assert construction["established"]["client"]["initial_inventory"] == []
        assert {k: v["verdict"] for k, v in construction["independent_witness_checking"]["functions"].items()} == {
            "constructor": "accepted", "consume": "accepted", "client": "accepted"}
        print("Isolated empty-entry constructor, destructor and borrowing client CFGs replayed", flush=True)
        subprocess.run(["python3", stage / "tests/differential/c_integer_arithmetic.py",
                        "--lean", args.lean.resolve(), "--cc", args.llvm / "bin/clang"], check=True)
        subprocess.run([args.lean, stage / "formal/lean/Ownership.lean"], check=True)
        subprocess.run(["python3", stage / "tests/differential/package_witness.py", args.lean.resolve(),
                        build / "src/package/package_trace"], check=True)


if __name__ == "__main__":
    main()
