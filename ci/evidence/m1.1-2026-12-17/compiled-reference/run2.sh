#!/bin/bash
set -u
exec > /out/container.log 2>&1
T0=$(date +%s)
apt-get update -qq && apt-get install -y -qq python3 zstd cmake clang make acl libclang-rt-18-dev > /dev/null
echo "packages: $(( $(date +%s)-T0 ))s"; uname -a; clang --version | head -1; ldd --version | head -1; stat -f -c '%T' /work /crust-toolchain
tar --zstd -xf /toolchain/lean-4.19.0-linux_aarch64.tar.zst -C /crust-toolchain && chown -R root:root /crust-toolchain
LEAN=$(ls -d /crust-toolchain/lean-4.19.0-*)/bin/lean; $LEAN --version
cmake -S /src -B /work/build -DCMAKE_BUILD_TYPE=Release -DCRUST_FRONTEND=OFF -DCMAKE_C_COMPILER=clang -DCMAKE_CXX_COMPILER=clang++ -DCMAKE_EXE_LINKER_FLAGS=-rtlib=compiler-rt > /out/cmake.log 2>&1 && cmake --build /work/build --target crust-ir -j8 > /out/kernel-build.log 2>&1; echo "kernel rc $?"
install -d -m 700 /work/cache; export CRUST_LEAN_MODEL_CACHE=/work/cache/lean-models CRUST_LEAN_REFERENCE_CACHE=/work/cache/lean-references
cd /src
T=$(date +%s); python3 src/contracts/lean_model.py --lean $LEAN path > /out/model-path.txt 2>&1; echo "model build rc $? $(( $(date +%s)-T ))s"
python3 src/contracts/lean_reference.py --lean $LEAN build /work/ref1 > /out/ref1.json 2> /out/ref1.err; echo "ref1 rc $?"; cat /work/ref1/build-times.json
cp /work/ref1/identity.json /out/identity-linux.json; cp /work/ref1/build-times.json /out/build-times-linux-1.json; 
NV=/src/tests/contracts/dispatch/nonvacuity; M=$(tail -1 /out/model-path.txt)
install -d -m 700 /work/t && echo 'import ResourceCFG' > /work/t/Run.lean
TIMEFORMAT='%R s wall %U+%S s cpu'
CRUST_LEAN_REFERENCE_DIR=/work/ref1 python3 tests/contracts/lean_reference/differential.py --lean $LEAN --kernel /work/build/src/kernel/crust-ir --work /work/diffwork --results /out/diff > /out/differential.txt 2>&1; echo "differential rc $?"; tail -3 /out/differential.txt
echo "total $(( $(date +%s)-T0 ))s"
