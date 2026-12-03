#!/bin/bash
# Canonical qualification on x86-64 Ubuntu 24.04 (Rosetta), mirroring the hosted jobs.
set -u
cd /w
[ -x lean-4.19.0-linux/bin/lean ] || { curl -sS --fail --location --retry 3 https://github.com/leanprover/lean4/releases/download/v4.19.0/lean-4.19.0-linux.tar.zst -o lean.tar.zst && tar -xf lean.tar.zst; }
chmod -R go-w lean-4.19.0-linux
for r in keel:10fad338355998829987d9dd51244799fd4ef087 bitnet.c:ab9e8e8661371ee33fb086980b675aae88246de5; do
  n=${r%%:*}; rev=${r#*:}; [ -d ext/$n ] || git clone -q https://github.com/artalis-io/$n.git ext/$n; git -C ext/$n checkout -q $rev; done
rm -rf src-head/.git && cd src-head && git init -q && git add -A >/dev/null && git -c user.email=q@q -c user.name=q commit -qm snapshot && cd /w
export CRUST_LEAN_MODEL_CACHE=/w/model-cache TMPDIR=/tmp
rm -rf b-q-front b-q-formal q && mkdir -p q
echo "== static"; (cd src-head && python3 ci/qualification.py --tier self-contained --group static --report /w/q/static.json)
echo "== kernel"; (cd src-head && python3 ci/qualification.py --tier self-contained --group kernel --cxx /w/llvm/bin/clang++ --work /w/q/k --report /w/q/kernel.json)
cmake -S src-head -B b-q-front -DCRUST_PRODUCTION_QUALIFICATION=ON -DCMAKE_PREFIX_PATH=/w/llvm -DCMAKE_C_COMPILER=/w/llvm/bin/clang -DCMAKE_CXX_COMPILER=/w/llvm/bin/clang++ -DCRUST_SANITIZE=ON -DCRUST_KEEL_SOURCE=/w/ext/keel > q/cfg-front.log 2>&1 && cmake --build b-q-front --parallel 6 > q/build-front.log 2>&1; echo "front build=$?"
echo "== frontend"; (cd src-head && python3 ci/qualification.py --tier self-contained --tier external --group frontend --llvm /w/llvm --build /w/b-q-front --keel /w/ext/keel --work /w/q/f --report /w/q/frontend.json)
(cd src-head && python3 ci/qualification.py --tier platform --group frontend --build /w/b-q-front --work /w/q/fp --report /w/q/frontend-platform.json)
cmake -S src-head -B b-q-formal -DCMAKE_PREFIX_PATH=/w/llvm -DCMAKE_C_COMPILER=/w/llvm/bin/clang -DCMAKE_CXX_COMPILER=/w/llvm/bin/clang++ > q/cfg-formal.log 2>&1 && cmake --build b-q-formal --parallel 6 > q/build-formal.log 2>&1; echo "formal build=$?"
echo "== formal+contracts"; (cd src-head && python3 ci/qualification.py --tier self-contained --tier external --group formal --group contracts --lean /w/lean-4.19.0-linux/bin/lean --llvm /w/llvm --build /w/b-q-formal --keel /w/ext/keel --bitnet /w/ext/bitnet.c --work /w/q/c --report /w/q/formal.json)
(cd src-head && python3 ci/qualification.py --tier platform --group formal --lean /w/lean-4.19.0-linux/bin/lean --work /w/q/cp --report /w/q/formal-platform.json)
echo LINUX-QUAL-DONE
# NOTE (recorded after this run): this script predates the cache's Linux filesystem
# allowlist. /w is a virtiofs mount, which the cache now refuses; rerun with
# CRUST_LEAN_MODEL_CACHE and the Lean toolchain on ext4 (e.g. /home/<user>, /opt).
