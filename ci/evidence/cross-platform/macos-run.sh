#!/bin/bash
# macOS frozen cross-platform release qualification through the canonical inventory.
set -u
SRC=/Users/mark/artalis.io/src/crust
ROOT=/private/tmp/crust-final-qual
SNAP=$ROOT/snapshot; BUILD=$ROOT/build; OUT=$ROOT/results
LEAN=/private/tmp/crust-lean-419/bin/lean
LLVM=/opt/homebrew/Cellar/llvm/22.1.8
export PYTHONDONTWRITEBYTECODE=1 SDKROOT=$(xcrun --show-sdk-path)
unset CRUST_LEAN_MODEL_MODE CRUST_LEAN_MODEL_PIN CRUST_LEAN_MODEL_CACHE
rm -rf $ROOT; mkdir -p $SNAP $OUT $ROOT/release; chmod 700 $ROOT/release
cd $SRC && git ls-files -co --exclude-standard -z | grep -zv '^build' | xargs -0 -I{} rsync -R "{}" $SNAP/ 2>/dev/null
manifest() { (cd $SNAP && find . -type f ! -name '*.pyc' | LC_ALL=C sort | xargs shasum -a 256); }
manifest > $OUT/manifest.sha256; shasum -a 256 $OUT/manifest.sha256 | cut -d' ' -f1 > $OUT/manifest.digest
(cd $SRC && git rev-parse HEAD; git status --porcelain) > $OUT/source-state.txt
# The canonical runner checks external pins with git; give the snapshot no git metadata of its own.
T0=$(date +%s)
cmake -S $SNAP -B $BUILD -DCMAKE_C_COMPILER=$LLVM/bin/clang -DCMAKE_CXX_COMPILER=$LLVM/bin/clang++ -DLLVM_DIR=$LLVM/lib/cmake/llvm \
  -DCRUST_SANITIZE=ON -DCRUST_PRODUCTION_QUALIFICATION=ON -DCRUST_EXTERNAL_CONTRACT_TESTS=ON \
  -DCRUST_KEEL_SOURCE=/Users/mark/artalis.io/src/keel > $OUT/configure.log 2>&1 && cmake --build $BUILD --parallel 8 > $OUT/build.log 2>&1
echo "build rc=$?" | tee $OUT/steps.txt
export CRUST_LEAN_RELEASE_PARENT=$ROOT/release
cd $SNAP && /usr/bin/time -l python3 src/contracts/lean_model.py --lean $LEAN --module ResourceCFG --module Temporal release --record $OUT/release.json -- \
  python3 ci/qualification.py --tier release --lean $LEAN --llvm $LLVM --build $BUILD --cc $LLVM/bin/clang --cxx $LLVM/bin/clang++ \
  --keel /Users/mark/artalis.io/src/keel --bitnet /Users/mark/artalis.io/src/bitnet.c --work $ROOT/work --results $OUT/results --report $OUT/report.json > $OUT/qualification.log 2>&1
echo "release rc=$?" | tee -a $OUT/steps.txt
echo "total $(( $(date +%s)-T0 ))s" | tee -a $OUT/steps.txt
manifest | cmp -s - $OUT/manifest.sha256 && echo "manifest-final rc=0" | tee -a $OUT/steps.txt || echo "manifest-final rc=1" | tee -a $OUT/steps.txt
echo DONE | tee -a $OUT/steps.txt
