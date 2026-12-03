#!/bin/bash
# Frozen qualification of the hardened cache. Same steps, tools and inputs as
# frozen-infra.sh, but run inside `lean_model.py release`: a fresh private
# cache built once, pinned, and verified after the run.
#  * CTest runs before the snapshot is made read-only (two tests copy snapshot
#    files and need writable copies); content immutability is proven by the
#    manifest, checked after CTest, after the run, and at the end.
set -u
SRC=/Users/mark/artalis.io/src/crust
ROOT=/private/tmp/crust-harden-qual
SNAP=$ROOT/snapshot; BUILD=$ROOT/build; OUT=$ROOT/results; LOG=$ROOT/log
REAL_LEAN=/private/tmp/crust-lean-419/bin/lean
LLVM=/opt/homebrew/Cellar/llvm/22.1.8
SDK=$(xcrun --show-sdk-path)
export PYTHONDONTWRITEBYTECODE=1 SDKROOT=$SDK
unset CRUST_LEAN_MODEL_MODE CRUST_LEAN_MODEL_PIN CRUST_LEAN_MODEL_CACHE CRUST_LEAN_MODEL_COMPILE_TIMEOUT
rm -rf $ROOT; mkdir -p $SNAP $OUT $LOG $ROOT/bin $ROOT/release; chmod 700 $ROOT/release
LEAN=$REAL_LEAN  # the toolchain binary itself: wrappers are refused by the hardened cache
cd $SRC && git ls-files -co --exclude-standard -z | grep -zv '^build' | xargs -0 -I{} rsync -R "{}" $SNAP/ 2>/dev/null
manifest() { (cd $SNAP && find . -type f ! -name '*.pyc' | LC_ALL=C sort | xargs shasum -a 256); }
manifest > $OUT/manifest.sha256
shasum -a 256 $OUT/manifest.sha256 | cut -d' ' -f1 > $OUT/manifest.digest
(cd $SRC && git rev-parse HEAD; git status --porcelain) > $OUT/source-state.txt
step() { local name=$1; shift; local t0=$(date +%s); /usr/bin/time -l "$@" > $LOG/$name.log 2>&1; local rc=$?
  local rss=$(grep 'maximum resident set size' $LOG/$name.log | tail -1 | awk '{print $1}')
  echo "$name rc=$rc $(( $(date +%s)-t0 ))s rss=${rss:-?}" | tee -a $OUT/steps.txt; }
verify() { manifest | cmp -s - $OUT/manifest.sha256 && echo "manifest-$1 rc=0" | tee -a $OUT/steps.txt || echo "manifest-$1 rc=1" | tee -a $OUT/steps.txt; }
T0=$(date +%s)
step configure cmake -S $SNAP -B $BUILD -DCMAKE_C_COMPILER=$LLVM/bin/clang -DCMAKE_CXX_COMPILER=$LLVM/bin/clang++ -DLLVM_DIR=$LLVM/lib/cmake/llvm -DCRUST_SANITIZE=ON -DCRUST_PRODUCTION_QUALIFICATION=ON -DCRUST_EXTERNAL_CONTRACT_TESTS=ON -DCRUST_KEEL_SOURCE=/Users/mark/artalis.io/src/keel
step build cmake --build $BUILD --parallel 8
step cache-test python3 $SNAP/tests/contracts/lean_model/cache.py --lean $REAL_LEAN
export CRUST_LEAN_RELEASE_PARENT=$ROOT/release
cat > $ROOT/steps.sh <<EOF
#!/bin/bash
set -u
export PYTHONDONTWRITEBYTECODE=1 SDKROOT=$SDK
OUT=$OUT; LOG=$LOG; SNAP=$SNAP; BUILD=$BUILD; LEAN=$LEAN; LLVM=$LLVM
MOD=\$CRUST_LEAN_MODEL_PATH_RESOURCECFG
$(declare -f step verify manifest)
echo "model \$MOD" | tee -a \$OUT/steps.txt
step ctest ctest --test-dir \$BUILD --output-on-failure --timeout 3600
verify after-ctest
chmod -R a-w \$SNAP
cd \$SNAP
for m in Ownership Construction Interface Package Mutation View Range InputComposition SearchPrefix MultipartLedger; do step lean-\$m \$LEAN formal/lean/\$m.lean; done
K=\$BUILD/src/kernel/crust-ir; P=\$BUILD/src/package
step local-calls env LEAN_PATH=\$MOD python3 tests/contracts/local_calls/qualification.py --lean \$LEAN --kernel \$K
for t in "compare.py \$LEAN \$K" "resource_cfg.py \$LEAN \$K" "reborrows.py --lean \$LEAN --kernel \$K" "initialization.py --lean \$LEAN --kernel \$K" \\
  "conditional_resize_review.py --lean \$LEAN --kernel \$K" "scalar_graph_review.py --graph tests/g2/cfg/mutate.ir --kernel \$K --lean \$LEAN" \\
  "consumer_completeness.py --provider-graph tests/g2/cfg/construct.ir --lean \$LEAN --kernel \$K" "symbolic_room.py --lean \$LEAN --kernel \$K" \\
  "bound_extents.py --lean \$LEAN --kernel \$K" "c_integer_arithmetic.py --lean \$LEAN" "arithmetic_entry_environments.py --lean \$LEAN" \\
  "resource_views.py --lean \$LEAN --kernel \$K" "resource_mutation.py --lean \$LEAN --kernel \$K" "construction.py \$LEAN \$K" \\
  "package.py \$LEAN \$P/package_trace --depth 5" "package_seal.py \$LEAN \$P/package_seal_trace" "mutation.py \$LEAN \$P/mutation_trace" \\
  "range.py \$LEAN \$P/range_trace" "temporal.py \$LEAN" "package_witness.py \$LEAN \$P/package_trace" "parser_cfg_witness.py \$LEAN"; do
  set -- \$t; step diff-\${1%.py} python3 tests/differential/\$t
done
step kernel-conditional python3 tests/kernel/conditional.py --lean \$LEAN --kernel \$K
D=\$BUILD/src/contracts/crust-contracts; A=\$BUILD/src/admission/libcrust-admission-audit.so; C=\$LLVM/bin/clang
step typed-memory python3 tests/contracts/typed_memory/qualification.py --clang \$C --audit \$A --kernel \$K --driver \$D --lean \$LEAN --modules \$MOD --results \$OUT/typed_memory
step function-effects python3 tests/contracts/function_effects/qualification.py --driver \$D --lean \$LEAN --clang \$C --plugin \$A --modules \$MOD
step mutable-receiver python3 tests/contracts/mutable_receiver/qualification.py --driver \$D --lean \$LEAN --clang \$C --kernel \$K --plugin \$A --modules \$MOD --results \$OUT/mutable_receiver
step owned-children python3 tests/contracts/owned_children/qualification.py --driver \$D --lean \$LEAN --results \$OUT/owned_children
step stage-a python3 tests/contracts/allocator_instances/qualification.py --suite keel_suite.json --driver \$D --lean \$LEAN --clang \$C --audit \$A --kernel \$K --results \$OUT/stage_a --interface /Users/mark/artalis.io/src/keel
step stage-b python3 tests/contracts/allocator_instances/qualification.py --suite bitnet_suite.json --driver \$D --lean \$LEAN --clang \$C --audit \$A --kernel \$K --results \$OUT/stage_b --interface /Users/mark/artalis.io/src/bitnet.c
verify after-run
EOF
chmod 700 $ROOT/steps.sh
step release python3 $SNAP/src/contracts/lean_model.py --lean $LEAN --module ResourceCFG --module Temporal release --record $OUT/release.json -- $ROOT/steps.sh
echo "total $(( $(date +%s)-T0 ))s" | tee -a $OUT/steps.txt
verify final
# Static: no harness, driver or test compiles a model module itself; only lean_model.py does.
(cd $SNAP && grep -rnE '"-o"|-o ' --include='*.py' --include='*.sh' --include='CMakeLists.txt' src tests ci 2>/dev/null | grep -E '(Ownership|ResourceCFG|Temporal)' | grep -v 'src/contracts/lean_model.py' | grep -v '/receipts/') > $OUT/static-model-compiles.txt
echo "static-model-compile-sites $(wc -l < $OUT/static-model-compiles.txt)" | tee -a $OUT/steps.txt
python3 -c "import json;r=json.load(open('$OUT/release.json'));print('release-builds',len(r['builds']),[b['roots'] for b in r['builds']]);print('release-verification',r['post_run_verification']);print('release-returncode',r['returncode'])" | tee -a $OUT/steps.txt
echo DONE | tee -a $OUT/steps.txt
