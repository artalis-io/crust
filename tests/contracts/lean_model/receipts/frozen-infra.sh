#!/bin/bash
# Frozen qualification of the allocator candidate with the shared compiled-model
# infrastructure. Same steps, order, tools and inputs as frozen.sh; differences:
#   * a fresh shared model cache, built once by the `modules` step;
#   * a logging wrapper around the same Lean executable counts every compilation;
#   * every step runs under /usr/bin/time -l for wall time and peak memory;
#   * the cache's own correctness test runs as a step.
set -u
SRC=/Users/mark/artalis.io/src/crust
ROOT=/private/tmp/crust-infra-qual
SNAP=$ROOT/snapshot; BUILD=$ROOT/build; OUT=$ROOT/results; LOG=$ROOT/log
REAL_LEAN=/private/tmp/crust-lean-419/bin/lean
LLVM=/opt/homebrew/Cellar/llvm/22.1.8
SDK=$(xcrun --show-sdk-path)
export PYTHONDONTWRITEBYTECODE=1 SDKROOT=$SDK CRUST_LEAN_MODEL_CACHE=$ROOT/cache
unset CRUST_LEAN_MODEL_MODE
rm -rf $ROOT; mkdir -p $SNAP $OUT $LOG $ROOT/bin
LEAN=$ROOT/bin/lean
cat > $LEAN <<EOF
#!/bin/sh
printf '%s\t%s\n' "\$(/bin/date +%s)" "\$*" >> $OUT/lean-invocations.log
exec $REAL_LEAN "\$@"
EOF
chmod 555 $LEAN
cd $SRC && git ls-files -co --exclude-standard -z | grep -zv '^build' | xargs -0 -I{} rsync -R "{}" $SNAP/ 2>/dev/null
(cd $SNAP && find . -type f ! -name '*.pyc' | sort | xargs shasum -a 256) > $OUT/manifest.sha256
shasum -a 256 $OUT/manifest.sha256 | cut -d' ' -f1 > $OUT/manifest.digest
chmod -R a-w $SNAP
T0=$(date +%s)
step() { local name=$1; shift; local t0=$(date +%s); /usr/bin/time -l "$@" > $LOG/$name.log 2>&1; local rc=$?
  local rss=$(grep 'maximum resident set size' $LOG/$name.log | tail -1 | awk '{print $1}')
  echo "$name rc=$rc $(( $(date +%s)-t0 ))s rss=${rss:-?}" | tee -a $OUT/steps.txt; }
step configure cmake -S $SNAP -B $BUILD -DCMAKE_C_COMPILER=$LLVM/bin/clang -DCMAKE_CXX_COMPILER=$LLVM/bin/clang++ -DLLVM_DIR=$LLVM/lib/cmake/llvm -DCRUST_SANITIZE=ON -DCRUST_PRODUCTION_QUALIFICATION=ON -DCRUST_EXTERNAL_CONTRACT_TESTS=ON -DCRUST_KEEL_SOURCE=/Users/mark/artalis.io/src/keel
step build cmake --build $BUILD --parallel 8
step ctest ctest --test-dir $BUILD --output-on-failure --timeout 3600
step modules python3 $SNAP/src/contracts/lean_model.py --lean $LEAN
MOD=$(grep -m1 "^$ROOT/cache/" $LOG/modules.log)
echo "model $MOD" | tee -a $OUT/steps.txt
python3 $SNAP/src/contracts/lean_model.py --lean $LEAN --provenance > $OUT/model-provenance.json
step cache-test python3 $SNAP/tests/contracts/lean_model/cache.py --lean $REAL_LEAN
cd $SNAP
for m in Ownership Construction Interface Package Mutation View Range InputComposition SearchPrefix MultipartLedger; do step lean-$m $LEAN formal/lean/$m.lean; done
K=$BUILD/src/kernel/crust-ir; P=$BUILD/src/package
step local-calls env LEAN_PATH=$MOD python3 tests/contracts/local_calls/qualification.py --lean $LEAN --kernel $K
for t in "compare.py $LEAN $K" "resource_cfg.py $LEAN $K" "reborrows.py --lean $LEAN --kernel $K" "initialization.py --lean $LEAN --kernel $K" \
  "conditional_resize_review.py --lean $LEAN --kernel $K" "scalar_graph_review.py --graph tests/g2/cfg/mutate.ir --kernel $K --lean $LEAN" \
  "consumer_completeness.py --provider-graph tests/g2/cfg/construct.ir --lean $LEAN --kernel $K" "symbolic_room.py --lean $LEAN --kernel $K" \
  "bound_extents.py --lean $LEAN --kernel $K" "c_integer_arithmetic.py --lean $LEAN" "arithmetic_entry_environments.py --lean $LEAN" \
  "resource_views.py --lean $LEAN --kernel $K" "resource_mutation.py --lean $LEAN --kernel $K" "construction.py $LEAN $K" \
  "package.py $LEAN $P/package_trace --depth 5" "package_seal.py $LEAN $P/package_seal_trace" "mutation.py $LEAN $P/mutation_trace" \
  "range.py $LEAN $P/range_trace" "temporal.py $LEAN" "package_witness.py $LEAN $P/package_trace" "parser_cfg_witness.py $LEAN"; do
  set -- $t; step diff-${1%.py} python3 tests/differential/$t
done
step kernel-conditional python3 tests/kernel/conditional.py --lean $LEAN --kernel $K
D=$BUILD/src/contracts/crust-contracts; A=$BUILD/src/admission/libcrust-admission-audit.so; C=$LLVM/bin/clang
step typed-memory python3 tests/contracts/typed_memory/qualification.py --clang $C --audit $A --kernel $K --driver $D --lean $LEAN --modules $MOD --results $OUT/typed_memory
step function-effects python3 tests/contracts/function_effects/qualification.py --driver $D --lean $LEAN --clang $C --plugin $A --modules $MOD
step mutable-receiver python3 tests/contracts/mutable_receiver/qualification.py --driver $D --lean $LEAN --clang $C --kernel $K --plugin $A --modules $MOD --results $OUT/mutable_receiver
step owned-children python3 tests/contracts/owned_children/qualification.py --driver $D --lean $LEAN --results $OUT/owned_children
step stage-a python3 tests/contracts/allocator_instances/qualification.py --suite keel_suite.json --driver $D --lean $LEAN --clang $C --audit $A --kernel $K --results $OUT/stage_a --interface /Users/mark/artalis.io/src/keel
step stage-b python3 tests/contracts/allocator_instances/qualification.py --suite bitnet_suite.json --driver $D --lean $LEAN --clang $C --audit $A --kernel $K --results $OUT/stage_b --interface /Users/mark/artalis.io/src/bitnet.c
echo "total $(( $(date +%s)-T0 ))s" | tee -a $OUT/steps.txt
(cd $SNAP && find . -type f ! -name '*.pyc' | sort | xargs shasum -a 256) > $OUT/manifest-after.sha256
if cmp -s $OUT/manifest.sha256 $OUT/manifest-after.sha256; then echo "manifest-verify rc=0" | tee -a $OUT/steps.txt; else echo "manifest-verify rc=1" | tee -a $OUT/steps.txt; fi
echo "lean-invocations $(wc -l < $OUT/lean-invocations.log)" | tee -a $OUT/steps.txt
for m in Ownership ResourceCFG Temporal; do echo "compilations-$m $(grep -cE -- "-o [^ ]*/$m\.olean " $OUT/lean-invocations.log)" | tee -a $OUT/steps.txt; done
echo "other-o-outputs $(grep -E -- '-o ' $OUT/lean-invocations.log | grep -vcE '/(Ownership|ResourceCFG|Temporal)\.olean ')" | tee -a $OUT/steps.txt
ls $ROOT/cache | tee -a $OUT/steps.txt
echo DONE | tee -a $OUT/steps.txt
