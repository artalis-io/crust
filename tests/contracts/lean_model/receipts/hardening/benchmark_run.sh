#!/bin/bash
# Shared-model layer (commit 3, infra snapshot) versus hardened layer, serially and alternating.
set -u
B=/private/tmp/crust-scratch/bench
INFRA=/private/tmp/crust-infra-qual/snapshot
HARD=/private/tmp/crust-harden-qual/snapshot
LEAN=/private/tmp/crust-lean-419/bin/lean
K=/private/tmp/crust-harden-qual/build/src/kernel/crust-ir
export PYTHONDONTWRITEBYTECODE=1
INFRA_CACHE=/private/tmp/crust-lean-models          # warm format-1 entry from the earlier cold build
HARD_CACHE=/private/tmp/crust-bench-harden-cache    # created private by the hardened cache
OUT=$B/results-harden; mkdir -p $OUT
run() { local label=$1 cache=$2; shift 2; echo "== $label swap: $(sysctl -n vm.swapusage | awk '{print $6}')" >> $OUT/runs.txt
  CRUST_LEAN_MODEL_CACHE=$cache /usr/bin/time -l "$@" > $OUT/$label.out 2> $OUT/$label.err; local rc=$?
  echo "  $label rc=$rc $(grep -E ' real ' $OUT/$label.err | awk '{print $1"s wall "$3"s user "$5"s sys"}') rss=$(grep 'maximum resident' $OUT/$label.err | awk '{print $1}')" >> $OUT/runs.txt
  tail -2 $OUT/$label.out | cut -c1-300 | sed "s/^/  $label: /" >> $OUT/runs.txt; }
run warm-hardened-cache $HARD_CACHE python3 $HARD/src/contracts/lean_model.py --lean $LEAN path
for c in invocation certificate; do
  run $c-infra-1 $INFRA_CACHE python3 $B/case.py $INFRA $LEAN $c
  run $c-hard-1 $HARD_CACHE python3 $B/case.py $HARD $LEAN $c
  run $c-hard-2 $HARD_CACHE python3 $B/case.py $HARD $LEAN $c
  run $c-infra-2 $INFRA_CACHE python3 $B/case.py $INFRA $LEAN $c
done
run resource_mutation-infra $INFRA_CACHE bash -c "cd $INFRA && python3 tests/differential/resource_mutation.py --lean $LEAN --kernel $K"
run resource_mutation-hard $HARD_CACHE bash -c "cd $HARD && python3 tests/differential/resource_mutation.py --lean $LEAN --kernel $K"
run cold-hard /unused python3 $B/case.py $HARD $LEAN cold
echo DONE >> $OUT/runs.txt
