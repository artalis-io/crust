#!/bin/bash
# Old versus new infrastructure, serially and alternating, same Lean, same inputs.
# OLD = frozen allocator candidate; NEW = frozen infrastructure snapshot with the warm cache from the first cold build.
set -u
B=/private/tmp/crust-scratch/bench
OLD=/private/tmp/crust-alloc-qual/snapshot
NEW=/private/tmp/crust-infra-qual/snapshot
LEAN=/private/tmp/crust-lean-419/bin/lean
K=/private/tmp/crust-alloc-qual/build/src/kernel/crust-ir
export PYTHONDONTWRITEBYTECODE=1 CRUST_LEAN_MODEL_CACHE=/private/tmp/crust-lean-models
OUT=$B/results; mkdir -p $OUT
run() { local label=$1; shift; echo "== $label load: $(sysctl -n vm.loadavg) swap: $(sysctl -n vm.swapusage | awk '{print $6}')" >> $OUT/runs.txt
  /usr/bin/time -l "$@" > $OUT/$label.out 2> $OUT/$label.err; local rc=$?
  echo "  $label rc=$rc $(grep -E 'real' $OUT/$label.err | awk '{print $1"s wall "$3"s user "$5"s sys"}') rss=$(grep 'maximum resident' $OUT/$label.err | awk '{print $1}')" >> $OUT/runs.txt
  tail -2 $OUT/$label.out | sed "s/^/  $label: /" >> $OUT/runs.txt; }
for c in invocation certificate; do
  run $c-old-1 python3 $B/case.py $OLD $LEAN $c
  run $c-new-1 python3 $B/case.py $NEW $LEAN $c
  run $c-new-2 python3 $B/case.py $NEW $LEAN $c
  run $c-old-2 python3 $B/case.py $OLD $LEAN $c
done
run cold-old python3 $B/case.py $OLD $LEAN cold
run cold-new python3 $B/case.py $NEW $LEAN cold
for s in resource_views resource_mutation initialization; do
  run $s-old bash -c "cd $OLD && timeout 1800 python3 tests/differential/$s.py --lean $LEAN --kernel $K"
  run $s-new bash -c "cd $NEW && python3 tests/differential/$s.py --lean $LEAN --kernel $K"
done
echo DONE >> $OUT/runs.txt
