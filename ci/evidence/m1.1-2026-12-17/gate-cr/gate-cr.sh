#!/bin/zsh
set -u
cd /Users/mark/artalis.io/src/crust
J=/Users/mark/.claude/jobs/f96eef8d/tmp; G=$J/m11/gate-cr; rm -rf $G; mkdir -p $G
LEAN=$HOME/.local/share/crust/toolchains/lean-4.19.0-darwin_aarch64/bin/lean; B=/Users/mark/.claude/jobs/f96eef8d/tmp/build; SYS="$(xcrun --show-sdk-path)/usr/include"
CL=/opt/homebrew/Cellar/llvm/22.1.8/bin/clang; AU=$B/src/admission/libcrust-admission-audit.so
shasum -a 256 formal/lean/*.lean src/contracts/*.py src/frontend/*.hpp src/frontend/*.cpp src/correspondence/*.cpp src/kernel/*.cpp src/kernel/*.hpp tests/contracts/direct_calls/*.py tests/contracts/lean_reference/*.py docs/lean-reference.md tests/contracts/dispatch/*.py tests/contracts/dispatch/nonvacuity/* tests/contracts/dispatch_source/*.py tests/contracts/dispatch_source/fixtures/*.c tests/contracts/dispatch_source/fixtures/nested_correspondence/*.c tests/contracts/dispatch_source/fixtures/identity/*.c tests/contracts/dispatch_source/fixtures/identity/*/*.h tests/contracts/dispatch_source/include/*.h tests/ownership_adoption/*.py ci/qualification.py $B/src/frontend/crust $B/src/kernel/crust-ir $AU > $G/sources.sha256; date +%s > $G/start
# the model, compiled from the frozen sources
M=$G/modules; mkdir -p $M; cp formal/lean/Ownership.lean formal/lean/ResourceCFG.lean $M/
(cd $M && env LEAN_PATH=$M $LEAN -o Ownership.olean Ownership.lean && env LEAN_PATH=$M $LEAN -o ResourceCFG.olean ResourceCFG.lean) > $G/model.txt 2>&1; echo "model rc $?" >> $G/model.txt
cmp $M/ResourceCFG.lean formal/lean/ResourceCFG.lean && echo "compiled = sources" >> $G/model.txt
# statements and axioms (the gate 2 audit lists)
cp $J/m1/gate2/Chk.lean $J/m1/gate2/Ax.lean $G/
(cd $G && env LEAN_PATH=$M $LEAN Chk.lean > chk.txt 2>&1; env LEAN_PATH=$M $LEAN Ax.lean > ax.txt 2>&1)
cmp -s $G/chk.txt $J/m1/gate4/chk.txt && echo "check output identical to gate 4" > $G/statements.txt || { echo "check output DIFFERS from gate 4" > $G/statements.txt; diff $J/m1/gate4/chk.txt $G/chk.txt | head -40 >> $G/statements.txt; }
cmp -s $G/ax.txt $J/m1/gate4/ax.txt && echo "axioms identical to gate 4" >> $G/statements.txt || { echo "axioms DIFFER from gate 4" >> $G/statements.txt; diff $J/m1/gate4/ax.txt $G/ax.txt | head -40 >> $G/statements.txt; }
git diff e1e77f4 -- formal/lean/ResourceCFG.lean > $G/model-since-m1.diff; echo "model diff since the M1 commit: $(grep -c "^[-+][^-+]" $G/model-since-m1.diff) lines" >> $G/statements.txt
printf 'import ResourceCFG\n' > $G/AxM1.lean
for n in dispatchAdmitted_iff dispatchAdmitted_eq applicationAdmitted_bridge application_summary_sound decodeCallerAt_base decodeCallerAt_wf decodeCallerAt_layout decodeCallerAt_target call_summary_sound callAdmitted_application applicationAdmitted_layout application_sizeBits call_decoded_sound call_closed_sound dispatch_decoded_nested_sound dispatch_closed_nested_sound guard_some_iff decodeFunctionGraphForEntry_targets decodeFunctionGraph_targets split_agree split_noHeaders decodeCallerAt_flatChild mapM_flat filter_tagFlat decodeCallerNested_flat; do echo "#print axioms CRust.ResourceCFG.$n" >> $G/AxM1.lean; done
(cd $G && env LEAN_PATH=$M $LEAN AxM1.lean > axm1.txt 2>&1)
echo "M1 and M1.1 theorems: $(grep -c 'depends on axioms' $G/axm1.txt) audited; beyond propext/Quot.sound: $(grep 'depends on axioms' $G/axm1.txt | grep -v -E 'axioms: \[(propext|Quot.sound)(, (propext|Quot.sound))*\]$' | wc -l)" >> $G/statements.txt
KA=(--root $J/keel-ee63966 --driver $B/src/contracts/crust-contracts --crust $B/src/frontend/crust --lean $LEAN --system "$SYS")
CA=(--crust $B/src/frontend/crust --driver $B/src/contracts/crust-contracts --lean $LEAN --system "$SYS" --clang $CL --audit $AU)
run() { local n=$1; shift; ( time "$@" ) > $G/$n.txt 2>&1; echo "rc $?" >> $G/$n.txt; }
run composition python3 -u tests/contracts/exported_records/native_composition.py --kernel $B/src/kernel/crust-ir --lean $LEAN --modules $M --results $G/composition &
run malformed python3 -u tests/contracts/native_correspondence/malformed_pipeline.py --kernel $B/src/kernel/crust-ir --crust $B/src/frontend/crust --lean $LEAN --modules $M --clang $CL --audit $AU &
run lean_reference python3 -u tests/contracts/lean_reference/differential.py --lean $LEAN --kernel $B/src/kernel/crust-ir --work $G/lr/work --results $G/lr &
run graphs python3 -u tests/contracts/dispatch/graphs.py --kernel $B/src/kernel/crust-ir --lean $LEAN --modules $M &
run nonvacuity python3 -u tests/contracts/dispatch/nonvacuity/qualification.py --lean $LEAN --modules $M &
run arithmetic python3 ci/arithmetic_inventory.py &
run nested python3 -u tests/contracts/direct_calls/nested.py "${CA[@]}" --kernel $B/src/kernel/crust-ir --modules $M --work $G/nested/work --results $G/nested --jobs 4 &
wait
run decoder python3 -u tests/contracts/direct_calls/decoder.py --kernel $B/src/kernel/crust-ir --lean $LEAN --modules $M --work $G/decoder/work --results $G/decoder
run receipts python3 -u tests/contracts/direct_calls/receipts.py --crust $B/src/frontend/crust --driver $B/src/contracts/crust-contracts --baseline-crust $J/m11/base/build/src/frontend/crust --baseline-driver $J/m11/base/build/src/contracts/crust-contracts --lean $LEAN --system "$SYS" --work $G/receipts/work --results $G/receipts
run direct_calls python3 -u tests/contracts/direct_calls/qualification.py "${CA[@]}" --work $G/dc/work --results $G/dc
run dispatch_source python3 -u tests/contracts/dispatch_source/qualification.py "${CA[@]}" --work $G/ds/work --results $G/ds --jobs 6
run e2_correspondence python3 -u tests/contracts/dispatch_source/e2_correspondence.py --crust $B/src/frontend/crust --system "$SYS" --clang $CL --audit $AU --work $G/e2c/work --results $G/e2c
run on_body python3 -u tests/ownership_adoption/keel_dispatch.py "${KA[@]}" --results $G/on_body
run s4 python3 -u tests/ownership_adoption/keel_body_error.py "${KA[@]}" --results $G/s4
run s2 python3 -u tests/ownership_adoption/keel_body_complete.py "${KA[@]}" --results $G/s2
# the reference route's receipts: compiled execution by default (its identity recorded), interpreted when forced
python3 - > $G/route_mode.txt 2>&1 <<PY
import json, subprocess, os
from pathlib import Path
R=Path("/Users/mark/artalis.io/src/crust"); T=R/"tests/contracts"; FIX=T/"dispatch_source/fixtures"
W=Path("$G/route_mode"); W.mkdir(parents=True, exist_ok=True)
src=open(T/"direct_calls/receipts.py").read()
g=dict(json=json, hashlib=__import__("hashlib"), T=T, W=W, SDK="$SYS", INCLUDES=[T/"entry_scalars/include",T/"consumed_records/include",T/"typed_instances/include",T/"receiver_resize/include",T/"dispatch_source/include"])
exec(src[src.index("pool = json.loads"):src.index("def native(")].replace("opts.work","W").replace("opts.system","SDK"), g)
Z="0"*64; A=FIX/"a/reader.c"
def ref(extra_env):
    env=dict(os.environ, **extra_env)
    r=subprocess.run(["$B/src/contracts/crust-contracts","--source",str(A),"--admit-function","feed_impl","--contracts",str(g["contracts"]("z",[dict(id=0,function="feed_impl",linkage="internal",source_sha256=Z,graph_sha256=Z,contract_sha256=Z)])),"--lean","$LEAN",*g["config"]()],capture_output=True,text=True,env=env)
    return json.loads(r.stdout.strip().splitlines()[-1])
c=ref({}); i=ref({"CRUST_LEAN_REFERENCE_MODE":"interpreted"})
ce=(c.get("witness") or {}).get("lean_execution") or {}; ie=(i.get("witness") or {}).get("lean_execution") or {}
print("compiled default:", c.get("status"), ce.get("mode"), ce.get("executable_sha256","")[:16], ce.get("identity_sha256","")[:16])
print("interpreted forced:", i.get("status"), ie.get("mode"))
ok = c.get("status")==i.get("status")=="verified_with_trust" and ce.get("mode")=="compiled" and ie.get("mode")=="interpreted" and c.get("graph_sha256", (c.get("source_correspondence") or {}).get("graph_sha256"))==i.get("graph_sha256", (i.get("source_correspondence") or {}).get("graph_sha256"))
print("route execution modes:", "ok" if ok else "FAIL")
PY
grep -q 'route execution modes: ok' $G/route_mode.txt; echo "rc $?" >> $G/route_mode.txt
(cd $B && ctest -R kernel --output-on-failure) > $G/ctest.txt 2>&1; echo "rc $?" >> $G/ctest.txt
date +%s > $G/end; shasum -a 256 -c $G/sources.sha256 | grep -v ': OK$' > $G/changed.txt; echo "changed: $(wc -l < $G/changed.txt)"
cat $G/model.txt | tail -2; cat $G/statements.txt
for f in arithmetic composition malformed lean_reference route_mode graphs nonvacuity nested decoder receipts direct_calls dispatch_source e2_correspondence on_body s4 s2 ctest; do echo "== $f"; grep -E 'FAIL|^rc|checks$|cases$|controls$|cases \(|hold$|tests passed|evaluated|compatible|failures;|Numerical|equations|mismatches|malformed graphs|byte-identical|route execution|default|forced' $G/$f.txt | tail -4; done
echo "elapsed $(( $(cat $G/end) - $(cat $G/start) ))s"
