#!/bin/sh
set -eu
mkdir "$W/cert"
export LEAN_PATH="$W/cert:$W/model:$CRUST2_RELEASE_MODEL"
export CRUST2_REQUESTS="$W/requests"
lean ../../r2/Run.lean >evidence/r2-lean.json
for file in Cases Packets Evidence; do
  lean -s 65536 -o "$W/cert/$file.olean" "$file.lean"
done
lean -s 65536 Replay.lean >evidence/lean.json
{ echo 'import Evidence'
  awk '/^theorem / {print "#check Crust2.Flow." $2; print "#print axioms Crust2.Flow." $2}' Cases.lean Packets.lean Evidence.lean
} >"$W/Audit.lean"
lean -s 65536 "$W/Audit.lean" >evidence/statements.txt
