#!/bin/bash
# go.sh NAME CONTRACT TAG [provider...]  -- runs one attempt into attempts/NN-NAME
R=/Users/mark/artalis.io/src/crust/tests/ownership_adoption/generality
A=/Users/mark/.claude/jobs/f96eef8d/tmp/adopt
N=$(python3 -c "import json;print('%02d'%next(f['attempt'] for f in json.load(open('$R/registration.json'))['functions'] if f['function']=='$1'))")
D=$A/attempts/$N-$1; mkdir -p $D
P=(); for p in "${@:4}"; do P+=(--provider "$p"); done
echo "$(date +%s) $(date '+%F %T') $N $1 run-$3-start" >> $A/timeline.tsv
python3 $R/attempt.py --root $A/../keel-ee63966 --crust $A/build/src/frontend/crust --driver $A/build/src/contracts/crust-contracts \
  --lean $HOME/.local/share/crust/toolchains/lean-4.19.0-darwin_aarch64/bin/lean --system "$(xcrun --show-sdk-path)/usr/include" \
  --out $D --function $1 --contract $2 --tag $3 "${P[@]}"
echo "$(date +%s) $(date '+%F %T') $N $1 run-$3-end" >> $A/timeline.tsv
