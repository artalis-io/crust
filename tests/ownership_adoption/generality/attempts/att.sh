#!/bin/bash
# att.sh NAME FORM [result] [inputs]
A=/Users/mark/.claude/jobs/f96eef8d/tmp/adopt
N=$(python3 -c "import json;print('%02d'%next(f['attempt'] for f in json.load(open('/Users/mark/artalis.io/src/crust/tests/ownership_adoption/generality/registration.json'))['functions'] if f['function']=='$1'))")
echo "$(date +%s) $(date '+%F %T') $N $1 prep-start" >> $A/timeline.tsv
$A/mk.py $1 $2 $A/c/$N.json ${3:-scalar} "$4"
echo "$(date +%s) $(date '+%F %T') $N $1 prep-end" >> $A/timeline.tsv
$A/go.sh $1 $A/c/$N.json prep
