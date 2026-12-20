#!/usr/bin/env python3
# record.py NAME CLASS 'first blocker' 'additional blockers' 'partial' 'notes' [reused_providers]
import json, sys, time
A="/Users/mark/.claude/jobs/f96eef8d/tmp/adopt"
name, cls, first, more, partial, notes = sys.argv[1:7]
reused = sys.argv[7] if len(sys.argv) > 7 else ""
reg = json.load(open("/Users/mark/artalis.io/src/crust/tests/ownership_adoption/generality/registration.json"))
f = next(x for x in reg["functions"] if x["function"] == name)
assert cls in ("V-R","V-T","V-C-meaningful","V-C-trivial","X-cap","X-contract","X-defect","N-A")
open(A+"/timeline.tsv","a").write("%d %s %02d %s classified %s\n" % (time.time(), time.strftime("%F %T"), f["attempt"], name, cls))
open(A+"/ledger.jsonl","a").write(json.dumps({"attempt": f["attempt"], "function": name, "category": f["category"],
  "class": cls, "first_blocker": first, "additional_blockers": more, "partial": partial, "notes": notes,
  "reused_providers": reused}) + "\n")
print("recorded", f["attempt"], name, cls)
