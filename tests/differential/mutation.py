"""Compare each private mutation transition through a bounded instruction alphabet."""
from itertools import product
from pathlib import Path
import subprocess
import sys
import tempfile

alphabet = {
    "c2": ".capacity 2", "f7,3,3": ".replace 7 3 3 false", "open": ".enter", "lend": ".lend", "end": ".endLoan", "ok": ".close true",
    "err": ".close false", "install": ".install", "c3": ".capacity 3", "u5": ".used 5",
    "u2": ".used 2", "r7,2,3": ".replace 7 2 3 true", "f7,2,3": ".replace 7 2 3 false",
    "r6,2,3": ".replace 6 2 3 true", "r7,1,3": ".replace 7 1 3 true",
    "r7,2,0": ".replace 7 2 0 true", "r7,3,3": ".replace 7 3 3 true",
    "c5": ".capacity 5", "r7,2,5": ".replace 7 2 5 true",
}

harness = r'''
open CRust.Mutation
def parse : String → Option Op
ARMS
  | _ => none
def runLine (line : String) : String := Id.run do
  let mut state : State := ⟨.sealed, ⟨7,0,0,2,2,1,4⟩⟩
  let mut trace := #[]
  for token in (line.trim.splitOn " ").filter (· != "") do
    match (parse token).bind (step state) with
    | none => trace := trace.push "reject"; break
    | some s =>
      state := s
      let p := s.p
      let mode := match s.mode with | .sealed => 0 | .shared => 1 | .opened => 2
      trace := trace.push (String.intercalate "," ([mode,p.allocator,p.generation,p.fieldGeneration,p.extent,p.capacity,p.used,p.limit].map toString))
  return String.intercalate ";" trace.toList

def main : IO Unit := do
  let input ← IO.getStdin
  repeat
    let line ← input.getLine
    if line.isEmpty then break
    IO.println (runLine line)
'''
root = Path(__file__).resolve().parents[2]
lean, cpp = sys.argv[1:]
traces = [ops for length in range(4) for ops in product(alphabet, repeat=length)]
for replacement, capacity, used in [("r7,2,3", "c3", "u2"), ("r7,2,5", "c5", "u5")]:
    prefix = ("open", replacement)
    for length in range(4):
        for updates in product(("install", capacity, used), repeat=length):
            for end in ("ok", "err", "r7,3,3"):
                traces.append(prefix + updates + (end,))
traces.extend([("open","r7,2,3","install","c3","u2","err","lend","end","open","ok"),
               ("open","f7,2,3","u2","err","open","ok")])
for first,second in product(("r7,2,3","f7,2,3"),repeat=2):
    succeeded = first.startswith("r")
    next_op = second.replace(",2,",",3,") if succeeded else second
    traces.append(("open",first,"install","c3" if succeeded else "c2","err",
                   "open",next_op,"install","c3" if succeeded or second.startswith("r") else "c2","ok"))
input_text = "".join(" ".join(t) + "\n" for t in traces)
with tempfile.TemporaryDirectory() as tmp:
    path = Path(tmp) / "MutationTrace.lean"
    arms = "\n".join(f'  | "{word}" => some ({op})' for word, op in alphabet.items())
    path.write_text((root / "formal/lean/Mutation.lean").read_text() + harness.replace("ARMS", arms))
    def run(argv):
        rows = subprocess.run(argv, input=input_text, text=True, capture_output=True)
        if rows.returncode:
            raise RuntimeError(rows.stdout[:1000] + rows.stderr[:1000])
        return rows.stdout.splitlines()
    reference = run([lean, "--run", str(path)])
    implementation = run([cpp])
if len(reference) != len(traces) or len(implementation) != len(traces):
    raise AssertionError("trace output length mismatch")
for trace, wanted, actual in zip(traces, reference, implementation):
    if wanted != actual:
        raise AssertionError((trace,wanted,actual))
assert reference[-6].endswith("0,7,1,1,3,3,2,4")
assert reference[-5].endswith("0,7,0,0,2,2,2,4")
assert all("reject" not in row for row in reference[-4:])
print(f"{len(traces)} mutation traces agreed, {sum(r.endswith('reject') for r in reference)} rejected")
