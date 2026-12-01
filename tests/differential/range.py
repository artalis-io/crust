"""Compare every accepted range-loan transition and first rejected instruction."""
from itertools import product
from pathlib import Path
import subprocess
import sys
import tempfile

root = Path(__file__).resolve().parents[2]
lean, cpp = sys.argv[1:]
harness = r'''
open CRust.Range
def parseStep (token : String) : Option Op := do
  let code :: args := token.splitOn "," | none
  let ns ← args.mapM String.toNat?
  guard (ns.all (fun n => n ≤ 18446744073709551615))
  match code, ns with
  | "share", [a,b] => some (.lend ⟨a,b⟩ false)
  | "exclusive", [a,b] => some (.lend ⟨a,b⟩ true)
  | "enter", [a,b] => some (.callbackEnter ⟨a,b⟩)
  | "exit", [] => some .callbackExit
  | "end", [id] => some (.endLoan id)
  | "sub", [id,a,b] => some (.narrow id ⟨a,b⟩)
  | "read", [id,a,b] => some (.access id ⟨a,b⟩ false)
  | "through", [id,a,b] => some (.access id ⟨a,b⟩ true)
  | "write", [a,b] => some (.write ⟨a,b⟩)
  | "move", [a,b,c] => some (.moveBytes ⟨a,b⟩ c)
  | "append", [a] => some (.append a)
  | "trim", [a] => some (.truncate a)
  | "compact", [a] => some (.compact a)
  | "replace", [a] => some (.replace a true)
  | "fail", [a] => some (.replace a false)
  | "destroy", [] => some .destroy
  | "escape", [] => some .escape
  | _, _ => none
def bit (b : Bool) := if b then "1" else "0"
def observe (s : State) : String := Id.run do
  let cb := s.callback.elim "-" toString
  let fields := [bit s.live,toString s.extent,toString s.used,toString s.gen,toString s.fresh,cb]
  let refs := s.loans.map fun l => String.intercalate "," [toString l.ticket,toString l.gen,
                                        toString l.span.start,toString l.span.count,bit l.exclusive]
  return String.intercalate "/" ((String.intercalate "," fields)::refs)
def render (line : String) : String := Id.run do
  let mut s : State := {extent := 8, used := 6}
  let mut output := #[]
  for token in (line.trim.splitOn " ").filter (· != "") do
    match (parseStep token).bind (step s) with
    | none => output := output.push "reject"; break
    | some t => s := t; output := output.push (observe t)
  return String.intercalate ";" output.toList
def main : IO Unit := do
  let input ← IO.getStdin
  repeat
    let line ← input.getLine
    if line.isEmpty then break
    IO.println (render line)
'''
alphabet = ("share,0,2", "share,1,1", "exclusive,0,2", "exclusive,2,2", "enter,0,2",
            "exit", "end,0", "sub,0,1,1", "read,0,0,1", "through,0,0,1",
            "write,3,1", "move,4,2,0", "append,2", "trim,3", "compact,2",
            "replace,8", "fail,8", "destroy", "escape")
traces = [" ".join(t) for n in range(4) for t in product(alphabet, repeat=n)]
cases = {
    "exclusive,0,2 exclusive,2,2 through,1,0,2 through,0,1,1": True,
    "exclusive,0,2 exclusive,1,2": False,
    "share,2,2 share,1,3 write,0,1": True,
    "share,2,2 write,3,1": False,
    "share,4,2 move,4,2,0 read,0,0,2": True,
    "share,4,2 move,0,2,4": False,
    "share,0,1 compact,2": False,
    "compact,2 compact,1 trim,0 append,2 enter,0,1 exit destroy": True,
    "exclusive,0,2 sub,0,2,0 read,1,0,0": True,
    "exclusive,0,2 sub,0,1,2": False,
    "share,0,2 sub,0,0,1 read,0,0,1": False,
    "share,0,2 end,0 replace,8 share,0,2 read,0,0,1": False,
    "share,0,2 end,0 replace,8 share,0,2 read,1,0,1": True,
    "enter,0,1 read,0,0,1 exit read,0,0,1": False,
    "enter,0,1 destroy": False,
    "enter,0,1 escape": False,
    "enter,0,1 append,0": False,
    "exclusive,0,1 enter,4,1 read,0,0,1": False,
    "enter,0,1 exit enter,0,1 read,0,0,1": False,
    "share,2,2 append,1 trim,4 read,0,0,2": True,
    "share,2,2 trim,3": False,
    "replace,18446744073709551615 append,18446744073709551609 append,1": False,
    "share,18446744073709551615,2": False,
    "fail,8 share,0,1 end,0 destroy": True,
}
traces.extend(cases)
data = "\n".join(traces) + "\n"
with tempfile.TemporaryDirectory() as tmp:
    source = Path(tmp) / "RangeTrace.lean"
    source.write_text((root / "formal/lean/Range.lean").read_text()+harness)
    def run(args):
        result = subprocess.run(args,input=data,text=True,capture_output=True,check=False)
        if result.returncode:
            raise RuntimeError(result.stdout[:2000]+result.stderr[:2000])
        return result.stdout.splitlines()
    ref, native = run([lean,"--run",str(source)]), run([cpp])
assert len(ref) == len(native) == len(traces)
for ops,a,b in zip(traces,ref,native):
    assert a == b, (ops,a,b)
for ops,line in zip(cases,ref[-len(cases):]):
    assert (not line.endswith("reject")) == cases[ops], (ops,line,cases[ops])
print(f"{len(traces)} range traces agreed; {sum(row.endswith('reject') for row in ref)} rejected; {len(cases)} specified outcomes")
