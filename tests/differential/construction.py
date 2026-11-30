"""Compare partial construction in the checked Lean model, a fresh-object heap, and CRust IR."""
import argparse
from dataclasses import dataclass, replace
import itertools
from pathlib import Path
import subprocess
import tempfile


@dataclass(frozen=True)
class Case:
    # Domains 0 and 1 denote immutable allocator parameters.
    parent: int = 0
    child: int = 1
    failure_release: int | None = 0
    install: bool = True
    action: str = "deep"
    parent_via: int = 0
    child_via: int = 1
    repeat: bool = False


def concrete(case, parent_success, child_success):
    """Execute with object addresses, independently of IR slots and Lean's data types."""
    heap = {}
    field = {}

    def allocate(domain):
        address = object()
        heap[address] = domain
        return address

    def drop(address, allocator):
        if address not in heap or heap[address] != allocator:
            return False
        del heap[address]
        return True

    if parent_success:
        reader = allocate(case.parent)
        if not child_success:
            if case.failure_release is not None and not drop(reader, case.failure_release):
                return False
        else:
            data = allocate(case.child)
            if case.install:
                field[reader] = data
            for _ in range(1 + int(case.repeat)):
                if case.action == "deep":
                    if reader not in field or not drop(field.pop(reader), case.child_via):
                        return False
                    if not drop(reader, case.parent_via):
                        return False
                elif case.action == "shallow":
                    if reader in field or not drop(reader, case.parent_via):
                        return False
                elif case.action != "skip":
                    raise ValueError(case.action)
    return not heap


def ir(case):
    # 0 parent, 1 local child, 2 installed child, 3 parent loan, 4/5 allocator parameters.
    program = ["crust-ir 1", "slot 0 owner", "slot 1 owner", "slot 2 owner",
               "slot 3 loan", "slot 4 allocator", "slot 5 allocator",
               "block 0", f"try_alloc_with 0 {4 + case.parent} @1 1 4",
               "block 1", f"try_alloc_with 1 {4 + case.child} @2 2 3", "block 2"]
    if case.install:
        program += ["exclusive 0 3 @3", "move 1 2 @3"]
    for _ in range(1 + int(case.repeat)):
        if case.action == "deep":
            program += [f"destroy_with 2 {4 + case.child_via} @4", "end 3 @4",
                        f"destroy_with 0 {4 + case.parent_via} @4"]
        elif case.action == "shallow":
            program.append(f"destroy_with 0 {4 + case.parent_via} @4")
    program += ["return", "block 3"]
    if case.failure_release is not None:
        program.append(f"destroy_with 0 {4 + case.failure_release} @5")
    return "\n".join(program + ["return", "block 4", "return", ""])


# This adapter supplies fixed allocation outcomes and tracks local obligations at
# return. install/shallow/deep themselves are executed from Construction.lean.
LEAN_DRIVER = """
open CRust.Construction
inductive Action | deep | shallow | skip
def verdict (p c pv cv : Nat) (failureVia : Option Nat)
    (put again : Bool) (act : Action) (parentOk childOk : Bool) : Bool := Id.run do
  if !parentOk then return true
  let parent : Allocation := ⟨10, p⟩
  let child : Allocation := ⟨11, c⟩
  let empty : Object := ⟨parent, .uninitialized⟩
  if !childOk then
    match failureVia with
    | none => return false
    | some via => return shallow empty via == some [parent]
  let some obj := (if put then install empty child else some empty) | return false
  let result := match act with
    | .deep => deep obj pv cv
    | .shallow => shallow obj pv
    | .skip => some []
  -- Both live allocations must be released once, in dependency order. A second
  -- releasing call would address a consumed parent.
  return result == some [child, parent] && !again

def main : IO Unit := do
"""


def lean_results(executable, cases, outcomes):
    model = Path(__file__).resolve().parents[2] / "formal/lean/Construction.lean"
    lines = []
    for case in cases:
        via = "none" if case.failure_release is None else f"(some {case.failure_release})"
        for parent_ok, child_ok in outcomes:
            line = (f"  IO.println (verdict {case.parent} {case.child} {case.parent_via} "
                    f"{case.child_via} {via} {str(case.install).lower()} "
                    f"{str(case.repeat).lower()} .{case.action} "
                    f"{str(parent_ok).lower()} {str(child_ok).lower()})")
            lines.append(line)
    with tempfile.TemporaryDirectory() as tmp:
        main = Path(tmp) / "Reference.lean"
        main.write_text(model.read_text() + LEAN_DRIVER + "\n".join(lines) + "\n")
        proc = subprocess.run([executable, "--run", main], capture_output=True, text=True)
        if proc.returncode:
            raise SystemExit(proc.stdout + proc.stderr)
    values = [{"true": True, "false": False}[word] for word in proc.stdout.splitlines()]
    if len(values) != len(cases) * len(outcomes):
        raise SystemExit("incomplete Lean output")
    return values


def main():
    parser = argparse.ArgumentParser()
    parser.add_argument("lean")
    parser.add_argument("kernel")
    args = parser.parse_args()
    cases = []
    outcomes = [(False, False), (True, False), (True, True)]
    for parent, child in itertools.product(range(2), repeat=2):
        base = Case(parent, child, parent, True, "deep", parent, child)
        cases += [base, replace(base, failure_release=None), replace(base, failure_release=1-parent),
                  replace(base, install=False), replace(base, action="shallow"), replace(base, action="skip"),
                  replace(base, repeat=True), replace(base, parent_via=1-parent),
                  replace(base, child_via=1-child), replace(base, install=False, action="shallow")]
    results = iter(lean_results(args.lean, cases, outcomes))
    accepted = 0
    for case in cases:
        paths = []
        for outcome in outcomes:
            lean = next(results)
            reference = concrete(case, *outcome)
            if reference != lean:
                raise SystemExit(f"{case} outcome {outcome}: concrete={reference}, Lean={lean}")
            paths.append(lean)
        listing = ir(case)
        result = subprocess.run([args.kernel], input=listing, text=True, capture_output=True)
        if result.returncode != (0 if all(paths) else 1):
            raise SystemExit(f"{case} paths {paths}: {result}\n{listing}")
        accepted += int(all(paths))
    print(f"{len(cases)} IR programs ({accepted} accepted), {len(cases) * len(outcomes)} "
          "Lean/concrete path outcomes agreed")


if __name__ == "__main__":
    main()
