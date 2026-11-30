"""Compare the kernel against execution with fresh heap identities on small acyclic CFGs."""
import random
import subprocess
import sys

rng = random.Random(80417)
kinds = ["owner", "owner", "loan", "loan"]


def execute(blocks, pc=0, bindings=(None,) * 4, counter=0):
    slots = list(bindings)
    instructions, edges = blocks[pc]
    for op, a, b in instructions:
        value = slots[a]
        if op == "alloc":
            if value is not None:
                return False
            slots[a] = (counter, "owner")
            counter += 1
            continue
        if value is None:
            return False
        identity, mode = value
        loans = [s[1] for s in slots if s and s[0] == identity and s[1] != "owner"]
        if op == "end":
            slots[a] = None
        elif op in ("read", "write"):
            if mode == "owner" and ("exclusive" in loans or (loans and op == "write")):
                return False
            if mode == "shared" and op == "write":
                return False
        elif op == "destroy":
            if loans:
                return False
            slots[a] = None
        else:
            if slots[b] is not None or "exclusive" in loans or (loans and op != "shared"):
                return False
            if op == "move":
                slots[a] = None
                slots[b] = value
            else:
                slots[b] = (identity, op)
    if not edges:
        return all(s is None for s in slots)
    return all(execute(blocks, target, slots, counter) for target in edges)


def render(blocks):
    lines = ["crust-ir 1"] + [f"slot {i} {k}" for i, k in enumerate(kinds)]
    for pc, (instructions, edges) in enumerate(blocks):
        lines.append(f"block {pc}")
        for op, a, b in instructions:
            args = str(a) if b is None else f"{a} {b}"
            lines.append(f"  {op} {args} @0")
        lines.append("  edges " + " ".join(map(str, edges)) if edges else "  return")
    return "\n".join(lines) + "\n"


corpus = []
for a in range(2):
    b = 1 - a
    for mode in ("shared", "exclusive"):
        for borrow in (2, 3):
            before = [("alloc", a, None), (mode, a, borrow)]
            active = [("read", borrow, None), ("end", borrow, None)]
            after = [("move", a, b), ("alloc", a, None), ("destroy", a, None), ("destroy", b, None)]
            corpus.append([(before, [1, 2]), (active, [3]), (active, [3]), (after, [])])

ops = [(op, a, None) for op in ("read", "write") for a in range(4)]
ops += [(op, a, None) for op in ("alloc", "destroy") for a in range(2)]
ops += [("end", a, None) for a in (2, 3)]
ops += [(mode, a, b) for mode in ("shared", "exclusive") for a in range(2) for b in (2, 3)]
ops += [("move", a, b) for a in range(2) for b in range(2)]
for case in range(128):
    blocks = [(i.copy(), e.copy()) for i, e in rng.choice(corpus)]
    if case >= len(corpus):
        instructions, _ = rng.choice(blocks)
        pos = rng.randrange(len(instructions))
        if case % 2:
            instructions.insert(pos, rng.choice(ops))
        else:
            instructions.pop(pos)
    text = render(blocks)
    expected = 0 if execute(blocks) else 1
    actual = subprocess.run([sys.argv[1]], input=text, capture_output=True, text=True)
    if actual.returncode != expected:
        raise SystemExit(f"case {case} expected {expected}, got {actual.returncode}\n{text}")
