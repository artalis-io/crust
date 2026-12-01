"""Check source arithmetic evaluation occurrences on each path to a numeric consumer."""
from collections import defaultdict

from schema import need


def check_schedule(rows, numeric_nodes, comparisons, byte_operands, byte_accesses):
    # A source occurrence, unlike an interned scalar value, must appear once per
    # dynamic evaluation. The IR subset admits only pure operand expressions.
    # C imposes child-before-parent order but generally permits either sibling first.
    sites = {node["id"]: key for key, node in numeric_nodes.items()}
    enclosing = {}
    requirements = {}

    def add_consumer(key, operands):
        required = {}
        def visit(node):
            if node.get("kind") == "UnaryExprOrTypeTraitExpr":
                return set()
            children = set()
            for child in node.get("inner", []):
                children.update(visit(child))
            event = sites.get(node.get("id"))
            if event is not None:
                need(event not in enclosing, "ambiguous arithmetic evaluation consumer")
                enclosing[event] = key
                required[event] = frozenset(children)
                children.add(event)
            return children
        for operand in operands:
            visit(operand)
        requirements[key] = frozenset(required)
        return required

    dependencies = {}
    for location, guards in comparisons.items():
        for op, operands in guards:
            dependencies.update(add_consumer((*location, op), operands))
    for location, operand in byte_operands.items():
        dependencies.update(add_consumer((*location, "request"), [operand]))

    for location, (op, _, index, stored) in byte_accesses.items():
        dependencies.update(add_consumer((*location,op), [index,*stored]))

    blocks = defaultdict(list)
    for row in rows:
        blocks[row["block"]].append(row)
    todo = [(0, frozenset())]
    visited = set()
    checked = set()
    while todo:
        start = todo.pop()
        if start in visited:
            continue
        visited.add(start)
        need(len(visited) <= 8192, "arithmetic evaluation path budget exhausted")
        pc, pending = start
        need(pc in blocks, "missing evaluation block")
        for row in blocks[pc]:
            words = row["effect"].split()
            op = words[0]
            key = row["function"], row["source_offset"]
            if op == "scalar_eval":
                event = (key[0], row.get("source_preorder"))
                if event in enclosing:
                    need(event not in pending and dependencies[event] <= pending,
                         "duplicate or out-of-order operand evaluation")
                    pending = pending | {event}
            elif op in ("scalar_branch","try_alloc_with","try_replace","scalar_byte_read","scalar_byte_write"):
                site_kind = {"scalar_branch":words[1], "try_alloc_with":"request", "try_replace":"request"}.get(op,op)
                consumer = (*key,site_kind)
                if consumer in requirements:
                    need(requirements[consumer] <= pending, "missing operand evaluation on incoming path")
                    pending = pending - requirements[consumer]
                    checked.add((pc, consumer))
        if op == "scalar_branch":
            yes, no = map(int, words[4:6])
            targets = {"both": (yes, no), "true": (yes,), "false": (no,)}[words[6]]
        elif op == "edges":
            targets = map(int, words[1:])
        elif op in ("try_alloc", "try_alloc_with", "try_alloc_sized", "try_replace", "present"):
            targets = map(int, words[-2:])
        else:
            need(op == "return" and not pending, "operand evaluation escapes its consuming operation")
            targets = ()
        todo.extend((dst, pending) for dst in targets)
    return {"operand_schedules": len(checked), "scheduled_source_evaluations": len(enclosing)}
