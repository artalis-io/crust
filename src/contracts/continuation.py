"""Independently check local source continuations that unconditionally evaluate one contracted call."""
from collections import defaultdict

from schema import need


def offset(node):
    loc = node["range"]["begin"]
    return loc.get("expansionLoc", loc)["offset"]


def sole_operand(node):
    while node.get("kind") in ("ImplicitCastExpr", "CStyleCastExpr", "ParenExpr"):
        children = node.get("inner", [])
        if len(children) != 1:
            return {}
        node = children[0]
    return node


def first_call(statements, effects, locals_):
    """Recognize the first mandatory call through straight-line local assignments only."""
    pending = list(reversed(statements))
    for _ in range(32):
        if not pending:
            break
        expr = pending.pop()
        children = expr.get("inner", [])
        if expr["kind"] == "CompoundStmt":
            pending.extend(reversed(children[:32]))
            if len(children) > 32:
                return None
            continue
        if expr["kind"] == "BinaryOperator" and expr.get("opcode") == "=" and len(children) == 2:
            # Crossing arbitrary expressions would require a C effect/control-flow model.
            left, right = children
            source = right
            while source.get("kind") == "ParenExpr" or (
                    source.get("kind") == "ImplicitCastExpr" and source.get("castKind") == "IntegralCast"):
                source = source["inner"][0]
            if (left.get("kind") == "DeclRefExpr" and left["referencedDecl"]["id"] in locals_
                    and source.get("kind") == "IntegerLiteral" and 0 <= int(source["value"]) <= 127):
                continue
        if expr["kind"] == "IfStmt":
            expr = children[0]
        expr = sole_operand(expr)
        if expr.get("kind") == "UnaryOperator" and expr.get("opcode") == "!":
            expr = sole_operand(expr["inner"][0])
        if expr.get("kind") == "BinaryOperator" and expr.get("opcode") == "=":
            lhs, rhs = expr["inner"]
            if lhs.get("kind") != "DeclRefExpr":
                return None
            expr = sole_operand(rhs)
        if expr.get("kind") != "CallExpr":
            return None
        callee = sole_operand(expr["inner"][0]).get("referencedDecl", {})
        effect = effects.get(callee.get("name"))
        if callee.get("kind") == "FunctionDecl" and effect:
            return offset(expr), effect[0]
        return None
    return None


def mandatory_calls(ast, selected, effects, graph, trace):
    """All emitted copies of supported scalar if-arms must reach their C continuation's call."""
    destinations = {}
    integer_types = {"char","signed char","unsigned char","short","unsigned short","int","unsigned int",
                     "long","unsigned long","long long","unsigned long long","_Bool"}
    locals_by_name = defaultdict(set)
    pending = [(fn["name"], fn) for fn in ast["inner"] if fn.get("kind") == "FunctionDecl"
               and fn.get("name") in selected]
    declarations = pending.copy()
    while declarations:
        name, node = declarations.pop()
        if node["kind"] == "VarDecl" and node.get("storageClass") not in ("static","extern"):
            ty = node["type"]
            if ty.get("desugaredQualType",ty.get("qualType")) in integer_types:
                locals_by_name[name].add(node["id"])
        declarations.extend((name, child) for child in node.get("inner",[]) if child.get("kind"))
    while pending:
        name, node = pending.pop()
        children = node.get("inner", [])
        if node["kind"] == "CompoundStmt":
            for i, stmt in enumerate(children):
                parts = stmt.get("inner", [])
                if stmt["kind"] != "IfStmt" or len(parts) not in (2,3):
                    continue
                condition = sole_operand(parts[0])
                if condition.get("kind") != "BinaryOperator" or condition.get("opcode") not in ("<","<=",">",">=","==","!="):
                    continue
                # Preserve block boundaries. An unknown statement or a return
                # ends the recognizer before a later call could be mistaken as mandatory.
                tail = children[i+1:i+33]
                for which, arm in enumerate(([parts[1]], parts[2:])):
                    call = first_call([*arm, *tail], effects, locals_by_name[name])
                    if call:
                        key = (name, offset(condition), which)
                        need(key not in destinations, "ambiguous source arm continuation")
                        destinations[key] = call
        pending.extend((name, child) for child in children if child.get("kind"))

    blocks = defaultdict(list)
    for line in graph.splitlines():
        words = line.split()
        if words[0] == "block":
            block = int(words[1])
            blocks[block] = []
        elif blocks:
            blocks[block].append(words)
    traces = defaultdict(list)
    for row in trace:
        traces[row["block"]].append(row)

    count = 0
    for start, rows in blocks.items():
        branch = rows[-1]
        if branch[0] != "scalar_branch":
            continue
        origin = traces[start][-1]
        for which, (successor, excluded) in enumerate(zip(branch[4:6], ("false","true"))):
            key = (origin["function"],origin["source_offset"],which)
            expected = destinations.get(key)
            if expected is None or branch[-1] == excluded:
                continue
            todo = [int(successor)]
            seen = set()
            while todo:
                pc = todo.pop()
                if pc in seen:
                    continue
                need(len(seen) < 512, "mandatory source continuation exceeds block budget")
                seen.add(pc)
                body = blocks.get(pc)
                need(body and len(body) == len(traces[pc]), "missing mandatory source call continuation block")
                for inst, source in zip(body, traces[pc]):
                    if (source["function"] == key[0] and source["source_offset"] == expected[0]
                            and inst[0] == expected[1]):
                        break
                    if inst[0] == "present":
                        targets = set(map(int,inst[-2:]))
                        # The recognized transparent prefix is acyclic. A backedge
                        # would require proving termination before claiming the call.
                        need(all(dst > pc for dst in targets), "cyclic mandatory source call continuation")
                        todo.extend(targets)
                        break
                    need(inst[0] in ("read","scalar_eval"), "missing mandatory source call on scalar branch arm")
                else:
                    need(False, "missing mandatory source call at block exit")
            count += 1
    return {"mandatory_source_call_arms": count}
