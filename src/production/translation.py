"""Specialized receipt correspondence checks layered on frozen C11 admission."""
from pathlib import Path
import sys
sys.path.insert(0, str(Path(__file__).resolve().parents[1]))
from admission.translation import Translation as FrozenTranslation, sha, validate_operands


class Translation(FrozenTranslation):
    plugin_action = "crust-production-audit"

    def check_operands(self, ast, operands):
        return validate_operands(ast, operands)

    def validate_release_effects(self, source, ast, spec, report):
        """Cross-check concrete destructor event arguments for native operand forms.

        Same-CompilerInstance node IDs join two synchronous AST views. IDs never
        enter reproducible output. Factory store and recovery events define the
        environment for this check and require their own refinement argument.
        """
        target = spec["destructor"]
        native = self.call_operands[str(Path(source).resolve())][target]
        by_id = {call["id"]:call for call in native}
        points = {}
        for fn in ast["inner"]:
            if fn.get("kind") != "FunctionDecl" or fn.get("name") != target:
                continue
            work = [n for n in fn.get("inner",[]) if n["kind"] == "CompoundStmt"]
            index = 0
            while work:
                node = work.pop()
                if node["kind"] == "CallExpr":
                    points[f"{target}/{index}"] = by_id.get(node["id"])
                work.extend(reversed([n for n in node.get("inner",[]) if n.get("kind") != "FullComment"]))
                index += 1

        checked = {"allocator":0,"base":0,"size":0}
        partial = 0
        for path in report["paths"]:
            if path["outcome"] != "package":
                continue
            store = {}
            parent = None
            for event in path["effects"]:
                op = event["operation"]
                if op == "initialize_member":
                    store[event["base"],event["member"]] = (event["value_kind"],event.get("value"))
                elif op == "recover":
                    parent = event["base"]
                elif op == "release" and event["point"].startswith(target+"/"):
                    call = points.get(event["point"])
                    if not call or call["target"] != spec["release"] or len(call["args"]) != 3 or parent is None:
                        raise ValueError("native release target or recovery disagrees with lowering")
                    for key, arg in zip(checked,call["args"]):
                        kind = arg["kind"]
                        if kind == "parent":
                            ref = ("base",parent)
                        elif kind == "sizeof":
                            ref = ("size","sizeof."+arg["type"])
                        elif kind == "field":
                            ref = store.get((parent,arg["name"]))
                        elif kind == "other":
                            partial += 1
                            continue
                        else:
                            raise ValueError("invalid native release operand receipt")
                        expected = {"allocator":"domain","base":"base","size":"size"}[key]
                        if ref is None or ref[0] != expected:
                            raise ValueError("native release operand has incompatible kind: "+key)
                        value = "arg"+ref[1] if key == "allocator" else ref[1]
                        if value != event[key]:
                            raise ValueError("native release operand disagrees with lowered "+key)
                        checked[key] += 1
        return {"destructor":target,"checked_operands":checked,"unclassified_operands":partial}
