"""Pinned native C11 analysis over an explicit read-only header namespace."""
import hashlib
import json
import os
from pathlib import Path
import re
import shlex
import subprocess
import tempfile


def sha(data):
    return hashlib.sha256(data).hexdigest()


class Translation:
    """Both provider and consumer use the same frozen header bytes and driver."""
    def __init__(self, clang, sources, includes, headers, systems):
        self.clang = Path(clang).resolve(strict=True)
        self.temp = tempfile.TemporaryDirectory()
        self.work = Path(self.temp.name)
        self.env = {"PATH": "/usr/bin:/bin", "LC_ALL": "C", "TMPDIR": self.temp.name}
        def query(*args):
            return subprocess.check_output([self.clang, "--no-default-config", *args],
                                           env=self.env, text=True, timeout=10).strip()
        version = query("--version").splitlines()[0]
        if not re.search(r"\bclang version 22\.1\.8\b", version):
            raise ValueError("production admission requires Clang 22.1.8")
        roots = lambda values: [Path(v).resolve(strict=True) for v in values]
        self.sources = roots(sources)
        self.includes = roots(includes)
        self.systems = roots([Path(query("-print-resource-dir")) / "include", *systems])
        self.audit_events = {}
        self.call_operands = {}
        self.include_probes = {}
        self.files = {}
        self.contents = {}
        self.total = 0
        for source in self.sources:
            self.snapshot(source)
        for directory in dict.fromkeys(self.includes + roots(headers) + self.systems):
            if not directory.is_dir():
                raise ValueError(f"expected header directory {directory}")
            for base, _, names in os.walk(directory, followlinks=False):
                for name in sorted(names):
                    path = Path(base, name)
                    if path.suffix in {".h", ".inc", ".def"} and path.is_file():
                        if path.resolve().is_relative_to(directory):
                            self.snapshot(path)
        files = [{"type":"file", "name":key, "external-contents":str(self.work / value)}
                 for key,value in sorted(self.files.items())]
        self.overlay = self.work / "vfs.json"
        self.overlay.write_text(json.dumps({"version":0,"use-external-names":False,
                                            "redirecting-with":"redirect-only","roots":files}))
        self.profile = {"clang":version, "target":query("-print-effective-triple"),
                        "driver_sha256":sha(self.clang.read_bytes()),
                        "namespace_sha256":sha(json.dumps(sorted(self.files.items())).encode()),
                        "include_dirs":list(map(str,self.includes)), "system_dirs":list(map(str,self.systems)),
                        "flags":["--no-default-config", "-std=c11","-nostdinc","-fno-modules",
                                 "-pedantic-errors","-Werror"], "environment":"fixed native C11"}

    def size_width(self):
        # Query an empty TU in the identical driver profile, before user macros.
        macros = subprocess.check_output([*self.compile_args(), "-dM", "-E", "-"],
                                         input="", text=True, cwd=self.work, env=self.env, timeout=10)
        match = re.search(r"^#define __SIZE_WIDTH__ (32|64)$", macros, re.MULTILINE)
        if not match:
            raise ValueError("unsupported native size_t width")
        return int(match[1])

    def snapshot(self, path):
        if str(path) in self.files:
            return
        if len(self.files) >= 16384 or self.total > 256 * 1024**2 or path.stat().st_size > 8 * 1024**2:
            raise ValueError("translation snapshot exceeds admission budget")
        with path.open("rb") as stream:
            data = stream.read(8 * 1024**2 + 1)
        if len(data) > 8 * 1024**2 or len(data) + self.total > 256 * 1024**2:
            raise ValueError("translation snapshot exceeds byte budget")
        self.total += len(data)
        digest = sha(data)
        if digest not in self.contents:
            (self.work / digest).write_bytes(data)
            self.contents[digest] = len(data)
        self.files[str(path)] = digest

    def compile_args(self, isolated=True):
        args = [str(self.clang), *self.profile["flags"], "-x","c"]
        if isolated:
            args.extend(["-ivfsoverlay",str(self.overlay)])
        for flag,directories in [("-I",self.includes),("-isystem",self.systems)]:
            for directory in directories:
                args.extend([flag,str(directory)])
        return args

    def parse(self, source, audit=None, selected=()):
        source = Path(source).resolve(strict=True)
        if source not in self.sources:
            raise ValueError("source outside frozen translation")
        deps = self.work / "unit.d"
        args = self.compile_args() + ["-fsyntax-only"]
        args.extend(["-MD","-MF",str(deps),"-MT","unit","-Xclang","-ast-dump=json",str(source)])
        receipt = self.work / "syntax-receipt.json"
        receipt.unlink(missing_ok=True)
        if audit is not None:
            if not selected or not all(re.fullmatch(r"[A-Za-z_]\w*",name) for name in selected):
                raise ValueError("invalid syntax audit roles")
            args.extend(["-Xclang","-load","-Xclang",str(Path(audit).resolve(strict=True)),
                         "-Xclang","-add-plugin","-Xclang","crust-production-audit"])
            for value in [str(receipt),*sorted(set(selected))]:
                args.extend(["-Xclang","-plugin-arg-crust-production-audit","-Xclang",value])
        with tempfile.TemporaryFile() as output:
            run = subprocess.run(args, cwd=self.work, env=self.env, stdout=output,
                                 stderr=subprocess.PIPE, timeout=30)
            if run.returncode:
                raise ValueError("Clang rejected production TU: " + run.stderr.decode(errors="replace")[:2048])
            if output.tell() > 96 * 1024**2:
                raise ValueError("AST exceeds admission budget")
            output.seek(0)
            ast = json.load(output)
        if audit is not None:
            record = json.loads(receipt.read_bytes())
            reviewed = record["events"]
            self.call_operands[str(source)] = record["call_operands"]
            self.include_probes[str(source)] = record["include_probes"]
            expected = {}
            kinds = {"CallExpr","BinaryOperator","UnaryOperator","MemberExpr","ReturnStmt","IfStmt","CompoundAssignOperator"}
            for fn in ast.get("inner",[]):
                if fn.get("kind") != "FunctionDecl" or fn.get("name") not in selected:
                    continue
                stack = [n for n in fn.get("inner",[]) if n.get("kind") == "CompoundStmt"]
                if not stack:
                    continue
                events = []
                while stack:
                    node = stack.pop()
                    if node.get("kind") in kinds:
                        loc = node["range"]["begin"]
                        events.append(node["kind"] + "@" + str(loc.get("expansionLoc",loc)["offset"]))
                    stack.extend(node.get("inner",[]))
                expected[fn["name"]] = sorted(events)
            if not expected or {k:sorted(v) for k,v in reviewed.items()} != expected:
                raise ValueError("native AST event inventory disagrees with serialized input")
            self.audit_events[str(source)] = {name:len(events) for name,events in expected.items()}
        depwords = shlex.split(deps.read_text().replace("\\\n"," "))
        depwords[1:] = [os.path.normpath(word) for word in depwords[1:]]
        if depwords[0] != "unit:" or any(p not in self.files for p in depwords[1:]):
            raise ValueError("compiler dependency outside frozen snapshot")
        return ast, {p:self.files[p] for p in sorted(set(depwords[1:]))}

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

    def close(self):
        self.temp.cleanup()
