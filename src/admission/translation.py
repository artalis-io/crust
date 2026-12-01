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
    plugin_action = "crust-admission-audit"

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
        self.operand_coverage = {}
        self.window_ops = {}
        self.layouts = {}
        self.size_operands = {}
        self.scalar_constants = {}
        self.branch_operands = {}
        self.call_operands = {}
        self.include_probes = {}
        self._integer_profile = None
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

    def integer_profile(self):
        if self._integer_profile is None:
            text = subprocess.check_output([*self.compile_args(), "-dM", "-E", "-"], cwd=self.work,
                                           env=self.env, input="", text=True, timeout=10)
            macros = dict(re.findall(r"^#define (\w+) (.+)$", text, re.M))
            profile = {}
            for name, bits, maximum, storage in (
                    ("signed char", "__CHAR_BIT__", "__SCHAR_MAX__", None),
                    ("short", "__SHRT_WIDTH__", "__SHRT_MAX__", "__SIZEOF_SHORT__"),
                    ("int", "__INT_WIDTH__", "__INT_MAX__", "__SIZEOF_INT__"),
                    ("long", "__LONG_WIDTH__", "__LONG_MAX__", "__SIZEOF_LONG__"),
                    ("long long", "__LLONG_WIDTH__", "__LONG_LONG_MAX__", "__SIZEOF_LONG_LONG__")):
                width = int(macros[bits])
                if (int(macros["__CHAR_BIT__"]) != 8 or width > 64 or width < (16 if storage else 8)
                    or (storage and width != 8 * int(macros[storage]))
                    or int(macros[maximum].rstrip("Ll")) != (1 << (width-1)) - 1):
                    raise ValueError("unsupported integer representation: " + name)
                profile[name] = (-(1 << (width-1)), (1 << (width-1))-1)
                unsigned = "unsigned char" if name == "signed char" else "unsigned " + name
                profile[unsigned] = (0, (1 << width)-1)
            profile["char"] = profile["unsigned char" if "__CHAR_UNSIGNED__" in macros else "signed char"]
            words = macros["__SIZE_TYPE__"].split()
            if "unsigned" not in words or set(words) - {"unsigned", "long", "int"}:
                raise ValueError("unknown native size type")
            size_type = "unsigned " + (" ".join(["long"] * words.count("long")) or "int")
            width = int(macros["__SIZE_WIDTH__"])
            if width not in (32, 64) or profile[size_type][1] != (1 << width)-1:
                raise ValueError("unsupported native size_t width")
            profile.update(size_type=size_type, pointer_bytes=int(macros["__SIZEOF_POINTER__"]))
            self._integer_profile = profile
        return self._integer_profile.copy()

    def size_width(self):
        profile = self.integer_profile()
        return profile[profile["size_type"]][1].bit_length()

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

    def parse(self, source, audit=None, selected=(), *, literal_array_bounds=False, layout_operands=False, resource_operands=False):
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
                         "-Xclang","-add-plugin","-Xclang",self.plugin_action])
            for value in [str(receipt), *sorted(set(selected)), *(["--literal-array-bounds"] if literal_array_bounds else []),
                          *(["--layout-operands"] if layout_operands else []),
                          *(["--resource-operands"] if resource_operands else [])]:
                args.extend(["-Xclang","-plugin-arg-"+self.plugin_action,"-Xclang",value])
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
            if resource_operands:
                self.scalar_constants[str(source)] = {fn: {key: int(value) for key, value in constants.items()}
                                                      for fn, constants in record["scalar_constants"].items()}
                self.size_operands[str(source)] = record["sizes"]
                self.branch_operands[str(source)] = record["branches"]
            if layout_operands:
                self.layouts[str(source)] = record["layouts"]
            reviewed = record["events"]
            self.window_ops[str(source)] = record["window_ops"]
            self.operand_coverage[str(source)] = self.check_operands(ast, record["expressions"])
            if resource_operands:
                type_counts = validate_scalar_types(ast, record["scalar_types"], self.integer_profile())
                for name, count in type_counts.items():
                    self.operand_coverage[str(source)][name]["integer_result_types"] = count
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

    def check_operands(self, ast, operands):
        return validate_operands(ast, operands)

    def close(self):
        self.temp.cleanup()

def validate_operands(ast, native):
    """Cross-check the selected C AST before any production transfer functions run.

    Transient pointer IDs identify nodes in a single CompilerInstance. Only
    reproducible category counts leave that instance in the certificate.
    """
    result = {}
    for fn in ast["inner"]:
        name = fn.get("name")
        if fn["kind"] != "FunctionDecl" or name not in native:
            continue
        stack = [n for n in fn.get("inner",[]) if n.get("kind") == "CompoundStmt"]
        if not stack:
            continue
        observed = {}
        counts = {}
        while stack:
            n = stack.pop()
            children = n.get("inner",[])
            stack.extend(children)
            k = n.get("kind","")
            row = {}
            if k in ("UnaryOperator","BinaryOperator","CompoundAssignOperator"):
                row["opcode"] = n["opcode"]
            elif k == "MemberExpr":
                row.update(field=n["referencedMemberDecl"],arrow=n["isArrow"],name=n["name"])
            elif k == "DeclRefExpr":
                row.update(binding=n["referencedDecl"]["id"],name=n["referencedDecl"].get("name",""))
            elif k == "IntegerLiteral":
                row["integer"] = n["value"]
            elif k in ("ImplicitCastExpr","CStyleCastExpr"):
                row["conversion"] = n["castKind"]
            elif k not in ("CallExpr","IfStmt","ReturnStmt","CompoundStmt","SwitchStmt","CaseStmt","DefaultStmt","ForStmt"):
                continue
            row.update(kind=k,edges=[c.get("id") for c in children if k == "ForStmt" or c.get("kind")])
            observed[n["id"]] = row
            counts[k] = counts.get(k,0) + 1
        # Clang JSON can omit the literal bound from a constant-size declarator.
        # Only the opt-in audit recognizes this TypeLoc, and only integer literals
        # can reach here. The bound has no executable side effects.
        expected = {}
        for key, row in native[name].items():
            if row.get("literal_array_bound"):
                if key not in observed:
                    counts["unevaluated_literal_array_bound"] = counts.get("unevaluated_literal_array_bound",0)+1
                    continue
                row = {k:v for k,v in row.items() if k!="literal_array_bound"}
            expected[key] = row
        if expected != observed:
            raise ValueError("independent ordered operand or control-edge mismatch: " + name)
        result[name] = dict(sorted(counts.items()))
    if result.keys() != native.keys():
        raise ValueError("missing independently audited body")
    return result


def validate_scalar_types(ast, native, profile):
    """Check result types at each integer expression, including the children of casts."""
    typedefs = {n["id"]: n["type"] for n in ast["inner"] if n.get("kind") == "TypedefDecl"}
    counts = {}
    for fn in ast["inner"]:
        name = fn.get("name")
        if fn.get("kind") != "FunctionDecl" or name not in native:
            continue
        pending = [n for n in fn.get("inner", []) if n.get("kind") == "CompoundStmt"]
        if not pending:
            continue
        observed = {}
        while pending:
            node = pending.pop()
            pending.extend(node.get("inner", []))
            if node.get("kind") not in SCALAR_NODES:
                continue
            ctype = node["type"]
            underlying = ctype.get("desugaredQualType")
            if underlying is None:
                alias = typedefs.get(ctype.get("typeAliasDeclId"), {})
                underlying = alias.get("desugaredQualType", alias.get("qualType", ctype["qualType"]))
            standard = " ".join(w for w in underlying.split() if w not in ("const", "volatile", "restrict"))
            if standard in profile and isinstance(profile[standard], tuple):
                low, high = profile[standard]
                observed[node["id"]] = [ctype["qualType"], standard, high.bit_length() + int(low < 0), low < 0]
        if observed != native[name]:
            raise ValueError("native integer type, width or signedness mismatch: " + name)
        counts[name] = len(observed)
    if counts.keys() != native.keys():
        raise ValueError("missing integer-audited definition")
    return counts


SCALAR_NODES = {"IntegerLiteral", "ImplicitCastExpr", "CStyleCastExpr", "UnaryOperator",
                "BinaryOperator", "CompoundAssignOperator", "DeclRefExpr", "MemberExpr",
                "ArraySubscriptExpr", "ConditionalOperator", "ParenExpr", "CallExpr",
                "UnaryExprOrTypeTraitExpr"}
