"""Pinned native C11 analysis over an explicit read-only header namespace."""
import hashlib
import json
import os
from pathlib import Path
import re
import subprocess
import tempfile


def sha(data):
    return hashlib.sha256(data).hexdigest()


def dependency_paths(text):
    """Parse Clang's single -MT unit Make rule. Quotes are filename bytes."""
    words = []
    word = []
    i = 0
    while i < len(text):
        c = text[i]
        i += 1
        if c == "\\":
            if i == len(text) or text[i] not in " #\n":
                raise ValueError("unsupported dependency-file escape")
            c = text[i]
            i += 1
            if c != "\n":
                word.append(c)
                continue
        elif c == "$":
            if i == len(text) or text[i] != "$":
                raise ValueError("unsupported dependency-file variable")
            i += 1
            word.append("$")
            continue
        if c in " \t\n":
            if word:
                words.append("".join(word))
                word = []
        else:
            word.append(c)
    if word:
        words.append("".join(word))
    if len(words) < 2 or words[0] != "unit:":
        raise ValueError("missing frozen translation dependencies")
    return [os.path.normpath(path) for path in words[1:]]


def configuration_flags(defines, target, flags, native_target):
    """Only options with modeled effects may enter the pinned driver profile."""
    if target is not None and target != native_target:
        raise ValueError("only the pinned driver's native target is admitted")
    selected = list(flags)
    kinds = set()
    for flag in selected:
        if flag in ("-fsigned-char", "-funsigned-char"):
            kind = "plain-char"
        elif native_target.startswith(("arm64-", "aarch64-")) and re.fullmatch(r"-mcpu=[a-z][a-z0-9-]{0,40}",flag) and flag != "-mcpu=native":
            # Clang validates the named CPU and supplies its predefined macros.
            kind = "cpu"
        else:
            raise ValueError("unsupported compilation flag: " + flag)
        if kind in kinds:
            raise ValueError("conflicting compilation flags for " + kind)
        kinds.add(kind)
    options = ["--target=" + native_target] if target is not None else []
    names = set()
    for definition in defines:
        sdk_feature = "-apple-" in native_target and definition in ("_DARWIN_C_SOURCE","_FILE_OFFSET_BITS=64")
        # A quoted replacement is a single literal token. No escape sequences,
        # token pasting, directives or shell interpretation enter this grammar.
        if not sdk_feature and (not isinstance(definition, str) or not re.fullmatch(
                r'[A-Za-z][A-Za-z0-9_]*(?:=(?:0|[1-9][0-9]{0,8}|"[A-Za-z0-9._/-]{0,128}"))?', definition)):
            raise ValueError("unsupported configuration macro: " + str(definition))
        name = definition.partition("=")[0]
        if name.startswith(("CR_", "CRUST_")) or name in names:
            raise ValueError("reserved or repeated configuration macro: " + name)
        names.add(name)
        options.append("-D" + definition)
    return [*options, *selected]


def validate_assignment_layouts(ast, layouts, selected):
    """Check assignment-local declaration and converted operand bindings in a TU dump."""
    expected = {fn.get("name") for fn in ast.get("inner", [])
                if fn.get("kind") == "FunctionDecl" and fn.get("name") in selected
                and any(node.get("kind") == "CompoundStmt" for node in fn.get("inner", []))}
    if set(layouts) != expected:
        raise ValueError("missing or unexpected assignment layout partition")
    records = {}
    struct_fields = set()
    assignments = {}

    def visit(node, function=None):
        kind = node.get("kind")
        children = node.get("inner", [])
        if kind == "FunctionDecl":
            function = node.get("name")
        if kind == "RecordDecl" and node.get("completeDefinition"):
            records[node["id"]] = [child.get("id") for child in children if child.get("kind") == "FieldDecl"]
            if node.get("tagUsed") == "struct":
                struct_fields.update(child["id"] for child in children if child.get("kind") == "FieldDecl"
                                     and not child.get("isBitfield"))
        if kind == "BinaryOperator" and node.get("opcode") == "=" and function in selected:
            assignments[(function, node["id"])] = children
        for child in children:
            visit(child, function)
    visit(ast)
    def plain_int(node):
        ty = node.get("type", {})
        return ty.get("desugaredQualType", ty.get("qualType")) == "int"

    # Reconstruct the direct unary pointer-producing call independently from
    # configured Clang JSON. These rows describe operands, never ownership.
    expected_calls = {}
    for key, operands in assignments.items():
        if len(operands) != 2:
            continue
        dst, converted = operands
        field = dst.get("referencedMemberDecl")
        base = dst.get("inner", [])
        rhs = converted.get("inner", [])
        if (dst.get("kind") != "MemberExpr" or not dst.get("isArrow") or field not in struct_fields
                or len(base) != 1 or converted.get("kind") != "ImplicitCastExpr"
                or converted.get("castKind") != "BitCast" or len(rhs) != 1
                or rhs[0].get("kind") != "CallExpr"):
            continue
        call = rhs[0]
        args = call.get("inner", [])
        if len(args) != 2:
            continue
        target = args[0]
        while target.get("kind") in ("ParenExpr", "ImplicitCastExpr") and len(target.get("inner", [])) == 1:
            target = target["inner"][0]
        decl = target.get("referencedDecl", {})
        if target.get("kind") != "DeclRefExpr" or decl.get("kind") != "FunctionDecl":
            continue
        parent, = (r for r, members in records.items() if field in members)
        expected_calls[key] = dict(kind="pointer_call_assignment", base=base[0]["id"],
            destination=dst["id"], operand=converted["id"], call=call["id"], callee=decl["id"],
            argument=args[1]["id"], field=field, parent=parent, ordinal=records[parent].index(field))
    observed_calls = {(fn, site): fact for fn, sites in layouts.items() for site, fact in sites.items()
                      if fact.get("kind") == "pointer_call_assignment"}
    if observed_calls != expected_calls:
        raise ValueError("pointer assignment destination or evaluated call operand mismatch")

    for (function, site), operands in assignments.items():
        if len(operands) != 2:
            raise ValueError("invalid assignment operands")
        dst, rhs = operands
        if (dst.get("kind") == "MemberExpr" and dst.get("isArrow")
                and dst.get("referencedMemberDecl") in struct_fields and plain_int(dst) and plain_int(rhs)
                and layouts[function].get(site, {}).get("kind") != "member_assignment"):
            raise ValueError("missing member assignment operands")
    for function, facts in layouts.items():
        for site, fact in facts.items():
            if fact.get("kind") != "member_assignment":
                continue
            operands = assignments.get((function, site), [])
            fields = records.get(fact["parent"], [])
            ordinal = fact["ordinal"]
            if len(operands) != 2 or not (0 <= ordinal < len(fields)):
                raise ValueError("unbound member assignment")
            dst, rhs = operands
            base = dst.get("inner", [])
            member_layout = facts.get(dst.get("id"), {})
            if (fact["field"] not in struct_fields or not plain_int(dst) or not plain_int(rhs)
                    or dst.get("kind") != "MemberExpr" or not dst.get("isArrow") or len(base) != 1
                    or (dst["id"], base[0]["id"], rhs["id"]) !=
                       (fact["destination"], fact["base"], fact["operand"])
                    or dst.get("referencedMemberDecl") != fields[ordinal]
                    or fields[ordinal] != fact["field"]
                    or member_layout != {key: fact[key] for key in ("parent", "field", "bit_offset")}):
                raise ValueError("member assignment operand or layout mismatch")


def validate_store_abi(ast, facts, layouts, int_bits, int_align_bits):
    """Match assignment widths and offsets to a separate configured layout dump.

    The initial typed-store profile only links unambiguous named file-scope
    structs. Other C declarations can still be parsed by ordinary admission.
    """
    names = {node["id"]: node.get("name") for node in ast.get("inner", [])
             if node.get("kind") == "RecordDecl" and node.get("tagUsed") == "struct"}
    for rows in facts.values():
        for fact in rows.values():
            if fact.get("kind") != "member_assignment":
                continue
            candidates = layouts.get("struct " + (names.get(fact["parent"]) or ""), [])
            if len(candidates) != 1:
                raise ValueError("ambiguous or unavailable typed store record layout")
            size, alignment, offsets = candidates[0]
            ordinal = fact["ordinal"]
            if not (0 <= ordinal < len(offsets)) or (
                    size, alignment, offsets[ordinal], int_bits, int_align_bits) != (
                    fact["record_bits"], fact["record_align_bits"], fact["bit_offset"],
                    fact["width_bits"], fact["align_bits"]):
                raise ValueError("typed store target layout mismatch")


def checked_store_ranges(assignments):
    """Subobject intervals for the narrow naturally aligned integer-store profile.

    Inputs have already passed declaration, conversion and independent target
    layout comparison. This stage establishes the spatial premises shared by
    repeated assignments. Allocation extent and allocator alignment are dynamic.
    """
    by_record = {}
    ranges = []
    for site, fact in assignments:
        offset, width = fact["bit_offset"], fact["width_bits"]
        required, size, alignment = fact["align_bits"], fact["record_bits"], fact["record_align_bits"]
        if (min(width, required, size, alignment) <= 0 or offset < 0 or offset > size
                or width > size - offset or offset % required or alignment % required):
            raise ValueError("integer subobject outside ordinary aligned record storage")
        record_size, record_alignment, members = by_record.setdefault(fact["parent"], (size, alignment, {}))
        if (record_size, record_alignment) != (size, alignment):
            raise ValueError("inconsistent layout for the same record declaration")
        interval = (offset, width, required, fact["ordinal"])
        previous = members.setdefault(fact["field"], interval)
        if previous != interval:
            raise ValueError("inconsistent range for the same member declaration")
        for declaration, (start, length, _, ordinal) in members.items():
            if declaration == fact["field"]:
                continue
            if ordinal == fact["ordinal"]:
                raise ValueError("ambiguous ordinal within a record declaration")
            if offset < start + length and start < offset + width:
                raise ValueError("distinct integer subobjects have overlapping storage")
        ranges.append({"tu_assignment": site, "tu_base": fact["base"], "tu_destination": fact["destination"],
                       "tu_converted_rhs": fact["operand"], "tu_record_decl": fact["parent"], "tu_member_decl": fact["field"],
                       "member_ordinal": fact["ordinal"], "offset_bits": offset, "width_bits": width,
                       "record_bits": size, "required_record_alignment_bits": alignment,
                       "required_member_alignment_bits": required})
    return ranges


class Translation:
    """Both provider and consumer use the same frozen header bytes and driver."""
    plugin_action = "crust-admission-audit"

    def __init__(self, clang, sources, includes, headers, systems, *, defines=(), target=None, flags=(), scoped_admission=False):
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
        native_target = query("-print-effective-triple")
        configured = configuration_flags(defines, target, flags, native_target)
        if scoped_admission:
            configured.append("-Wno-gnu-zero-variadic-macro-arguments")
        self.scoped_admission = scoped_admission
        roots = lambda values: [Path(v).resolve(strict=True) for v in values]
        self.sources = roots(sources)
        self.includes = []
        absent_includes = []
        for value in includes:
            path = Path(value)
            if scoped_admission and not path.exists() and not path.is_symlink():
                # Clang searches past a missing -I directory. Keep its spelling
                # in argv and freeze that empty search location in the VFS.
                missing = path.resolve()
                self.includes.append(missing)
                absent_includes.append(missing)
            else:
                self.includes.extend(roots([path]))
        self.systems = roots([Path(query("-print-resource-dir")) / "include", *systems])
        self.direct_returns = {}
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
            if directory in absent_includes:
                continue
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
        self.profile = {"clang":version, "target":native_target,
                        "driver_sha256":sha(self.clang.read_bytes()),
                        "namespace_sha256":sha(json.dumps(sorted(self.files.items())).encode()),
                        "include_dirs":list(map(str,self.includes)), "absent_include_dirs":list(map(str,absent_includes)), "system_dirs":list(map(str,self.systems)),
                        "flags":["--no-default-config", "-std=c11","-nostdinc","-fno-modules",
                                 "-pedantic-errors","-Werror", *configured], "environment":"fixed native C11"}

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
        if any(c in str(path) for c in "\\\t\r\n"):
            raise ValueError("ambiguous dependency filename in translation snapshot")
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

    def record_layouts(self, source=None):
        args = [*self.compile_args(), "-Xclang", "-fdump-record-layouts-complete",
                "-Xclang", "-fdump-record-layouts-simple", "-fsyntax-only", str(Path(source).resolve()) if source else "-"]
        probe = b"struct crust_int_alignment_probe { char value[_Alignof(int)]; char end; };"
        with tempfile.TemporaryFile() as output:
            run = subprocess.run(args, cwd=self.work, env=self.env, stdout=output,
                                 stderr=subprocess.PIPE, input=None if source else probe, timeout=30)
            if run.returncode or output.tell() > 16 * 1024**2:
                raise ValueError("configured record layout dump unavailable")
            output.seek(0)
            dump = output.read().decode()
        layouts = {}
        for match in re.finditer(r"Type: ([^\n]+)\n\s*Layout: <ASTRecordLayout\s+"
                                 r"Size:(\d+)\s+DataSize:\d+\s+Alignment:(\d+)\s+"
                                 r"FieldOffsets: \[([0-9, ]*)\]>", dump):
            tag, size, alignment, fields = match.groups()
            offsets = [int(value) for value in fields.split(",") if value.strip()]
            layouts.setdefault(tag, []).append((int(size), int(alignment), offsets))
        return layouts

    def type_sizes(self, source, types):
        """Clang's `sizeof` of each named file-scope type, from a separate compilation.

        The frozen source is included unchanged by a probe unit that declares one
        enumerator per type. The values are read from that unit's JSON AST, so they
        do not come from the C++ lowerer. A type that is not nameable at file scope,
        incomplete or variably modified makes the probe fail, and no size is returned.
        """
        return self._type_constants(source, types, "sizeof")

    def type_alignments(self, source, types):
        """Clang's `_Alignof` of each named file-scope type, as `type_sizes`."""
        return self._type_constants(source, types, "_Alignof")

    def member_offsets(self, source, type_name, members):
        """Clang's byte offset of each named member of a file-scope type, as `type_sizes`.

        Each offset is `__builtin_offsetof(type, member)` evaluated by a separate
        probe unit that includes the frozen source unchanged.
        """
        if not re.fullmatch(r"[A-Za-z_]\w*( [A-Za-z_]\w*)?", type_name) or \
                not all(re.fullmatch(r"[A-Za-z_]\w*(\.[A-Za-z_]\w*)?", m) for m in members):
            raise ValueError("unsupported offsetof operand")
        return self._type_constants(source, list(members), "__builtin_offsetof", type_name)

    def _type_constants(self, source, types, operator, record=None):
        source = Path(source).resolve(strict=True)
        types = sorted(set(types))
        # Object type names, a nested member designator (offsetof only), or a function
        # pointer type name such as `int (*)(struct s *, size_t)`.
        if source not in self.sources or not all(
                re.fullmatch(r"[A-Za-z_][\w *]*(\[\d+\])*", t) or
                (record is not None and re.fullmatch(r"[A-Za-z_]\w*\.[A-Za-z_]\w*", t)) or
                (record is None and re.fullmatch(r"[A-Za-z_][\w ]*\**\s*\(\*\)\([\w *,]*\)", t))
                for t in types):
            raise ValueError("unsupported sizeof operand")
        probe = "#include \"%s\"\n" % source + "".join(
            "enum { crust_sizeof_probe_%d = %s(%s) };\n" % (i, operator, t if record is None else record + ", " + t)
            for i, t in enumerate(types))
        args = [*self.compile_args(), "-fsyntax-only", "-Werror=vla", "-Xclang", "-ast-dump=json",
                "-Xclang", "-ast-dump-filter=crust_sizeof_probe_", "-"]
        run = subprocess.run(args, cwd=self.work, env=self.env, input=probe.encode(),
                             capture_output=True, timeout=30)
        if run.returncode:
            raise ValueError("sizeof operand not established by the configured compiler")
        values = {}
        for match in re.finditer(r'"name":\s*"crust_sizeof_probe_(\d+)".*?"value":\s*"(\d+)"',
                                 run.stdout.decode(), re.S):
            values.setdefault(types[int(match.group(1))], int(match.group(2)))
        if set(values) != set(types):
            raise ValueError("sizeof operand not established by the configured compiler")
        return values

    def unit_dependencies(self, source):
        """The analysed unit's actual dependencies (Clang's -M rule), over the snapshot."""
        source = Path(source).resolve(strict=True)
        args = [*self.compile_args(), "-M", "-MT", "unit", str(source)]
        run = subprocess.run(args, cwd=self.work, env=self.env, capture_output=True, timeout=60)
        if run.returncode:
            raise ValueError("frozen translation dependencies unavailable")
        return dependency_paths(run.stdout.decode())

    def unit_preprocessed(self, source):
        """The analysed unit preprocessed without line markers (`-E -P`), over the snapshot: what the
        compiler proper receives. Path-sensitive expansions (__FILE__, ...) stay in it."""
        source = Path(source).resolve(strict=True)
        args = [*self.compile_args(), "-E", "-P", str(source)]
        run = subprocess.run(args, cwd=self.work, env=self.env, capture_output=True, timeout=60)
        if run.returncode:
            raise ValueError("frozen translation preprocessed unit unavailable")
        return run.stdout

    def unit_macros(self, source):
        """The analysed unit's macro table at its end (`-dM -E`), over the snapshot."""
        source = Path(source).resolve(strict=True)
        args = [*self.compile_args(), "-E", "-dM", str(source)]
        run = subprocess.run(args, cwd=self.work, env=self.env, capture_output=True, timeout=60)
        if run.returncode:
            raise ValueError("frozen translation macro table unavailable")
        return run.stdout.decode()

    def constant_layout(self, include, constant):
        """The configured compiler's size of `char[constant]` in a probe unit that includes
        `include`, over the snapshot; None when the constant is not an integer constant
        expression there."""
        if not re.fullmatch(r"[A-Za-z_]\w*", constant) or not re.fullmatch(r"[A-Za-z0-9_./-]+\.h", include) or \
                ".." in include:
            return None
        probe = f"#include <{include}>\nstruct crust_alignment_probe {{ char bytes[({constant})]; }};\n"
        args = [*self.compile_args(), "-Xclang", "-fdump-record-layouts-complete", "-Xclang", "-fdump-record-layouts-simple",
                "-fsyntax-only", "-Werror=vla", "-"]
        run = subprocess.run(args, cwd=self.work, env=self.env, input=probe.encode(), capture_output=True, timeout=60)
        if run.returncode:
            return None
        match = re.search(r"Type: struct crust_alignment_probe\n\s*Layout: <ASTRecordLayout\s+Size:(\d+)",
                          run.stdout.decode())
        return int(match.group(1)) // 8 if match else None

    def checked_store_layouts(self, source, ast, selected):
        facts = self.layouts[str(Path(source).resolve())]
        validate_assignment_layouts(ast, facts, selected)
        profile = self.integer_profile()
        bits = profile["int"][1].bit_length() + 1
        probe = self.record_layouts().get("struct crust_int_alignment_probe", [])
        if len(probe) != 1 or len(probe[0][2]) != 2 or probe[0][2][0] != 0:
            raise ValueError("configured int alignment unavailable")
        validate_store_abi(ast, facts, self.record_layouts(source), bits, probe[0][2][1])
        return facts

    def check_production_tokens(self, source):
        # The configured external contract route accepts only TUs whose
        # executable and declaration tokens are unchanged by analysis mode.
        digests = []
        for flags in ([], ["-DCRUST_ANALYSIS=1"]):
            with tempfile.TemporaryFile() as output:
                run = subprocess.run([*self.compile_args(), *flags, "-E", "-P", source],
                                     cwd=self.work, env=self.env, stdout=output,
                                     stderr=subprocess.PIPE, timeout=30)
                if run.returncode:
                    raise ValueError("frozen preprocessing failed: " + run.stderr.decode(errors="replace")[:2048])
                if output.tell() > 96 * 1024**2:
                    raise ValueError("could not compare frozen production and analysis preprocessing")
                output.seek(0)
                digests.append(hashlib.file_digest(output, "sha256").hexdigest())
        if digests[0] != digests[1]:
            raise ValueError("analysis preprocessing changes tokens; use the restricted inline route")
        return digests[0]

    def parse(self, source, audit=None, selected=(), *, literal_array_bounds=False, layout_operands=False, resource_operands=False, function_contracts=None, link_interface=None):
        source = Path(source).resolve(strict=True)
        if source not in self.sources:
            raise ValueError("source outside frozen translation")
        deps = self.work / "unit.d"
        args = self.compile_args() + ["-fsyntax-only"]
        args.extend(["-MD","-MF",str(deps),"-MT","unit","-Xclang","-ast-dump=json",str(source)])
        receipt = self.work / "syntax-receipt.json"
        receipt.unlink(missing_ok=True)
        extra = []
        if self.scoped_admission and audit is None:
            raise ValueError("scoped preprocessing requires configured body audit")
        if function_contracts is not None:
            contract_file = self.work / "function-contracts.json"
            contract_file.write_bytes(function_contracts)
            extra = ["--lower=" + str(contract_file)]
        if link_interface is not None:
            if not audit or not re.fullmatch(r"[A-Za-z_]\w*",link_interface):
                raise ValueError("invalid interface audit request")
            extra.append("--interface="+link_interface)
        if self.scoped_admission:
            extra.append("--scoped-admission")
        if audit is not None:
            if not selected or not all(re.fullmatch(r"[A-Za-z_]\w*",name) for name in selected):
                raise ValueError("invalid syntax audit roles")
            args.extend(["-Xclang","-load","-Xclang",str(Path(audit).resolve(strict=True)),
                         "-Xclang","-add-plugin","-Xclang",self.plugin_action])
            for value in [str(receipt), *sorted(set(selected)), *extra, *(["--literal-array-bounds"] if literal_array_bounds else []),
                          *(["--layout-operands"] if layout_operands else []),
                          *(["--resource-operands"] if resource_operands else [])]:
                args.extend(["-Xclang","-plugin-arg-"+self.plugin_action,"-Xclang",value])
        with tempfile.TemporaryFile() as output:
            run = subprocess.run(args, cwd=self.work, env=self.env, stdout=output,
                                 stderr=subprocess.PIPE, timeout=30)
            if (self.scoped_admission and run.returncode == 1 and
                    b"enumerator value which exceeds the range of 'int'" in run.stderr):
                # Retry the unchanged frozen TU; this plugin option remaps only
                # Clang's exact wide-enumerator diagnostic. It independently
                # rejects each non-int enumerator without an isolation proof,
                # including declarations in SDK headers during the retry.
                output.seek(0)
                output.truncate()
                receipt.unlink(missing_ok=True)
                option = ["-Xclang", "-plugin-arg-" + self.plugin_action, "-Xclang", "--unused-enum-retry"]
                run = subprocess.run([*args, *option], cwd=self.work, env=self.env, stdout=output,
                                     stderr=subprocess.PIPE, timeout=30)
            if run.returncode:
                raise ValueError("Clang rejected production TU: " + run.stderr.decode(errors="replace")[:2048])
            if output.tell() > 96 * 1024**2:
                raise ValueError("AST exceeds admission budget")
            output.seek(0)
            ast = json.load(output)
        if audit is not None:
            record = json.loads(receipt.read_bytes())
            self.link_interfaces = record.get("link_interfaces", {})
            self.bound_inspections = record.get("bound_inspections", {})
            self.lowered = record.get("lowered", {})
            self.direct_returns[str(source)] = record.get("direct_returns", {})
            if resource_operands:
                self.scalar_constants[str(source)] = {fn: {key: int(value) for key, value in constants.items()}
                                                      for fn, constants in record["scalar_constants"].items()}
                self.size_operands[str(source)] = record["sizes"]
                self.branch_operands[str(source)] = record["branches"]
            if layout_operands:
                validate_assignment_layouts(ast, record["layouts"], selected)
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
        paths = dependency_paths(deps.read_text())
        if str(source) not in paths or any(p not in self.files for p in paths):
            raise ValueError("compiler dependency outside frozen snapshot")
        return ast, {p:self.files[p] for p in sorted(set(paths))}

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
