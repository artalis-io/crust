"""L3c: the bounded cross-translation-unit binding of a dispatch provider (the qualified route's).

Independent of the native route's binding (native_route.cpp): the facts come from separate probe
compilations of the unchanged unit, through the Translation snapshot and its configuration.

A dispatch provider is pinned by the caller's contract (`entry.interface.providers`): its definition's
name and linkage, its unit's content digest and its verified graph's digest. The route verifies it in its
own unit, under exactly the caller's configuration, and binds it only when

  * the provider's own receipt is verified, of the pinned function, unit and graph;
  * the compiler identity and effective configuration are the caller's;
  * the definition is in its own unit with the pinned linkage (a static name is scoped to its unit: no
    name is resolved in the caller's, or any global, scope);
  * the container and its interface base are declared by one shared header, the same path and content in
    both units, outside both main files, with the same slots;
  * the slot's canonical type is the definition's: each spelled only with builtin types and the shared
    header's tags, and shown to denote the unit's type by `__builtin_types_compatible_p` in that unit; an
    attributed (non-default) calling convention is refused;
  * the configured record layout and interface table rows agree.
"""
import hashlib
import json
import re
import subprocess
from pathlib import Path

BUILTIN = {"void", "char", "short", "int", "long", "float", "double", "signed", "unsigned", "_Bool", "const",
           "volatile", "restrict", "struct", "union", "enum"}


class Refused(ValueError):
    pass


def _probe(tx, source, text, name):
    """The JSON AST nodes a probe unit (including the unchanged unit) dumps for the filter `name`."""
    probe = '#include "%s"\n' % source + text
    args = [*tx.compile_args(), "-fsyntax-only", "-Xclang", "-ast-dump=json", "-Xclang", "-ast-dump-filter=" + name, "-"]
    run = subprocess.run(args, cwd=tx.work, env=tx.env, input=probe.encode(), capture_output=True, timeout=60)
    if run.returncode:
        raise Refused("interface probe not established by the configured compiler")
    out, dump, at, decoder = [], run.stdout.decode(), 0, json.JSONDecoder()
    while True:
        while at < len(dump) and dump[at].isspace():
            at += 1
        if at >= len(dump):
            return out
        node, at = decoder.raw_decode(dump, at)
        out.append(node)


def _where(tx, source, node):
    loc = node.get("loc") or {}
    loc = loc.get("spellingLoc", loc) if "file" not in loc else loc
    name = loc.get("file")
    if not name:
        raise Refused("declaration location unavailable")
    real = Path(name).resolve()
    digest = tx.files.get(str(real)) or tx.files.get(name) or ""
    return {"file": str(real), "sha256": digest, "in_main_file": real == Path(source).resolve()}


def _spelled(tx, source, expression):
    """The type of `expression` in this unit, spelled with builtin types and tags only, and checked."""
    nodes = _probe(tx, source, "typedef __typeof__(%s) crust_type_probe;\n" % expression, "crust_type_probe")
    typedef = [n for n in nodes if n.get("kind") == "TypedefDecl" and n.get("name") == "crust_type_probe"]
    if len(typedef) != 1:
        raise Refused("interface probe not established by the configured compiler")
    t = typedef[0]["type"]
    spelling = t.get("desugaredQualType", t["qualType"])
    terminal = set()  # typedef names of anonymous structs: the type's only name, kept as spelled
    for _ in range(8):
        names = [m for m in re.finditer(r"[A-Za-z_]\w*", spelling)
                 if m.group() not in BUILTIN and m.group() not in terminal and
                 not re.search(r"\b(struct|union|enum)\s+$", spelling[:m.start()])]
        if not names:
            break
        name = names[0].group()
        if name.startswith("__attribute"):
            raise Refused("an attributed calling convention or type is outside the binding")
        nodes = _probe(tx, source, "typedef %s crust_name_probe;\n" % name, "crust_name_probe")
        typedef = [n for n in nodes if n.get("kind") == "TypedefDecl" and n.get("name") == "crust_name_probe"]
        if len(typedef) != 1:
            raise Refused("unsupported slot type spelling")
        t = typedef[0]["type"]
        resolved = t.get("desugaredQualType", t["qualType"])
        if not re.fullmatch(r"(unsigned |signed )?(char|short|int|long|long long)|struct [A-Za-z_]\w*|_Bool", resolved):
            raise Refused("unsupported slot type spelling")
        if resolved == "struct " + name and not any(
                n.get("kind") == "RecordDecl" and n.get("name") == name and n.get("tagUsed") == "struct"
                for n in _probe(tx, source, "", name)):
            terminal.add(name)  # an anonymous struct named only by this typedef
            continue
        spelling = spelling[:names[0].start()] + resolved + spelling[names[0].end():]
    else:
        raise Refused("unsupported slot type spelling")
    if "__attribute" in spelling:
        raise Refused("an attributed calling convention or type is outside the binding")
    check = ("_Static_assert(__builtin_types_compatible_p(__typeof__(%s), %s), \"crust\");\n"
             "typedef int crust_checked_probe;\n" % (expression, spelling))
    if not any(n.get("name") == "crust_checked_probe" for n in _probe(tx, source, check, "crust_checked_probe")):
        raise Refused("interface probe not established by the configured compiler")
    return spelling


def facts(tx, source, row, function):
    """This unit's binding facts for a record provider whose entry premises an interface."""
    spec = row["parameter"]
    out = {}
    container = spec["container"]
    nodes = _probe(tx, source, "", container)
    named = [n for n in nodes if n.get("kind") == "TypedefDecl" and n.get("name") == container]
    tagged = [n for n in nodes if n.get("kind") == "RecordDecl" and n.get("name") == container and
              n.get("completeDefinition")]
    if len(named) + len(tagged) != 1:
        raise Refused("consumed container is not uniquely declared")
    out["container"] = dict(_where(tx, source, (named or tagged)[0]),
                            name=container if named else "struct " + container)
    type_name = container if named else "struct " + container
    base = _spelled(tx, source, "((%s *)0)->%s" % (type_name, spec["first_member"]))
    if not re.fullmatch(r"struct [A-Za-z_]\w*", base):
        raise Refused("interface base is not a struct")
    tag = base[len("struct "):]
    records = [n for n in _probe(tx, source, "", tag) if n.get("kind") == "RecordDecl" and n.get("name") == tag and
               n.get("completeDefinition")]
    if len(records) != 1:
        raise Refused("interface base is not uniquely declared")
    fields = [f["name"] for f in records[0].get("inner", []) if f.get("kind") == "FieldDecl"]
    out["base"] = dict(_where(tx, source, records[0]), name=tag, slots={
        f: {"type": _spelled(tx, source, "((%s *)0)->%s.%s" % (type_name, spec["first_member"], f))}
        for f in fields})
    definitions = [n for n in _probe(tx, source, "", function) if n.get("kind") == "FunctionDecl" and
                   n.get("name") == function and any(c.get("kind") == "CompoundStmt" for c in n.get("inner", []))]
    if len(definitions) == 1:
        d = definitions[0]
        out["definition"] = dict(_where(tx, source, d), function=function,
                                 type=_spelled(tx, source, "&" + function),
                                 variadic=bool(d.get("variadic")),
                                 linkage="internal" if d.get("storageClass") == "static" else "external")
    # M1: each declared direct callee's canonical type as this unit declares it.
    calls = spec.get("calls") or []
    if calls:
        out["callees"] = {}
        for c in calls:
            decls = [n for n in _probe(tx, source, "", c["function"]) if n.get("kind") == "FunctionDecl" and
                     n.get("name") == c["function"]]
            if decls:
                out["callees"][c["function"]] = dict(type=_spelled(tx, source, "&" + c["function"]),
                                                     variadic=bool(decls[0].get("variadic")))
    return out


def provider_command(args, source, function):
    """This route, for the provider in its own unit: the caller's configuration and contracts."""
    import sys
    here = str(Path(__file__).resolve().parent)
    command = [sys.executable, "-I", "-c",
               "import runpy, sys; sys.path.insert(0, %r); sys.dont_write_bytecode = True; "
               "runpy.run_path(%r, run_name='__main__')" % (here, here + "/check.py"),
               "--source", str(source), "--clang", str(args.clang), "--kernel", str(args.kernel),
               "--audit", str(args.audit), "--contracts", str(args.contracts), "--admit-function", function,
               "--lean", str(args.lean)]
    for i in args.include:
        command += ["-I", str(i)]
    for s in args.system:
        command += ["--system", str(s)]
    for d in args.define:
        command += ["-D", d]
    for c in args.cflag:
        command += ["--cflag", c]
    if args.target:
        command += ["--target", args.target]
    return command


def rows_of(ir, head):
    return [line for line in ir.splitlines() if line.startswith(head + " ")]


def bind(pin, receipt, caller_facts, caller_ir, caller_source, provider_source, caller_profile, slot, direct=False):
    """The binding checks, in order; the first that fails refuses. Returns the checks made."""
    checks = []

    def need(ok, check):
        if not ok:
            raise Refused("cross-TU binding of provider %d: %s" % (pin["id"], check))
        checks.append(check)
    correspondence = receipt.get("source_correspondence") or {}
    pe = receipt.get("interface_binding") or {}
    definition = pe.get("definition") or {}

    def profile(p):
        return {k: v for k, v in (p or {}).items() if k != "namespace_sha256"}

    def header(a, b):
        return (bool(a) and bool(b) and a.get("name") == b.get("name") and a.get("file") == b.get("file") and
                a.get("sha256") and a.get("sha256") == b.get("sha256") and a.get("in_main_file") is False and
                b.get("in_main_file") is False and a.get("file") not in (str(caller_source), str(provider_source)))
    need(receipt.get("function") == pin["function"], "the receipt is of the pinned function " + pin["function"])
    need(Path(receipt.get("source", "")).resolve() == Path(provider_source).resolve() and
         correspondence.get("source_sha256") == pin["source_sha256"],
         "its unit is the pinned one (content sha256 %s)" % pin["source_sha256"])
    need(correspondence.get("graph_sha256") == pin["graph_sha256"] and
         hashlib.sha256(((receipt.get("lowering") or {}).get("ir") or "").encode()).hexdigest() == pin["graph_sha256"],
         "its verified graph is the pinned qualified one (sha256 %s)" % pin["graph_sha256"])
    need(bool(receipt.get("effective_contracts_sha256")) and
         receipt.get("effective_contracts_sha256") == pin["contract_sha256"],
         "its effective contract is the pinned one (unit-scoped rows, sha256 %s)" % pin["contract_sha256"])
    need(profile(receipt.get("profile")) == profile(caller_profile),
         "the same compiler identity and effective preprocessing configuration")
    need(definition.get("function") == pin["function"] and definition.get("in_main_file") is True and
         definition.get("file") == str(Path(provider_source).resolve()) and definition.get("linkage") == pin["linkage"],
         "its definition is in its own unit with the pinned linkage (%s)" % pin["linkage"])
    need(header(caller_facts.get("container"), pe.get("container")) and
         header(caller_facts.get("base"), pe.get("base")) and
         (caller_facts.get("base") or {}).get("slots") == (pe.get("base") or {}).get("slots"),
         "the container and its interface base are declared by one shared header, the same path and content in both "
         "units, outside both main files")
    if direct:
        callee = (caller_facts.get("callees") or {}).get(pin["function"]) or {}
        need(callee.get("type") is not None and callee.get("type") == definition.get("type") and
             callee.get("variadic") is False and definition.get("variadic") is False,
             "the call's canonical callee type and calling convention are the definition's")
    else:
        slot_type = ((caller_facts.get("base") or {}).get("slots") or {}).get(slot, {}).get("type")
        need(slot_type is not None and slot_type == definition.get("type") and definition.get("variadic") is False,
             "the slot's canonical type and calling convention are the definition's")
    provider_ir = (receipt.get("lowering") or {}).get("ir") or ""
    need(provider_ir and all(rows_of(provider_ir, h) == rows_of(caller_ir, h)
                             for h in ("typed_record", "integer_record", "interface_table")),
         "the configured record layout and interface table agree")
    return checks


def in_unit_of(rows, selected):
    """Unit scoping: a function pinned as a dispatch provider is defined in its own unit; its row binds only
    in that unit's run, and the rows that pin providers bind only outside it."""
    def pins(r):
        p = r.get("parameter")
        # M1: a direct-call pin (`calls`) scopes rows as an interface provider pin does
        return (((p.get("interface") or {}).get("providers") or []) + (p.get("calls") or [])
                if isinstance(p, dict) else []) or None
    pinned = {p["function"] for r in rows for p in (pins(r) or [])}
    return [r for r in rows if not ((r.get("function") in pinned and r.get("function") != selected) or
                                    (pins(r) and selected in pinned and r.get("function") != selected))]


def classify_callee_premises(rows, caller_rows, function, target, level, nullable=False):
    """M1 (native_route classifyCalleePremises): each premise of a direct callee's receipt discharged (a fixed
    reason) or propagated (instantiated, with provenance); any other premise refuses the call. Returns the record
    and the propagated rows; raises Refused."""
    record, inherited = [], []
    for row in rows:
        at = row.find("=crust.entry.")
        disposition, reason = "discharged", None
        if at < 0:
            if row in caller_rows:
                reason = "subsumed: identical caller premise"
            elif "=crust.provider.byte_source." in row or "=crust.provider.size:" in row:
                disposition = "propagated"
                reason = ("%s [inherited via the direct call of %s (target %d) at access-path level %d; a callee "
                          "input premise, for the call's argument]" % (row, function, target, level))
            else:
                raise Refused("an unaccounted-for premise of direct callee %s: %s" % (function, row[:120]))
        else:
            key = row[at + len("=crust.entry."):].split(" ")[0]
            cls, num = key[:1], key[1:]
            numeric = num.isdigit() and num.isascii() and len(num) < 9
            if cls == "E" and numeric and 1 <= int(num) <= 12:
                reason = ("admission: interfaceClosure" if int(num) in (11, 12) else
                          "admission: closureAt" if int(num) in (8, 9) else
                          "admission: entryMatchesEntry, closureAt, permissionOk")
                if nullable:  # M1.2: a nullable-entry callee's record premises hold in its live alternative only
                    reason += "; live receiver only (the null alternative premises no record)"
            elif cls == "P" and numeric:
                reason = "composition: P%d" % (int(num) + level)
            elif key == "I1":
                reason = "identity: caller I1"
            elif key == "N1":
                reason = "subsumed: caller N1"
            elif key == "T1":
                reason = "subsumed: caller T1"
            elif cls in ("W", "C") and numeric:
                disposition = "propagated"
                reason = ("%s [inherited via the direct call of %s (target %d) at access-path level %d; "
                          "instantiated key %s%d]" % (row, function, target, level, cls, int(num) + level))
            else:
                raise Refused("an unaccounted-for premise of direct callee %s: %s" % (function, key))
        if disposition == "propagated":
            inherited.append(reason)
        record.append({"premise": row, "disposition": disposition,
                       "reason": "propagated" if disposition == "propagated" else reason})
    return record, inherited
