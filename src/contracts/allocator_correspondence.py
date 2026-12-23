"""Compare a closed caller over declared allocator descriptors with its CFG.

This validator reads Clang's JSON AST and the textual graph only. It does not
share code with the C++ lowerer. For every combination of acquisition outcomes
it derives the ordered source events (descriptor copies and writes, sized
acquisitions, null tests, sized releases with their base displacement, and the
returned literal) and interprets the graph along the same outcomes. A single
bijection must relate source descriptors and pointers to graph slots.

It establishes no ownership, instance or extent judgment. Those are made by the
kernel and Lean on the compared graph. In particular the instance named by an
acquisition is not computed here: both engines check it against the evaluated
descriptor designation on every path.

Typed records (D3a). When a pointer acquired through the declared interface is
used as a complete struct, the record's layout row is derived independently
(`record_members.record_layout`) and compared with the graph header; every
member store, load and `!= NULL` test is an event on the same path traversal;
and each `allocator_alignment` premise must name an acquiring instance and equal
the alignment the acquisition contract declares. The premise is a declared
guarantee of the interface, recorded in the trust inventory, not a property
proved about the allocator's implementation.

Owned members (D3c). A data-pointer member that the function assigns an
acquisition result or a local object pointer is an owned member, classified
here by an independent syntactic scan of the body. Its graph representation is
a child owner slot declared by `owned_field` under the record's
`aggregate_storage` root. Acquisitions into it (with their field destination),
installation of a local owner, extraction into a local, null assignment, null
tests and releases through it are events on the same path traversal, and the
child slot is bound to the source member in the same bijection. Ownership is
judged only by the engines.

Consumed-record providers (P1-P6). For a `consumed_record` contract the single
formal must be the container's first member, used only by the downcast
`T *r = (T *)formal;`. The container (named by typedef or tag), its first member
at offset 0, and its descriptor, owned and extent members are resolved from the
AST, with offsets, size and alignment from separate probe compilations. The
graph's entry declarations (`aggregate_drop`, `entry_record`, `entry_descriptor`,
`entry_child`, `owned_field`) must name exactly those members, the record's
size and the contract's alignment and nullability. A nullable owned child is a
path choice on both sides. Entry premises are recorded in the trust inventory;
correspondence establishes only that the graph represents this provider.
"""
import re

from schema import need as _need
from translation import sha

def entry_scalars_match(headers, entry, kinds, extents):
    """M2b: the graph's entry_scalar rows name exactly the contract's scalar members, in order, each with
    its own fresh symbol slot (a symbol that is no extent literal); its entry_relation rows are exactly
    the contract's relations, in order."""
    rows = [h for h in headers if h[:1] == ["entry_scalar"]]
    symbols = [h[2] for h in rows if len(h) == 3]
    return (len(symbols) == len(rows) and [h[1] for h in rows] == [str(m) for m in entry["scalar_members"]] and
            len(set(symbols)) == len(symbols) and all(kinds.get(k) == "symbol" and k not in extents for k in symbols) and
            [h for h in headers if h[:1] == ["entry_relation"]] == entry.get("relation_rows", []) and
            # M4: the declared exit relations and initialized-prefix member, exactly, in order.
            [h for h in headers if h[:1] == ["exit_relation"]] == entry.get("exit_rows", []) and
            [h for h in headers if h[:1] == ["entry_initialized"]] == entry.get("initialized_rows", []))


# The admitted spellings of a byte-source provider formal (M2a): a pointer to const bytes.
BYTE_SOURCE_TYPES = ("const char *", "const unsigned char *", "const signed char *", "const void *")


# E2: the integer types a declared member write may store (as Clang spells them, desugared).
WRITE_CASTS = ("LValueToRValue", "IntegralCast", "IntegralToBoolean")
INTEGER_TYPES = {"_Bool", "char", "signed char", "unsigned char", "short", "unsigned short", "int", "unsigned int",
                 "long", "unsigned long", "long long", "unsigned long long"}


def canonical_ids(ast):
    """Stable names for AST node ids (which are process-local addresses): kind, name, offset."""
    names = {}

    def walk(n):
        if isinstance(n, dict):
            if "id" in n and "kind" in n:
                pos = n.get("loc") or n.get("range", {}).get("begin") or {}
                names.setdefault(n["id"], f'{n["kind"]}:{n.get("name", "")}:{pos.get("offset", "")}')
            for v in n.values():
                if isinstance(v, (dict, list)):
                    walk(v)
        elif isinstance(n, list):
            for v in n:
                walk(v)
    walk(ast)
    return names


def canonical(value, names):
    """A trace value with AST ids replaced by their stable names (reporting only)."""
    if isinstance(value, (tuple, list)):
        return [canonical(v, names) for v in value]
    if isinstance(value, dict):
        return {str(canonical(k, names)): canonical(v, names) for k, v in value.items()}
    if isinstance(value, str):
        return names.get(value, value)
    if isinstance(value, int) and not isinstance(value, bool) and not -2**63 <= value < 2**63:
        return f"int:{value}"  # beyond JSON's portable integers: spelled exactly, as the native trace does
    return value


# DC1: the header lines and instructions a direct-record graph may contain (DirectRecord.lean: DC1Op, DC1Term).
DIRECT_GRAPH_TOKENS = frozenset((
    "crust-ir", "scalar_function", "typed_record", "aggregate_borrow", "owned_field", "entry_record", "entry_descriptor",
    "entry_child", "receiver", "entry_scalar", "entry_relation", "exit_relation", "entry_initialized",
    "resize_preserves_prefix", "provider_input", "source_region", "source_disjoint", "source_unshared", "path_facts",
    "input_value", "allocator_instance", "size_bits", "extent_literal", "slot", "block",
    "shared", "exclusive", "end", "load_member", "test_pointer", "load_descriptor", "define_int", "store_member",
    "store_value", "load_value", "value_add", "value_sub", "value_mul", "value_div", "value_set", "copy_bytes", "move",
    "set_null",
    "edges", "return", "return_int", "present", "compare_branch", "resize_child", "branch_value", "unreachable"))


def check(ast, source, data, name, graph, declarations, files_sha, sizes=None, records=None, containers=None,
          trace=None, binding=None, macros=None, dependencies=None, offsets=None):
    """`trace`, when a dict, receives a reporting-only record of the decision procedure:
    every `need` evaluation in order (obligation, outcome, path context), each path's
    source and graph events, the final binding, and the result or refusal. It changes
    no evaluation, order or verdict."""
    if trace is None:
        return _check(ast, source, data, name, graph, declarations, files_sha, sizes, records, containers, None,
                      binding, macros, dependencies, offsets)
    names = canonical_ids(ast)
    trace.update(needs=[], paths=[], binding=[], result=None, refused=None)
    try:
        result = _check(ast, source, data, name, graph, declarations, files_sha, sizes, records, containers,
                        trace, binding, macros, dependencies, offsets)
    except Exception as error:
        explicit = type(error).__name__ in ("Unsupported", "Violation") or (
            type(error) is ValueError and str(error) in EXPLICIT_REFUSALS or
            any(str(error).startswith(p) for p in EXPLICIT_PREFIXES))
        trace["refused"] = str(error) if explicit else "structural"
        _canonical_trace(trace, names)
        raise
    trace["result"] = result
    _canonical_trace(trace, names)
    return result


# Refusals raised directly (not through `need`); every other exception is structural.
EXPLICIT_REFUSALS = {"invalid scalar field predicate", "unsupported comparison", "missing control transfer", "unsupported sizeof operand",
                     "sizeof operand not established by the configured compiler", "unsupported offsetof operand",
                     "configured record layout dump unavailable", "unsupported nested member of an exported record"}
EXPLICIT_PREFIXES = ("unaccounted executable source operation ", "unaccounted allocator invocation operation ")


def _canonical_trace(trace, names):
    trace["paths"] = [canonical(p, names) for p in trace["paths"]]
    trace["binding"] = canonical(trace["binding"], names)
    if trace.get("result") is not None:
        trace["result"] = canonical(trace["result"], names)


def macro_table(text):
    """The correspondence's own reading of a `-dM -E` macro table: {name: (function_like, tokens)}."""
    table = {}
    token = re.compile(r"[A-Za-z_]\w*|0[xX][0-9a-fA-F]+[uUlL]*|\d+[uUlL]*|\S")
    for line in text.splitlines():
        match = re.match(r"#define ([A-Za-z_]\w*)(\([^)]*\))?(?: (.*))?$", line)
        if match:
            table[match.group(1)] = (match.group(2) is not None, token.findall(match.group(3) or ""))
    return table


def macro_constant(table, name, depth=0):
    """The correspondence's own evaluation of an object-like macro chain to one integer literal
    (independent of the alignment binding's): None when it is anything else."""
    if depth > 16 or name not in table or table[name][0]:
        return None
    tokens = table[name][1]
    while len(tokens) >= 2 and tokens[0] == "(" and tokens[-1] == ")":
        inner, level = tokens[1:-1], 0
        if any((level := level + (t == "(") - (t == ")")) < 0 for t in inner) or level:
            break
        tokens = inner
    if len(tokens) != 1:
        return None
    if re.fullmatch(r"[A-Za-z_]\w*", tokens[0]):
        return macro_constant(table, tokens[0], depth + 1)
    match = re.fullmatch(r"(0[xX][0-9a-fA-F]+|0[0-7]*|[1-9][0-9]*)([uU]?[lL]{0,2}|[lL]{1,2}[uU])", tokens[0])
    if not match:
        return None
    digits = match.group(1)
    return int(digits, 16) if digits[:2].lower() == "0x" else int(digits, 8) if len(digits) > 1 and digits[0] == "0" \
        else int(digits)


def _check(ast, source, data, name, graph, declarations, files_sha, sizes, records, containers, trace,
           binding=None, macros=None, dependencies=None, offsets=None):
    context = ["setup"]

    def need(test, message):
        if trace is not None:
            trace["needs"].append([message, bool(test), context[0]])
        _need(test, message)
    need(sha(data) == files_sha, "source changed during allocator correspondence")
    # A derived alignment's binding, checked against this unit independently of the binding
    # step: the configuration header is the unit's, the constant evaluates (from the unit's own
    # macro table) to the bound value, and the acquisition declares that value.
    for bound in binding or ():
        header = bound["configuration_header"]
        need(dependencies is not None and dependencies.get(header["path"]) == header["sha256"],
             "alignment binding configuration header is not the analysed unit's")
        need(macros is not None and macro_constant(macros(), bound["constant"]) == bound["value"],
             "alignment binding constant differs from the analysed unit's")
        rows = [r for r in declarations if r.get("function") == bound["function"] and
                r.get("effect") == "allocator_acquire"]
        need(len(rows) == 1 and type((rows[0].get("parameter") or {}).get("alignment")) is int and
             rows[0]["parameter"]["alignment"] == bound["value"], "declared acquisition alignment differs from its binding")
    decls = {d["id"]: d for d in ast["inner"] if "id" in d}
    confirmed = {}

    def line(n):
        pos = n["range"]["begin"]
        need("offset" in pos and "spellingLoc" not in pos and "expansionLoc" not in pos,
             "unsupported macro evaluation site")
        return data.count(b"\n", 0, pos["offset"]) + 1

    def site_line(n):
        # An M2c operand-expression site (a checked operation, a provider comparison) whose first token
        # comes from a macro (e.g. `SIZE_MAX - r->len`): its line is the macro's expansion line, as
        # lowering records it, when that expansion lies inside the analysed definition (which holds no
        # directive). Any other macro site stays refused.
        pos = n["range"]["begin"]
        if "spellingLoc" not in pos and "expansionLoc" not in pos:
            return line(n)
        e = pos.get("expansionLoc") or {}
        need("offset" in e and "includedFrom" not in e and begin["offset"] <= e["offset"] <= end["offset"],
             "unsupported macro evaluation site")
        return data.count(b"\n", 0, e["offset"]) + 1

    def child(n):
        value, = n["inner"]
        return value

    def qual(n):
        return n["type"]["qualType"]

    def copy_call(n):
        # M5: a call of the C library's memcpy, or of its fortified form `__builtin___memcpy_chk(D, S, N,
        # __builtin_object_size(...))` (a system header's expansion: the same copy, or an abort that never
        # returns; the object-size operand is not evaluated).
        callee = n["inner"][0]
        while callee.get("kind") in ("ImplicitCastExpr", "ParenExpr") and callee.get("inner"):
            callee = callee["inner"][0]
        name = callee.get("referencedDecl", {}).get("name") if callee.get("kind") == "DeclRefExpr" else None
        if name == "memcpy":
            return len(n["inner"]) == 4
        if name == "__builtin___memcpy_chk" and len(n["inner"]) == 5:
            # Exactly the configured header's form: __builtin_object_size of the same destination expression,
            # with type 0. Any other fortified form stays refused.
            def bare(x):
                while x.get("kind") in ("ImplicitCastExpr", "ParenExpr") and x.get("inner"):
                    x = x["inner"][0]
                return x

            def shape(x):
                if isinstance(x, dict):
                    return {k: (x[k]["id"] if k == "referencedDecl" else shape(x[k]))
                            for k in x if k not in ("id", "range", "loc")}
                if isinstance(x, list):
                    return [shape(y) for y in x]
                return x
            size = bare(n["inner"][4])
            if size.get("kind") != "CallExpr" or len(size.get("inner", [])) != 3:
                return False
            inner = bare(size["inner"][0])
            kind = bare(size["inner"][2])
            return (inner.get("referencedDecl", {}).get("name") == "__builtin_object_size" and
                    kind.get("kind") == "IntegerLiteral" and kind.get("value") == "0" and
                    shape(bare(size["inner"][1])) == shape(bare(n["inner"][1])))
        return False

    def strip(n, *kinds):
        while n["kind"] == "ParenExpr" or n.get("castKind") in kinds:
            n = child(n)
        return n

    def ref(n):
        n = strip(n, "LValueToRValue", "FunctionToPointerDecay")
        need(n["kind"] == "DeclRefExpr", "expected direct binding")
        return n["referencedDecl"]["id"]

    # ---- declared interface ----
    rows = {d["function"]: d for d in declarations}
    acquire, = [r for r in declarations if r.get("effect") == "allocator_acquire"]
    release, = [r for r in declarations if r.get("effect") == "allocator_release"]
    caller = rows[name]
    provider = caller.get("effect") in ("consumed_record", "borrowed_record")
    borrowing = caller.get("effect") == "borrowed_record"  # the receiver is lent: the caller keeps ownership
    factory = caller.get("effect") == "exported_record"
    need(provider or factory or (caller.get("effect") == "scalar_function" and isinstance(caller.get("parameter"), list) and
                                 caller["parameter"]), "expected a closed descriptor caller or consumed-record provider")
    need(caller.get("evidence") == "definition", "expected a checked definition")
    copy_preserves = acquire["parameter"]["copy"] == "same_instance"

    def interface(row, result, arity):
        named = [d for d in decls.values() if d["kind"] == "FunctionDecl" and d.get("name") == row["function"]]
        need(named and all(not any(c["kind"] == "CompoundStmt" for c in d.get("inner", [])) for d in named),
             "assumed allocator primitive has a definition in this translation unit")
        types = set()
        for d in named:
            params = [c for c in d.get("inner", []) if c["kind"] == "ParmVarDecl"]
            # Documentation comments carry no semantics; any attribute is refused.
            others = [c for c in d.get("inner", []) if c["kind"] not in ("ParmVarDecl", "FullComment")]
            need(len(params) == arity and not others and
                 d.get("storageClass") not in ("static", "extern") and not d.get("variadic") and
                 qual(d).startswith(result + "("), "allocator primitive declaration mismatch")
            types.add(tuple(qual(p) for p in params))
        need(len(types) == 1, "inconsistent allocator primitive redeclarations")
        return named, types.pop()

    acq_decls, acq_types = interface(acquire, "void *", 2)
    rel_decls, rel_types = interface(release, "void ", 3)
    a, r = acquire["parameter"], release["parameter"]
    descriptor_pointer = acq_types[a["descriptor"]]
    need(descriptor_pointer.endswith(" *") and rel_types[r["descriptor"]] == descriptor_pointer and
         acq_types[a["size"]] == "size_t" and rel_types[r["size"]] == "size_t" and rel_types[r["base"]] == "void *",
         "allocator interface formals differ from contract")
    descriptor_type = descriptor_pointer[:-2]
    acq_ids = {d["id"] for d in acq_decls}
    rel_ids = {d["id"] for d in rel_decls}
    # M3: a declared resize (`allocator_resize`): `void *f(D *, void *, size_t old, size_t new)`.
    resizes = [x for x in declarations if x.get("effect") == "allocator_resize"]
    res_ids, z = set(), {}
    if resizes:
        need(len(resizes) == 1, "more than one declared resize")
        res_decls, res_types = interface(resizes[0], "void *", 4)
        z = resizes[0]["parameter"]
        need(res_types[z["descriptor"]] == descriptor_pointer and res_types[z["base"]] == "void *" and
             res_types[z["old_size"]] == "size_t" and res_types[z["new_size"]] == "size_t",
             "resize interface formals differ from contract")
        res_ids = {d["id"] for d in res_decls}
        # M4 (R5): an optional "preserves": "prefix" declares the published content preservation.
        need(set(z) - {"preserves"} == {"descriptor", "base", "old_size", "new_size"} and
             z.get("preserves", "prefix") == "prefix", "resize interface formals differ from contract")

    def resize_target(n):
        # Whether n calls the declared resize (no obligation is evaluated: existing traces are unchanged).
        if not res_ids or n.get("kind") != "CallExpr" or not n.get("inner"):
            return False
        callee = n["inner"][0]
        while callee.get("kind") == "ParenExpr" or callee.get("castKind") in ("FunctionToPointerDecay",):
            callee = callee["inner"][0]
        return callee.get("kind") == "DeclRefExpr" and callee["referencedDecl"]["id"] in res_ids

    def failure_shape(n, var):
        # M3's restricted failure branch: `if (!x) return ...;` with no else.
        if n.get("kind") != "IfStmt" or len(n.get("inner", [])) != 2:
            return False
        test, then = n["inner"]
        if test.get("kind") != "UnaryOperator" or test.get("opcode") != "!":
            return False
        x = test["inner"][0]
        while x.get("kind") == "ParenExpr" or x.get("castKind") in ("LValueToRValue", "PointerToBoolean", "NoOp"):
            x = x["inner"][0]
        if x.get("kind") != "DeclRefExpr" or x["referencedDecl"]["id"] != var:
            return False
        if then.get("kind") == "CompoundStmt" and len(then.get("inner", [])) == 1:
            then = then["inner"][0]
        return then.get("kind") == "ReturnStmt"

    # ---- caller declaration ----
    fn, = [f for f in ast["inner"] if f["kind"] == "FunctionDecl" and f.get("name") == name and
           any(c["kind"] == "CompoundStmt" for c in f.get("inner", []))]
    params = [c for c in fn["inner"] if c["kind"] == "ParmVarDecl"]
    body, = [c for c in fn["inner"] if c["kind"] == "CompoundStmt"]
    # Site numbers count newlines in the main file. The definition must lie in
    # that file and contain no directive that could splice text from elsewhere.
    begin, end = fn["range"]["begin"], fn["range"]["end"]
    need(all(k not in pos for pos in (begin, end, fn["loc"]) for k in ("includedFrom", "spellingLoc", "expansionLoc"))
         and "offset" in begin and "offset" in end and data[fn["loc"]["offset"]:].startswith(name.encode()),
         "caller definition is not located in the analysed source file")
    need(not re.search(rb"^[ \t]*#", data[begin["offset"]:end["offset"]], re.M),
         "preprocessor directive inside the caller definition")
    # S1-C: an entry condition decides the source's test of the condition value. The body's first statement
    # declares that value, initialized by the condition's accessor applied to formal 0; the next statement is an `if`
    # testing exactly that value (`!v` or `v`). Under the condition the test's outcome is decided, so the analysed
    # body is the specialized one: the declaration (only when it names a path value), the selected branch, and the
    # statements after the `if` unless the selected branch ends in a return. The excluded branch is never analysed;
    # nothing is claimed for executions where the condition fails. The accessor, member and types are bound below.
    condition = caller["parameter"].get("condition") if provider else None
    condition_var = None
    if condition is not None:
        def bare(n, *casts):
            while n.get("kind") == "ParenExpr" or (n.get("kind") == "ImplicitCastExpr" and n.get("castKind") in casts):
                n = n["inner"][0]
            return n

        def load_of(n, decl_id):
            n = bare(n)
            n = bare(n["inner"][0]) if n.get("kind") == "ImplicitCastExpr" and n.get("castKind") == "LValueToRValue" \
                else {}
            return n.get("kind") == "DeclRefExpr" and n.get("referencedDecl", {}).get("id") == decl_id

        stmts = body.get("inner", [])
        d0 = stmts[0] if stmts else {}
        v = d0["inner"][0] if d0.get("kind") == "DeclStmt" and len(d0.get("inner", [])) == 1 else {}
        init = bare(v["inner"][0]) if v.get("kind") == "VarDecl" and v.get("init") == "c" and \
            not v.get("storageClass") and len(v.get("inner", [])) == 1 else {}
        callee = bare(init["inner"][0], "FunctionToPointerDecay") \
            if init.get("kind") == "CallExpr" and len(init.get("inner", [])) == 2 else {}
        arg = bare(init["inner"][1]) if callee else {}
        arg = arg["inner"][0] if arg.get("kind") == "ImplicitCastExpr" and arg.get("castKind") == "NoOp" else arg
        need(callee.get("kind") == "DeclRefExpr" and callee.get("referencedDecl", {}).get("kind") == "FunctionDecl" and
             callee["referencedDecl"].get("name") == condition["accessor"] and bool(params) and
             load_of(arg, params[0]["id"]),
             "the condition value is not the condition accessor's read of formal 0, declared first")
        t = stmts[1] if len(stmts) > 1 else {}
        test = t["inner"][0] if t.get("kind") == "IfStmt" and not t.get("hasInit") and not t.get("hasVar") and \
            len(t.get("inner", [])) in (2, 3) else {}
        test = bare(test)
        negated = test.get("kind") == "UnaryOperator" and test.get("opcode") == "!"
        tested = bare(test["inner"][0]) if negated else test
        tested = bare(tested, "PointerToBoolean")
        need(bool(t) and bool(test) and load_of(tested, v["id"]),
             "the condition value is not tested by the next statement")
        holds = negated == condition["null"]  # the test's outcome under the condition
        branch = t["inner"][1] if holds else (t["inner"][2] if len(t["inner"]) == 3 else None)
        ends = branch is not None and (branch.get("kind") == "ReturnStmt" or (
            branch.get("kind") == "CompoundStmt" and bool(branch.get("inner")) and
            branch["inner"][-1].get("kind") == "ReturnStmt"))
        body = dict(body, inner=([] if condition["null"] else [d0]) + ([branch] if branch is not None else []) +
                    ([] if ends else stmts[2:]))

        def mentions(n, decl_id):
            here = n.get("kind") == "DeclRefExpr" and n.get("referencedDecl", {}).get("id") == decl_id
            return int(here) + sum(mentions(c, decl_id) for c in n.get("inner", []))
        # A null condition value is never used beyond its test: never dereferenced, passed, copied or reassigned.
        need(not condition["null"] or mentions(body, v["id"]) == 0,
             "the condition value is used other than by its test")
        condition_var = v
    entry = None
    if provider:
        spec = caller["parameter"]
        # DC1/DC2: a direct record designates the receiver formal itself (no first member). Only a borrowed
        # receiver and only the formally covered subset (DirectRecord.lean): no interface, path, accesses,
        # values, imports, calls or entry condition.
        direct = spec.get("designation") == "direct"
        need("designation" not in spec or (direct and borrowing and "first_member" not in spec and
                                           not {"interface", "path", "accesses", "values", "imports", "calls",
                                                "condition"} & set(spec)),
             "unsupported direct-record contract")
        need(containers is not None and sizes is not None and
             set(spec) - {"inputs", "result", "scalars", "relations", "exit_relations", "initialized", "interface",
                         "path", "accesses", "values", "imports", "calls", "condition", "designation", "predicate"} ==
             {"receiver", "container", *(() if direct else ("first_member",)),
                                                                          "alignment", "descriptor",
                                                  "owned", "nullable", "extent", *(("mode",) if borrowing else ())} and
             spec["receiver"] == 0 and (not borrowing or spec["mode"] in ("shared", "exclusive")) and
             len(params) == 1 + len(spec.get("inputs", [])) + len(spec.get("values", [])) and
             qual(fn).startswith("int (" if spec.get("result") == "scalar" else "void ("),
             "provider declaration differs from its consumed-record contract")
        # Provider signature (M2a): each further formal has its declared kind, in order.
        provider_inputs = {params[x["parameter"]]["id"]: x["kind"] for x in spec.get("inputs", [])}
        # E2: value formals, after the inputs, each an `int` used only as a declared member write's value.
        if spec.get("values"):  # (correspondence.cpp: checked only when declared, as the trace records)
            need(all(len(spec.get("inputs", [])) < v < len(params) and qual(params[v]) == "int"
                     for v in spec["values"]), "provider formal type differs from its contract")
        value_formals = {params[v]["id"] for v in spec.get("values", [])}
        if provider_inputs:
            need(all(qual(params[x["parameter"]]) == "size_t" if x["kind"] == "size" else
                     qual(params[x["parameter"]]) in BYTE_SOURCE_TYPES for x in spec["inputs"]),
                 "provider formal type differs from its contract")
        # The container: one complete struct named by its tag or by a typedef of it.
        named = [d for d in ast["inner"] if d.get("kind") == "TypedefDecl" and d.get("name") == spec["container"]]
        tagged = [d for d in ast["inner"] if d.get("kind") == "RecordDecl" and d.get("tagUsed") == "struct" and
                  d.get("name") == spec["container"] and d.get("completeDefinition")]
        # A same-name typedef and tag may denote one and the same complete declaration.
        if "predicate" in spec and len(named) == len(tagged) == 1 and [
                t["decl"]["id"] for t in named[0].get("inner", []) if t["kind"] == "RecordType"] == [tagged[0]["id"]]:
            tagged = []
        need(len(named) + len(tagged) == 1, "consumed container is not uniquely declared")
        if named:
            target, = [c for c in named[0].get("inner", []) if c["kind"] == "RecordType"]
            record_id, type_name = target["decl"]["id"], spec["container"]
        else:
            record_id, type_name = tagged[0]["id"], "struct " + spec["container"]
        record, = [d for d in ast["inner"] if d.get("kind") == "RecordDecl" and d.get("id") == record_id and
                   d.get("completeDefinition") and d.get("tagUsed") == "struct"]
        by_name = {f["name"]: f for f in record.get("inner", []) if f.get("kind") == "FieldDecl"}
        need(all(spec[k] in by_name for k in (() if direct else ("first_member",)) + ("descriptor", "owned", "extent")),
             "consumed-record member is not declared")
        # A forward tag declaration introduced by a pointer field has no storage.
        layout_record = record
        if "predicate" in spec:
            layout_record = dict(record, inner=[d for d in record["inner"] if not (
                d["kind"] == "RecordDecl" and d.get("tagUsed") == "struct" and d.get("name")
                and not d.get("completeDefinition") and not d.get("inner"))])
        row, members, modeled, every = containers(layout_record, type_name, (descriptor_pointer,),
                                                  {by_name[spec["owned"]]["id"]})
        first = every[0]
        # L3d: a receiver reached by an access path from formal 0: each step a pointer member (never
        # volatile) of the previous step's record; a `void *` member's object type designated explicitly;
        # the last step's pointee the container's first member type.
        path_steps = []
        accessors = {}  # S1-B: a bound accessor's name -> the step (level) it reads

        def strip_parens(n):
            while n.get("kind") == "ParenExpr":
                n = n["inner"][0]
            return n
        member_writes, footprints, path_member_types = [], [], []  # E2
        member_reads, imported = [], {}  # S2
        if spec.get("path"):
            def record_spelled(t):
                # The complete RecordDecl a type spelling names: `struct TAG` by its tag; a typedef through its
                # desugared spelling (a typedef chain ends in `struct TAG`), or, for an anonymous struct, its
                # direct record type.
                def tagged(tag):
                    found = [d for d in ast["inner"] if d.get("kind") == "RecordDecl" and d.get("tagUsed") == "struct"
                             and d.get("name") == tag and d.get("completeDefinition")]
                    return found[0] if len(found) == 1 else None
                if t.startswith("struct "):
                    return tagged(t[7:])
                # C11 admits a repeated typedef of the same type: every declaration must spell the same type.
                tds = [d for d in ast["inner"] if d.get("kind") == "TypedefDecl" and d.get("name") == t]
                spellings = {d["type"].get("desugaredQualType", d["type"]["qualType"]) for d in tds}
                if not tds or len(spellings) != 1:
                    return None
                spelled = next(iter(spellings))
                if spelled.startswith("struct ") and tagged(spelled[7:]) is not None:
                    return tagged(spelled[7:])
                ids = {c["decl"]["id"] for d in tds for c in d.get("inner", []) if c.get("kind") == "RecordType"}
                found = [d for d in ast["inner"] if d.get("kind") == "RecordDecl" and d.get("id") in ids and
                         d.get("completeDefinition")]
                return found[0] if len(found) == 1 else None

            def named(name):
                if any(d.get("kind") == "TypedefDecl" and d.get("name") == name for d in ast["inner"]):
                    return name
                return "struct " + name
            root_type = qual(params[0])
            need(root_type.endswith(" *") and "volatile" not in root_type and "const" not in root_type,
                 "access path root is not an unqualified record pointer")
            current = record_spelled(root_type[:-2])
            level_types = [root_type[:-2]]

            def packed(rec):
                return any(a.get("kind") in ("PackedAttr", "MaxFieldAlignmentAttr") for a in rec.get("inner", []))

            def embedded(rec, name):
                # E2: an embedded (non-pointer, non-array) struct member of a complete, unpacked struct.
                if rec is None or rec.get("tagUsed") != "struct" or packed(rec):
                    return None, None
                fs = [f for f in rec.get("inner", []) if f.get("kind") == "FieldDecl" and f.get("name") == name]
                if len(fs) != 1 or fs[0].get("isBitfield"):
                    return None, None
                t = fs[0]["type"]["qualType"]
                if "*" in t or "[" in t or "const" in t or "volatile" in t:
                    return None, None
                inner = record_spelled(t)
                return (fs[0], inner) if inner is not None and inner.get("tagUsed") == "struct" else (None, None)

            def along(rec, names):
                # The embedded members `names` from `rec`: their ids and the record holding the last name's members.
                ids = []
                for name in names:
                    f, rec = embedded(rec, name)
                    need(f is not None, "access path member differs from its declaration")
                    ids.append(f["id"])
                return ids, rec
            def bind_accessor(acc_name, f, rec, target, member, embedded):
                # S1-B: the step may be read through a bound accessor: a function of this unit whose body is
                # exactly `return (T *)p->member;`, p its only parameter (a pointer to this level's record,
                # possibly const), T the designation. Bound here from the source, never assumed.
                acc_defs = [acc_d for acc_d in ast.get("inner", []) if acc_d.get("kind") == "FunctionDecl" and
                        acc_d.get("name") == acc_name and
                        any(c.get("kind") == "CompoundStmt" for c in acc_d.get("inner", []))]
                need(len(acc_defs) == 1, "the accessor %s has no single definition in the unit" % acc_name)
                acc_d = acc_defs[0]
                acc_parms = [c for c in acc_d.get("inner", []) if c.get("kind") == "ParmVarDecl"]
                acc_body = [c for c in acc_d.get("inner", []) if c.get("kind") == "CompoundStmt"][0]
                acc_pt = acc_parms[0]["type"]["qualType"] if len(acc_parms) == 1 else ""
                acc_base_t = acc_pt[:-2].replace("const ", "", 1) if acc_pt.endswith(" *") else ""
                acc_ret = acc_body.get("inner", [])
                acc_r = strip_parens(acc_ret[0]["inner"][0]) if len(acc_ret) == 1 and acc_ret[0].get("kind") == "ReturnStmt" and \
                    acc_ret[0].get("inner") else {}
                acc_load = acc_r["inner"][0] if acc_r.get("kind") == "CStyleCastExpr" and acc_r.get("castKind") == "BitCast" and \
                    len(acc_r.get("inner", [])) == 1 else {}
                acc_mem = strip_parens(acc_load["inner"][0]) if acc_load.get("kind") == "ImplicitCastExpr" and \
                    acc_load.get("castKind") == "LValueToRValue" else {}
                acc_arg = strip_parens(acc_mem["inner"][0]) if acc_mem.get("kind") == "MemberExpr" and acc_mem.get("isArrow") and \
                    acc_mem.get("referencedMemberDecl") == f["id"] and not embedded else {}
                acc_ref = strip_parens(acc_arg["inner"][0]) if acc_arg.get("kind") == "ImplicitCastExpr" and \
                    acc_arg.get("castKind") == "LValueToRValue" else {}
                need(len(acc_parms) == 1 and record_spelled(acc_base_t) is not None and
                     record_spelled(acc_base_t).get("id") == (rec or {}).get("id") and
                     bool(acc_r) and qual(acc_r) == target + " *" and
                     acc_d.get("type", {}).get("qualType", "").startswith(target + " *(") and
                     acc_ref.get("kind") == "DeclRefExpr" and
                     acc_ref.get("referencedDecl", {}).get("id") == acc_parms[0].get("id"),
                     "the accessor %s is not exactly the load of %s cast to %s *" % (
                         acc_name, member, target))

            root_record = current  # S1-C: formal 0's record
            for step in spec["path"]["steps"]:
                within_ids, current = along(current, step.get("within", []))
                need(current is not None and current.get("tagUsed") == "struct" and not packed(current),
                     "access path member differs from its declaration")
                fields = {f.get("name"): f for f in (current or {}).get("inner", []) if f.get("kind") == "FieldDecl"}
                f = fields.get(step["member"])
                t = f["type"]["qualType"] if f else ""
                need(f is not None and t.endswith(" *") and "volatile" not in t and not f.get("isBitfield") and
                     not t.endswith("* const") and "(*)" not in t,
                     "access path member differs from its declaration")
                pointee = t[:-2]
                if "designates" in step:
                    need(pointee == "void", "an explicit designation applies to a void * member only")
                    target = named(step["designates"])
                else:
                    need(pointee != "void", "a void * path member needs an explicit designation")
                    target = pointee
                need("const" not in target and record_spelled(target) is not None,
                     "access path step does not designate a complete record")
                if "accessor" in step:
                    bind_accessor(step["accessor"], f, current, target, step["member"], bool(within_ids))
                    accessors[step["accessor"]] = len(path_steps)
                path_steps.append((f["id"], target, "designates" in step, tuple(within_ids)))
                path_member_types.append(t)
                level_types.append(target)
                current = record_spelled(target)
            # E2: each declared member write: an integer member (never a bit-field, qualified, union or packed
            # member) of the path object at its level, its configured byte range disjoint from that object's path
            # member's. Offsets are the configured compilation's (`__builtin_offsetof`), sizes its `sizeof`.
            for x in spec.get("accesses", []):
                level = x["level"]
                rec = record_spelled(level_types[level])
                ids, rec = along(rec, x.get("within", []))
                fs = [f for f in (rec or {}).get("inner", []) if f.get("kind") == "FieldDecl" and
                      f.get("name") == x["member"]]
                plain = fs[0]["type"].get("desugaredQualType", fs[0]["type"]["qualType"]) if fs else ""
                need(rec is not None and rec.get("tagUsed") == "struct" and not packed(rec) and len(fs) == 1 and
                     not fs[0].get("isBitfield") and "const" not in fs[0]["type"]["qualType"] and
                     "volatile" not in fs[0]["type"]["qualType"] and
                     (plain in INTEGER_TYPES or (x["access"] == "read" and plain.startswith("enum "))),
                     "member access differs from its declaration")
                if x["access"] == "read":  # S2: a read changes no storage: no disjointness to check
                    member_reads.append((level, tuple(ids), fs[0]["id"]))
                    continue
                need(offsets is not None, "member access layout unavailable")
                step = spec["path"]["steps"][level]
                written = ".".join([*x.get("within", []), x["member"]])
                held = ".".join([*step.get("within", []), step["member"]])
                at = offsets(level_types[level], [written, held])
                width = sizes(fs[0]["type"]["qualType"])
                held_width = sizes(path_member_types[level])
                need(at[written] + width <= at[held] or at[held] + held_width <= at[written],
                     "a member write overlaps the access path's storage")
                member_writes.append((level, tuple(ids), fs[0]["id"]))
                footprints.append(dict(level=level, member=written, offset=at[written], size=width,
                                       path_member=held, path_offset=at[held], path_size=held_width))
            # S2: imported read-only calls `int f(T *)` (or `const T *`) of the path object at the declared level,
            # declared in this unit; a trusted contract (premise C), not verified.
            for x in spec.get("imports", []):
                t = level_types[x["argument"]]
                decls = [d for d in ast["inner"] if d.get("kind") == "FunctionDecl" and d.get("name") == x["function"]]
                need(decls and all(qual(d) in ("int (%s *)" % t, "int (const %s *)" % t) for d in decls),
                     "imported call differs from its declaration")
                imported[x["function"]] = x["argument"]
            if condition is not None:
                # S1-C: the condition's member: a `void *` member of formal 0's record (never embedded), designating a
                # complete record, read through its bound accessor (the same rule as a path step's), the tested value
                # of exactly that pointer type. A non-null condition is the path's first step (P1 premises it, so it
                # adds no premise); a null one never is (P1 would contradict it).
                c_fields = [f for f in (root_record or {}).get("inner", []) if f.get("kind") == "FieldDecl" and
                            f.get("name") == condition["member"]]
                c_field = c_fields[0] if len(c_fields) == 1 else None
                need(c_field is not None and c_field["type"]["qualType"] == "void *" and
                     not c_field.get("isBitfield") and not packed(root_record),
                     "the condition member differs from its declaration")
                c_target = named(condition["designates"])
                need("const" not in c_target and record_spelled(c_target) is not None,
                     "the condition does not designate a complete record")
                bind_accessor(condition["accessor"], c_field, root_record, c_target, condition["member"], False)
                need(qual(condition_var) == c_target + " *", "the condition value's type differs from its designation")
                first_step = spec["path"]["steps"][0]
                if condition["null"]:
                    need(path_steps[0][0] != c_field["id"], "a null condition contradicts the path's first-step premise")
                else:
                    need(path_steps[0][0] == c_field["id"] and first_step.get("designates") == condition["designates"]
                         and first_step.get("accessor") == condition["accessor"] and not first_step.get("within"),
                         "a non-null condition is not the path's first step")
            need(first[1] == spec["first_member"] and first[2] == 0 and
                 path_steps[-1][1] == by_name[spec["first_member"]]["type"]["qualType"],
                 "formal is not the container's first member at offset 0")
        elif direct:
            # E2d: the formal designates the container record itself: `T *`, or `const T *` for a shared loan only;
            # const premises nothing (no ownership, deep immutability or non-interference is inferred from it).
            need(qual(params[0]) in (type_name + " *", "const " + type_name + " *"),
                 "direct receiver is not a pointer to the container record")
            need(not qual(params[0]).startswith("const ") or spec["mode"] == "shared",
                 "a const direct receiver admits only a shared loan")
        else:
            need(first[1] == spec["first_member"] and first[2] == 0 and
                 qual(params[0]) == by_name[spec["first_member"]]["type"]["qualType"] + " *",
                 "formal is not the container's first member at offset 0")
        index = {fid: i for i, fid in enumerate(modeled)}
        need(all(by_name[spec[k]]["id"] in index for k in ("descriptor", "owned", "extent")),
             "consumed-record member is not modeled")
        need(members[index[by_name[spec["descriptor"]]["id"]]][0] == "desc" and
             qual(by_name[spec["extent"]]) == "size_t", "consumed-record member kinds differ from contract")
        receiver = params[0]["id"]
        predicate = spec.get("predicate")
        atoms = []
        if "predicate" in spec:
            # Recover every operand before path enumeration, including skipped reads.
            def require(ok):
                if not ok:
                    raise ValueError("invalid scalar field predicate")

            def cast(n, kind, t):
                require(n["kind"] == "ImplicitCastExpr" and n["castKind"] == kind and qual(n) == t)
                return child(n)

            def root(n):
                d = cast(n, "LValueToRValue", qual(params[0]))
                require(d["kind"] == "DeclRefExpr" and d["referencedDecl"]["id"] == receiver)

            def atom(n):
                if qual(n) == qual(params[0]):
                    root(n)
                    require(not atoms and conjunction)
                    return "live"
                op = n.get("opcode")
                comparison = op in ("==", "!=")
                zero = comparison and n["inner"][1]["kind"] == "IntegerLiteral"
                tag = comparison and not zero
                if zero:
                    require(n["kind"] == "BinaryOperator" and qual(n) == "int")
                    n, literal = n["inner"]
                    require(qual(literal) == "int" and literal["value"] == "0")
                elif tag:
                    require(n["kind"] == "BinaryOperator" and qual(n) == "int")
                    lhs, rhs = n["inner"]
                    n = cast(lhs, "IntegralCast", "unsigned int")
                    k = cast(rhs, "IntegralCast", "unsigned int")
                    require(k["kind"] == "DeclRefExpr" and qual(k) == "int")
                elif op == "!":
                    require(n["kind"] == "UnaryOperator" and qual(n) == "int")
                    n = child(n)
                m = cast(n, "LValueToRValue", qual(n))
                require(m["kind"] == "MemberExpr" and m["isArrow"])
                root(child(m))
                f = by_name[m["name"]]
                require(f["id"] == m["referencedMemberDecl"] and qual(n) == qual(f) and
                        qual(m) == "const " + qual(f) and sizes(qual(f)) == 4)
                off, = [x[2] for x in every if x[0] == f["id"]]
                require(off % 4 == 0 and 0 <= off <= sizes(type_name) - 4)
                field = f'{m["name"]}@{off}'
                if not tag:
                    require(qual(f) == "int")
                    if zero:
                        return ("eq0:" if op == "==" else "ne0:") + field
                    return ("zero:" if op == "!" else "nz:") + field
                td, = [x for x in ast["inner"] if x.get("id") == f["type"]["typeAliasDeclId"]]
                et, = [x for x in td["inner"] if x["kind"] == "EnumType"]
                ed, = [x for x in ast["inner"] if x.get("id") == et["decl"]["id"]]
                names = [x for x in ed["inner"] if x["kind"] == "EnumConstantDecl"]
                require(ed["kind"] == "EnumDecl" and "fixedUnderlyingType" not in ed and
                        all(qual(x) == "int" and all(c["kind"] == "FullComment" for c in x.get("inner", []))
                            for x in names) and all(x["kind"] in ("EnumConstantDecl", "FullComment") for x in ed["inner"]))
                index_, = [j for j, x in enumerate(names) if x["id"] == k["referencedDecl"]["id"]]
                return ("eq:" if op == "==" else "ne:") + field + ":" + names[index_]["name"] + "=" + str(index_)

            require(direct and len(params) == 1 and qual(params[0]) == "const " + type_name + " *" and
                    spec.get("mode") == "shared" and spec.get("result") == "scalar" and sizes("int") == 4 and
                    child(body)["kind"] == "ReturnStmt")
            expr = child(child(body))
            operator = expr.get("opcode")
            require(operator in ("&&", "||"))
            conjunction = operator == "&&"
            tail = []
            while expr["kind"] == "BinaryOperator" and expr["opcode"] == operator:
                require(qual(expr) == "int" and len(tail) < 3)
                expr, rhs_ = expr["inner"]
                tail.append(rhs_)
            for operand_ in [expr, *reversed(tail)]:
                atoms.append((atom(operand_), operand_))
            require(len(atoms) >= 2 and predicate == ("all" if conjunction else "any") +
                    "".join("," + x for x, _ in atoms))
        guarded = bool(atoms and atoms[0][0] == "live")

        def receiver_uses(n):
            here = n.get("kind") == "DeclRefExpr" and n.get("referencedDecl", {}).get("id") == receiver
            return int(here) + sum(receiver_uses(c) for c in n.get("inner", []))
        # L3c: the receiver's premised interface. Its base (the first member's type) is one complete struct
        # of function pointers only; the contract binds every one of its members, by name, to a provider id.
        # The table is the base's whole extent (at offset 0); each slot's offset is the configured one.
        interface = None
        if spec.get("interface"):
            need(offsets is not None, "interface layout unavailable")
            base_type = by_name[spec["first_member"]]["type"]
            plain = base_type.get("desugaredQualType", base_type["qualType"])
            need(plain.startswith("struct ") and "*" not in plain, "interface base is not a struct")
            bases = [d for d in ast["inner"] if d.get("kind") == "RecordDecl" and d.get("tagUsed") == "struct" and
                     d.get("name") == plain[len("struct "):] and d.get("completeDefinition")]
            need(len(bases) == 1, "interface base is not uniquely declared")
            base_fields = [f for f in bases[0].get("inner", []) if f.get("kind") != "FullComment"]
            need(base_fields and all(f.get("kind") == "FieldDecl" and f.get("name") and not f.get("isBitfield") and
                                     "(*)(" in f["type"].get("desugaredQualType", f["type"]["qualType"])
                                     for f in base_fields) and
                 {f["name"] for f in base_fields} == set(spec["interface"]["slots"]),
                 "interface slots differ from the base's function-pointer members")
            where = offsets(type_name, [spec["first_member"] + "." + f["name"] for f in base_fields])
            interface = dict(
                table=sizes(base_type["qualType"]),
                slots={f["id"]: (f["name"], where[spec["first_member"] + "." + f["name"]],
                                 spec["interface"]["slots"][f["name"]]) for f in base_fields})

        path_locals = {}  # L3d: a single-assignment local naming a path prefix's value -> its level

        def path_level(x):
            # The access-path level an expression's value designates (lowering's pathLevel): a load of the
            # formal (0) or of a path local, a load of the next step's member through an arrow, or, for an
            # explicitly designated `void *` member, its implicit conversion to the designated pointer.
            while x.get("kind") == "ParenExpr":
                x = x["inner"][0]
            if x.get("kind") == "CallExpr" and len(x.get("inner", [])) == 2:
                # S1-B: a call of a bound accessor of step k on the level-k value: the level-(k+1) value
                callee_ = strip(x["inner"][0], "FunctionToPointerDecay")
                name_ = callee_.get("referencedDecl", {}).get("name") if callee_.get("kind") == "DeclRefExpr" and \
                    callee_.get("referencedDecl", {}).get("kind") == "FunctionDecl" else None
                k = accessors.get(name_)
                if k is not None:
                    a_ = strip_parens(x["inner"][1])
                    if a_.get("kind") == "ImplicitCastExpr" and a_.get("castKind") == "NoOp":  # T * to const T *
                        a_ = strip_parens(a_["inner"][0])
                    return k + 1 if path_level(a_) == k else None
                return None
            if x.get("kind") != "ImplicitCastExpr" or len(x.get("inner", [])) != 1:
                return None
            sub = x["inner"][0]
            while sub.get("kind") == "ParenExpr":
                sub = sub["inner"][0]
            if x.get("castKind") == "BitCast":
                if sub.get("kind") != "ImplicitCastExpr" or sub.get("castKind") != "LValueToRValue":
                    return None
                k = step_level(sub["inner"][0])
                if k is None or not path_steps[k][2] or qual(x) != path_steps[k][1] + " *":
                    return None
                return k + 1
            if x.get("castKind") != "LValueToRValue":
                return None
            if sub.get("kind") == "DeclRefExpr":
                d = sub.get("referencedDecl", {}).get("id")
                return 0 if d == receiver else path_locals.get(d)
            if sub.get("kind") == "MemberExpr":
                k = step_level(sub)
                if k is None or path_steps[k][2]:
                    return None
                return k + 1
            return None

        def chain_base(m, within, member):
            # E2: the base object expression of `X->w1.w2…member` (an arrow into X, then dots through `within`).
            while m.get("kind") == "ParenExpr":
                m = m["inner"][0]
            if m.get("kind") != "MemberExpr" or m.get("referencedMemberDecl") != member:
                return None
            if not within:
                return m["inner"][0] if m.get("isArrow") else None
            if m.get("isArrow"):
                return None
            base = m["inner"][0]
            for i in reversed(range(len(within))):
                while base.get("kind") == "ParenExpr":
                    base = base["inner"][0]
                if base.get("kind") != "MemberExpr" or base.get("referencedMemberDecl") != within[i] or \
                        bool(base.get("isArrow")) != (i == 0):
                    return None
                base = base["inner"][0]
            return base

        def step_level(m):
            # The level k whose path member `m` reads through the path object at level k.
            for k, (member, _, _, within) in enumerate(path_steps):
                b = chain_base(m, within, member)
                if b is not None and path_level(b) == k:
                    return k
            return None

        def declared_write(lhs):
            # E2: `X->…member` for a declared write, X the path object at the declared level.
            for level, within, member in member_writes:
                b = chain_base(lhs, within, member)
                if b is not None and path_level(b) == level:
                    return True
            return False

        def declared_read(e):
            # S2: `X->…member` for a declared read, X the path object at the declared level.
            for level, within, member in member_reads:
                b = chain_base(e, within, member)
                if b is not None and path_level(b) == level:
                    return True
            return False

        def imported_call(e):
            # S2: a call of a declared import whose one argument is the declared path object (through a
            # qualification conversion to `const T *`).
            e = strip(e)
            if e.get("kind") != "CallExpr" or len(e.get("inner", [])) != 2:
                return False
            callee = strip(e["inner"][0], "FunctionToPointerDecay")
            name = callee.get("referencedDecl", {}).get("name")
            if callee.get("kind") != "DeclRefExpr" or callee["referencedDecl"].get("kind") != "FunctionDecl" or \
                    name not in imported:
                return False
            return path_level(strip(e["inner"][1], "NoOp")) == imported[name]

        def unmodelled_atom(e):
            e = strip(e, "LValueToRValue", "IntegralCast", "IntegralToBoolean")
            return declared_read(e) or imported_call(e)

        def constant_operand(e):
            e = strip(e, "IntegralCast", "LValueToRValue")
            if e.get("kind") == "UnaryOperator" and e.get("opcode") == "-":
                e = strip(child(e), "IntegralCast")
            return e.get("kind") == "IntegerLiteral" or (
                e.get("kind") == "DeclRefExpr" and e.get("referencedDecl", {}).get("kind") == "EnumConstantDecl")

        def unmodelled(e):
            # S2: a condition over declared reads and imported calls only (lowering's unmodelledCondition).
            if not (member_reads or imported):
                return False
            e = strip(e, "IntegralToBoolean")
            if e.get("kind") == "UnaryOperator" and e.get("opcode") == "!":
                return unmodelled(child(e))
            if e.get("kind") == "BinaryOperator" and e.get("opcode") in ("||", "&&"):
                return unmodelled(e["inner"][0]) and unmodelled(e["inner"][1])
            if e.get("kind") == "BinaryOperator" and e.get("opcode") in ("==", "!=", "<", "<=", ">", ">="):
                a, b = e["inner"]
                return (unmodelled_atom(a) and constant_operand(b)) or (constant_operand(a) and unmodelled_atom(b))
            return unmodelled_atom(e)

        def unmodelled_uses(n):
            # S2: the path reads of declared reads and imported calls (each one path read).
            here = int(declared_read(n) or imported_call(n))
            return here + sum(unmodelled_uses(c) for c in n.get("inner", []))

        def write_value(v):
            # E2: a write's value through its integer conversions: a literal (possibly negated) or a formal.
            v = strip(v, *WRITE_CASTS)
            if v.get("kind") == "UnaryOperator" and v.get("opcode") == "-":
                v = strip(child(v), *WRITE_CASTS)
            return v

        def write_value_ok(v):
            v = write_value(v)
            return v.get("kind") == "IntegerLiteral" or (
                v.get("kind") == "DeclRefExpr" and v.get("referencedDecl", {}).get("id") in value_formals)

        def writes(n):
            # E2: the declared member writes in `n` (each's object a path object: one path read).
            here = int(n.get("kind") == "BinaryOperator" and n.get("opcode") == "=" and declared_write(n["inner"][0]))
            return here + sum(writes(c) for c in n.get("inner", []))

        def recv_load(x):
            if path_steps:
                return path_level(x) == len(path_steps)
            return (x.get("kind") == "ImplicitCastExpr" and x.get("castKind") == "LValueToRValue" and
                    len(x.get("inner", [])) == 1 and x["inner"][0].get("kind") == "DeclRefExpr" and
                    x["inner"][0].get("referencedDecl", {}).get("id") == receiver)

        def dispatch_call(n):
            # `R->f(R, …)`: no direct callee; the callee the receiver formal's own slot `f`, read through an
            # arrow; the first argument the receiver formal. Returns the slot's (name, offset, provider).
            if n.get("kind") != "CallExpr" or len(n.get("inner", [])) < 2:
                return None
            callee = n["inner"][0]
            m = callee["inner"][0] if (callee.get("kind") == "ImplicitCastExpr" and
                                       callee.get("castKind") == "LValueToRValue" and
                                       len(callee.get("inner", [])) == 1) else {}
            if m.get("kind") != "MemberExpr" or not m.get("isArrow") or not recv_load(m["inner"][0]) or \
                    not recv_load(n["inner"][1]):
                return None
            need(interface is not None and m.get("referencedMemberDecl") in interface["slots"],
                 "unsupported indirect call: the callee must be the receiver's own interface slot")
            return interface["slots"][m["referencedMemberDecl"]]

        calls_ = {x["function"]: x for x in spec.get("calls", [])}

        def direct_call(n):
            # M1: `g(x, …)`, g a declared direct callee (a function, by declaration), x the access path's value at
            # the declared level (the receiver at the path's length). Returns the callee's target id.
            if n.get("kind") != "CallExpr" or len(n.get("inner", [])) < 2 or not calls_:
                return None
            callee = strip(n["inner"][0], "FunctionToPointerDecay")
            ref_ = callee.get("referencedDecl", {})
            if callee.get("kind") != "DeclRefExpr" or ref_.get("kind") != "FunctionDecl" or ref_.get("name") not in calls_:
                return None
            c = calls_[ref_["name"]]
            at = path_level(n["inner"][1]) if path_steps else None
            need(at == c["argument"], "unsupported direct call: the first argument must be the access path's value at "
                                      "the declared level")
            return c["id"]

        def directs(n):
            return int(direct_call(n) is not None) + sum(directs(c) for c in n.get("inner", []))

        def dispatches(n):
            return int(dispatch_call(n) is not None) + sum(dispatches(c) for c in n.get("inner", []))
        if path_steps:
            # L3d: the path's locals, in declaration order (each a single-assignment local of the path type).
            def declare(n):
                if n.get("kind") == "DeclStmt" and len(n.get("inner", [])) == 1:
                    v = n["inner"][0]
                    if v.get("kind") == "VarDecl" and "init" in v and not v.get("storageClass"):
                        k = path_level(v["inner"][0])
                        if k is not None and k > 0:
                            want = (by_name[spec["first_member"]]["type"]["qualType"] if k == len(path_steps)
                                    else path_steps[k - 1][1]) + " *"
                            need(qual(v) == want, "an access-path local's type differs from the path's")
                            path_locals[v["id"]] = k
                for c in n.get("inner", []):
                    declare(c)
            declare(body)

            def path_refs(n):
                here = n.get("kind") == "DeclRefExpr" and n.get("referencedDecl", {}).get("id") in \
                    {receiver, *path_locals}
                return int(here) + sum(path_refs(c) for c in n.get("inner", []))

            def tests(n):
                if n.get("kind") == "IfStmt":
                    t = strip(n["inner"][0])
                    t = strip(child(t)) if t.get("kind") == "UnaryOperator" and t.get("opcode") == "!" else t
                    here = int(recv_load(t) or recv_load(n["inner"][0]) or
                               (n["inner"][0].get("kind") == "UnaryOperator" and n["inner"][0].get("opcode") == "!"
                                and recv_load(child(n["inner"][0]))))
                    return here + sum(tests(c) for c in n["inner"][1:])
                return sum(tests(c) for c in n.get("inner", []))
            dispatch_uses = 2 * dispatches(body)
            # Every read of the path is one of: a path local's initializer, a null test of the receiver, or a
            # dispatch's slot read or first argument. No write, address, cast or other use of any path object.
            need(path_refs(body) == len(path_locals) + tests(body) + dispatch_uses + writes(body) +
                 unmodelled_uses(body) + directs(body),
                 "access path used other than by its admitted reads")
            dispatch_uses = receiver_uses(body)
        elif direct:
            # DC1: every use of a direct receiver is the base of an arrow member access (a read, or a store into a
            # member the operation list admits): no cast, address, store, return, comparison or argument use.
            def arrow_uses(n):
                here = 0
                if n.get("kind") == "MemberExpr" and n.get("isArrow"):
                    b = n["inner"][0]
                    if b.get("kind") == "ImplicitCastExpr" and b.get("castKind") == "LValueToRValue":
                        b = b["inner"][0]
                    here = int(b.get("kind") == "DeclRefExpr" and b.get("referencedDecl", {}).get("id") == receiver)
                return here + sum(arrow_uses(c) for c in n.get("inner", []))
            need(receiver_uses(body) == arrow_uses(body) + int(guarded), "direct receiver used other than by member access")
            dispatch_uses = 0
        else:
            dispatch_uses = 2 * dispatches(body)
            # A borrowed receiver may also be left unused, or only discarded by a void cast; each dispatch
            # through it uses it twice (its slot read and its first argument).
            need(receiver_uses(body) - dispatch_uses == 1 or (borrowing and receiver_uses(body) == dispatch_uses),
                 "receiver formal used other than by its downcast")

        def discarded_uses(n):
            if n.get("kind") == "CStyleCastExpr" and n.get("castKind") == "ToVoid":
                # S1-A: `(void)g(…)` discards a call's result, not the receiver: its arguments are no discard
                if strip(child(n)).get("kind") == "CallExpr":
                    return sum(discarded_uses(c) for c in n.get("inner", []))
                return receiver_uses(n)
            return sum(discarded_uses(c) for c in n.get("inner", []))
        # An unnamed borrowed receiver: the body never downcasts it, so the premised child
        # state is chosen at entry (as the graph side does), not at the downcast.
        unnamed = borrowing and not direct and receiver_uses(body) == discarded_uses(body) + dispatch_uses
        if provider_inputs:
            # A declared formal may only be discarded by a void cast.
            def uses_of(n, decl):
                here = n.get("kind") == "DeclRefExpr" and n.get("referencedDecl", {}).get("id") == decl
                return int(here) + sum(uses_of(c, decl) for c in n.get("inner", []))

            def discards_of(n, decl):
                if n.get("kind") == "CStyleCastExpr" and n.get("castKind") == "ToVoid":
                    # S1-A: `(void)g(…)` discards a call's result: its arguments are no discard (counted as call
                    # arguments by dispatch_sources)
                    if strip(child(n)).get("kind") == "CallExpr":
                        return sum(discards_of(c, decl) for c in n.get("inner", []))
                    return uses_of(n, decl)
                return sum(discards_of(c, decl) for c in n.get("inner", []))
            # M2c: a `size` formal's uses are scalar operands (checked where they occur); a byte source
            # stays discard-only, except (M5) as the source operand of a copy when its region is declared.
            regions = {params[x["parameter"]]["id"] for x in spec.get("inputs", []) if "region" in x}

            def copy_sources(n, decl):
                if n.get("kind") == "CallExpr" and copy_call(n):
                    source_ = strip(n["inner"][2], "BitCast", "LValueToRValue", "NoOp")
                    here = int(decl in regions and source_.get("kind") == "DeclRefExpr" and
                               source_.get("referencedDecl", {}).get("id") == decl)
                    return here + sum(copy_sources(c, decl) for i, c in enumerate(n.get("inner", [])) if i != 2)
                return sum(copy_sources(c, decl) for c in n.get("inner", []))

            def dispatch_sources(n, decl):
                # L3c: a byte-source formal passed, unchanged, as a dispatch argument (M1: or a direct call's).
                if dispatch_call(n) is not None or direct_call(n) is not None:
                    return sum(int(strip(a, "LValueToRValue").get("kind") == "DeclRefExpr" and
                                   strip(a, "LValueToRValue").get("referencedDecl", {}).get("id") == decl)
                               for a in n["inner"][2:])
                return sum(dispatch_sources(c, decl) for c in n.get("inner", []))
            need(all(uses_of(body, d) == discards_of(body, d) + copy_sources(body, d) + dispatch_sources(body, d)
                     for d, kind in provider_inputs.items() if kind != "size"),
                 "provider formal outside its admitted use")
        if value_formals:
            # E2: a value formal is used only as the value of declared member writes.
            def value_uses(n, decl):
                here = n.get("kind") == "DeclRefExpr" and n.get("referencedDecl", {}).get("id") == decl
                return int(here) + sum(value_uses(c, decl) for c in n.get("inner", []))

            def write_values(n, decl):
                if n.get("kind") == "BinaryOperator" and n.get("opcode") == "=" and declared_write(n["inner"][0]):
                    v = write_value(n["inner"][1])
                    return int(v.get("kind") == "DeclRefExpr" and v.get("referencedDecl", {}).get("id") == decl)
                return sum(write_values(c, decl) for c in n.get("inner", []))
            need(all(value_uses(body, d) == write_values(body, d) for d in value_formals),
                 "provider formal outside its admitted use")
        entry = dict(spec=spec, type_name=type_name, row=row, members=members, modeled=modeled,
                     descriptor=index[by_name[spec["descriptor"]]["id"]], owned=index[by_name[spec["owned"]]["id"]],
                     extent=index[by_name[spec["extent"]]["id"]], receiver=receiver, size=sizes(type_name),
                     unnamed=unnamed, direct=direct, guarded=guarded, atoms=atoms, const_receiver=direct and qual(params[0]).startswith("const "),
                     inputs=provider_inputs, scalar=spec.get("result") == "scalar",
                     interface=interface, path=bool(path_steps), path_level=path_level, path_locals=path_locals,
                     declared_write=declared_write if path_steps else None, write_value_ok=write_value_ok
                     if path_steps else None, footprints=footprints, unmodelled=unmodelled if path_steps else None,
                     reads=member_reads, imports=sorted(imported))
        # Symbolic scalar entry values (M2b): each a declared, modeled size_t member, by ordinal.
        entry["scalar_members"] = []
        entry["size_inputs"] = {x["parameter"]: params[x["parameter"]]["id"] for x in spec.get("inputs", [])
                                if x["kind"] == "size"}
        if spec.get("scalars"):
            need(all(m in by_name and by_name[m]["id"] in index and qual(by_name[m]) == "size_t"
                     for m in spec["scalars"]), "entry scalar member differs from its contract")
            entry["scalar_members"] = [index[by_name[m]["id"]] for m in spec["scalars"]]
            entry["relation_rows"] = [
                ["entry_relation", "le", str(index[by_name[r["le"][0]]["id"]]), str(index[by_name[r["le"][1]]["id"]])]
                if "if_positive" not in r else
                ["entry_relation", "le_if_positive", str(index[by_name[r["if_positive"]]["id"]]),
                 str(index[by_name[r["le"][0]]["id"]]), str(index[by_name[r["le"][1]]["id"]])]
                for r in spec.get("relations", [])]
            # M4: exit relations over declared scalars, and the initialized-prefix member.
            entry["exit_rows"] = [
                ["exit_relation", "le", str(index[by_name[r["le"][0]]["id"]]), str(index[by_name[r["le"][1]]["id"]])]
                if "if_positive" not in r else
                ["exit_relation", "le_if_positive", str(index[by_name[r["if_positive"]]["id"]]),
                 str(index[by_name[r["le"][0]]["id"]]), str(index[by_name[r["le"][1]]["id"]])]
                for r in spec.get("exit_relations", [])]
            entry["initialized_rows"] = ([["entry_initialized", str(index[by_name[spec["initialized"]]["id"]])]]
                                        if "initialized" in spec else [])
        entry["arith"] = bool(entry["scalar_members"]) or bool(entry["size_inputs"])
        formals = []
    elif factory:
        # Exported-record construction: one descriptor formal, discarded formals, one
        # converted input, and the container whose first member the result designates.
        spec = caller["parameter"]
        need(containers is not None and sizes is not None and
             set(spec) == {"allocator", "discarded", "input", "container", "first_member", "alignment", "descriptor",
                           "owned", "extent"} and
             sorted([spec["allocator"], *spec["discarded"], *([spec["input"]] if spec["input"] >= 0 else [])]) ==
             list(range(len(params))) and qual(params[spec["allocator"]]) == descriptor_pointer,
             "factory declaration differs from its exported-record contract")
        named = [d for d in ast["inner"] if d.get("kind") == "TypedefDecl" and d.get("name") == spec["container"]]
        tagged = [d for d in ast["inner"] if d.get("kind") == "RecordDecl" and d.get("tagUsed") == "struct" and
                  d.get("name") == spec["container"] and d.get("completeDefinition")]
        need(len(named) + len(tagged) == 1, "exported container is not uniquely declared")
        if named:
            target, = [c for c in named[0].get("inner", []) if c["kind"] == "RecordType"]
            record_id, type_name = target["decl"]["id"], spec["container"]
        else:
            record_id, type_name = tagged[0]["id"], "struct " + spec["container"]
        record, = [d for d in ast["inner"] if d.get("kind") == "RecordDecl" and d.get("id") == record_id and
                   d.get("completeDefinition") and d.get("tagUsed") == "struct"]
        by_name = {f["name"]: f for f in record.get("inner", []) if f.get("kind") == "FieldDecl"}
        need(all(spec[k] in by_name for k in ("first_member", "descriptor", "owned", "extent")),
             "exported-record member is not declared")
        row, members, modeled, every = containers(record, type_name, (descriptor_pointer,),
                                                  {by_name[spec["owned"]]["id"]}, ast)
        first = every[0]
        need(first[1] == spec["first_member"] and first[2] == 0 and
             qual(fn).startswith(by_name[spec["first_member"]]["type"]["qualType"] + " *("),
             "result is not the container's first member at offset 0")
        index = {fid: i for i, fid in enumerate(modeled)}
        need(all(by_name[spec[k]]["id"] in index for k in ("descriptor", "owned", "extent")),
             "exported-record member is not modeled")
        need(members[index[by_name[spec["descriptor"]]["id"]]][0] == "desc" and
             qual(by_name[spec["extent"]]) == "size_t", "exported-record member kinds differ from contract")

        def uses(n, decl):
            here = n.get("kind") == "DeclRefExpr" and n.get("referencedDecl", {}).get("id") == decl
            return int(here) + sum(uses(c, decl) for c in n.get("inner", []))
        for d in spec["discarded"]:
            need(uses(body, params[d]["id"]) == 1, "discarded formal used other than by its discard")
        if spec["input"] >= 0:
            need(uses(body, params[spec["input"]]["id"]) == 1 and qual(params[spec["input"]]).endswith("*"),
                 "converted input used other than by its one conversion")
        # The descriptor queries: pure int predicates over their descriptor formal.
        queries = {}
        for qrow in (r for r in declarations if r.get("effect") == "descriptor_query"):
            qdefs = [d for d in ast["inner"] if d.get("kind") == "FunctionDecl" and d.get("name") == qrow["function"] and
                     any(c["kind"] == "CompoundStmt" for c in d.get("inner", []))]
            need(len(qdefs) == 1 and qrow["parameter"] == {"descriptor": 0}, "descriptor query is not defined once")
            qfn = qdefs[0]
            qparams = [c for c in qfn["inner"] if c["kind"] == "ParmVarDecl"]
            qbody, = [c for c in qfn["inner"] if c["kind"] == "CompoundStmt"]
            need(len(qparams) == 1 and qual(qfn).startswith("int (") and
                 qual(qparams[0]).replace("const ", "") == descriptor_pointer and
                 len(qbody.get("inner", [])) == 1 and qbody["inner"][0]["kind"] == "ReturnStmt",
                 "descriptor query is not a single returned predicate")

            def pure(n):
                k = n["kind"]
                if k == "DeclRefExpr":
                    return n["referencedDecl"]["id"] == qparams[0]["id"]
                if k == "MemberExpr":
                    return n.get("isArrow") and pure(child(n))
                if k == "BinaryOperator":
                    return n["opcode"] in ("&&", "||") and all(pure(c) for c in n["inner"])
                if k == "UnaryOperator":
                    return n["opcode"] == "!" and pure(child(n))
                if k in ("ImplicitCastExpr", "ParenExpr"):
                    return n.get("castKind") in (None, "LValueToRValue", "PointerToBoolean", "NoOp",
                                                 "IntegralToBoolean", "IntegralCast", "FunctionToPointerDecay") and \
                        pure(child(n))
                return False
            need(pure(child(qbody["inner"][0])), "descriptor query is not a pure predicate of its formal")
            queries[qfn["id"]] = qrow["function"]
            for d in ast["inner"]:
                if d.get("kind") == "FunctionDecl" and d.get("name") == qrow["function"]:
                    queries[d["id"]] = qrow["function"]
        entry = dict(spec=spec, type_name=type_name, row=row, members=members, modeled=modeled,
                     descriptor=index[by_name[spec["descriptor"]]["id"]], owned=index[by_name[spec["owned"]]["id"]],
                     extent=index[by_name[spec["extent"]]["id"]], size=sizes(type_name), first=first[0],
                     input=params[spec["input"]]["id"] if spec["input"] >= 0 else None,
                     discarded={params[d]["id"] for d in spec["discarded"]}, queries=queries)
        formals = [params[spec["allocator"]]["id"]]
    else:
        ordinals = [p["allocator"] for p in caller["parameter"]]
        need(sorted(ordinals) == list(range(len(params))) and
             all(qual(p) == descriptor_pointer for p in params) and qual(fn).startswith("int ("),
             "caller formals are not exactly the declared descriptors")
        formals = [params[i]["id"] for i in ordinals]

    class MoreChoices(Exception):
        pass

    def literal_size(n):
        n = strip(n, "IntegralCast")
        if n["kind"] == "UnaryExprOrTypeTraitExpr":
            # sizeof(T): the value comes from a separate compilation (sizes), never the lowerer.
            need(n.get("name") == "sizeof" and "argType" in n and "inner" not in n and sizes is not None,
                 "expected sizeof with a type operand")
            value = sizes(n["argType"]["qualType"])
            need(0 < value < 2**31, "expected positive literal size")
            confirmed[n["argType"]["qualType"]] = value
            return value
        need(n["kind"] == "IntegerLiteral" and 0 < int(n["value"]) < 2**31, "expected positive literal size")
        return int(n["value"])

    def call_target(n):
        need(n["kind"] == "CallExpr", "expected direct call")
        return ref(n["inner"][0])

    typed_tags = set()  # struct types accessed through acquired pointers
    if borrowing:
        # The lent record is bound by the contract whether or not the body names it: its
        # configured layout is checked against the container's declaration in every case.
        typed_tags.add(entry["type_name"])
    downcasts = set()   # the provider's record variable, on every path

    # Owned members: assigned an acquisition result or a local object pointer.
    body_locals = set()
    owned_fields = set()

    def scan(n):
        if n.get("kind") == "VarDecl":
            body_locals.add(n["id"])
        if n.get("kind") == "BinaryOperator" and n.get("opcode") == "=":
            dst, rhs = n["inner"]
            dst = strip(dst)
            if dst["kind"] == "MemberExpr" and dst.get("isArrow") and qual(dst).endswith("*") and \
                    "(" not in qual(dst) and qual(dst) != descriptor_pointer:
                value = strip(rhs, "BitCast", "LValueToRValue", "NoOp")
                if (value["kind"] == "CallExpr" and value["inner"] and
                        strip(value["inner"][0], "FunctionToPointerDecay").get("referencedDecl", {}).get("id") in acq_ids):
                    owned_fields.add(dst["referencedMemberDecl"])
                elif value["kind"] == "DeclRefExpr" and value["referencedDecl"].get("kind") == "VarDecl":
                    owned_fields.add(("local?", dst["referencedMemberDecl"], value["referencedDecl"]["id"]))
        for c in n.get("inner", []):
            scan(c)
    if provider or factory:
        owned_fields = {entry["modeled"][entry["owned"]]}
    else:
        scan(body)
        owned_fields = {f[1] if isinstance(f, tuple) else f for f in owned_fields
                        if not isinstance(f, tuple) or f[2] in body_locals}

    def layout(tag):
        if (provider or factory) and tag == entry["type_name"]:
            return entry["row"], entry["members"], None, entry["modeled"]
        row, members, record_id, fields = records(tag, (descriptor_pointer,))
        if any(f in owned_fields for f in fields):
            members = [("own", *m[1:]) if fields[i] in owned_fields and m[0] == "ptr" else m
                       for i, m in enumerate(members)]
            need(row[0] == "typed_record" and all(m[0] == "own" for i, m in enumerate(members)
                                                  if fields[i] in owned_fields), "unsupported owned member type")
            row = row[:5] + [f"{k}:{b}:{o}:{al}" for k, b, o, al in members]
        return row, members, record_id, fields

    def source_path(choices):
        descriptors = set(formals)  # declaration ids naming descriptor storage
        owners = set()
        live = {}
        events = []
        tags = {}      # owner declaration -> struct type of the pointee
        locals_ = {}   # int local -> event index of its defining load or test
        pointer_aliases = {}  # local descriptor pointer -> the descriptor operand it copies
        entry_child = []      # the provider's premised child state, once its record is named
        if provider and (entry.get("guarded") or entry["path"] and entry["spec"]["path"]["nullable"]):
            root_live = next(choices, None)  # L3d: the root's alternative (null or live), chosen at entry
            if root_live is None:
                raise MoreChoices()
            live[("receiver",)] = root_live
        elif provider and entry["path"]:
            live[("receiver",)] = True
        if provider and entry["unnamed"] and entry["spec"]["nullable"] and next(choices, None) is None:
            raise MoreChoices()  # the premised child state of an unnamed borrowed receiver
        if provider and entry.get("direct"):
            # DC1: the receiver formal is the premised entry record itself (the embedded route's downcast local):
            # it creates no resource; the premised child state is chosen at entry.
            r_ = entry["receiver"]
            owners.add(r_)
            tags[r_] = entry["type_name"]
            live[r_] = True
            token_ = ("child", r_, entry["owned"])
            owners.add(token_)
            if entry["spec"]["nullable"]:
                ok_ = next(choices, None)
                if ok_ is None:
                    raise MoreChoices()
            else:
                ok_ = True
            live[token_] = ok_
            entry_child.append(r_)
            downcasts.add(r_)

        def descriptor_ref(n):
            # A descriptor operand: a formal or &local, a local alias of one, or a
            # descriptor member read. A member read is an event whose token is bound
            # to the storage the graph's load claims (the engines check the claim).
            m = strip(n, "LValueToRValue", "NoOp")
            if m["kind"] == "MemberExpr" and m.get("isArrow"):
                owner, idx, members = member_of(m)
                need(members[idx][0] == "desc", "descriptor operand is not a descriptor member")
                events.append(("dload", owner, idx, line(m)))
                return ("field", len(events) - 1)
            if m["kind"] == "DeclRefExpr" and m["referencedDecl"]["id"] in pointer_aliases:
                return pointer_aliases[m["referencedDecl"]["id"]]
            return descriptor_operand(n)

        def member_of(n):
            n = strip(n)
            need(n["kind"] == "MemberExpr" and n.get("isArrow"), "unsupported member place")
            owner = ref(child(n))
            need(owner in owners and owner in tags, "member access through an untracked pointer")
            row, members, record_id, fields = layout(tags[owner])
            typed_tags.add(tags[owner])
            need(n["referencedMemberDecl"] in fields, "member of another record")
            return owner, fields.index(n["referencedMemberDecl"]), members

        def null_constant(n):
            n = strip(n, "NullToPointer", "BitCast", "NoOp")
            if n["kind"] == "CStyleCastExpr" and n.get("castKind") == "NullToPointer" and qual(n) == "void *":
                n = strip(child(n))
            return n["kind"] == "IntegerLiteral" and int(n["value"]) == 0

        def pointer_constant(n):
            # A null constant, a string literal or a file-scope object; never a tracked pointer.
            if null_constant(n):
                return False
            n = strip(n, "BitCast", "NoOp")
            if n.get("castKind") == "ArrayToPointerDecay":
                array = strip(child(n))
                if array["kind"] == "StringLiteral":
                    return True
                target = decls.get(ref(array))
            else:
                need(n["kind"] == "UnaryOperator" and n["opcode"] == "&", "unsupported pointer member operand")
                target = decls.get(ref(child(n)))
            need(target is not None and target["kind"] == "VarDecl", "pointer operand is not a file-scope object")
            return True

        def scalar(n):
            # An int local's defining expression: a member load or a member != NULL test.
            need(qual(n) == "int", "unsupported scalar type")
            n = strip(n)
            if n["kind"] == "BinaryOperator" and n["opcode"] == "!=":
                for load, other in (n["inner"], n["inner"][::-1]):
                    if load.get("castKind") == "LValueToRValue" and null_constant(other):
                        owner, idx, members = member_of(child(load))
                        need(members[idx][0] == "ptr", "pointer test of a non-pointer member")
                        events.append(("ptest", owner, idx, line(n)))
                        return len(events) - 1
                raise ValueError("unsupported comparison")
            need(n.get("castKind") == "LValueToRValue", "unsupported scalar initializer")
            owner, idx, members = member_of(child(n))
            need(members[idx][0] != "ptr", "integer load of a pointer member")
            events.append(("load", owner, idx, line(child(n))))
            return len(events) - 1

        def descriptor_operand(n):
            n = strip(n, "LValueToRValue")
            if n["kind"] == "UnaryOperator" and n["opcode"] == "&":
                d = ref(child(n))
                need(d in descriptors and d not in formals and qual(child(n)) == descriptor_type,
                     "descriptor operand is not a local descriptor")
                return d
            d = ref(n)
            need(d in formals, "descriptor operand is not a declared formal")
            return d

        def descriptor_value(n):
            n = strip(n, "LValueToRValue")
            if n["kind"] == "UnaryOperator" and n["opcode"] == "*":
                d = ref(child(n))
                return d if d in formals else None
            if n["kind"] == "DeclRefExpr" and n["referencedDecl"]["id"] in descriptors - set(formals):
                return n["referencedDecl"]["id"]
            return None

        def inert(n):
            # Descriptor writes may not evaluate calls, assignments or tracked pointers.
            need(n["kind"] not in ("CallExpr", "BinaryOperator", "CompoundAssignOperator") or
                 (n["kind"] == "BinaryOperator" and n["opcode"] not in ("=",)),
                 "effectful descriptor operand")
            need(n["kind"] != "UnaryOperator" or n["opcode"] not in ("++", "--"), "effectful descriptor operand")
            if n["kind"] == "DeclRefExpr":
                need(n["referencedDecl"]["id"] not in owners, "descriptor write exposes a tracked pointer")
            for c in n.get("inner", []):
                inert(c)

        def aliases(d, site):
            # Distinct formals may name the same descriptor object.
            if d in formals:
                events.extend(("invalidate", other, site) for other in formals if other != d)
                validated.difference_update(formals)  # a write through one formal may change any aliased one

        def owned(n):
            # The child token of an owned member read or place, or None.
            m = strip(n, "LValueToRValue", "NoOp", "BitCast")
            if m["kind"] != "MemberExpr" or not m.get("isArrow"):
                return None
            owner, idx, members = member_of(m)
            if members[idx][0] != "own":
                return None
            token = ("child", owner, idx)
            owners.add(token)
            return token

        values = set()  # factory: size_t scalar locals
        value_aliases = {}  # M2c: a size_t local initialized by checked arithmetic -> the result's node id

        # size_t compatibility by canonical type identity (not by spelling). Clang's JSON gives each
        # expression its written type and, when sugared, its fully desugared type; a type's canonical
        # form is the latter if present. The configured canonical type of size_t is established
        # independently from (a) every top-level `typedef ... size_t` of the translation unit, (b) the
        # declared `size` formals, and (c) every node of the body written as size_t; they must all
        # agree on exactly one canonical type, or no operand is a size_t. An operand is a size_t
        # exactly when its canonical type is that one: typedef chains desugar to it; a distinct integer
        # type of the same width (unsigned int on ILP32, unsigned long long on LP64) does not, and is
        # left to lowering's refusal; signed types never match an unsigned canonical type.
        def canonical(t):
            return t.get("desugaredQualType", t.get("qualType")) if isinstance(t, dict) else None

        size_canonical = set()
        for d in ast.get("inner", []):
            if d.get("kind") == "TypedefDecl" and d.get("name") == "size_t":
                size_canonical.add(canonical(d.get("type")))
        if provider:
            for ordinal in entry["size_inputs"]:
                if 0 <= ordinal < len(params):
                    size_canonical.add(canonical(params[ordinal].get("type")))

        def spellings(x):
            t = x.get("type")
            if isinstance(t, dict) and t.get("qualType") == "size_t":
                size_canonical.add(canonical(t))
            for y in x.get("inner", []):
                spellings(y)
        spellings(body)
        size_type = next(iter(size_canonical)) if len(size_canonical) == 1 else None

        def sized(x):
            return size_type is not None and canonical(x.get("type")) == size_type

        def pconstant(n):
            """A size_t constant operand's value (lowering's providerConstant), else None."""
            if not sized(n):
                return None
            c = strip(n, "IntegralCast")
            return int(c["value"]) if c["kind"] == "IntegerLiteral" and int(c["value"]) >= 0 else None

        def assign_event(target, operand_, site):
            # M2d: lowering's providerAssignOperand: a local's value assigned (value_set), a constant
            # defining the target's fresh symbol (value_add x c:K c:0), nothing for `x = x`.
            if operand_[0] == "v":
                if operand_[1] != target:
                    events.append(("vset", target, operand_, site))
            else:
                events.append(("arith", "add", operand_, ("c", 0), target, site))

        def size_formal(d):
            return provider and entry["inputs"].get(d) == "size"

        def pvalue(n, at=None):
            # M2c: a record provider's size_t operand, evaluated left to right as lowering does: a
            # nonnegative constant, a `size` formal, a value local, a declared entry scalar member
            # (a value load), or a checked `+`/`-` of operands.
            need(sized(n), "scalar operand is not size_t")
            m = strip(n, "LValueToRValue")
            if m["kind"] == "DeclRefExpr":
                d = value_aliases.get(m["referencedDecl"]["id"], m["referencedDecl"]["id"])
                need(d in values or size_formal(d), "unsupported scalar comparison operand")
                return ("v", d)
            if m["kind"] == "MemberExpr" and m is not n:
                owner, idx, members = member_of(m)
                need(idx in entry["scalar_members"] and tags.get(owner) == entry["type_name"],
                     "unsupported scalar comparison operand")
                events.append(("vload", owner, idx, n["id"], (at or line)(m)))
                return ("v", n["id"])
            if m["kind"] == "BinaryOperator" and m["opcode"] in ("+", "-"):
                left = pvalue(m["inner"][0], at)
                right = pvalue(m["inner"][1], at)
                events.append(("arith", "add" if m["opcode"] == "+" else "sub", left, right, m["id"], site_line(m)))
                return ("v", m["id"])
            if m["kind"] == "BinaryOperator" and m["opcode"] in ("*", "/"):
                # M2d: `a * K`, `K * a` and `a / K`, K a positive size_t constant (lowering's order: the
                # non-constant operand is the operation's first).
                k, other = pconstant(m["inner"][1]), m["inner"][0]
                if m["opcode"] == "*" and k is None:
                    k, other = pconstant(m["inner"][0]), m["inner"][1]
                need(k is not None and k > 0, "unsupported scalar comparison operand")
                operand_ = pvalue(other, at)
                events.append(("arith", "mul" if m["opcode"] == "*" else "div", operand_, ("c", k), m["id"],
                               site_line(m)))
                return ("v", m["id"])
            c = strip(n, "IntegralCast")
            need(c["kind"] == "IntegerLiteral" and int(c["value"]) >= 0, "unsupported scalar comparison operand")
            return ("c", int(c["value"]))
        validated = set()  # factory: descriptors whose declared query returned nonzero on this path

        def value_of(n):
            # A size_t operand: a scalar local or a nonnegative integer constant.
            need(qual(n) == "size_t", "scalar operand is not size_t")
            m = strip(n, "LValueToRValue")
            if m["kind"] == "DeclRefExpr" and m["referencedDecl"]["id"] in values:
                return ("v", m["referencedDecl"]["id"])
            m = strip(n, "IntegralCast")
            need(m["kind"] == "IntegerLiteral" and int(m["value"]) >= 0, "unsupported scalar operand")
            return ("c", int(m["value"]))

        comparisons = {">": "gt", ">=": "ge", "<": "lt", "<=": "le", "==": "eq", "!=": "ne"}

        def condition(t):
            # Factory conditions: a descriptor query, a size_t comparison, or a conjunction
            # of those. Each query or comparison outcome is one path choice. None: not one.
            t0 = strip(t)
            neg = t0["kind"] == "UnaryOperator" and t0["opcode"] == "!"
            inner = strip(child(t0)) if neg else t0
            if inner["kind"] == "CallExpr" and factory:
                callee = strip(inner["inner"][0], "FunctionToPointerDecay")
                if callee.get("referencedDecl", {}).get("id") not in entry["queries"]:
                    return None
                need(len(inner["inner"]) == 2, "descriptor query arity")
                d = descriptor_operand(strip(inner["inner"][1], "NoOp"))
                ok = next(choices, None)
                if ok is None:
                    raise MoreChoices()
                events.append(("query", d, line(inner)))
                if ok:
                    validated.add(d)
                return ok != neg
            if inner["kind"] == "BinaryOperator" and inner["opcode"] == "&&" and not neg:
                left = condition(inner["inner"][0])
                need(left is not None, "unsupported conjunction operand")
                if not left:
                    return False
                right = condition(inner["inner"][1])
                need(right is not None, "unsupported conjunction operand")
                return right
            if inner["kind"] == "BinaryOperator" and inner["opcode"] in comparisons:
                if provider:
                    need(all(sized(x) for x in inner["inner"]), "unsupported scalar condition operands")
                    lhs = pvalue(inner["inner"][0])
                    rhs = pvalue(inner["inner"][1])
                else:
                    lhs, rhs = (value_of(x) for x in inner["inner"])
                ok = next(choices, None)
                if ok is None:
                    raise MoreChoices()
                events.append(("compare", comparisons[inner["opcode"]], lhs, rhs,
                               site_line(inner) if provider else line(inner)))
                return ok != neg
            return None

        def acquisition(var, call, dest=None):
            need(call_target(call) in acq_ids and len(call["inner"]) == 3, "expected declared acquisition")
            args = call["inner"][1:]
            d = descriptor_ref(args[a["descriptor"]])
            # F1 (partial): with a declared descriptor query, every acquisition follows a
            # nonzero outcome of that query on the same descriptor on this path.
            need(not factory or not entry["queries"] or d in validated,
                 "acquisition not preceded by the declared descriptor query")
            sized = strip(args[a["size"]], "LValueToRValue")
            if factory and sized["kind"] == "DeclRefExpr" and sized["referencedDecl"]["id"] in values:
                size = ("v", sized["referencedDecl"]["id"])
            else:
                size = literal_size(args[a["size"]])
            owners.add(var)
            ok = next(choices, None)
            if ok is None:
                raise MoreChoices()
            live[var] = ok
            # A reacquired record starts without children.
            for token in [t for t in live if isinstance(t, tuple) and t[1] == var]:
                live[token] = False
            events.append(("acquire", var, d, size, line(call), dest))

        shape = [None]  # M3: the resize result whose null test must be the next statement

        def resize(var, call):
            # M3: `T *x = resize(d, r->child, OLD, NEW);` in the order lowering evaluates it: the
            # descriptor operand, the owned member, the old extent, the requested extent.
            need(borrowing and entry["arith"] and entry["spec"]["mode"] == "exclusive" and len(call["inner"]) == 5,
                 "resize outside an exclusive receiver with path arithmetic")
            args = call["inner"][1:]
            d = descriptor_ref(args[z["descriptor"]])
            token = owned(args[z["base"]])
            need(token is not None and token[1] in entry_child, "resize base is not the receiver's owned member")
            old = pvalue(args[z["old_size"]])
            new = pvalue(args[z["new_size"]])
            need(old[0] == "v" and new[0] == "v", "resize extents must be size_t values")
            owners.add(var)
            ok = next(choices, None)
            if ok is None:
                raise MoreChoices()
            live[var] = ok
            if ok:
                live[token] = False
            events.append(("resize", var, d, token, old, new, line(call)))
            shape[0] = var

        def dispatch_test(t):
            # L3c: `R->f(R, …) OP K`, or its negation, K an int literal (possibly negated); the call's
            # result is an int. Returns (call, slot, comparison, op, K, negated) or None.
            t0 = strip(t)
            neg = t0.get("kind") == "UnaryOperator" and t0.get("opcode") == "!"
            cmp = strip(child(t0)) if neg else t0
            if cmp.get("kind") != "BinaryOperator" or cmp.get("opcode") not in comparisons:
                return None
            call = strip(cmp["inner"][0])
            slot_ = dispatch_call(call)
            if slot_ is None:
                dc = direct_call(call)  # M1
                if dc is None:
                    return None
                slot_ = (None, None, dc)  # None: no slot (slot names are identifiers)
            rhs = strip(cmp["inner"][1])
            minus = rhs.get("kind") == "UnaryOperator" and rhs.get("opcode") == "-"
            literal = strip(child(rhs)) if minus else rhs
            need(qual(call) == "int" and literal.get("kind") == "IntegerLiteral",
                 "unsupported dispatch result use: an int result compared with an int literal")
            return (call, slot_, cmp, comparisons[cmp["opcode"]],
                    -int(literal["value"]) if minus else int(literal["value"]), neg)

        def dispatch_event(call, slot_, test, at):
            # The slot (its configured offset), the provider bound to it, the arguments after the receiver
            # (a byte-source formal by ordinal, or a size_t value), the result test, the site.
            kind_, offset, provider_id = slot_
            args = []
            for a in call["inner"][2:]:
                d = strip(a, "LValueToRValue")
                ordinal = next((x["parameter"] for x in entry["spec"].get("inputs", []) if x["kind"] == "byte_source"
                                and d.get("kind") == "DeclRefExpr" and
                                params[x["parameter"]]["id"] == d.get("referencedDecl", {}).get("id")), None)
                if ordinal is not None:
                    args.append(("s", ordinal))
                    continue
                need(entry["arith"], "unsupported dispatch argument: a byte-source formal or a size_t value")
                value = pvalue(a, site_line)
                need(value[0] == "v", "unsupported dispatch argument: a byte-source formal or a size_t value")
                args.append(value)
            if kind_ is None:  # M1: a direct call's event (no slot); M1.2: the pin's nullable-entry flag
                nullable_ = any(x["id"] == provider_id and x.get("nullable") is True for x in calls_.values())
                events.append(("call", provider_id, args, test, at, nullable_))
            else:
                events.append(("dispatch", offset, provider_id, args, test, at))

        def visit(n):
            k = n["kind"]
            if k == "CompoundStmt":
                for c in n.get("inner", []):
                    if shape[0] is not None:
                        need(failure_shape(c, shape[0]), "a resize result must be tested by the next statement")
                        shape[0] = None
                    if visit(c):
                        return True
                if shape[0] is not None:
                    need(False, "a resize result must be tested by the next statement")
                return False
            if provider and k == "CStyleCastExpr" and n.get("castKind") == "ToVoid":
                # S1-A: `(void)g(…)`: a direct call of a declared callee, its result discarded (the call event)
                inner_ = n["inner"][0]
                while inner_.get("kind") == "ParenExpr":
                    inner_ = inner_["inner"][0]
                dc = direct_call(inner_) if inner_.get("kind") == "CallExpr" else None
                if dc is not None:
                    dispatch_event(inner_, (None, None, dc), None, site_line(inner_))
                    return False
            if borrowing and k == "CStyleCastExpr" and n.get("castKind") == "ToVoid" and \
                    ref(child(n)) == entry["receiver"]:
                return False  # a discarded borrowed receiver: no operation
            if provider and entry["inputs"] and k == "CStyleCastExpr" and n.get("castKind") == "ToVoid" and \
                    ref(child(n)) in entry["inputs"]:
                return False  # a discarded provider formal: no operation
            if factory and k == "CStyleCastExpr" and n.get("castKind") == "ToVoid":
                need(ref(child(n)) in entry["discarded"], "discard of an undeclared formal")
                return False
            if provider and k == "CallExpr":
                slot_ = dispatch_call(n)
                if slot_ is not None:
                    dispatch_event(n, slot_, None, site_line(n))
                    return False
                dc = direct_call(n)  # M1: a direct call of a declared callee
                if dc is not None:
                    dispatch_event(n, (None, None, dc), None, site_line(n))
                    return False
            if provider and k == "IfStmt" and entry.get("unmodelled") and entry["unmodelled"](n["inner"][0]):
                # S2: an unmodelled condition: one nondeterministic choice (the graph's two-target `edges`).
                test, yes, *no = n["inner"]
                ok = next(choices, None)
                if ok is None:
                    raise MoreChoices()
                events.append(("choose",))
                return any(visit(c) for c in ([yes] if ok else no))
            if provider and k == "IfStmt":
                test, yes, *no = n["inner"]
                dt = dispatch_test(test)
                if dt is not None:
                    call, slot_, cmp, op, value, neg = dt
                    dispatch_event(call, slot_, (op, value), site_line(cmp))
                    ok = next(choices, None)
                    if ok is None:
                        raise MoreChoices()
                    return any(visit(c) for c in ([yes] if ok != neg else no))
            if (factory or (provider and entry["arith"])) and k == "IfStmt":
                test, yes, *no = n["inner"]
                outcome = condition(test)
                if outcome is not None:
                    return any(visit(c) for c in ([yes] if outcome else no))
            if factory and k == "ReturnStmt":
                value = child(n)
                if null_constant(value):
                    events.append(("export_null", line(n)))
                    return True
                address = strip(value)
                need(address["kind"] == "UnaryOperator" and address["opcode"] == "&", "unsupported factory result")
                m = strip(child(address))
                need(m["kind"] == "MemberExpr" and m.get("isArrow") and m["referencedMemberDecl"] == entry["first"],
                     "result is not the container's first member")
                owner = ref(child(m))
                need(owner in owners and tags.get(owner) == entry["type_name"], "result is not the constructed record")
                events.append(("export", owner, line(n)))
                return True
            if k == "DeclStmt":
                v = child(n)
                if provider and entry["path"] and v.get("id") in entry["path_locals"]:
                    return False  # L3d: a path local names a path prefix's value: no operation
                if provider and entry["arith"] and v["kind"] == "VarDecl" and not v.get("storageClass") and \
                        "init" not in v and sized(v):
                    # M2d: `size_t x;` an unassigned local (a read before assignment is CR001).
                    values.add(v["id"])
                    return False
                need(v["kind"] == "VarDecl" and not v.get("storageClass") and "init" in v,
                     "unsupported automatic declaration")
                init = child(v)
                if provider and entry["arith"] and sized(v) and strip(init)["kind"] == "BinaryOperator" and \
                        strip(init)["opcode"] in ("+", "-", "*", "/"):
                    # M2c/M2d: `size_t x = a + b;` (or -, *, /) names the checked result.
                    result = pvalue(init)
                    value_aliases[v["id"]] = result[1]
                    values.add(result[1])
                    return False
                if provider and entry["arith"] and qual(v) == "size_t":
                    # M2b: `size_t x = r->m;` names m's entry symbol (the engines check the claim).
                    load = strip(init)
                    if not (load.get("castKind") == "LValueToRValue" and strip(child(load))["kind"] == "MemberExpr"):
                        # M2d: another provider value initializes x's own local.
                        operand_ = pvalue(init)
                        values.add(v["id"])
                        assign_event(v["id"], operand_, line(v))
                        return False
                    owner, idx, members = member_of(child(load))
                    need(idx in entry["scalar_members"] and tags.get(owner) == entry["type_name"],
                         "unsupported size_t local initializer")
                    values.add(v["id"])
                    events.append(("vload", owner, idx, v["id"], line(v)))
                    return False
                if factory and qual(v) == "size_t":
                    cast = strip(init)
                    values.add(v["id"])
                    if cast["kind"] == "CStyleCastExpr" and cast.get("castKind") == "PointerToIntegral":
                        need(qual(cast) == "size_t" and ref(child(cast)) == entry["input"], "unsupported converted input")
                        events.append(("input", v["id"], line(v)))
                    else:
                        values.discard(v["id"])
                        operand_ = value_of(init)
                        values.add(v["id"])
                        events.append(("vset", v["id"], operand_, line(v)))
                    return False
                if factory and qual(v) == entry["type_name"] + " *":
                    tags[v["id"]] = entry["type_name"]
                if qual(v) == descriptor_type:
                    descriptors.add(v["id"])
                    src = descriptor_value(init)
                    if src is not None and copy_preserves:
                        events.append(("copy", src, v["id"], line(v)))
                    else:
                        inert(init)
                        events.append(("invalidate", v["id"], line(v)))
                    return False
                if qual(v) == "int":
                    locals_[v["id"]] = scalar(init)
                    return False
                if qual(v) == descriptor_pointer:
                    pointer_aliases[v["id"]] = descriptor_ref(init)
                    return False
                cast = strip(init)
                if provider and cast["kind"] == "CStyleCastExpr":
                    # P2: the downcast names the premised entry record; it creates no resource.
                    need(not tags and cast.get("castKind") == "BitCast" and
                         qual(v) == entry["type_name"] + " *" and qual(cast) == qual(v) and
                         ref(child(cast)) == entry["receiver"], "unsupported consumed receiver downcast")
                    owners.add(v["id"])
                    tags[v["id"]] = entry["type_name"]
                    live[v["id"]] = True
                    token = ("child", v["id"], entry["owned"])
                    owners.add(token)
                    if entry["spec"]["nullable"]:
                        ok = next(choices, None)
                        if ok is None:
                            raise MoreChoices()
                    else:
                        ok = True
                    live[token] = ok
                    entry_child.append(v["id"])
                    downcasts.add(v["id"])
                    return False
                token = owned(init)
                if token is not None:
                    # Extraction: the local becomes the owner; the member is vacated.
                    need(qual(v).endswith("*") and not qual(v).startswith("const"), "unsupported extraction")
                    owners.add(v["id"])
                    live[v["id"]] = live.get(token, False)
                    live[token] = False
                    events.append(("move", token, v["id"], line(v)))
                    return False
                call = strip(init, "BitCast")
                need(qual(v).endswith("*") and not qual(v).startswith("const") and call["kind"] == "CallExpr",
                     "unsupported local declaration")
                if resize_target(call):
                    resize(v["id"], call)
                    return False
                if re.fullmatch(r"struct [A-Za-z_]\w* \*", qual(v)):
                    tags[v["id"]] = qual(v)[:-2]
                acquisition(v["id"], call)
                return False
            if k == "CompoundAssignOperator" and provider and entry["arith"]:
                # M4: `r->m += e;` exactly as lowering: m a size_t entry scalar of the receiver record (its
                # base the receiver variable itself), size_t computation; m's value load, then e, then the
                # checked addition, stored into m.
                need(n["opcode"] == "+=", "unsupported compound assignment operator")
                dst, rhs = n["inner"]
                dst = strip(dst)
                need(dst["kind"] == "MemberExpr" and dst.get("isArrow") and
                     strip(child(dst), "LValueToRValue")["kind"] == "DeclRefExpr" and ref(child(dst)) in owners,
                     "unsupported compound assignment")
                owner, idx, _ = member_of(dst)
                need(idx in entry["scalar_members"] and tags.get(owner) == entry["type_name"] and sized(dst) and
                     canonical(n.get("computeLHSType")) == size_type and
                     canonical(n.get("computeResultType")) == size_type, "unsupported compound assignment")
                written = rhs
                while written["kind"] in ("ParenExpr", "ImplicitCastExpr"):
                    written = child(written)
                need(sized(rhs) and (sized(written) or written["kind"] == "IntegerLiteral"),
                     "compound assignment operand is not a size_t value")
                events.append(("vload", owner, idx, dst["id"], line(dst)))
                right = pvalue(rhs)
                events.append(("arith", "add", ("v", dst["id"]), right, n["id"], site_line(n)))
                events.append(("vstore", owner, idx, n["id"], line(n)))
                return False
            if k == "BinaryOperator":
                need(n["opcode"] == "=", "unsupported assignment")
                dst, rhs = n["inner"]
                if provider and entry.get("declared_write") and entry["declared_write"](dst):
                    # E2: a declared write of an integer member of a path object, disjoint from the path's
                    # storage (checked from the configured layout): a literal or a value formal; no event.
                    need(entry["write_value_ok"](rhs), "unsupported member write value")
                    return False
                dst = strip(dst)
                if factory and dst["kind"] == "DeclRefExpr" and dst["referencedDecl"]["id"] in values:
                    events.append(("vset", dst["referencedDecl"]["id"], value_of(rhs), line(dst)))
                    return False
                if provider and entry["arith"] and dst["kind"] == "DeclRefExpr" and \
                        value_aliases.get(dst["referencedDecl"]["id"], dst["referencedDecl"]["id"]) in values and \
                        dst["referencedDecl"].get("kind") == "VarDecl":
                    # M2d: `x = value;` reassigns a size_t local.
                    target = value_aliases.get(dst["referencedDecl"]["id"], dst["referencedDecl"]["id"])
                    assign_event(target, pvalue(rhs), line(dst))
                    return False
                if factory and dst["kind"] == "MemberExpr" and not dst.get("isArrow"):
                    # `r->m.f = function;`: a designator into a flattened function member.
                    outer = strip(child(dst))
                    need(outer["kind"] == "MemberExpr" and outer.get("isArrow"), "unsupported nested member place")
                    owner = ref(child(outer))
                    need(owner in owners and owner in tags, "member access through an untracked pointer")
                    _, members_, _, fields_ = layout(tags[owner])
                    typed_tags.add(tags[owner])
                    key = (outer["referencedMemberDecl"], dst["referencedMemberDecl"])
                    need(key in fields_ and members_[fields_.index(key)][0] == "fn", "unsupported nested member")
                    target = strip(rhs, "FunctionToPointerDecay")
                    need(target["kind"] == "DeclRefExpr" and target["referencedDecl"].get("kind") == "FunctionDecl" and
                         qual(strip(rhs)) == qual(dst), "function member store of another operand")
                    events.append(("fstore", owner, fields_.index(key), target["referencedDecl"]["name"], line(dst)))
                    return False
                if dst["kind"] == "DeclRefExpr" and dst["referencedDecl"]["id"] in owners:
                    acquisition(dst["referencedDecl"]["id"], strip(rhs, "BitCast"))
                    return False
                if dst["kind"] == "MemberExpr" and dst.get("isArrow") and ref(child(dst)) in owners:
                    owner, idx, members = member_of(dst)
                    kind = members[idx][0]
                    if kind == "own":
                        token = owned(dst)
                        value = strip(rhs, "BitCast")
                        if value["kind"] == "CallExpr":
                            acquisition(token, value, (owner, idx))
                        elif null_constant(rhs):
                            live[token] = False
                            events.append(("setnull", token, line(dst)))
                        else:
                            local = ref(rhs)
                            need(local in owners and local in live and local not in tags,
                                 "unsupported owned member operand")
                            live[token] = live[local]
                            live[local] = False
                            events.append(("move", local, token, line(dst)))
                        return False
                    if kind == "desc":
                        events.append(("dstore", owner, idx, descriptor_ref(rhs), line(dst)))
                        return False
                    if kind == "ptr":
                        events.append(("pstore", owner, idx, pointer_constant(rhs), line(dst)))
                        return False
                    if (factory or (provider and entry["scalar_members"])) and kind in ("uint", "ulong", "ullong"):
                        m = strip(rhs, "LValueToRValue")
                        ref_ = value_aliases.get(m["referencedDecl"]["id"], m["referencedDecl"]["id"]) \
                            if m["kind"] == "DeclRefExpr" else None
                        if ref_ is not None and (ref_ in values or size_formal(ref_)):
                            need(qual(rhs) == "size_t", "value store of another type")
                            events.append(("vstore", owner, idx, ref_, line(dst)))
                            return False
                    value = strip(rhs, "IntegralCast") if kind != "int" else strip(rhs)
                    need(value["kind"] == "IntegerLiteral" and qual(value) == "int",
                         "unsupported member store operand")
                    events.append(("store", owner, idx, int(value["value"]), line(dst)))
                    return False
                if dst["kind"] == "MemberExpr":
                    base = strip(child(dst), "LValueToRValue")
                    d = ref(base)
                    need((dst["isArrow"] and d in formals) or (not dst["isArrow"] and d in descriptors - set(formals)),
                         "unsupported descriptor member place")
                    inert(rhs)
                    events.append(("invalidate", d, line(dst)))
                    validated.discard(d)  # a descriptor write voids its earlier validity check
                    aliases(d, line(dst))
                    return False
                if dst["kind"] == "UnaryOperator" and dst["opcode"] == "*":
                    d = ref(child(dst))
                    need(d in formals, "unsupported descriptor place")
                else:
                    d = ref(dst)
                    need(d in descriptors - set(formals), "unsupported assignment destination")
                src = descriptor_value(rhs)
                if src is not None and src != d and copy_preserves:
                    events.append(("copy", src, d, line(dst)))
                else:
                    inert(rhs)
                    events.append(("invalidate", d, line(dst)))
                    validated.discard(d)  # a descriptor write voids its earlier validity check
                aliases(d, line(dst))
                return False
            if k == "CallExpr" and provider and copy_call(n):
                # M5: memcpy(r->m + OFF, src, N), its result discarded, exactly as lowering: m the owned
                # child (a char pointer: byte arithmetic), src the byte-source formal with a declared region;
                # OFF, then N, then the checked end, then the copy.
                need(entry["arith"], "unsupported copy: no path facts")
                args = n["inner"][1:]
                dst = strip(args[0], "BitCast")
                need(dst["kind"] == "BinaryOperator" and dst["opcode"] == "+" and
                     qual(dst["inner"][0]) in ("char *", "signed char *", "unsigned char *"),
                     "unsupported copy destination")
                token = owned(dst["inner"][0])
                need(token is not None, "a copy destination must be the receiver's owned member")
                src = strip(args[1], "BitCast", "LValueToRValue", "NoOp")
                ordinal = next((x["parameter"] for x in entry["spec"].get("inputs", [])
                                if src.get("kind") == "DeclRefExpr" and "region" in x and
                                params[x["parameter"]]["id"] == src.get("referencedDecl", {}).get("id")), None)
                need(ordinal is not None, "a copy source must be a byte-source formal with a declared region")
                off = pvalue(dst["inner"][1], site_line)
                count = pvalue(args[2], site_line)
                need(off[0] == "v" and count[0] == "v", "unsupported copy operand")
                events.append(("arith", "add", off, count, n["id"], site_line(n)))
                events.append(("bytecopy", token, off, count, n["id"], ordinal, site_line(n)))
                return False
            if k == "CallExpr":
                need(call_target(n) in rel_ids and len(n["inner"]) == 4, "unaccounted call")
                args = n["inner"][1:]
                d = descriptor_ref(args[r["descriptor"]])
                size_arg = strip(args[r["size"]], "LValueToRValue")
                if provider and size_arg["kind"] == "MemberExpr":
                    # P4: the size is the premised extent member of the entry record.
                    # Any size_t member of the entry record, bound exactly; whether it is the
                    # premised extent member is judged by the engines (E6).
                    owner, idx, members_ = member_of(size_arg)
                    need(owner in entry_child and qual(size_arg) == "size_t" and members_[idx][0] in ("ulong", "ullong", "uint"),
                         "release size is not a size member of the entry record")
                    size = ("member", idx)
                else:
                    size = literal_size(args[r["size"]])
                ptr = strip(args[r["base"]], "BitCast")
                offset = 0
                if ptr["kind"] == "BinaryOperator":
                    need(ptr["opcode"] == "+", "unsupported released pointer")
                    lhs, rhs = ptr["inner"]
                    lhs = strip(lhs)
                    rhs = strip(rhs)
                    need(lhs["kind"] == "CStyleCastExpr" and lhs.get("castKind") == "BitCast" and
                         qual(lhs) in ("char *", "unsigned char *") and rhs["kind"] == "IntegerLiteral",
                         "unsupported released pointer displacement")
                    offset = int(rhs["value"])
                    ptr = child(lhs)
                base = owned(ptr) or ref(ptr)
                need(base in owners, "release operand is not a tracked pointer")
                events.append(("release", base, d, size, offset, line(n)))
                return False
            if k == "IfStmt":
                test, yes, *no = n["inner"]
                neg = test["kind"] == "UnaryOperator" and test["opcode"] == "!"
                operand_ = child(test) if neg else test
                if provider and entry["path"] and entry["path_level"](operand_) == len(entry["spec"]["path"]["steps"]):
                    # L3d: the actual null test of the receiver path selects the root's alternative.
                    events.append(("test", ("receiver",), line(test)))
                    return any(visit(c) for c in ([yes] if live.get(("receiver",), False) != neg else no))
                var = owned(operand_) or ref(operand_)
                need(var in owners, "branch does not test an acquired pointer")
                events.append(("test", var, line(test)))
                return any(visit(c) for c in ([yes] if live.get(var, False) != neg else no))
            if k == "ReturnStmt" and provider and entry["scalar"]:
                if entry.get("atoms"):
                    for token, operand_ in entry["atoms"]:
                        if token == "live":
                            bit = live[("receiver",)]
                            events.append(("test", entry["receiver"], line(operand_)))
                        else:
                            bit = next(choices, None)
                            if bit is None:
                                raise MoreChoices()
                            events.append(("choose",))
                            bit ^= token.startswith(("zero:", "ne:", "eq0:"))
                        if bit != conjunction:
                            break
                    events.append(("return", int(bit)))
                    return True
                # An int result: an integer literal, possibly negated.
                need("inner" in n, "record provider returns only integer literals")
                value = child(n)
                negative = value.get("kind") == "UnaryOperator" and value.get("opcode") == "-"
                literal = strip(child(value) if negative else value)
                need(literal.get("kind") == "IntegerLiteral", "record provider returns only integer literals")
                events.append(("return", -int(literal["value"]) if negative else int(literal["value"])))
                return True
            if k == "ReturnStmt" and provider:
                need("inner" not in n, "void provider returns a value")
                events.append(("return", None))
                return True
            if k == "ReturnStmt":
                value = child(n)
                if value["kind"] == "IntegerLiteral":
                    events.append(("return", int(value["value"])))
                else:
                    local = ref(value)
                    need(local in locals_, "returned local is not a typed member result")
                    events.append(("return", ("event", locals_[local])))
                return True
            raise ValueError("unaccounted executable source operation " + k)

        if not visit(body):
            need(provider and not factory, "incomplete closed function path")
            events.append(("return", None))
        return events

    paths = []

    def explore(choices):
        context[0] = "source:" + "".join("T" if c else "F" for c in choices)
        try:
            events = source_path(iter(choices))
        except MoreChoices:
            need(len(choices) < 12, "too many acquisition outcomes")
            for flag in (True, False):
                explore(choices + (flag,))
        else:
            paths.append((choices, events))
    explore(())

    # ---- graph ----
    blocks, headers = [], []
    for raw in graph.splitlines():
        words = raw.split()
        if words == ["block", str(len(blocks))]:
            blocks.append([])
        elif blocks:
            blocks[-1].append(words)
        else:
            headers.append(words)
    if provider and entry.get("direct"):
        # DC1: the graph of a direct record contains only the operations and terminators of DirectRecord.lean's
        # covered subset (DC1Op, DC1Term): no dispatch, call, release, export, creation, interface or path.
        bad = sorted({w[0] for w in headers + [x for b in blocks for x in b] if w} - DIRECT_GRAPH_TOKENS -
                      ({"entry_root_nullable"} if entry.get("guarded") else set()))
        need(not bad, "operation outside the direct-record subset: " + ",".join(bad))
    kinds = {h[1]: h[2] for h in headers if h[:1] == ["slot"]}
    extents = {h[1]: int(h[2]) for h in headers if h[:1] == ["extent_literal"]}
    instances = [h[1] for h in headers if h[:1] == ["allocator_instance"]]
    record_rows = [h for h in headers if h[0] in ("typed_record", "integer_record")]
    alignments = {h[1]: int(h[2]) for h in headers if h[:1] == ["allocator_alignment"]}
    storage = [h for h in headers if h[:1] == ["aggregate_storage"] or
               (provider and h[:1] == (["aggregate_borrow"] if borrowing else ["aggregate_drop"])) or
               (factory and h[:1] == ["aggregate_result"])]
    owned_rows = {h[1]: (h[2], int(h[3])) for h in headers if h[:1] == ["owned_field"]}
    children = storage[0][3:] if storage else []
    need(len(storage) <= 1 and (not storage or ((storage[0][2] == "default" or provider or factory) and
                                                sorted(children) == sorted(owned_rows))) and
         len(owned_rows) == len([h for h in headers if h[:1] == ["owned_field"]]),
         "owned members differ from the record's children")
    if typed_tags:
        need(len(typed_tags) == 1 and records is not None, "one configured record per invocation")
        row, members, _, _ = layout(next(iter(typed_tags)))
        need(record_rows == [row], "configured record layout differs from the source declaration")
        # The premise must be the declared guarantee of the acquisition contract.
        # Without a declared guarantee there must be no premise, and both engines
        # then refuse every typed access for lack of alignment evidence.
        declared = a.get("alignment")
        need(all(v == declared and i in instances for i, v in alignments.items()),
             "alignment premise differs from the declared acquisition contract")
    else:
        need(not record_rows and not alignments, "typed record premise without typed source access")
        members = []
    need(headers[:2] == [["crust-ir", "1"], ["scalar_function", ("int" if entry["scalar"] else "void") if provider else
                                             "pointer" if factory else "int",
                                             headers[1][2]]] and
         all(h[0] in ("crust-ir", "scalar_function", "allocator_instance", "size_bits", "extent_literal", "slot",
                      "typed_record", "integer_record", "allocator_alignment", "aggregate_storage", "owned_field") or
             (provider and h[0] in ("aggregate_borrow" if borrowing else "aggregate_drop", "entry_record",
                                    "entry_descriptor", "entry_child")) or
             (borrowing and h == ["receiver", caller["parameter"]["mode"]]) or
             (provider and entry.get("interface") and h[0] in ("interface_table", "entry_interface")) or
             (provider and (entry.get("path") or entry.get("guarded")) and h == ["entry_root_nullable"]) or
             (provider and h[0] in ("provider_input", "entry_scalar", "entry_relation", "path_facts", "input_value",
                                    "exit_relation", "entry_initialized", "resize_preserves_prefix",
                                    "source_region", "source_disjoint", "source_unshared")) or
             (factory and h[0] in ("aggregate_result", "exit_record", "exit_descriptor", "exit_child", "owned_extent",
                                   "token", "designator"))
             for h in headers) and len(instances) == len(set(instances)) == len(formals) + int(provider) and
         all(kinds.get(i) == "allocator" for i in instances) and
         all(kinds.get(k) == "symbol" for k in extents) and
         [h[1] for h in headers if h[0] == "slot"] == [str(n) for n in range(len(kinds))] and
         (not provider or [h for h in headers if h[:1] == ["provider_input"]] ==
          [["provider_input", str(x["parameter"]), x["kind"]] for x in caller["parameter"].get("inputs", [])]) and
         (not provider or entry_scalars_match(headers, entry, kinds, extents)) and
         # M5: the byte-source premises, exactly as declared (regions, then disjointness, then exclusivity).
         (not provider or [h for h in headers if h[:1] in (["source_region"], ["source_disjoint"], ["source_unshared"])] ==
          [["source_region", str(x["parameter"]), str(x["region"]["length"])]
           for x in caller["parameter"].get("inputs", []) if "region" in x] +
          [["source_disjoint", str(x["parameter"])] for x in caller["parameter"].get("inputs", []) if x.get("disjoint")] +
          [["source_unshared", str(x["parameter"])] for x in caller["parameter"].get("inputs", []) if x.get("unshared")]) and
         # M4 (R5): declared exactly when the program resizes through an interface that preserves the prefix.
         [h for h in headers if h[:1] == ["resize_preserves_prefix"]] ==
         ([["resize_preserves_prefix"]] if z.get("preserves") == "prefix" and
          any(b and b[-1][:1] == ["resize_child"] for b in blocks) else []) and
         # L3c: the interface table and the premised interface, exactly as configured and declared.
         (not provider or [h for h in headers if h[:1] in (["interface_table"], ["entry_interface"])] ==
          ([["interface_table", "0", str(entry["interface"]["table"])],
            ["entry_interface", *[f"{o}:{p}" for _, o, p in sorted(entry["interface"]["slots"].values(),
                                                                   key=lambda x: x[1])]]]
           if entry.get("interface") else [])) and
         # L3d: declared exactly when the contract's access path is nullable.
         [h for h in headers if h[:1] == ["entry_root_nullable"]] ==
         ([["entry_root_nullable"]] if provider and (entry.get("guarded") or entry.get("path") and entry["spec"]["path"]["nullable"]) else []),
         "unexpected graph prerequisites")

    def member_ops(w, kind_check):
        # Member operands must equal the independently derived declaration.
        idx = int(w[3])
        need(w[2] == "0" and idx < len(members), "member outside the configured record")
        kind, bits, offset, _ = members[idx]
        kind_check(kind, bits, offset, w)
        return idx

    seen_symbols = set()

    def graph_path(choices):
        events, defs, live, loans = [], {}, {}, {}
        seen_symbols.clear()
        produced.clear()  # each input token is produced at most once on each path
        pc = 0
        if provider:
            # The premised child state: the same path choice as on the source side.
            child_slot = next(iter(owned_rows), None)
            if entry["path"] or entry.get("guarded"):  # L3d: the root's alternative, chosen at entry (as on the source side)
                root_live = next(choices, None) if (entry.get("guarded") or entry["spec"]["path"]["nullable"]) else True
                need(root_live is not None and bool(storage), "graph entry root differs from the contract")
                live[storage[0][1]] = root_live
            ok = next(choices, None) if entry["spec"]["nullable"] else True
            need(child_slot is not None and ok is not None, "graph entry child differs from the contract")
            live[child_slot] = ok
        current = [h[2] for h in headers if h[:1] == ["entry_scalar"] and len(h) >= 3]
        seen_symbols.update(current)  # a fresh symbol is none of the entry's, nor an earlier dispatch's
        while True:
            ops = blocks[pc]
            for j, w in enumerate(ops):
                op = w[0]
                if op == "dispatch" and provider:
                    # L3c: dispatch SLOT RECV PROVIDER ARGS CURRENT FRESH TEST @L YES NO
                    need(j == len(ops) - 1 and len(w) == 11, "malformed dispatch")
                    _, slot, recv, provider_id, args, cur, fr, test, loc, yes, no = w
                    fresh_ = [] if fr == "-" else fr.split(",")
                    need(recv == storage[0][1] and (cur.split(",") if cur != "-" else []) == current and
                         len(fresh_) == len(current) == len(set(fresh_)) and
                         all(kinds.get(x) == "symbol" and x not in seen_symbols and x not in extents for x in fresh_),
                         "dispatch receiver or symbols differ from the entry")
                    seen_symbols.update(fresh_)
                    current = fresh_
                    gargs = [] if args == "-" else [tuple(x.split(":")) for x in args.split(",")]
                    gargs = [("s", int(v)) if k_ == "s" else ("v", v) for k_, v in gargs]
                    if test == "none":
                        need(yes == no, "a dispatch statement has one successor")
                        gtest, target = None, yes
                    else:
                        top, tk = test.split(":")
                        ok = next(choices, None)
                        need(ok is not None, "graph dispatch tests differ from source")
                        gtest, target = (top, int(tk)), (yes if ok else no)
                    events.append(("dispatch", int(slot), int(provider_id), gargs, gtest, int(loc[1:])))
                    need(pc < int(target) < len(blocks), "unsupported control edge")
                    pc = int(target)
                    break
                if op in ("call", "call_nullable") and provider:
                    # M1: call RECV PROVIDER ARGS CURRENT FRESH TEST @L YES NO (the dispatch form without the slot);
                    # M1.2: call_nullable, the same fields, for a nullable-entry callee
                    need(j == len(ops) - 1 and len(w) == 10, "malformed call")
                    _, recv, provider_id, args, cur, fr, test, loc, yes, no = w
                    fresh_ = [] if fr == "-" else fr.split(",")
                    need(recv == storage[0][1] and (cur.split(",") if cur != "-" else []) == current and
                         len(fresh_) == len(current) == len(set(fresh_)) and
                         all(kinds.get(x) == "symbol" and x not in seen_symbols and x not in extents for x in fresh_),
                         "call receiver or symbols differ from the entry")
                    seen_symbols.update(fresh_)
                    current = fresh_
                    gargs = [] if args == "-" else [tuple(x.split(":")) for x in args.split(",")]
                    gargs = [("s", int(v)) if k_ == "s" else ("v", v) for k_, v in gargs]
                    if test == "none":
                        need(yes == no, "a call statement has one successor")
                        gtest, target = None, yes
                    else:
                        top, tk = test.split(":")
                        ok = next(choices, None)
                        need(ok is not None, "graph call tests differ from source")
                        gtest, target = (top, int(tk)), (yes if ok else no)
                    events.append(("call", int(provider_id), gargs, gtest, int(loc[1:]), op == "call_nullable"))
                    need(pc < int(target) < len(blocks), "unsupported control edge")
                    pc = int(target)
                    break
                if op in ("try_alloc_sized", "present", "edges", "query", "compare_branch"):
                    need(j == len(ops) - 1, "misplaced control transfer")
                    if op == "edges" and len(w) == 3 and provider and (entry.get("atoms") or entry.get("reads") or entry.get("imports")):
                        # S2: either successor, paired with the source's unmodelled condition.
                        ok = next(choices, None)
                        need(ok is not None, "graph branches differ from source")
                        events.append(("choose",))
                        target = w[1] if ok else w[2]
                    elif op == "edges":
                        _, target = w
                    elif op in ("query", "compare_branch") and (factory or (provider and entry["arith"])):
                        ok = next(choices, None)
                        need(ok is not None, "graph branches differ from source")
                        if op == "query":
                            _, slot, loc, yes, no = w
                            events.append(("query", slot, int(loc[1:])))
                        else:
                            _, cop, lhs, rhs, loc, yes, no = w

                            def gop(x):
                                k_, v_ = x.split(":")
                                return ("v", v_) if k_ == "v" else ("c", int(v_))
                            events.append(("compare", cop, gop(lhs), gop(rhs), int(loc[1:])))
                        target = yes if ok else no
                    elif op == "present":
                        _, slot, loc, yes, no = w
                        events.append(("test", slot, int(loc[1:])))
                        target = yes if live.get(slot, False) else no
                    else:
                        dest = None
                        if len(w) == 11:
                            need(w[4] == "field", "malformed acquisition destination")
                            dest = (w[5], w[6], int(w[7]))
                            w = w[:4] + w[8:]
                        _, slot, inst, key, loc, yes, no = w
                        need(j >= 1 and ops[j-1][0] == "allocator_require" and ops[j-1][2] == inst and
                             ops[j-1][3] == loc and kinds.get(slot) == "owner" and yes == no,
                             "acquisition lacks its descriptor check")
                        ok = next(choices, None)
                        need(ok is not None, "graph acquisitions differ from source")
                        live[slot] = ok
                        if storage and slot == storage[0][1]:
                            for c in children:
                                live[c] = False
                        size = ("v", key) if factory and kinds.get(key) == "extent" else extents[key]
                        events.append(("acquire", slot, ops[j-1][1], size, int(loc[1:]), dest))
                        target = yes
                    need(pc < int(target) < len(blocks), "unsupported control edge")
                    pc = int(target)
                    break
                if op == "resize_child" and resizes:
                    # M3: both outcomes continue to one block that is only the result's null test.
                    need(j == len(ops) - 1 and len(w) == 9 and kinds.get(w[2]) == "owner" and w[7] == w[8] and
                         pc < int(w[7]) < len(blocks) and len(blocks[int(w[7])]) == 1 and
                         blocks[int(w[7])][0][:2] == ["present", w[2]], "resize lacks its null test")
                    ok = next(choices, None)
                    need(ok is not None, "graph resizes differ from source")
                    live[w[2]] = ok
                    if ok:
                        live[w[1]] = False
                    events.append(("resize", w[2], w[3], w[1], ("v", w[4]), ("v", w[5]), int(w[6][1:])))
                    pc = int(w[7])
                    break
                if op == "return_value":
                    need(j == len(ops) - 1 and len(w) == 3, "malformed return")
                    events.append(("return", defs[(w[1], w[2])]))
                    return events
                if op == "return_int":
                    need(j == len(ops) - 1 and len(w) == 2, "malformed return")
                    events.append(("return", int(w[1])))
                    return events
                if op == "return":
                    need((provider or factory) and j == len(ops) - 1 and len(w) == 1, "malformed return")
                    if factory:
                        need(events and events[-1][0] in ("export_null", "export"), "factory return without its result")
                    else:
                        events.append(("return", None))
                    return events
                loc = int(w[-1][1:])
                if op == "define_int":
                    defs[(str(pc), str(j))] = int(w[1])
                elif op == "allocator_require":
                    need(j == len(ops) - 2, "descriptor check outside an acquisition")
                elif op == "set_null":
                    need(len(w) == 3, "malformed null assignment")
                    live[w[1]] = False
                    events.append(("setnull", w[1], loc))
                elif op == "move":
                    need(len(w) == 4, "malformed move")
                    live[w[2]] = live.get(w[1], False)
                    live[w[1]] = False
                    events.append(("move", w[1], w[2], loc))
                elif op == "allocator_copy":
                    events.append(("copy", w[1], w[2], loc))
                elif factory and op == "value_input":
                    need(len(w) == 4 and kinds.get(w[2]) == "symbol" and w[2] in tokens_declared and
                         w[2] not in produced, "input token produced more than once")
                    produced.add(w[2])
                    events.append(("input", w[1], loc))
                elif (factory or (provider and entry["arith"])) and op == "value_set":
                    need(len(w) == 4, "malformed value assignment")
                    source_ = ("c", extents[w[2]]) if kinds.get(w[2]) == "symbol" and w[2] in extents else ("v", w[2])
                    events.append(("vset", w[1], source_, loc))
                elif factory and op == "store_function":
                    def designator(kind, bits, offset, w):
                        need(kind == "fn" and len(w) == 7 and w[4] == str(offset * 8), "function store differs from its declaration")
                    idx = member_ops(w, designator)
                    events.append(("fstore", w[1], idx, w[5], loc))
                elif provider and entry["arith"] and op == "copy_bytes":
                    # M5: copy_bytes CHILD OFF N END SRC @L
                    need(len(w) == 7 and kinds.get(w[1]) == "owner" and all(kinds.get(x) == "extent" for x in w[2:5]),
                         "copy differs from its declaration")
                    events.append(("bytecopy", w[1], ("v", w[2]), ("v", w[3]), w[4], int(w[5]), loc))
                elif provider and entry["arith"] and op in ("value_add", "value_sub", "value_mul", "value_div"):
                    need(len(w) == 6 and kinds.get(w[4]) == "symbol" and kinds.get(w[1]) == "extent",
                         "checked arithmetic differs from its declaration")

                    def aop(x):
                        k_, v_ = x.split(":")
                        return ("v", v_) if k_ == "v" else ("c", int(v_))
                    events.append(("arith", op[len("value_"):], aop(w[2]), aop(w[3]), w[1], loc))
                elif provider and entry["scalar_members"] and op == "load_value":
                    def loaded_value(kind, bits, offset, w):
                        need(kind in ("uint", "ulong", "ullong") and len(w) == 8 and w[4] == str(offset * 8),
                             "value load differs from its declaration")
                    idx = member_ops(w, loaded_value)
                    events.append(("vload", loans[w[1]], idx, w[5], loc))
                elif (factory or (provider and entry["scalar_members"])) and op == "store_value":
                    def valued(kind, bits, offset, w):
                        need(kind in ("uint", "ulong", "ullong") and len(w) == 7 and w[4] == str(offset * 8),
                             "value store differs from its declaration")
                    idx = member_ops(w, valued)
                    events.append(("vstore", w[1], idx, w[5], loc))
                elif factory and op == "export_null":
                    need(j == len(ops) - 2, "misplaced null result")
                    events.append(("export_null", loc))
                elif factory and op == "export_record":
                    need(j == len(ops) - 2, "misplaced record export")
                    events.append(("export", w[1], loc))
                elif op == "allocator_invalidate":
                    events.append(("invalidate", w[1], loc))
                elif op == "release_sized" and provider and len(w) == 12 and w[3] == "member":
                    _, slot, d, _, rec, idx, ty, bits, bitoff, ob, oi, _ = w
                    kind, width, offset, _ = members[int(idx)]
                    need(rec == "0" and ty == kind and bits == str(width) and bitoff == str(offset * 8),
                         "release size member differs from its declaration")
                    events.append(("release", slot, d, ("member", int(idx)), defs[(ob, oi)], loc))
                elif op == "release_sized":
                    _, slot, d, sb, si, ob, oi, _ = w
                    events.append(("release", slot, d, defs[(sb, si)], defs[(ob, oi)], loc))
                elif op == "store_member":
                    def integer(kind, bits, offset, w):
                        need(kind != "ptr" and w[4:7] == [kind, str(bits), str(offset * 8)] and len(w) == 10,
                             "member store differs from its declaration")
                    idx = member_ops(w, integer)
                    value = defs.get((w[7], w[8]))
                    need(isinstance(value, int), "member store operand is not an executed literal")
                    events.append(("store", w[1], idx, value, loc))
                elif op == "store_pointer":
                    def pointer(kind, bits, offset, w):
                        need(kind == "ptr" and len(w) == 7 and w[4] == str(offset * 8) and w[5] in ("null", "nonnull"),
                             "pointer store differs from its declaration")
                    idx = member_ops(w, pointer)
                    events.append(("pstore", w[1], idx, w[5] == "nonnull", loc))
                elif op == "store_descriptor":
                    def stored(kind, bits, offset, w):
                        need(kind == "desc" and len(w) == 7 and w[4] == str(offset * 8),
                             "descriptor store differs from its declaration")
                    idx = member_ops(w, stored)
                    events.append(("dstore", w[1], idx, w[5], loc))
                elif op == "load_descriptor":
                    def loaded(kind, bits, offset, w):
                        need(kind == "desc" and len(w) == 7 and w[4] == str(offset * 8),
                             "descriptor load differs from its declaration")
                    idx = member_ops(w, loaded)
                    events.append(("dload", loans[w[1]], idx, w[5], loc))
                elif op == "shared":
                    _, backing, loan, _ = w
                    need(j + 2 < len(ops) and ops[j+1][0] in ("load_member", "test_pointer", "load_descriptor", "load_value") and
                         ops[j+1][1] == loan and ops[j+2] == ["end", loan, w[-1]] and ops[j+1][-1] == w[-1],
                         "loan does not bracket exactly one member read")
                    loans[loan] = backing
                elif op in ("load_member", "test_pointer"):
                    def read(kind, bits, offset, w):
                        need((kind == "ptr" and op == "test_pointer" and len(w) == 6 and w[4] == str(offset * 8)) or
                             (kind != "ptr" and op == "load_member" and len(w) == 8 and
                              w[4:7] == [kind, str(bits), str(offset * 8)]), "member read differs from its declaration")
                    idx = member_ops(w, read)
                    defs[(str(pc), str(j))] = ("event", len(events))
                    events.append(("load" if op == "load_member" else "ptest", loans[w[1]], idx, loc))
                elif op == "end":
                    need(w[1] in loans, "end of an unknown loan")
                    del loans[w[1]]
                else:
                    raise ValueError("unaccounted allocator invocation operation " + op)
            else:
                raise ValueError("missing control transfer")

    # One bijection relates source declarations to graph slots on every path.
    binding = {formal: instance for formal, instance in zip(formals, instances)}
    if provider:
        # Entry declarations name exactly the contract's record, members, size,
        # alignment and nullability; the premised storage is the declared instance.
        drop, = storage
        decl = {h[0]: h[1:] for h in headers if h[0] in ("entry_record", "entry_descriptor", "entry_child")}
        literal = {h[1]: int(h[2]) for h in headers if h[:1] == ["extent_literal"]}
        need(set(decl) == {"entry_record", "entry_descriptor", "entry_child"} and instances == [drop[2]] and
             len(decl["entry_record"]) >= 4 and  # its arity, before any operand (the native checker's order)
             decl["entry_record"][0] == drop[1] and decl["entry_record"][1] == drop[2] and
             literal.get(decl["entry_record"][2]) == entry["size"] and
             decl["entry_record"][3] == str(entry["spec"]["alignment"]) and
             decl["entry_descriptor"] == [str(entry["descriptor"]), drop[2]] and
             decl["entry_child"] == [drop[3], str(entry["extent"]),
                                     "nullable" if entry["spec"]["nullable"] else "live"] and
             drop[3:] == [decl["entry_child"][0]] and owned_rows.get(drop[3]) == ("0", entry["owned"]),
             "entry declarations differ from the consumed-record contract")
        binding[("entry", "storage")] = drop[2]
    tokens_declared = {h[1] for h in headers if h[:1] == ["token"]}
    produced = set()
    designators = {}  # source function name -> graph designator id
    designator_names = {h[1]: h[2] for h in headers if h[:1] == ["designator"]}
    need(len(designator_names) == len([h for h in headers if h[:1] == ["designator"]]) and
         len(set(designator_names.values())) == len(designator_names), "duplicate function designator")
    if factory:
        res, = storage
        decl = {h[0]: h[1:] for h in headers if h[0] in ("exit_record", "exit_descriptor", "exit_child")}
        literal = {h[1]: int(h[2]) for h in headers if h[:1] == ["extent_literal"]}
        bits = [h[1] for h in headers if h[:1] == ["size_bits"]]
        need(set(decl) == {"exit_record", "exit_descriptor", "exit_child"} and instances == [res[2]] and
             decl["exit_record"][0] == res[1] and decl["exit_record"][1] == res[2] and
             literal.get(decl["exit_record"][2]) == entry["size"] and
             decl["exit_record"][3] == str(entry["spec"]["alignment"]) and
             decl["exit_descriptor"] == [str(entry["descriptor"]), res[2]] and
             decl["exit_child"] == [res[3], str(entry["extent"])] and res[3:] == [decl["exit_child"][0]] and
             owned_rows.get(res[3]) == ("0", entry["owned"]) and
             [h[1:] for h in headers if h[:1] == ["owned_extent"]] == [[res[3], "0", str(entry["extent"])]] and
             all(kinds.get(t) == "symbol" and t not in literal for t in tokens_declared) and
             all(h[2] == bits[0] for h in headers if h[:1] == ["token"]) and
             len(tokens_declared) == int(entry["input"] is not None),
             "exit declarations differ from the exported-record contract")

    def bind(src, slot, kind):
        need(kinds.get(slot) == kind, "graph slot kind differs from source operand")
        if src in binding:
            need(binding[src] == slot, "source operand is bound to different graph slots")
        else:
            need(slot not in binding.values(), "distinct source operands share a graph slot")
            binding[src] = slot
        return slot

    def operand(src, slot):
        # A member-read token stands for the storage its graph load claims.
        if isinstance(src, tuple) and src[0] == "field":
            need(tokens.get(src[1]) == slot, "descriptor operand differs from the member read it uses")
            return slot
        return bind(src, slot, "allocator")

    for choices, expected in paths:
        tokens = {}
        context[0] = "graph:" + "".join("T" if c else "F" for c in choices)
        actual = graph_path(iter(choices))
        if trace is not None:
            trace["paths"].append({"choices": context[0][6:], "source": expected, "graph": actual})
        context[0] = "compare:" + context[0][6:]
        need(len(actual) == len(expected), "source and CFG execution sites differ")
        for position, (s, g) in enumerate(zip(expected, actual)):
            need(s[0] == g[0], "source and CFG event kinds differ")
            if s[0] == "acquire":
                if isinstance(s[3], tuple):
                    need(isinstance(g[3], tuple) and bind(s[3][1], g[3][1], "extent"), "acquisition size local differs")
                else:
                    need(s[3] == g[3], "acquisition operand, extent or site differs")
                need(bind(s[1], g[1], "owner") and operand(s[2], g[2]) and s[4] == g[4],
                     "acquisition operand, extent or site differs")
                need((s[5] is None) == (g[5] is None), "acquisition destination differs")
                if s[5] is not None:
                    need(bind(s[5][0], g[5][0], "owner") and g[5][1] == row[1] and s[5][1] == g[5][2] and
                         owned_rows.get(g[1]) == (row[1], s[5][1]), "acquisition destination differs")
            elif s[0] == "resize":
                for x, y in ((s[4], g[4]), (s[5], g[5])):
                    need(x[0] == y[0] and bind(x[1], y[1], "extent"), "resize extent operand differs")
                need(bind(s[1], g[1], "owner") and operand(s[2], g[2]) and bind(s[3], g[3], "owner") and s[6] == g[6],
                     "resize result, allocator, child or site differs")
            elif s[0] == "setnull":
                need(bind(s[1], g[1], "owner") and s[2] == g[2], "owned member null assignment differs")
            elif s[0] == "move":
                need(bind(s[1], g[1], "owner") and bind(s[2], g[2], "owner") and s[3] == g[3],
                     "owned member installation or extraction differs")
            elif s[0] == "release":
                need(bind(s[1], g[1], "owner") and operand(s[2], g[2]) and s[3:] == g[3:],
                     "release operand, size, base displacement or site differs")
            elif s[0] == "dstore":
                need(bind(s[1], g[1], "owner") and s[2] == g[2] and operand(s[3], g[3]) and s[4] == g[4],
                     "descriptor member store differs")
            elif s[0] == "dload":
                need(bind(s[1], g[1], "owner") and s[2] == g[2] and s[3] == g[4],
                     "descriptor member read differs")
                tokens[position] = g[3]
            elif s[0] == "copy":
                need(bind(s[1], g[1], "allocator") and bind(s[2], g[2], "allocator") and s[3] == g[3],
                     "descriptor copy differs")
            elif s[0] == "invalidate":
                need(bind(s[1], g[1], "allocator") and s[2] == g[2], "descriptor write differs")
            elif s[0] == "test":
                need(bind(s[1], g[1], "owner") and s[2] == g[2], "null test differs")
            elif s[0] == "query":
                need(operand(s[1], g[1]) and s[2] == g[2], "descriptor query differs")
            elif s[0] == "compare":
                for x, y in ((s[2], g[2]), (s[3], g[3])):
                    need(x[0] == y[0] and (bind(x[1], y[1], "extent") if x[0] == "v" else x == y),
                         "comparison operand differs")
                need(s[1] == g[1] and s[4] == g[4], "comparison operator or site differs")
            elif s[0] == "input":
                need(bind(s[1], g[1], "extent") and s[2] == g[2], "converted input differs")
            elif s[0] == "vset":
                need(bind(s[1], g[1], "extent") and s[2][0] == g[2][0] and
                     (bind(s[2][1], g[2][1], "extent") if s[2][0] == "v" else s[2] == g[2]) and s[3] == g[3],
                     "scalar local assignment differs")
            elif s[0] == "fstore":
                # The graph names the stored function itself; it must be the source's.
                need(designator_names.get(g[3]) == s[3], "function designator differs")
                designators[s[3]] = g[3]
                need(bind(s[1], g[1], "owner") and s[2] == g[2] and s[4] == g[4], "function member store differs")
            elif s[0] == "arith":
                for x, y in ((s[2], g[2]), (s[3], g[3])):
                    need(x[0] == y[0] and (bind(x[1], y[1], "extent") if x[0] == "v" else x == y),
                         "checked arithmetic operand differs")
                need(s[1] == g[1] and bind(s[4], g[4], "extent") and s[5] == g[5], "checked arithmetic differs")
            elif s[0] == "vload":
                need(bind(s[1], g[1], "owner") and s[2] == g[2] and bind(s[3], g[3], "extent") and s[4] == g[4],
                     "value member load differs")
            elif s[0] == "dispatch":
                need(len(s[3]) == len(g[3]) and
                     all(x[0] == y[0] and (x == y if x[0] == "s" else bind(x[1], y[1], "extent"))
                         for x, y in zip(s[3], g[3])), "dispatch argument differs")
                need(s[1] == g[1] and s[2] == g[2] and s[4] == g[4] and s[5] == g[5],
                     "dispatch slot, provider, result test or site differs")
            elif s[0] == "call":
                need(len(s[2]) == len(g[2]) and
                     all(x[0] == y[0] and (x == y if x[0] == "s" else bind(x[1], y[1], "extent"))
                         for x, y in zip(s[2], g[2])), "call argument differs")
                need(s[1] == g[1] and s[3] == g[3] and s[4] == g[4] and s[5] == g[5],
                     "call target, result test or site differs")
            elif s[0] == "bytecopy":
                for x, y in ((s[2], g[2]), (s[3], g[3])):
                    need(x[0] == y[0] == "v" and bind(x[1], y[1], "extent"), "copy offset or length operand differs")
                need(bind(s[1], g[1], "owner") and bind(s[4], g[4], "extent") and s[5] == g[5] and s[6] == g[6],
                     "copy destination, source, end or site differs")
            elif s[0] == "vstore":
                need(bind(s[1], g[1], "owner") and s[2] == g[2] and bind(s[3], g[3], "extent") and s[4] == g[4],
                     "value member store differs")
            elif s[0] == "export":
                need(bind(s[1], g[1], "owner") and s[2] == g[2] and g[1] == storage[0][1], "exported record differs")
            elif s[0] in ("store", "pstore", "load", "ptest"):
                need(bind(s[1], g[1], "owner") and s[2:] == g[2:], "typed member access differs")
            else:
                need(s == g, "returned result differs")
    context[0] = "final"
    used = {n for b in blocks for w in b for n in ([w[1]] if w and w[0] in
            ("try_alloc_sized", "present", "allocator_copy", "allocator_invalidate", "release_sized",
             "store_member", "store_pointer", "store_descriptor", "shared", "set_null", "query", "value_input",
             "value_set", "store_value", "store_function", "export_record", "value_add", "value_sub", "value_mul",
             "value_div") else
            w[1:3] if w and w[0] == "move" else w[1:6] if w and w[0] == "resize_child" else
            w[1:5] if w and w[0] == "copy_bytes" else
            [x.split(":")[1] for x in w[4].split(",") if x.startswith("v:")] if w and w[0] == "dispatch" and w[4] != "-"
            else [x.split(":")[1] for x in w[3].split(",") if x.startswith("v:")] if w and w[0] in ("call", "call_nullable") and w[3] != "-"
            else [])}
    need(used <= set(binding.values()), "graph uses a slot with no source operand")
    # Every child slot is the bound representation of exactly its source member,
    # and the shape's root is the record owner that holds them.
    if provider:
        # The record and its child are bound by the contract and the entry
        # declarations, whether or not the body names them.
        need(len(downcasts) == 1 or (borrowing and not downcasts), "provider does not name its entry record")
        if borrowing:  # evaluated only for a borrowed receiver, as in the native checker (identical traces)
            need([h for h in headers if h[:1] == ["receiver"]] == [["receiver", caller["parameter"]["mode"]]],
                 "receiver mode differs from the borrowed-receiver contract")
        # M2c: the path facts slot, and each used `size` formal bound to its scalar local.
        fact_rows = [h for h in headers if h[:1] == ["path_facts"]]
        input_rows = [h for h in headers if h[:1] == ["input_value"]]
        # The facts slot is lowered for path arithmetic and, since L3c, for every premised interface (also for a
        # provider without scalars); input rows still need declared size inputs.
        if fact_rows or input_rows:
            need((entry["arith"] or bool(entry.get("interface"))) and len(fact_rows) == 1 and len(fact_rows[0]) == 2 and
                 kinds.get(fact_rows[0][1]) == "facts" and
                 all(len(h) == 4 and h[1].isdigit() and int(h[1]) in entry["size_inputs"] and
                     kinds.get(h[2]) == "extent" and kinds.get(h[3]) == "symbol" and
                     bind(entry["size_inputs"][int(h[1])], h[2], "extent") for h in input_rows),
                 "path arithmetic declarations differ from the provider signature")
        if downcasts:
            record_var = next(iter(downcasts))
            need(bind(record_var, storage[0][1], "owner") and
                 bind(("child", record_var, entry["owned"]), storage[0][3], "owner"),
                 "downcast record is not the entry record")
    if trace is not None:
        trace["binding"] = [[s, g] for s, g in binding.items()]
    for slot, (rec, idx) in owned_rows.items():
        if borrowing and not downcasts:
            break  # an unnamed borrowed receiver: the graph touches neither the record nor its child
        tokens_ = [s for s, g in binding.items() if g == slot]
        need(len(tokens_) == 1 and isinstance(tokens_[0], tuple) and tokens_[0][0] == "child" and
             tokens_[0][2] == idx and rec == row[1] and binding.get(tokens_[0][1]) == storage[0][1],
             "owned member declaration differs from the source member")
    return {"source_sha256": sha(data), "graph_sha256": sha(graph.encode()),
            "feasible_source_paths": len(paths), "descriptor_formals": len(formals),
            **({"consumed_record": {"container": entry["type_name"], "first_member": entry["spec"]["first_member"],
                                    "record_bytes": entry["size"], "alignment": entry["spec"]["alignment"],
                                    "nullable_child": entry["spec"]["nullable"]}} if provider and not borrowing else {}),
            **({"borrowed_record": {"container": entry["type_name"],
                                    **({"designation": "direct", "const_receiver": entry["const_receiver"]}
                                       if entry.get("direct") else {"first_member": entry["spec"]["first_member"]}),
                                    "record_bytes": entry["size"], "alignment": entry["spec"]["alignment"],
                                    "nullable_child": entry["spec"]["nullable"],
                                    "mode": entry["spec"]["mode"],
                                    **({"member_writes": entry["footprints"]} if entry.get("footprints") else {})}}
               if borrowing else {}),
            **({"exported_record": {"container": entry["type_name"], "first_member": entry["spec"]["first_member"],
                                    "record_bytes": entry["size"], "alignment": entry["spec"]["alignment"],
                                    "designators": dict(sorted(designators.items())),
                                    "queries": sorted(set(entry["queries"].values()))}} if factory else {}),
            "checked": "direct shared receiver, configured predicate field identities, offsets, representations, conversions, short-circuit paths and literal returns, both field outcomes checked"
                       if provider and entry.get("atoms") else (("downcast to the container's first member, " if downcasts else
                         "the receiver reached by its access path, read only, " if provider and entry["path"] else
                         "the receiver formal only discarded or unused, ") +
                        "entry declarations against the contract and layout, " if provider else "") +
                       ("first-member result, exit declarations against the contract and layout, discarded formals, "
                        "the converted input, descriptor query purity and outcomes, size_t locals, comparisons and "
                        "their outcomes, value-sized acquisitions, value and function member stores, " if factory else "") +
                       "acquisition outcomes, descriptor copies and writes, sized acquisitions and releases, "
                       "released base displacement, null tests and literal results" +
                       (", typed record layout, declared alignment premise, member stores, loads and pointer tests, "
                        "descriptor member stores and reads, and the allocator operands that use them"
                        if typed_tags else "") +
                       (", owned members: acquisition destinations, installation, extraction, null assignment, "
                        "null tests and releases through the member" if owned_rows else ""),
            **({"sizeof_extents": dict(sorted(confirmed.items()))} if confirmed else {})}
