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
"""
import re

from schema import need
from translation import sha


def check(ast, source, data, name, graph, declarations, files_sha, sizes=None, records=None):
    need(sha(data) == files_sha, "source changed during allocator correspondence")
    decls = {d["id"]: d for d in ast["inner"] if "id" in d}
    confirmed = {}

    def line(n):
        pos = n["range"]["begin"]
        need("offset" in pos and "spellingLoc" not in pos and "expansionLoc" not in pos,
             "unsupported macro evaluation site")
        return data.count(b"\n", 0, pos["offset"]) + 1

    def child(n):
        value, = n["inner"]
        return value

    def qual(n):
        return n["type"]["qualType"]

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
    need(caller.get("effect") == "scalar_function" and caller.get("evidence") == "definition" and
         isinstance(caller.get("parameter"), list) and caller["parameter"], "expected a closed descriptor caller")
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

    def source_path(choices):
        descriptors = set(formals)  # declaration ids naming descriptor storage
        owners = set()
        live = {}
        events = []
        tags = {}      # owner declaration -> struct type of the pointee
        locals_ = {}   # int local -> event index of its defining load or test
        pointer_aliases = {}  # local descriptor pointer -> the descriptor operand it copies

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
            row, members, record_id, fields = records(tags[owner], (descriptor_pointer,))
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

        def acquisition(var, call):
            need(call_target(call) in acq_ids and len(call["inner"]) == 3, "expected declared acquisition")
            args = call["inner"][1:]
            d = descriptor_ref(args[a["descriptor"]])
            size = literal_size(args[a["size"]])
            owners.add(var)
            ok = next(choices, None)
            if ok is None:
                raise MoreChoices()
            live[var] = ok
            events.append(("acquire", var, d, size, line(call)))

        def visit(n):
            k = n["kind"]
            if k == "CompoundStmt":
                return any(visit(c) for c in n.get("inner", []))
            if k == "DeclStmt":
                v = child(n)
                need(v["kind"] == "VarDecl" and not v.get("storageClass") and "init" in v,
                     "unsupported automatic declaration")
                init = child(v)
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
                call = strip(init, "BitCast")
                need(qual(v).endswith("*") and not qual(v).startswith("const") and call["kind"] == "CallExpr",
                     "unsupported local declaration")
                if re.fullmatch(r"struct [A-Za-z_]\w* \*", qual(v)):
                    tags[v["id"]] = qual(v)[:-2]
                acquisition(v["id"], call)
                return False
            if k == "BinaryOperator":
                need(n["opcode"] == "=", "unsupported assignment")
                dst, rhs = n["inner"]
                dst = strip(dst)
                if dst["kind"] == "DeclRefExpr" and dst["referencedDecl"]["id"] in owners:
                    acquisition(dst["referencedDecl"]["id"], strip(rhs, "BitCast"))
                    return False
                if dst["kind"] == "MemberExpr" and dst.get("isArrow") and ref(child(dst)) in owners:
                    owner, idx, members = member_of(dst)
                    kind = members[idx][0]
                    if kind == "desc":
                        events.append(("dstore", owner, idx, descriptor_ref(rhs), line(dst)))
                        return False
                    if kind == "ptr":
                        events.append(("pstore", owner, idx, pointer_constant(rhs), line(dst)))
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
                aliases(d, line(dst))
                return False
            if k == "CallExpr":
                need(call_target(n) in rel_ids and len(n["inner"]) == 4, "unaccounted call")
                args = n["inner"][1:]
                d = descriptor_ref(args[r["descriptor"]])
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
                base = ref(ptr)
                need(base in owners, "release operand is not a tracked pointer")
                events.append(("release", base, d, size, offset, line(n)))
                return False
            if k == "IfStmt":
                test, yes, *no = n["inner"]
                neg = test["kind"] == "UnaryOperator" and test["opcode"] == "!"
                var = ref(child(test) if neg else test)
                need(var in owners, "branch does not test an acquired pointer")
                events.append(("test", var, line(test)))
                return any(visit(c) for c in ([yes] if live[var] != neg else no))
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

        need(visit(body), "incomplete closed function path")
        return events

    paths = []

    def explore(choices):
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
    kinds = {h[1]: h[2] for h in headers if h[:1] == ["slot"]}
    extents = {h[1]: int(h[2]) for h in headers if h[:1] == ["extent_literal"]}
    instances = [h[1] for h in headers if h[:1] == ["allocator_instance"]]
    record_rows = [h for h in headers if h[0] in ("typed_record", "integer_record")]
    alignments = {h[1]: int(h[2]) for h in headers if h[:1] == ["allocator_alignment"]}
    if typed_tags:
        need(len(typed_tags) == 1 and records is not None, "one configured record per invocation")
        row, members, _, _ = records(next(iter(typed_tags)), (descriptor_pointer,))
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
    need(headers[:2] == [["crust-ir", "1"], ["scalar_function", "int", headers[1][2]]] and
         all(h[0] in ("crust-ir", "scalar_function", "allocator_instance", "size_bits", "extent_literal", "slot",
                      "typed_record", "integer_record", "allocator_alignment")
             for h in headers) and len(instances) == len(set(instances)) == len(formals) and
         all(kinds.get(i) == "allocator" for i in instances) and
         all(kinds.get(k) == "symbol" for k in extents) and
         [h[1] for h in headers if h[0] == "slot"] == [str(n) for n in range(len(kinds))],
         "unexpected graph prerequisites")

    def member_ops(w, kind_check):
        # Member operands must equal the independently derived declaration.
        idx = int(w[3])
        need(w[2] == "0" and idx < len(members), "member outside the configured record")
        kind, bits, offset, _ = members[idx]
        kind_check(kind, bits, offset, w)
        return idx

    def graph_path(choices):
        events, defs, live, loans = [], {}, {}, {}
        pc = 0
        while True:
            ops = blocks[pc]
            for j, w in enumerate(ops):
                op = w[0]
                if op in ("try_alloc_sized", "present", "edges"):
                    need(j == len(ops) - 1, "misplaced control transfer")
                    if op == "edges":
                        _, target = w
                    elif op == "present":
                        _, slot, loc, yes, no = w
                        events.append(("test", slot, int(loc[1:])))
                        target = yes if live[slot] else no
                    else:
                        _, slot, inst, key, loc, yes, no = w
                        need(j >= 1 and ops[j-1][0] == "allocator_require" and ops[j-1][2] == inst and
                             ops[j-1][3] == loc and kinds.get(slot) == "owner" and yes == no,
                             "acquisition lacks its descriptor check")
                        ok = next(choices, None)
                        need(ok is not None, "graph acquisitions differ from source")
                        live[slot] = ok
                        events.append(("acquire", slot, ops[j-1][1], extents[key], int(loc[1:])))
                        target = yes
                    need(pc < int(target) < len(blocks), "unsupported control edge")
                    pc = int(target)
                    break
                if op == "return_value":
                    need(j == len(ops) - 1 and len(w) == 3, "malformed return")
                    events.append(("return", defs[(w[1], w[2])]))
                    return events
                if op == "return_int":
                    need(j == len(ops) - 1 and len(w) == 2, "malformed return")
                    events.append(("return", int(w[1])))
                    return events
                loc = int(w[-1][1:])
                if op == "define_int":
                    defs[(str(pc), str(j))] = int(w[1])
                elif op == "allocator_require":
                    need(j == len(ops) - 2, "descriptor check outside an acquisition")
                elif op == "allocator_copy":
                    events.append(("copy", w[1], w[2], loc))
                elif op == "allocator_invalidate":
                    events.append(("invalidate", w[1], loc))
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
                    need(j + 2 < len(ops) and ops[j+1][0] in ("load_member", "test_pointer", "load_descriptor") and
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
        actual = graph_path(iter(choices))
        need(len(actual) == len(expected), "source and CFG execution sites differ")
        for position, (s, g) in enumerate(zip(expected, actual)):
            need(s[0] == g[0], "source and CFG event kinds differ")
            if s[0] == "acquire":
                need(bind(s[1], g[1], "owner") and operand(s[2], g[2]) and s[3:] == g[3:],
                     "acquisition operand, extent or site differs")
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
            elif s[0] in ("store", "pstore", "load", "ptest"):
                need(bind(s[1], g[1], "owner") and s[2:] == g[2:], "typed member access differs")
            else:
                need(s == g, "returned result differs")
    used = {n for b in blocks for w in b for n in ([w[1]] if w and w[0] in
            ("try_alloc_sized", "present", "allocator_copy", "allocator_invalidate", "release_sized",
             "store_member", "store_pointer", "store_descriptor", "shared") else [])}
    need(used <= set(binding.values()), "graph uses a slot with no source operand")
    return {"source_sha256": sha(data), "graph_sha256": sha(graph.encode()),
            "feasible_source_paths": len(paths), "descriptor_formals": len(formals),
            "checked": "acquisition outcomes, descriptor copies and writes, sized acquisitions and releases, "
                       "released base displacement, null tests and literal results" +
                       (", typed record layout, declared alignment premise, member stores, loads and pointer tests, "
                        "descriptor member stores and reads, and the allocator operands that use them"
                        if typed_tags else ""),
            **({"sizeof_extents": dict(sorted(confirmed.items()))} if confirmed else {})}
