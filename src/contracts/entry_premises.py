"""Entry premises E1-E7 of a consumed-record provider: the trust inventory.

The authoritative representation of a provider's entry contract is its
contract row's `entry` object (container, first member, alignment, descriptor,
owned and extent members, nullability), together with the function, its
formal and the record's size. Lowering reports which premises its graph relies
on as structured keys only. This module derives both:

* `keys` is what lowering must report, exactly. A missing, extra or
  differently parameterized premise is refused before any receipt is written.
* `render` is the receipt text, derived from the same representation.

`REQUIRED` lists, per premise, the elements of the frozen contract
(docs/production/buf-destroy-provider.md §3) that every rendering must state.
The `contracts/entry-trust-inventory` check enforces it.
"""

PREFIX = "crust.entry."


def keys(function, formal, entry, record_bytes):
    """The structured premise keys lowering must report for this contract."""
    e = entry
    head = f"{function}.{formal}={PREFIX}"
    direct = e.get("designation") == "direct"  # DC1/DC2: the direct premises E1d, E2d, E4d
    return {
        head + f"E1{'d' if direct else ''} record={e['container']} extent={record_bytes} alignment={e['alignment']}",
        head + ("E2d receiver=direct" + (" const" if e.get("const_receiver") else "") if direct else
                f"E2 first_member={e['first_member']}"),
        head + (f"E3 loan mode={e['mode']}" if e.get("mode") else "E3 transfer"),
        head + f"E4{'d' if direct else ''} descriptor={e['descriptor']}",
        head + f"E5 owned={e['owned']} nullable={int(bool(e['nullable']))}",
        head + f"E6 owned={e['owned']} extent={e['extent']}",
        head + "E7 loans=none",
        *([head + "E13 predicate=" + e["predicate"]] if e.get("predicate") else []),
        *([head + "E8 scalars=" + ",".join(e["scalars"])] if e.get("scalars") else []),
        *[head + "E9 " + relation_key(r) for r in e.get("relations", [])],
        *([head + f"E10 initialized={e['initialized']}"] if e.get("initialized") else []),
        *([head + "E11 interface=" + interface_key(e)] if e.get("interface") else []),
        *[head + key for key, _ in path_rows(e, formal)],
    }


def path_rows(e, formal):
    """L3d: (key, text) of the imported-interface provenance (E12) and of the access path's premises: one row per
    dereference (P0..Pn+1), and the separate identity (I1), non-interference (N1) and temporal (T1) rows."""
    rows = []
    factory = (e.get("interface") or {}).get("factory")
    if factory:
        rows.append((f"E12 factory={factory}",
                     f"E12 interface provenance: the interface of E11 is the one the factory {factory} exported for R's "
                     f"lifetime, imported as a premise; neither that export nor the binding of a slot to its provider is "
                     f"established here (see the bound providers)"))
    path = e.get("path")
    if not path:
        return rows
    steps = path["steps"]
    rows.append(("P0 root", f"P0 path root: formal {formal} is non-null and designates a live, readable object of its "
                            f"declared type throughout the call; a trusted caller premise, not established here"))
    for k, step in enumerate(steps, 1):
        # E2: a member reached through embedded struct members is spelled with its path (`req.body_reader`)
        m, d = ".".join([*step.get("within", []), step["member"]]), step.get("designates")
        a = step.get("accessor")  # S1-B
        rows.append((f"P{k} member={m}" + (f" designates={d}" if d else "") + (f" accessor={a}" if a else ""),
                     f"P{k} path step: the object the previous step designates has member {m}, initialized and readable "
                     f"at entry and written by no one during the call (stable); its value designates a live, readable "
                     + (f"{d} object: the contract's explicit designation of the void * value, not inferred from the "
                        f"conversion" if d else "object of the member's declared pointee type")
                     + "; a trusted premise, not established here"
                     + (f" (read through {a}, whose body both checkers establish is exactly this member's load cast to "
                        f"{d} *: the expansion is checked, the designation stays the premise)" if a else "")))
    n = len(steps) + 1
    rows.append((f"P{n} receiver nullable={int(bool(path['nullable']))}",
                 f"P{n} receiver: the last step's value is "
                 + ("either null or " if path["nullable"] else "")
                 + "the address of R's first member, R the record of E1"
                 + ("; the null alternative premises nothing and establishes nothing: the actual null test selects it, "
                    "and no dereference or dispatch is admitted on it" if path["nullable"] else "")))
    # S1-C: a null entry condition is its own trusted premise (a non-null one is P1's and adds none).
    cond = e.get("condition")
    if cond and cond["null"]:
        rows.append((f"Q1 condition member={cond['member']} designates={cond['designates']} accessor={cond['accessor']} "
                     f"null=1",
                     f"Q1 entry condition: formal {formal}'s member {cond['member']} is null at entry and written by no "
                     f"one during the call (stable), so its read through {cond['accessor']} (whose body both checkers "
                     f"establish is exactly that member's load cast to {cond['designates']} *) is null; a trusted "
                     f"premise selecting this entry alternative, not established here. Under it the source's test of "
                     f"that value is decided and only the selected branch is analysed; nothing is claimed for "
                     f"executions where it fails"))
    # E2: each declared member write of a path object: its writability and its separation from R, R's child and
    # every other object are premised; its disjointness from the same object's path member is checked.
    for a in [a for a in e.get("accesses", []) if a["access"] == "write"]:
        m = ".".join([*a.get("within", []), a["member"]])
        held = ".".join([*steps[a["level"]].get("within", []), steps[a["level"]]["member"]])
        obj = f"formal {formal}" if a["level"] == 0 else f"the object step P{a['level']} designates"
        rows.append((f"W{a['level']} write={m}",
                     f"W{a['level']} member write: the object {obj} designates is writable at member {m} during the "
                     f"call, and that member's bytes lie outside R, R's owned child and every other object the path "
                     f"reaches; a trusted caller premise, not established here (only the bytes' disjointness from "
                     f"{held} in the same object is checked, from the configured layout)"))
    for c in e.get("imports", []):  # S2: each imported read-only call
        rows.append((f"C{c['argument']} import={c['function']}",
                     f"C{c['argument']} imported call: {c['function']}, called with the object " + (f"formal {formal}" if c["argument"] == 0 else f"step P{c['argument']}") + " designates, is a trusted imported contract, not verified: it preserves every tracked object, its lifetime, permission and loans, the access path's storage and the interface bindings, writes nothing the caller observes, and returns an unconstrained int, used only in a condition; a trusted premise, not established here"))
    rows.append(("I1 identity",
                 "I1 receiver identity: every read of the path in the call reads the same storage with no intervening "
                 "write " + ("to that storage " if any(a["access"] == "write" for a in e.get("accesses", [])) else "") +
                 "in the function (checked in the source by both correspondence checkers) and, by the stability "
                 "of P1-P%d, yields the same value; structural equality of the expressions alone is not relied on"
                 % len(steps)))
    rows.append(("N1 interference",
                 "N1 non-interference: no other agent reads or writes R, its owned child or any object on the access "
                 "path during the call; a trusted premise, separate from E3's permission and from T1"))
    rows.append(("T1 temporal",
                 "T1 temporal authority: R is not destroyed, and its interface not replaced, before the call returns; "
                 "the lifecycle that installs and clears the receiver is premised, not established; a trusted premise, "
                 "separate from E3 and N1"))
    return rows


def interface_key(e):
    """L3c: the slots and their provider ids, by slot name."""
    return ",".join(f"{k}:{v}" for k, v in sorted(e["interface"]["slots"].items()))


def e11_text(e):
    """E11 (L3c): the receiver's premised interface."""
    slots = ", ".join(f"slot {k} bound to provider {v}" for k, v in sorted(e["interface"]["slots"].items()))
    return (f"E11 interface: R->{e['first_member']}'s function-pointer table carries the interface ({slots}); a trusted "
            f"entry premise (the factory's established binding, carried by contract closure, or imported), not "
            f"established here; it grants no ownership, loan or dispatch authority, which E3 and each call's admission "
            f"state separately")


def relation_key(r):
    a, b = r["le"]
    return (f"{r['if_positive']}>0=>" if "if_positive" in r else "") + f"{a}<={b}"


def e8_text(e):
    """E8 (M2b): the declared scalar members hold symbolic entry values."""
    members = ", ".join("R->" + m for m in e["scalars"])
    tied = (f"; R->{e['extent']}'s entry symbol is the child's captured extent K of E6 (one symbol, by the extent "
            f"relation; when the child is null it is only a size_t value)" if e["extent"] in e["scalars"] else "")
    return (f"E8 scalars: {members} are initialized at entry; each holds a value of type size_t, an entry symbol of "
            f"its own, independent of every other unless a relation (E9) states otherwise{tied}; no other member is "
            f"initialized by this premise")


def e9_text(r):
    """E9 (M2b): one declared relation between entry values."""
    a, b = r["le"]
    body = (f"if R->{r['if_positive']} > 0 then R->{a} <= R->{b}" if "if_positive" in r else f"R->{a} <= R->{b}")
    return (f"E9 relation: at entry, {body}; a trusted entry premise about the entry values, not established here "
            f"and not an exit guarantee; it says nothing of later contents of these members")


def e10_text(e):
    """E10 (M4): the owned child's initialized prefix at entry."""
    m = e["initialized"]
    return (f"E10 initialized prefix: at entry, when C exists, the first R->{m} bytes of C are initialized (R->{m}'s "
            f"entry value); a trusted entry premise, not established here; at every normal return the same bound over "
            f"the current values is an exit obligation, checked (see the guarantees)")


def exit_ensures(entry):
    """M4: the declared exit obligations, mechanically checked at every normal return."""
    lines = []
    for r in entry.get("exit_relations", []):
        a, b = r["le"]
        body = (f"if R->{r['if_positive']} > 0 then R->{a} <= R->{b}" if "if_positive" in r else f"R->{a} <= R->{b}")
        lines.append(f"declared exit relation: at every normal return, {body}, over the members' current values, "
                     f"entailed by the path facts at that return")
    if entry.get("initialized"):
        m = entry["initialized"]
        lines.append(f"declared initialized prefix: at every normal return, the first R->{m} bytes (its current value) "
                     f"of the current owned child are initialized, from premise E10 and, across a resize, only under "
                     f"the interface's declared content preservation (R5) and up to the replacement's requested extent; "
                     f"bytes written during the call count only through a checked copy that extends a contiguous prefix "
                     f"(no gap), up to its end")
    if any(a["access"] == "write" for a in entry.get("accesses", [])):
        # E2: the declared member writes, checked in the source by both correspondence checkers.
        names = ", ".join(f"{'.'.join([*a.get('within', []), a['member']])} (path level {a['level']})"
                          for a in entry["accesses"] if a["access"] == "write")
        lines.append(f"declared member writes: the call writes, of the access-path objects, only {names}, each with "
                     f"an integer literal or a declared value formal, never through another pointer; each member's "
                     f"configured bytes are disjoint from its object's path member (checked), so the path, the "
                     f"receiver identity and every interface binding are unaffected; no value of a written member is "
                     f"claimed, and no fact depends on one")
    if any(a["access"] == "read" for a in entry.get("accesses", [])) or entry.get("imports"):
        # S2: unmodelled conditions over declared reads and imported calls.
        reads = [".".join([*a.get("within", []), a["member"]]) for a in entry.get("accesses", []) if a["access"] == "read"]
        lines.append("unmodelled conditions: every condition over " +
                     ", ".join([*(f"the declared read {r}" for r in reads),
                                *(f"the imported call {c['function']}" for c in entry.get("imports", []))]) +
                     " is taken either way (both successors are verified); no value of a read or call result is "
                     "claimed, stored or returned, and no fact depends on one")
    return lines


def render(function, formal, entry, record_bytes):
    """The receipt's E1-E7 descriptions, in order."""
    e = entry
    t, f, r = e["container"], formal, "R->"
    head = f"{function}.{formal}={PREFIX}"
    child = r + e["owned"]
    if e["nullable"]:
        e5 = (f"{child} is either null, owning nothing, or a live allocation C owned by R through that member, "
              f"captured from I with captured extent K > 0 (both states verified)")
    else:
        e5 = f"{child} is a live allocation C owned by R through that member, captured from I with captured extent K > 0"
    if e.get("designation") == "direct":
        lines = direct_render(function, formal, entry, record_bytes, e5)
        if e.get("predicate"):
            lines.append(head + "E13 conditional field reads require valid initialized representations, read permission and no interference for the call. Offsets are configured bytes. nz, zero, eq0 and ne0 use signed int32. eq and ne use unsigned enum32. No Boolean or enumerator restriction. Predicate " + e["predicate"])
            if e["predicate"].startswith("all,live,"):
                lines = [line.replace("other use than member access", "other use than a null test and member access")
                         + " [live receiver only, null requires no record or child and returns 0]" for line in lines]
        return lines
    return [
        head + f"E1 record {t}: R is a live allocation holding exactly one complete {t} object; the record is the "
               f"whole allocation, with captured extent {record_bytes} bytes (sizeof({t})); its layout is the "
               f"configured, source-checked one; its base is aligned to at least {e['alignment']} bytes "
               f"(an entry precondition, not established by any cast and not an allocator guarantee)",
        head + f"E2 receiver: {f} is non-null and equals &R->{e['first_member']} (the first member, at offset 0, "
               f"checked against the source); the object at {f} is that member of the live R of E1 (premised; "
               f"offset 0 alone does not establish it); {f} and the downcast pointer designate one resource R "
               f"with one owner",
        head + (e3_loan(e["mode"]) if e.get("mode") else
                "E3 ownership: the caller transfers R and every child R owns to the call, and all are discharged "
                "at every normal exit; no other place owns R or its child, and none holds an outstanding loan of "
                "either"),
        head + f"E4 descriptor: {r}{e['descriptor']} is initialized and references descriptor storage D that "
               f"stays valid, live and unmodified by other agents during the call and designates allocator "
               f"instance I; R and its child were captured from I; their captured provenance is fixed by this "
               f"premise, independently of later contents of {r}{e['descriptor']}",
        head + "E5 owned child: " + e5,
        head + f"E6 extent: when C exists, {r}{e['extent']} holds K; the relation names this member of this "
               f"record lifetime and this child's identity; any write to {r}{e['extent']}, and any move, release "
               f"or replacement of C or R, ends it; {r}{e['extent']} keeps one authoritative representation, its "
               f"typed cell",
        head + "E7 permissions: no outstanding loan or view of R or its child at entry",
        *([head + e8_text(e)] if e.get("scalars") else []),
        *[head + e9_text(r) for r in e.get("relations", [])],
        *([head + e10_text(e)] if e.get("initialized") else []),
        *([head + e11_text(e)] if e.get("interface") else []),
        *[head + text for _, text in path_rows(e, formal)],
    ]


def e3_loan(mode, direct=False):
    """E3 of a borrowed receiver: the caller lends R and keeps its ownership."""
    permission = ("the call may read R and its child, and writes, releases, moves or replaces none of them "
                  "(every cell of R is unchanged at every return)" if mode == "shared" else
                  "the call may write R's members and its child within the admitted record operations")
    given = ("given back in its entry lifetime (its identity; no allocation of R is claimed) with E1d and E4d-E6"
             if direct else "given back in its entry lifetime with E1 and E4-E6")
    return (f"E3 loan ({mode}): the caller lends R and every child R owns for the call and keeps their ownership; "
            f"{permission}; at every normal return R is {given} "
            f"re-established, checked at every return on the actual exit state; no other place owns R or its "
            f"child, and none holds an outstanding loan of either")


def direct_render(function, formal, entry, record_bytes, e5):
    """DC1/DC2: the direct-record premises. R is storage holding one complete record, not an allocation: only the
    owned child carries allocator provenance (DirectRecord.lean, dc1_root_allocation_unobservable)."""
    e = entry
    t, f, r = e["container"], formal, "R->"
    head = f"{function}.{formal}={PREFIX}"
    const = (f"; {f} is declared const {t} *: a shared loan only, and const premises no ownership, deep immutability "
             f"or absence of interference" if e.get("const_receiver") else "")
    return [
        head + f"E1d record {t}: R designates storage holding exactly one complete {t} object, live for the whole call, "
               f"of {record_bytes} bytes (sizeof({t})); its layout is the configured, source-checked one; it is aligned "
               f"to at least {e['alignment']} bytes; R is not premised to be an allocation: no allocation identity, "
               f"allocator instance or whole-allocation claim is made for R, which may reside in stack, static, "
               f"embedded or heap storage (the model's root allocation evidence is unobservable: DirectRecord.lean) "
               f"(an entry precondition, not established by any cast and not an allocator guarantee)",
        head + f"E2d receiver: {f} is non-null and is R itself (direct designation: its declared type is a pointer to "
               f"{t}, checked against the source); no projection, cast or other use than member access; {f} "
               f"designates one resource R with one owner" + const,
        head + e3_loan(e["mode"], direct=True),
        head + f"E4d descriptor: {r}{e['descriptor']} is initialized and references descriptor storage D that stays "
               f"valid, live and unmodified by other agents during the call and designates allocator instance I; R's "
               f"child was captured from I, and R's own storage provenance is not premised; the child's captured "
               f"provenance is fixed by this premise, independently of later contents of {r}{e['descriptor']}",
        head + "E5 owned child: " + e5,
        head + f"E6 extent: when C exists, {r}{e['extent']} holds K; the relation names this member of this "
               f"record lifetime and this child's identity; any write to {r}{e['extent']}, and any move, release "
               f"or replacement of C or R, ends it; {r}{e['extent']} keeps one authoritative representation, its "
               f"typed cell",
        head + "E7 permissions: no outstanding loan or view of R or its child at entry",
        *([head + e8_text(e)] if e.get("scalars") else []),
        *[head + e9_text(x) for x in e.get("relations", [])],
        *([head + e10_text(e)] if e.get("initialized") else []),
    ]


# Elements of the frozen contract each premise must state (case-sensitive
# substrings, with {placeholders} filled from the contract row).
REQUIRED = {
    "E1": ["live allocation", "complete {container} object", "whole allocation", "captured extent {bytes} bytes",
           "configured, source-checked", "aligned to at least {alignment} bytes", "not established by any cast",
           "not an allocator guarantee"],
    "E2": ["non-null", "&R->{first_member}", "offset 0", "checked against the source", "premised",
           "one resource R with one owner"],
    "E3": ["transfers R and every child", "discharged at every normal exit", "no other place owns",
           "outstanding loan"],
    "E4": ["R->{descriptor}", "unmodified by other agents", "designates allocator instance I",
           "captured from I", "independently of later contents of R->{descriptor}"],
    "E5": ["R->{owned}", "owned by R through that member", "captured from I", "K > 0"],
    "E6": ["R->{extent} holds K", "this member", "this child's identity", "any write to R->{extent}",
           "move, release or replacement of C or R", "one authoritative representation"],
    "E7": ["no outstanding loan or view of R or its child at entry"],
}
NULLABLE_REQUIRED = ["either null, owning nothing", "both states verified"]
# E8 and E9 (M2b), present only with declared scalars and relations.
SCALARS_REQUIRED = ["initialized at entry", "type size_t", "an entry symbol of its own",
                    "unless a relation (E9) states otherwise"]
EXTENT_SCALAR_REQUIRED = ["is the child's captured extent K of E6"]
RELATION_REQUIRED = ["at entry", "a trusted entry premise", "not an exit guarantee",
                     "says nothing of later contents"]
# E10 (M4), present only with a declared initialized-prefix member.
INITIALIZED_REQUIRED = ["at entry", "the first R->{initialized} bytes of C are initialized", "a trusted entry premise",
                        "exit obligation"]
# DC1/DC2: the direct premises, in place of E1, E2 and E4.
DIRECT_REQUIRED = {
    "E1d": ["complete {container} object", "{bytes} bytes", "configured, source-checked",
            "aligned to at least {alignment} bytes", "not premised to be an allocation",
            "no allocation identity, allocator instance or whole-allocation claim", "stack, static, embedded or heap",
            "not established by any cast", "not an allocator guarantee"],
    "E2d": ["non-null", "is R itself", "pointer to {container}", "checked against the source",
            "one resource R with one owner"],
    "E4d": ["R->{descriptor}", "unmodified by other agents", "designates allocator instance I",
            "child was captured from I", "own storage provenance is not premised",
            "independently of later contents of R->{descriptor}"],
}
CONST_REQUIRED = ["shared loan only", "premises no ownership, deep immutability or absence of interference"]
DIRECT_LOAN_REQUIRED = ["no allocation of R is claimed", "E1d and E4d-E6"]
# E3 of a borrowed receiver, in place of REQUIRED["E3"].
LOAN_REQUIRED = ["lends R and every child", "keeps their ownership", "given back in its entry lifetime",
                 "re-established", "checked at every return", "no other place owns", "outstanding loan"]
SHARED_REQUIRED = ["writes, releases, moves or replaces none", "every cell of R is unchanged"]


def missing(lines, entry, record_bytes):
    """Required elements absent from a rendered inventory, as (premise, element) pairs."""
    fill = dict(entry, bytes=record_bytes)
    by_premise = {}
    for line in lines:
        if PREFIX not in line:
            continue
        name = line.split(PREFIX, 1)[1].split(" ", 1)[0]
        by_premise.setdefault(name, []).append(line)
    gaps = []
    required = dict(REQUIRED)
    direct = entry.get("designation") == "direct"
    if direct:
        for k in ("E1", "E2", "E4"):
            del required[k]
        required.update(DIRECT_REQUIRED)
        if entry.get("const_receiver"):
            required["E2d"] = DIRECT_REQUIRED["E2d"] + CONST_REQUIRED
    if entry.get("predicate"):
        required["E13"] = [entry["predicate"], "valid initialized", "read permission", "no interference"]
        if entry["predicate"].startswith("all,live,"):
            required["E13"].append("live receiver only")
    if entry.get("scalars"):
        required["E8"] = SCALARS_REQUIRED + (EXTENT_SCALAR_REQUIRED if entry["extent"] in entry["scalars"] else [])
    if entry.get("relations"):
        required["E9"] = RELATION_REQUIRED
    if entry.get("initialized"):
        required["E10"] = INITIALIZED_REQUIRED
    for premise, elements in required.items():
        text = " ".join(by_premise.get(premise, []))
        if premise == "E3" and entry.get("mode"):
            elements = LOAN_REQUIRED + (SHARED_REQUIRED if entry["mode"] == "shared" else []) + \
                (DIRECT_LOAN_REQUIRED if direct else [])
        wanted = elements + (NULLABLE_REQUIRED if premise == "E5" and entry["nullable"] else [])
        gaps += [(premise, w.format(**fill)) for w in wanted if w.format(**fill) not in text]
    return gaps


class Incomplete(ValueError):
    """Lowering's premise keys differ from the contract's, or a rendering omits a required element."""


def validate(trust, function, formal, entry, record_bytes):
    """Replace lowering's premise keys in `trust` by the derived descriptions.

    Refuses unless the reported keys are exactly the contract's and the
    rendering states every required element."""
    reported = {t for t in trust if "=" + PREFIX in t}
    expected = keys(function, formal, entry, record_bytes)
    if reported != expected:
        raise Incomplete("entry trust inventory differs from the contract's entry premises: missing "
                         f"{sorted(expected - reported)}, unexpected {sorted(reported - expected)}")
    lines = render(function, formal, entry, record_bytes)
    gaps = missing(lines, entry, record_bytes)
    if gaps:
        raise Incomplete(f"entry trust inventory omits required elements: {gaps}")
    return sorted(set(trust) - reported) + lines
