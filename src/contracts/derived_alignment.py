"""Allocation alignment derived from a public compile-time configuration constant.

An `allocator_acquire` contract row may state its alignment as derived, instead
of as an integer:

    "alignment": {"derived": {
        "constant": "LIB_ALLOC_ALIGNMENT",            # an object-like macro
        "include": "lib/allocator.h",                 # the public header that defines it
        "configuration_header": "lib/alloc_config.h", # the configuration header it depends on
        "configuration_sha256": "<64 hex>",           # that header's expected identity
        "target": "<effective target triple>",        # the configured target ABI
        "provenance": {"library": "...", "revision": "...", "qualification": "..."}}}

`bind` derives the value from the configured snapshot of the analysed unit,
before lowering. Lowering then receives the bound integer, so it is unchanged.
Literal integer alignments keep their meaning. A derived alignment that cannot
be bound is refused; it never falls back to a number.

1. **Target.** The configured effective target must equal the contract's.
2. **Configuration header.** Exactly one dependency of the analysed unit ends
   with the configuration header's spelling, and its snapshot digest equals the
   recorded identity.
3. **Preprocessor.** The constant is evaluated from the analysed unit's own
   macro table: an object-like macro chain, through parentheses, ending in one
   integer literal.
4. **Constant expression.** A probe unit including the header, compiled with
   the same configuration over the same snapshot, lays out
   `char[constant]`; its size is the compiler's value.
5. **Agreement.** The two values must be equal.
6. **Validity.** A power of two up to 4096.

The native route (`src/frontend/native_route.cpp`) implements the same
procedure in process, with the same refusal messages and order. The published
guarantee behind the constant stays a trusted premise: binding the value does
not prove that an allocator honours it.
"""
import hashlib
import json
import re

from schema import Unsupported

KEYS = {"constant", "include", "configuration_header", "configuration_sha256", "target", "provenance"}
PROVENANCE = {"library", "revision", "qualification"}
HEADER = re.compile(r"[A-Za-z0-9_][A-Za-z0-9_.-]*(/[A-Za-z0-9_][A-Za-z0-9_.-]*)*\.h")
LITERAL = re.compile(r"(0[xX][0-9a-fA-F]+|0[0-7]*|[1-9][0-9]*)([uU]?[lL]{0,2}|[lL]{1,2}[uU])")
PROFILE_KEYS = ("flags", "include_dirs", "absent_include_dirs", "system_dirs", "target")


def refuse(message):
    raise Unsupported(message)


def derived(row):
    """The derived specification of an allocator_acquire row, or None."""
    if not isinstance(row, dict) or row.get("effect") != "allocator_acquire":
        return None
    alignment = (row.get("parameter") or {}).get("alignment")
    return alignment["derived"] if isinstance(alignment, dict) and "derived" in alignment else \
        (alignment if isinstance(alignment, dict) else None)


def validate(alignment):
    """The derived specification, or a refusal: the shape admits nothing else."""
    spec = alignment.get("derived") if isinstance(alignment, dict) and set(alignment) == {"derived"} else None
    ok = isinstance(spec, dict) and set(spec) == KEYS and \
        isinstance(spec["constant"], str) and re.fullmatch(r"[A-Za-z_]\w*", spec["constant"]) and \
        all(isinstance(spec[k], str) and HEADER.fullmatch(spec[k]) and ".." not in spec[k]
            for k in ("include", "configuration_header")) and \
        isinstance(spec["configuration_sha256"], str) and re.fullmatch(r"[0-9a-f]{64}", spec["configuration_sha256"]) and \
        isinstance(spec["target"], str) and spec["target"] and \
        isinstance(spec["provenance"], dict) and set(spec["provenance"]) == PROVENANCE and \
        all(isinstance(v, str) and v for v in spec["provenance"].values())
    if not ok:
        refuse("malformed derived alignment contract")
    return spec


def configuration_digest(profile):
    return hashlib.sha256(json.dumps({k: profile[k] for k in PROFILE_KEYS}, sort_keys=True,
                                     separators=(",", ":")).encode()).hexdigest()


def evaluate_macro(macros, name, depth=0):
    """An object-like macro chain, through parentheses, to one integer literal; else None."""
    if depth > 16 or name not in macros:
        return None
    function_like, tokens = macros[name]
    if function_like:
        return None
    while len(tokens) >= 2 and tokens[0] == "(" and tokens[-1] == ")" and balanced(tokens[1:-1]):
        tokens = tokens[1:-1]
    if len(tokens) != 1:
        return None
    token = tokens[0]
    if re.fullmatch(r"[A-Za-z_]\w*", token):
        return evaluate_macro(macros, token, depth + 1)
    match = LITERAL.fullmatch(token)
    if not match:
        return None
    digits = match.group(1)
    return int(digits, 16) if digits[:2].lower() == "0x" else int(digits, 8) if digits.startswith("0") and len(digits) > 1 \
        else int(digits)


def balanced(tokens):
    level = 0
    for t in tokens:
        level += t == "("
        level -= t == ")"
        if level < 0:
            return False
    return level == 0


def configuration_header(spec, dependencies, digests):
    """The analysed unit's one dependency spelled as the configuration header, checked."""
    suffix = "/" + spec["configuration_header"]
    matches = [p for p in dependencies if p.endswith(suffix)]
    if not matches:
        refuse("derived alignment configuration header is not a dependency of the analysed unit")
    if len(matches) > 1:
        refuse("derived alignment configuration header is ambiguous in the analysed unit")
    if digests.get(matches[0]) != spec["configuration_sha256"]:
        refuse("derived alignment configuration header differs from its recorded identity")
    return matches[0]


def bind(row, *, target, profile, dependencies, digests, macros, constant_expression):
    """The binding record of one derived row.

    `dependencies` are the analysed unit's actual dependency paths and `digests` their snapshot
    digests; `macros` is the unit's macro table {name: (function_like, tokens)};
    `constant_expression(include, constant)` is the configured compiler's layout value of
    `char[constant]` in a probe unit including `include`, or None if it is not a constant.
    """
    spec = validate(row["parameter"]["alignment"])
    if target != spec["target"]:
        refuse("derived alignment configured for another target")
    header = configuration_header(spec, dependencies, digests)
    if spec["constant"] not in macros:
        refuse("derived alignment constant is not defined by the analysed unit")
    preprocessor = evaluate_macro(macros, spec["constant"])
    if preprocessor is None:
        refuse("derived alignment constant is not an object-like integer constant")
    compiled = constant_expression(spec["include"], spec["constant"])
    if compiled is None:
        refuse("derived alignment constant is not an integer constant expression of the configured compiler")
    if compiled != preprocessor:
        refuse("derived alignment extraction mechanisms disagree")
    if not (0 < preprocessor <= 4096 and preprocessor & (preprocessor - 1) == 0):
        refuse("derived alignment is not a power of two up to 4096")
    return {"function": row["function"], "constant": spec["constant"], "value": preprocessor,
            "include": spec["include"], "configuration_header": {"path": header, "sha256": digests[header]},
            "target": target, "configuration_sha256": configuration_digest(profile),
            "mechanisms": {"preprocessor": preprocessor, "constant_expression": compiled},
            "provenance": spec["provenance"]}


def premise(binding):
    """The trusted premise a binding adds to the receipt (the native route words it identically)."""
    p = binding["provenance"]
    return (f"{binding['function']} alignment {binding['value']} bytes is {binding['constant']}, bound from "
            f"{binding['configuration_header']['path']} (sha256 {binding['configuration_header']['sha256']}) of "
            f"{p['library']} at {p['revision']} ({p['qualification']}), evaluated in the configured profile by "
            f"preprocessing and by constant expression; the published guarantee is a trusted behavioural premise: "
            f"that {binding['function']} and any custom allocator honour it is not established")


def bound_rows(rows, bindings):
    """The rows lowering receives: each derived alignment replaced by its bound value."""
    by_function = {b["function"]: b["value"] for b in bindings}
    out = []
    for row in rows:
        if derived(row) is not None:
            row = json.loads(json.dumps(row))
            row["parameter"]["alignment"] = by_function[row["function"]]
        out.append(row)
    return out


def parse_macros(text):
    """`clang -dM -E` output as {name: (function_like, replacement tokens)}."""
    table = {}
    token = re.compile(r"[A-Za-z_]\w*|0[xX][0-9a-fA-F]+[uUlL]*|\d+[uUlL]*|\S")
    for line in text.splitlines():
        match = re.match(r"#define ([A-Za-z_]\w*)(\([^)]*\))?(?: (.*))?$", line)
        if match:
            table[match.group(1)] = (match.group(2) is not None, token.findall(match.group(3) or ""))
    return table
