# Alignment derived from a public compile-time configuration constant

Status: **accepted and qualified** (set A, `95ea30d`; hosted run 47999145040).
This is a contract-schema extension. It is generic: nothing in it names a library, a header or a
constant.

## 1. The contract form

An `allocator_acquire` row may give its `alignment` as a derivation instead of
an integer:

```json
"alignment": {"derived": {
  "constant": "LIB_ALLOC_ALIGNMENT",
  "include": "lib/allocator.h",
  "configuration_header": "lib/alloc_config.h",
  "configuration_sha256": "<64 hex digits>",
  "target": "<effective target triple>",
  "provenance": {"library": "...", "revision": "...", "qualification": "..."}
}}
```

| Field | Meaning |
|---|---|
| `constant` | An object-like macro naming the published alignment |
| `include` | The public header to include for it |
| `configuration_header` | The configuration header the value depends on, by include spelling |
| `configuration_sha256` | That header's expected identity |
| `target` | The configured target ABI the binding is for |
| `provenance` | The library, its revision and its qualification evidence, copied into the receipt |

The shape admits nothing else: no extra key, no numeric value beside the
derivation, no expression. Literal integer alignments are unchanged, in form
and meaning.

## 2. Binding

Both drivers bind a derived alignment from the configured snapshot of the
analysed unit, before lowering:

- the Python/Lean qualified route (`src/contracts/derived_alignment.py`, from
  `check.py`);
- the native route (`src/frontend/native_route.cpp`, in process).

The steps are the same in both, with the same messages, in this order.
**Any failure refuses the invocation (`unsupported`). A derived alignment
never falls back to a number.**

| Step | Requirement | Refusal |
|---|---|---|
| Shape | Exactly the fields above | `malformed derived alignment contract` |
| Target | The configured effective target equals `target` | `derived alignment configured for another target` |
| Configuration header | Exactly one actual dependency of the unit ends with the header's spelling, and its snapshot digest equals `configuration_sha256` | `… is not a dependency of the analysed unit`; `… is ambiguous …`; `… differs from its recorded identity` |
| Preprocessor | From the unit's own macro table, the constant is an object-like macro chain, through parentheses, ending in one integer literal | `derived alignment constant is not defined by the analysed unit`; `… is not an object-like integer constant` |
| Constant expression | A probe unit including `include`, compiled with the same configuration over the same snapshot, lays out `char[constant]`; its size is the compiler's value | `… is not an integer constant expression of the configured compiler` |
| Agreement | The two values are equal | `derived alignment extraction mechanisms disagree` |
| Validity | A power of two up to 4096 | `derived alignment is not a power of two up to 4096` |

Lowering then receives the bound integer, so lowering, the kernel and the
resource semantics are unchanged.

**Receipt.** Every receipt records `alignment_binding`:

- the function, constant and value;
- the included header;
- the configuration header's path and digest;
- the target;
- a digest of the configured profile (flags, include, absent and system
  directories, target);
- both mechanisms' values;
- the provenance.

Its trusted premises add one line per binding, worded identically in both
routes. That line names the constant, the value, the header and its digest,
and the library revision and qualification. It ends: *the published
guarantee is a trusted behavioural premise: that the allocator, and any custom
allocator, honour it is not established*.

**Native mechanisms.**

- The macro table comes from an in-process preprocessing pass over the
  snapshot.
- The probe is compiled in process over the same snapshot. Its own text is
  admitted from the private scratch directory, and its headers come from the
  same snapshot instance.
- No other program is run.

The two mechanisms are independent evaluations, not independent compiler
implementations: both use the pinned Clang.

**Established facts and supplied references are separate.** In the receipt's
`alignment_binding`, these were **established mechanically** by the binding
in this invocation:

- `value`;
- `mechanisms` (both evaluations);
- `configuration_header` (the path and digest observed in the snapshot);
- `target`;
- `configuration_sha256`.

`provenance` (library, revision, qualification) is **supplied** by the
contract and copied verbatim. It cites external qualification references,
which the binding neither checks nor establishes. Only the header's digest
ties the two together: the binding checks it equals the contract's pinned
value.

**A literal alignment** stays a legitimate contract. Its receipt has no
`alignment_binding` and no binding premise, so it can never stand for a
mechanically bound public library guarantee.

## 3. Correspondence

When a binding is present, both independent correspondence checkers check, at
setup and in the same order:

- the configuration header is among the unit's included files, with the
  bound digest;
- the constant, evaluated from the checker's own macro table, equals the
  bound value;
- the acquisition row declares that value.

The Python checker reads the macro table from a separate preprocessing run.
The native library reads it from its own separate parse, with the header
digest from that parse's source manager. A contract and graph corrupted
together, with a forged or truthful binding, are therefore refused.

## 4. Qualification (`contracts/derived-alignment`)

A synthetic library (`tests/contracts/derived_alignment/`) is configured
differently in each case. Every case runs through both routes, which must
agree on the status, the refusal reason, the binding record and the trusted
premises:

| Control | Result, both routes |
|---|---|
| Bound constant (positive) | verified (`verified_with_trust`, `native_verified`); binding equal, with both mechanisms at 8 |
| Configuration header not a dependency | refused |
| Constant missing | refused |
| Function-like constant; non-constant value | refused |
| Invalid value (12, 8192); 0 (not a valid array size) | refused |
| Insufficient alignment (4) | bound, then `rejected` (CR008): the record needs 8 |
| Configuration mismatch (16 configured, 8 pinned) | refused: identity |
| Header substitution (an earlier include root) | refused: identity |
| Changed header contents | refused: identity |
| Mechanisms disagree (the unit redefines the constant after the header) | refused |
| Mechanisms disagree (the native qualification build skews the probe) | refused |
| Incorrect target | refused |
| Malformed: no provenance; an extra numeric key | refused |
| Coordinated contract and graph corruption (forged binding 16; truthful binding 8 with contract and graph at 16) | refused by both correspondence checkers, with identical traces |
| Unbound literal 8 substituted | verifies (literal semantics) but carries no binding provenance |

22 checks pass.

## 5. Not established

- That any allocator, including custom ones, returns storage at the published
  alignment. This is a trusted premise, as the receipt states.
- Independence from shared compiler defects: both mechanisms use the pinned
  Clang.
- Constants that are expressions rather than a macro chain to one literal.
  They are refused.
