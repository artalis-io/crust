# `sizeof(T)` as an allocation extent

Scope: the declaration-bound allocator-instance route (`crust-contracts` with an
`allocator_acquire`/`allocator_release` contract). It was authorized as a single
bounded extension of the source pipeline, driven by the
[buffer-reader assessment](production/http-body-reader-buffer.md).

## What changed

Before this change, the size operand of an acquisition or a sized release had to
be a positive integer literal. It may now also be `sizeof(T)` with a type
operand, where T is a complete object type of constant, positive size. The
lowerer replaces it with the byte count Clang computes for T under the configured
target. That count is emitted exactly as an equal literal would be:

- `extent_literal` for an acquisition;
- `define_int` for a release.

Nothing downstream of lowering changed:

- no IR instruction;
- no kernel rule;
- no Lean definition, theorem or axiom;
- no trusted primitive;
- no ownership rule.

Code changes:

- `src/frontend/lowering.hpp`, `sizeofExtent`: the lowering itself.
- `src/admission/translation.py`, `Translation.type_sizes`: the separate
  compilation that confirms each size.
- `src/contracts/allocator_correspondence.py`: the correspondence rule.
- `src/contracts/check.py`: the wiring.

Still refused:

- `sizeof` applied to an expression (`sizeof *p`, `sizeof x`);
- arithmetic on sizes (`n * sizeof(T)`, `2 * sizeof(T)`);
- variable-length array types;
- incomplete types;
- `void` and function types;
- zero-sized (GNU empty) records;
- types that cannot be named at file scope;
- runtime sizes.

## Trust boundary

The judgment adds one explicit premise per distinct type. It appears in the
receipt's `requires`, for example:

```text
sizeof(struct padded)=12: Clang's layout of this complete type under the configured target
```

**Trusted:**

- Clang's record and type layout for the configured target. Compiled code uses
  the same layout.
- That the pinned driver's native target is the target the code is built for.

The contract driver admits only its own native target and refuses `--target`
for any other.

**Checked independently of the C++ lowerer:**

- **Correspondence.** The source correspondence reads Clang's JSON AST. It
  obtains each `sizeof(T)` from a second, separate Clang compilation: a probe
  unit that includes the unchanged frozen source and declares one enumerator per
  type. It then requires the graph's extent to equal that value. The confirmed
  values are recorded in the receipt under
  `source_correspondence.sizeof_extents`.
- **Native confirmation.** The qualification additionally compares each value
  with `sizeof(T)` evaluated by a natively compiled program.

All three routes depend on the same Clang layout engine. They are independent
of CRust's lowering, not of Clang.

**Not claimed:** that T is the type the allocation is later used as. Accesses
through allocations are outside the allocator-instance route and are refused.

## Qualification

The suite is `tests/contracts/sizeof_extents/` (`contracts/sizeof-extents` in
the canonical inventory, self-contained tier). It uses a synthetic allocator
interface, `interface/include/sx_alloc.h`, and depends on no production project.
These are qualification fixtures, never production evidence.

| Fixture | Case | Expected |
|---|---|---|
| `primitives` | `sizeof(long)`, `sizeof(char *)` | verified |
| `padding` | internal and trailing padding | verified |
| `nested` | nested record at its own alignment | verified |
| `arrays` | `sizeof(int[5])`, typedef'd array | verified |
| `typedefs` | anonymous record via typedef, typedef of typedef | verified |
| `target_layout` | `struct { char; long double; }`: 16 on arm64 macOS, 32 on x86-64 Linux | verified, per-host value |
| `mixed` | `sizeof(T)` acquire, equal literal release | verified |
| `padding_ignored` | release counts members, not padding | rejected `CR008` (kernel and Lean) |
| `wrong_type` | released with the size of another type | rejected `CR008` (kernel and Lean) |
| `incomplete` | incomplete type | unsupported (Clang error) |
| `vla` | variable-length array type | unsupported (admission audit) |
| `expression_operand` | `sizeof *allocator` | unsupported |
| `scaled` | `2 * sizeof(long)` | unsupported |
| `empty_record` | GNU empty record | unsupported |
| `void_type` | `sizeof(void)` | unsupported (Clang `-Werror`) |
| `undersized_access` | storage for `small` written as `large` | rejected `CR008` (kernel and Lean) since D3a; native AddressSanitizer reports the overflow |
| foreign targets | x86-64 / AArch64 / i686 Linux on another host | unsupported (non-native target) |

**Checks on each accepted fixture.** For each accepted fixture the suite
requires:

- **Value agreement.** The confirmed extents equal the expected table for this
  host and the natively compiled `sizeof`.
- **Trusted facts.** One trusted layout fact per type.
- **Literal twin.** The same source with each `sizeof(T)` replaced by its value
  lowers to a byte-identical graph, and that graph also verifies. This is the
  evidence that the kernel and Lean consume the extent without semantic change.
- **Mutation refusal.** Graph mutations of the acquisition extent or the
  release size are refused by correspondence.
- **Native run.** A clean run under AddressSanitizer with a size-checking
  tracker on every acquisition failure schedule.

**Checks on rejected fixtures.** Rejected fixtures are also lowered separately.
The kernel and Lean must both reject them, and the native tracker must report
the violation.

The expected-layout table records arm64 macOS and x86-64 Linux, the two
qualified hosts. On any other host the accepted fixtures fail with a note rather
than pass.

Before D3a, `undersized_access` was refused at the frontend ("unsupported
destination place"), because the allocator-instance route admitted no typed
member access. Since [D3a](typed-instances.md) the access is admitted. The
kernel and Lean now reject it with `CR008`: the record is larger than the
captured extent, and the interface declares no alignment guarantee.

## Regression

The extension changes the outcome only where the size operand is `sizeof(T)`.
Before, every such operand was refused. The existing receipts contain no
`sizeof` operands, and their correspondence records gain no new field. The full
canonical inventory was rerun with the modified build. See
[qualification.md](qualification.md) for the results.
