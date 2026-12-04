# Keel allocator alignment: contract assessment

Status: read-only assessment, 2026-12-04. Keel was not modified. No alignment
premise has been added to any CRust overlay or contract.

Source: Keel at the pinned revision `10fad33`, read from a `git archive` export.

## Why it matters

[D3a](../typed-instances.md) admits typed record access to allocations made
through a declared allocator interface only when the interface's contract
declares an alignment guarantee. CRust never infers alignment. Keel's
interface declares none, so typed access to `KlHttpBufReader` through
`kl_malloc` is refused. This assessment asks what Keel's contract actually is,
and what it should say.

## Findings

Each finding is labelled by the strength of its evidence:

- **Documented:** a guarantee stated by Keel.
- **Implementation evidence:** what the code observably does.
- **Assumption:** about allocator callbacks that users supply.

| Question | Finding | Kind |
|---|---|---|
| Public interface | `include/keel/allocator.h`: `malloc` is "Allocate size bytes". No alignment is stated for `kl_malloc` or `kl_realloc`. `kl_allocator_ops_valid` checks only that the three hooks are non-null. The README invites arena and pool allocators without mentioning alignment. | Documented: **nothing** |
| `kl_malloc`, `kl_realloc`, `kl_free` | Pure dispatch to the hooks (`src/allocator.c`). No header, no pointer adjustment, no check. Size 0 is passed through. | Implementation |
| Default allocator | `allocator_default_stdlib.c` wraps C `malloc`/`realloc`/`free`, which return storage suitably aligned for any type with fundamental alignment (`alignof(max_align_t)`). | Implementation, inherited from ISO C |
| Freestanding builds | `-DKEEL_FREESTANDING` omits the stdlib default, and the server refuses a null allocator. The in-tree UEFI integration uses `AllocatePool`, whose alignment comes from the UEFI specification, not from Keel. | Implementation, plus a platform assumption |
| In-tree custom allocators | About 40 test, fuzz and example allocators. All obtain host `malloc` blocks, some with reuse or always-move `realloc`. There is no bump or arena allocator in-tree. One test allocator offsets its result past a size header (details recorded privately). | Implementation |
| Strictest type Keel allocates itself | 8 bytes on 64-bit targets: pointers, `size_t`, `uint64_t`, `sockaddr_storage`, `cmsghdr`. No type with alignment above 8 is allocated through `kl_malloc` in-tree. | Implementation |
| Strictest public Keel type | `KlHttpServer`, through a `long double` member of a union: 16 on x86-64 and aarch64 Linux. It is always caller-allocated in-tree. | Implementation |
| Implicit reliance | Keel depends on base alignment it never states:<ul><li>watcher pointers are tagged in their low bit, which needs at least 2-byte alignment;</li><li>heap control buffers and the datagram slot block rely on the base alignment of `kl_malloc` results;</li><li>heap structures contain `_Alignas(cmsghdr)` members.</li></ul> | Implementation: **undocumented reliance** |

**Conclusion.** Keel already relies implicitly on `kl_malloc` returning
storage aligned for the fundamentally aligned types it places there, and in
practice that means at least 8 bytes on 64-bit targets. It does not document
the reliance, and it cannot guarantee it for user-supplied callbacks.

Two in-tree implementations appear inconsistent with a contract of
`alignof(max_align_t)` on some targets, though consistent with a weaker one.
They are recorded privately and were reported for review before any production
change is recommended.

## Recommended contract (for Keel to decide; not adopted)

The contract should not assume one universal number. It should be a named,
per-target property of the allocator interface:

1. **Keel declares a constant** in `allocator.h`, for example
   `KL_ALLOC_ALIGNMENT`, and documents: "every successful `kl_malloc` and
   `kl_realloc` returns storage whose address is a multiple of
   `KL_ALLOC_ALIGNMENT`. A user-supplied hook must honour it."
2. **Hosted default:** `_Alignof(max_align_t)`, which the stdlib default
   allocator already meets.
3. **Freestanding:** the platform integration defines the value it can honour.
   For UEFI's `AllocatePool` that would be 8. Keel must then not place a type
   with greater alignment in such storage.
4. **Keel enforces its own reliance.** Static assertions that every type Keel
   allocates through the interface has `_Alignof(T) <= KL_ALLOC_ALIGNMENT`.
   Optionally, a debug-mode check of returned addresses.
5. **`realloc`** preserves the guarantee for the new block.

A per-type contract ("aligned for the type the caller will use") would be
more general. But the allocator cannot see the type, so it cannot be honoured
or checked. A single named bound can.

## Trust boundary for CRust

No overlay premise will be added until such a contract exists.

If Keel adopts a named constant:

- the overlay could declare `"alignment"` as **the value of that constant for
  the configured target**;
- source correspondence would confirm the value from Keel's own header, by the
  same separate probe compilation used for `sizeof`;
- the receipt would record it as a declared contract premise of the Keel
  interface, not a property proved of any allocator implementation.

Native execution establishes nothing here: the default allocator happens to
over-align, which proves nothing about other hooks.

## Remaining composition restrictions (from D3a)

The allocator-instance profile still excludes:

- local providers;
- `shape`: aggregate packages and owned children, needed by D3c;
- shared inputs;
- projections;
- extent relations;
- typed scalar graphs.

Also unchanged:

- typed cells require no owned-children tree (`p.shape.isNone`);
- `resize` requires local entries and no record.

Each stays until a qualified step needs it lifted.
