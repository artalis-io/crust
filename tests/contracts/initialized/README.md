# Empty-inventory constructor and opaque borrowing client

The two translation units are a restricted verification fixture. The provider obtains size_t from the ordinary C11 stddef.h header. The driver checks its definition against the compilation target. The public client sees an incomplete struct declaration and three ordinary function prototypes. The constructor sets a scalar capacity, allocates a child with that actual size, writes two bytes, and exports ownership. The other two bytes remain outside the public read guarantee. A root allocation failure returns null. A child allocation failure releases the root before returning null. The getter returns a shared pointer into the initialized child. The destructor releases the child and root.

Use the general contract driver and the version 4 overlay.

```sh
build/src/contracts/crust-contracts \
  --source tests/contracts/initialized/provider.c \
  --client tests/contracts/initialized/client.c \
  --contracts tests/contracts/initialized/effects.json \
  --lean /path/to/lean-4.19.0/bin/lean
```

## Source and contract subset

Version 4 uses the existing package contract grammar with four function roles. A construct function returns a nullable owning pointer. A consume function requires definition evidence. A borrow_bytes function identifies the resource and the private owned field that implements its public byte span. A client starts with an empty inventory. Construct and client take no arguments. Function and field names come from declarations in the overlay. Multiple fields may be owned. Each owned_bytes entry names its own size field and declares positive literal extent and initialized_prefix postconditions. These quantities use the target size_t width.

A constructor must allocate the root at the compiler-established complete record size. Its byte allocations must use positive representable extents. A direct store to a tracked unsigned char field subscript uses a constant offset and an unsigned-byte-representable integer literal. The checked CFG grants an exclusive one-byte window, records the actual write, and ends the window. Scalars storing capacities produce separate extent_set operations. A successful export checks every owned byte field, its actual allocation extent, its capacity and its initialized prefix. The model conservatively rejects writes beyond a gap in its tracked prefix. Null exits check discharge of the open inventory. Partial raw struct byte initialization, padding, symbolic offset calculations and arbitrary helper effects are outside this source profile.

The public client first saves the constructor result to an automatic pointer. It may branch on that pointer or its logical negation. A shared getter result must be bound to a local const unsigned char pointer. A constant indexed read must fit the public prefix. Lexical scope exit ends the associated permission. The admitted program uses the checked destructor through its public name. Unknown calls, pointer casts, untracked aliases and ordinary ownership-bearing copies fail closed.

## Evidence and assumptions

The constructor and destructor receive separate typed CFG judgments. The getter checks a direct return of the declared field, relative to the actual receiver parameter. The client receipt records representation-independent operations for its two result branches. The linked whole-lifecycle CFG substitutes the checked constructor and destructor, preserving each distinct return and branch destination. Successfully returning the package enters the public nonnull continuation. A null return enters the null continuation. This closed graph starts with no owner or initialized bytes. It retains actual initialization stores, bounds and scalar writes. Its client read relies on the proved getter guarantee, even if the constructor wrote additional data. The implementation uses graph substitution; it does not yet support separately distributing and importing an arbitrary proof-carrying constructor summary.

The receipt inventories nullable allocation and release primitives, allocator family, ABI and environment assumptions. The supplied allocator must return a fresh appropriately aligned base of the requested extent on success. A family-compatible release retires it exactly once. There is no concurrent or reentrant modification and no unmodeled escape. The native harness separately checks the two failure outcomes and successful disposal. The Lean checker checks the supplied graphs. Source-side binding, frozen translation-unit admission, native sizes, calls, control edges, getter projection and graph substitution retain correspondence obligations. The byte-store validator independently checks the field, offset, width and mode for each admitted source store.
