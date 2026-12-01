# From an empty inventory to the first borrowed read

The version 4 overlay verifies a restricted C constructor in one translation unit and a client with an incomplete public struct tag in another. The client imports no owner, capacity or initialized bytes. Its example provider allocates a record, sets its capacity to four, acquires a child allocation, writes two bytes, and returns the owner. Its getter exposes two readable bytes. Its destructor releases the child before the record.

| Constructor path | Facts at return |
|---|---|
| Record allocation fails | Null result and no owner |
| Record succeeds, child fails | Record released, null result and no owner |
| Both succeed | One parent, one live child of the required family, capacity four and initialized prefix of at least two bytes |

The client takes a shared view only on the nonnull result. Leaving its lexical scope ends the permission. Reading index two violates the public contract even if the private implementation wrote there. On disposal the client must reach an empty inventory. The source and contract fixture contains a positive test and a mutation for this distinction. [Fixture](../tests/contracts/initialized)

## What the proof checks

* A sized creation splits the CFG into success and failure edges. Success introduces a fresh base, a family, a positive extent token and a guaranteed initialized prefix of zero. It never uses numerical pointer equality to determine freshness. A move transports all these facts. Allocator freshness and alignment are external assumptions.
* A constructor capacity place begins uninitialized. An actual scalar assignment establishes its value. Export checks the equality between the stored capacity, the child allocation extent and the declared extent. The complete-record allocation uses the native checked sizeof of its record tag. Its fields carry separate state. Struct padding is outside the initialization claim.
* An initializing byte store requires an active exclusive interval of the correct backing allocation. The checker validates the window using the target size width. The write must overlap or adjoin the initialized prefix. The new guaranteed prefix is the maximum of its old length and the write end. Bytes elsewhere remain unproved. An independently examined indexed assignment in the source must account for each emitted write.
* Each successful export must establish the declared prefix. Failure exits discharge live owners. The shared getter must return the declared field of the receiver. The linker substitutes distinct constructor exits and the verified destructor CFG into the client. A separate public check limits every source index to the promised prefix. Consequently, changing the private representation may change the linked proof graph even when client source and public behavior are stable.
* Lean independently checks the supplied graphs and entry-state witnesses. It checks both nullable successors, initialized-state transfer and all return obligations. The getter's C body, graph substitution, C integer conversions, native AST coverage, and the mapping of C declarations to CFG slots retain separate correspondence obligations. The store validator shares Clang's AST and the declaration-to-slot map with the lowerer. It independently checks the field slot, width, offset and permission against serialized instructions. It cannot prove that Clang captured every C effect.

Run the fixture with the contract driver from a frontend-enabled build. The optional Lean argument checks the constructor, consuming implementation and linked client witnesses.

```sh
build/src/contracts/crust-contracts \
  --source tests/contracts/initialized/provider.c \
  --client tests/contracts/initialized/client.c \
  --contracts tests/contracts/initialized/effects.json \
  --lean /path/to/lean-4.19.0/bin/lean
```

The participating primitives provide synchronous nullable allocation of suitably aligned disjoint live storage and compatible release. The receipt inventories the actual primitive names and families. It assumes the linked definitions match the checked units, and excludes reentry, concurrency and external retention. Initialized object representation establishes no claim about application data, strings or parser state.

## HTSlib boundary

The prior acquired HTSlib judgment starts with a heap-owned record, one distinct live child, capacity eight and an initialized prefix of one. Its entry precondition is still part of that receipt. The closed test instead reaches `ks_initialize` with a newly allocated record, then `kputc` calls `ks_resize` on a null child. The first successful growth from zero requests three bytes. The two indexed stores initialize the character and terminator.

The v4 production probe reports `unsupported` at contract admission for `replace_positive`. The specific semantic gap is the same primitive acting as fresh sized creation on null input and as replacement on live input. The first append additionally uses an assignment chain, a post-incremented metadata index, and a plain char pointer. The restricted source profile supports a direct unsigned-char field and literal-offset stores. The complete production constructor remains open. The separately tested acquired judgment and native fault harness retain their original scope. [Upstream source](../tests/g3/hts/upstream/kstring.h) · [Closed probe](../tests/g3/hts/construction/probe_closed.py)

## G3.5 boundary

Arithmetic consolidation can proceed for checked evaluation of scalar values, literal-size conversions and overflow-safe bounds. Keep its output as evidence supplied to the existing ownership transitions. Supporting HTSlib end to end also requires composing nullable allocation and replacement for a single call, with an explicit preservation rule for initialized bytes after successful replacement. Arithmetic reasoning by itself cannot establish either effect. No symbolic slices, asynchronous effects or unrestricted initialization writes are required for the restricted constructor.

## Local qualification

On arm64 Darwin with Clang 22.1.8, the final ASan/UBSan build passed all 95 CTests. The consumer-free build passed all 44 and replayed the closed lifecycle with production consumer directories absent. The native harness exercised success and both allocation failures. Twenty annotation checks and six ordinary C11 compile/link/run configurations passed.

The source suite exercised 28 constructor/client cases. Five deliberate changes to byte-store lowering were detected against unchanged source. C++ and Lean 4.19 agreed on 27 initialization graphs. Lean accepted seven genuine witnesses and rejected eight corrupted witnesses or graphs. The actual restricted C fixture produced three additional independently accepted CFG witnesses for construction, consumption and the linked client. The existing formal and differential workflow also passed.

The initial replay of the older 88-test suite overlapped working-tree edits. Several checks detected changing verifier inputs and a historical view-profile adapter regression. The adapter was corrected and the complete final suite was run from a fresh build. The original consumer-free baseline reproduced separately with 38 tests, and its 82 view/projection graphs agreed under independent replay. Qualification of the new code is local.
