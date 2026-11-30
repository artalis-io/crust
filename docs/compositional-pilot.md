# Buffer-reader construction and ownership

The acceptance target is the real kl_http_body_reader_buffer, including its returned interface and the destructor invoked through that interface. Its public allocator is an instance with a vtable and a context. Comparing one allocation function name with one release function name loses the context. Comparing just the vtable also conflates distinct contexts using the same dispatch functions.

## Provenance and construction

Each successful allocation has a fresh logical identity, an allocator origin, and a live owner. A match means that the verifier can establish that the same stable allocator capability is supplied to the consuming operation. Different formal allocator parameters can alias at runtime. A refusal to match two parameters means the checker cannot establish equality across all calls. It does not prove the two runtime addresses are unequal. Two typed wrappers may share a capability. A region parent link establishes a lifetime relationship and has a different meaning from allocator origin.

In the source profile, a creator of a shallow aggregate must return fresh storage carrying no hidden owning obligation. A field can start with indeterminate bytes. Its first allowed ownership store initializes it. An owning field must have a unique nonoverlapping projection from a known live parent. Whole-struct copies, unions, overlapping children, address arithmetic, aliases through unverified code and bytewise manipulation would invalidate a tree of places. They require rejection. When child ownership is consumed, pointer bits remaining in C storage carry no permission. A destructor that inspects those bits needs an initialized value with a suitable C lifetime, even when no owning obligation remains.

The executable Lean specification in formal/lean/Construction.lean distinguishes uninitialized, null, moved, destroyed and occupied field states. It checks four equations about extracting an installed field and discharging a two-level object. The deep rule consumes child then parent and checks both allocator instances. These are rules for an isolated object with no outstanding loans. Alignment of the frontend and C++ kernel with this model remains open. In particular, unused model states or transitions do not extend the supported source syntax.

## Interface projection obligation

An interface view needs a logical allocation identity, a declared member path, its complete enclosing type, its lifetime and a permission mode. A borrowing projection keeps the enclosing owner's obligation and freezes conflicting operations until the loan ends. An owning projection transfers the entire enclosing ownership tree, including the allocator obligations of installed fields. The interface address by itself is insufficient evidence of that transfer.

Keel returns &br->base. A destructor receives a KlHttpBodyReader pointer and recovers a KlHttpBufReader pointer. Another implementation of the same interface can designate a different enclosing type. A sound recovery rule needs evidence that the handle was minted for this specific embedding and that the callback target matches it. A first-member address can coincide with the enclosing object's address even though their destruction contracts differ. Direct free of the interface cannot be justified by address equality. Binding or overwriting the destructor callback must be accounted for throughout the handle lifetime. The current C profile rejects this production return and indirect dispatch.

## Native evidence from the actual checkout

The fixture tests/keel/reader_lifecycle.c links the unmodified Keel factory, callback and allocator dispatch. A sized allocator tracks the two live allocations and checks releases against their addresses, sizes and required order. The three executions force first-allocation failure, second-allocation failure, and complete construction followed by base->destroy(base). On success the test also checks that the base points into the allocated reader, the returned object retains the original allocator, and its data points to the second allocation.

Run from the CRust repository with the sibling Keel checkout:

```sh
clang -std=c11 -O1 -g -fsanitize=address,undefined -Wall -Wextra -Werror -pedantic-errors \
  -I../keel/include tests/keel/reader_lifecycle.c ../keel/src/allocator.c \
  ../keel/src/protocols/http/http_body_reader_buffer.c -o /tmp/crust-keel-reader
/tmp/crust-keel-reader
```

All three executions passed on the host configuration with LLVM 22.1.8. This exercises the real Keel headers. CRust's static driver still rejects the unmodified TU at preprocessing. Dynamic evidence covers only these selected executions. The pilot does not exercise growth through realloc, another backend, or a Cosmopolitan build.

## GPT review prompt

> Review the CRust diff, its field and allocator semantics, the actual Keel HTTP buffer-reader source, and the guarantee matrix as an independent compiler engineer. Trace the owner, allocation identity, allocator instance, field initialization and live loans through both allocation failures and a successful return. Check whether allocator aliases, incompatible context instances, conditional joins, whole-parent access, deep destruction, or reused parent storage could cause a false acceptance. For each suspected defect, give a minimal C or typed IR regression and the expected verdict. Distinguish static verification, trusted effects, finite runtime evidence and Lean theorems. Explain exactly what would justify recovery of the enclosing reader and destruction through its interface. Identify the smallest missing obligation before claiming the real factory verified.

## Production evidence still needed

The intended annotation-only pilot would designate the existing factory and buf_destroy, mark the allocator input, describe the allocator/size behavior of kl_malloc and kl_free, mark data as an owned field and base as an interface member, and specify that the factory returns an owning interface and buf_destroy consumes it. Those annotations alone cannot currently make the real bodies pass. The remaining lowering obligations include sized void-pointer allocation, char buffers, nullable field stores, ordinary metadata assignments, the checked allocator validation helper, construction of the callback table, the enclosing-object conversion, and the indirect destructor call. To cover buf_on_data as well would require realloc with success/failure identity changes and byte-copy and bounds contracts. No whole-factory trust entry is appropriate.

CRust now handles borrowed first-member views with integer-only payloads. The immutable callback-table rule checks a single statically resolved deep destructor target; the parent and child still undergo their ordinary consuming checks. Keel stores callbacks in a mutable per-object table and calls through its base pointer. Converting that call into an immutable-table call would change the program under study. Qualification requires proving which callback was installed on each constructor path, how its argument carries enclosing-object authority, and that intervening mutation and escape cannot invalidate the proof.

The native harness is also available through CTest. Configure with `-DCRUST_KEEL_SOURCE=/absolute/path/to/keel` to compile the two real Keel translation units as test inputs. The M7 owning-return profile can export a checked first-member obligation for an integer-only enclosing layout. It explicitly reports that an allocator parameter must remain stable through final release. The full Keel return combines an owning buffer field, allocator storage and mutable callbacks. Static composition of those effects remains open.
