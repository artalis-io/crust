# Scoped range permissions

`Range.lean` specifies a sequential IR operating on one already live backing resource. A verifier instance fixes the backing identity. Its state records the backing generation, positive or zero byte extent, initialized length, live permissions and (optionally) the current callback ticket. Tickets are scoped to the current interpreter instance. Cross-instance transfer is outside the language; numeric ticket values can coincide between instances. Each view carries a fresh ticket, backing generation, start, count and shared or exclusive permission. The initialized object occupies the prefix of length `used`. Content validity means the same physical initialized bytes remain available without conflicting writes. Applications with content-dependent interpretations, parser states or nested backing resources need additional validity predicates.

## Operations

- `share` and `exclusive` lend a contained range. The overlap check uses half-open intervals. Empty ranges may coexist. A shared loan excludes conflicting writes, and an exclusive loan excludes conflicting reads and writes. Rejection ends a path. The C++ check uses subtractive bounds before any addition.
- `read` and `through` access a relative subrange through a live ticket. Writing requires an exclusive ticket. `sub` transfers a view into a contained subview, retires the source ticket and issues a fresh ticket of the same mode. Parent suspension and simultaneous access through a mutable parent are outside this model. `end` retires the ticket. No retired identifier is allocated again.
- `write` requires an initialized range with no overlapping loan. `move` moves bytes inside initialized storage, requires no exclusive loan overlapping the source and no loan overlapping the destination, and admits overlap between source and destination (memmove semantics). Copy with nonoverlap would require an additional source/destination disjointness check. The interpreter tracks permissions without modeling byte values.
- `append` initializes a suffix within existing capacity. Existing views retain their tickets and contents. `trim` changes the logical length and requires all live views, including empty endpoints, to remain contained. `trim,0` models a length reset. `compact,k` moves the suffix after the first k bytes down to zero and truncates the logical interval. Conflicting live views must end first; an allocation generation alone cannot prove freshness after compaction. A parser view with a logical token tied to the next parser call needs an explicit end before advancing the protocol.
- `replace` accepts only an unloaned backing, positive new size and enough capacity for the initialized prefix. Successful replacement advances the generation even for the same extent and numerical address. `fail` models the positive-size allocation contract that preserves the original backing. `destroy` requires all loans to have ended. Region reset across multiple allocations is unsupported.
- `enter` temporarily issues a read-only callback ticket. During the call only relative reads on this ticket and callback exit are allowed. Reentrant calls, writes, destruction, asynchronous retention and `escape` reject. Exit retires the scoped ticket and preserves preexisting loans. This is a closed IR contract. Admission of arbitrary C callbacks still requires proof of the body's effects and output lifetime. Keel multipart PART_DATA returns a view from a pull API.

## Evidence and boundaries

Lean checks eight theorems on conflicting exclusive access, disjoint permissions, subview bounds, escape, callback destruction, explicit termination, scoped termination and append preservation. View.lean separately proves properties of the earlier one-prefix window model. The initial range state for differential execution has eight bytes of capacity, six initialized bytes and no outstanding loans. The C++ implementation consumes decimal uint64 operands and every accepted arithmetic operation stays representable. Proofs over mathematical naturals require the source layer to prove or check size_t conversion, extent bounds and physical C object liveness. The finite C++ trace length bounds fresh-ticket and generation counters.

Run the checker and comparison with:

```sh
lean formal/lean/Range.lean
python3 tests/differential/range.py lean build/src/package/range_trace
```

Across 7,264 traces, all intermediate states, tickets, loan inventories, generation and first-rejection positions agreed. The suite enumerates a 19-operation alphabet through length three, then asserts 24 targeted outcomes including multiple compactions, touching exclusive intervals, stale tickets following callback return and replacement, and uint64 boundary values. 6,026 traces rejected. This comparison is between two implementations of the range IR. It does not validate lowering of a C callback, storage effect or parser loop.
