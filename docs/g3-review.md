# G3 independent review

## Replacement and projection

The review exercised the typed CFG through its text reader and the annotated C frontend through its normal CLI. Both suites require their positive controls to verify. For negative cases they require an ownership diagnostic or an explicit unsupported verdict. A parsing failure, process crash or missing receipt cannot satisfy a positive control.

The CFG review ran 29 cases on the address- and undefined-behavior-sanitized kernel. Seven verified and 22 were refused. A pinned view prevented replacement. Parking relinquished permission to read. After positive-size replacement failed, the old view could resume. The success path could obtain and read a fresh view. Reinstalling the replacement into the old owning slot at the same extent still prevented the original view from resuming. Failure after a preceding success could not restore the retired view. A joined graph exercising both outcomes rejected an unconditional resume.

Other cases covered moving an owner with a parked or active view, outstanding ordinary loans, a conflicting intervening acquisition, two live allocations with the same range, explicit permission, destruction, zero-size replacement and unsigned 32- and 64-bit range arithmetic. The positive boundary case bound four bytes at offset 12 in a 16-byte backing allocation. The checker refused a one-byte overrun and an offset-plus-length wrap. Each bound comes from a CFG entry assumption in this suite. Applying a graph to C additionally requires a checked connection to the actual live allocation and target width. Reading initialized data requires a further initialized-range or representation obligation.

The projection suite ran ten C programs against the existing annotation frontend. Both the original and the renamed provider verified under their creation contract. Eight invalid or unsupported source variants were refused, including projection after moving the owner, projection during an exclusive borrow, projection through a different enclosing type with the same layout, nonzero offset, and a return expression that retained an alias. The annotated frontend also refused undischarged owned children and nested pointer payloads. These results cover the projected return expression. They provide no linked cross-unit or consuming-destructor judgment.

The linked declarative projection suite ran eight separate provider/client pairs. The provider with reordered private fields after the interface received the same verdict as the original and the client's serialized CFG was byte-identical. Both successful receipts verified the destructor definition. The suite refused union overlap, a client redefining the public layout, an opaque cast in place of the declared address-of projection, a leaked child, a stale client spelling and a second attempt to recover ownership using the transferred handle. Several refusals are conservative, including an alternate recovery spelling that a more expressive alias analysis might admit.

The upstream public-view review verified a no-op resize followed by use of the original view and then a growing resize. Evaluating the retired pointer, even by casting it to void, was rejected. Three more cases refused joined stale use, stale-address comparison and an untracked pointer copy. Reading the original view after the public backing-release function also failed. An isolated no-op method call initially received an unsupported verdict because the correspondence checker counted the unreachable replacement site. The larger positive control reaches that same site in another invocation. A syntax-level call-site census cannot distinguish reachability across different invocations.

Reproduce the review from the repository root.

```sh
python3 tests/g3/review_lifetimes.py build/src/kernel/crust-ir
python3 tests/g3/review_projection.py build/src/frontend/crust
python3 tests/g3/review_link.py build/src/contracts/crust-contracts
python3 tests/g3/review_public_views.py --driver build/src/contracts/crust-contracts \
  --system "$(xcrun --show-sdk-path)/usr/include"
```

## Independent source obligations

The BitNet backend session owns a GPU graph, an embedded value graph and a reallocated scratch array. Its ensure operation returns the scratch pointer through an output parameter. Each call supplies an element width while the resource tracks capacity in elements. If a call establishes a 16-byte allocation for 16 one-byte elements, a later request for four eight-byte elements can take the existing-capacity branch. Its success cannot establish that 32 bytes are accessible. Proving a varying-width view for this API requires a relation to the actual allocation's byte extent or an established stable-width precondition. Whether production callers maintain a stable width is a separate question. Other obligations include representable signed doubling, a nullable initial array and nonoverlapping output storage.

Keel's buffer-reader factory returns the address of the first embedded interface. The destructor recovers the private allocation and releases a separate child through an instance-sensitive sized allocator. A sound projected-owner judgment must retain the private inventory, the allocator instance, child extent and installed callback identity behind the public handle. First-member layout alone establishes none of the last three obligations. The historical specialized receipt retains its scope.

## External binding integrity

A further review trial changed the spelling of the external release operation and used an assembly label to direct it to a different linker symbol. The prequalification byte-view driver accepted the trial. The final declaration checker is shared by the package and byte-view profiles. It cross-checks the actual symbol and declaration attributes. The retained C source trial reports `unsupported linkage: dispose`. This was a false acceptance at a trust boundary, separate from the conservative refusals above.

## Frozen adoption attempts

The G3 profile evaluated BitNet at ab9e8e8661 and refused the incomplete record-field inventory. The first-member contract probe evaluated Keel at 10fad33835 and refused admission of the private record. Its public base also carries callback capabilities, and destruction requires an instance-sensitive sized allocator. Neither probe reached a body judgment. The full machine-readable receipts contain the attempted contracts, source hashes and frozen engine manifest. Reproduce both using `tests/g3/review_adoption.py`.
