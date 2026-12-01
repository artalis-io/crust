# HTSlib acquisition boundary

`client.c` builds an empty record with the unmodified HTSlib functions in the parent fixture. The client owns the record allocation as soon as `malloc` succeeds. `ks_initialize` establishes two zero counts and a null child. The first `kputc` calls `ks_resize` with that null child. Successful allocation establishes three bytes of capacity. The two indexed stores initialize the character and the terminating zero. An allocation failure leaves an empty record suitable for `ks_free`. After the first view read, the second resize preserves the child on failure and replaces it on success. Only the failure branch reuses the first pointer. Both paths destroy the child before the record.

The ASan/UBSan native harness drives eight combinations of root failure, initial-child failure, growth failure and success with same-address or distinct-address replacement configured. Only successful replacement exercises the address selection. The harness checks return values, replacement retirement and final allocation inventory. Same-address replacement uses a test allocator with extra physical space and models its specified lifetime effect. The C allocator's own realloc behavior on a particular platform cannot be inferred from this experiment.

`check.py` attempts static verification from a closed entry. The acquired-byte contract admits positive replacement and release primitives on an existing resource. Its first refusal is the missing primitive contract for root allocation. At the acquired-profile baseline the remaining obligations were as follows.

* The initial owner inventory is empty. The acquired profile opens a non-null parent and every child already live. Its ABI requires a caller-owned parameter.
* The first allocation through a null child must acquire a fresh owner with a checked byte extent. CFG `try_alloc_with` records provenance but lacks a size operand. CFG `try_replace` requires a live old allocation.
* The first indexed write into newly allocated storage needs permission to initialize a proven in-bounds byte. The profile only admits returned views inside an already established initialized prefix. The length post-increment and the terminator write must establish the concrete new prefix.
* The constructor must export those facts to the view client. Currently CFG `extent_relation` opens existing child/count relations in mutate/drop mode. The graph well-formedness check rejects it in construct mode. The existing client uses length 1 and capacity 8 at entry. Actual kputc on the empty string first establishes length 1 and capacity 3, so that client certificate cannot be linked unchanged.

The version 4 restricted constructor now implements sized nullable creation, initialized-prefix updates and checked constructor postconditions. This fixture still needs nullable-input replacement and verified index/metadata updates in the real source. The separate probe_closed.py exercises v4 contract admission. See [verified initialization](../../../../docs/verified-initialization.md). Independent client code could then use those exported facts. The only fresh source here is the test client and allocator harness. The fixture uses the existing pinned HTSlib headers and supplies no independent frozen-kernel application result.

Run the included cases on the qualified host with a built crust-contracts driver and a system include directory using the following commands.

```sh
clang -std=c11 -fsanitize=address,undefined -Itests/g3/hts/upstream \
  tests/g3/hts/construction/native.c -o /tmp/crust-hts-acquisition
/tmp/crust-hts-acquisition
python3 tests/g3/hts/construction/check.py \
  --driver build/src/contracts/crust-contracts --system "$(xcrun --show-sdk-path)/usr/include"
```
