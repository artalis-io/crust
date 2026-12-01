# G3.6 conditional byte allocation

A version 4 byte-package constructor can call an external primitive with C signature `void *(void *, size_t)`. Its overlay declares the allocator family and the effect of a null **result on live input**. For example:

```json
{"effect":"resize_nullable_positive","family":"heap","on_live_failure":"preserve"}
```

The other admitted failure policy is `consume`. The two policies have the same success behavior. Choose the policy for the linked implementation. The verifier checks the call against this declaration; the behavior of an external implementation is a trust assumption recorded in the receipt. A local primitive definition cannot be hidden behind this contract.

| Input | Result | Resource obligations after the call |
|---|---|---|
| Known null | Null | Input and result remain null; neither owns storage. |
| Known null | Non-null | The result owns fresh storage of the requested byte extent. Its initialized prefix is zero. |
| Live byte owner | Null | Under `preserve`, the old owner, extent, initialized bytes and eligible parked views survive. Under `consume`, the lifetime ends and the old owner and its views become unusable. |
| Live byte owner | Non-null | The old lifetime ends, its parked views expire, and the result owns the new lifetime in the same allocator family. Its initialized prefix is the smaller of the old prefix and the new byte extent. |

`set_null` initializes a vacant ownership-bearing place explicitly. A moved or uninitialized pointer cannot be supplied as a null argument. The common `try_resize` terminator takes separate input and result places, an allocator, a positive byte-extent key, the failure policy and the two result edges. A conflicting live loan prevents the call even on a run where the primitive would have failed. A stale pointer cannot resume after the owner moves back to its original place or its address is reused.

## Numerical and formal scope

The C adapter admits a fresh local byte-pointer destination, a literal null or direct owned-field base, and an independently recovered positive constant of target type `size_t`. The literal CFG profile requires a positive representable byte extent under its supplied 32- or 64-bit target. Negative conversions, zero-size behavior, unknown integer values, unrecognized pointer effects and arbitrary byte copies have no new admission rule.

`Consumer.reached_resize_branches` derives a positive extent, a defined transfer and reachability of **both** outcomes from literal-profile acceptance at a reachable resize. `resize_from_null` and `resize_live_inventory` describe the resulting stores, including preserved and consumed failures. `byte_resize_at_reused_address` gives old-view invalidation under the primitive's fresh-lifetime contract even when the addresses compare equal. These theorems use the existing resource store, initialized-prefix semantics and allocation identity assumptions. Constructor postconditions are checked by the existing package seal against the actual stored allocation and writes.

The G3.5 symbolic evaluator, target interpretation and theorem assumptions retain their scope. Typed symbolic graphs containing this new terminator are refused. Individual literal request checks can succeed in a linked program whose other operations still exclude the whole-graph arithmetic verdict. The witness records the policy, allocation operands, instruction block and both successor PCs. A witness for a different policy fails even on an execution where the two policies would have identical outcomes. Changing the graph and producing an entirely new valid witness still requires independent source-contract correspondence.

## Source qualification

The [restricted C constructor](../tests/contracts/conditional/provider.c) allocates its parent, sets the child to null, acquires two bytes, initializes both with actual writes, and replaces the child with four bytes. Its verified postcondition permits a two-byte initialized prefix. The [opaque client](../tests/contracts/conditional/client.c) starts empty, reads through the public getter, ends the borrow and invokes the verified destructor. The C source suite exercises both failure contracts and rejects incorrect cleanup, missing initialization, wrong extent, wrong allocator and zero size. The graph suite separately exercises reads after failed and successful replacement, disallowed stale access, shrinkage and newly grown bytes.

At the G3.6 baseline, HTSlib 1.21 remained a production blocker. Its unmodified first append requests three bytes, initializes byte zero with the character and byte one with a terminator. The subsequent call requesting 32 bytes asks the allocator for 48. With the new primitive contract the G3.6 closed-entry probe reached its next refusal, `only initialized zero supported`. The actual length after the first append is one. More fundamentally, the version 4 byte-package inventory supports capacities paired with byte owners and has no independent logical-length field. Relaxing that literal check alone cannot verify the function. The source lowering also needs plain-char storage and sequencing of `s->s[s->l++] = c` against the subsequent terminator write. The acquired-inventory certificate retains its original assumptions. G4 moves this refusal to byte-field ABI admission. [Current coverage](symbolic-storage.md) [HTSlib production probe](../tests/g3/hts/construction/probe_closed.py)

Run the source tests with the built contracts driver. Run the independent CFG replay with Lean 4.19.0:

```sh
python3 tests/contracts/conditional/source_cases.py build/src/contracts/crust-contracts
python3 tests/kernel/conditional.py --kernel build/src/kernel/crust-ir --lean "$LEAN"
```

## Local qualification

The clean sanitizer build passed 104 of 104 tests. A physically consumer-free build passed 49 of 49. Across 12 pre-existing function receipts for json-c, HTSlib acquired-resource borrowing, first-member projection and initialized construction, the CFG hashes, evidence hashes, ownership verdicts, allocation-request verdicts and whole-CFG arithmetic statuses matched the G3.5 baseline.

The conditional CFG suite compared 22 C++ and Lean decisions, replayed five accepted witnesses and rejected ten corruptions. The independent review compared another 30 graphs and rejected 39 altered witnesses. HTSlib passed eight native construction scenarios. The frozen curl experiment passed all four positive-size null/live and success/failure scenarios for its actual consuming-failure wrapper. Static verification of the restricted curl caller assumes that wrapper's declared effect. [Independent review and coverage](g36-review.md)
