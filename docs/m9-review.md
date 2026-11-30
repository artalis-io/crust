# Independent M8 trace for M9

The reviewed Keel checkout was `290950755af94e1b242147fcb42ac2c5d08716fe`. The traces below use the preorder labels in the M8 production certificate and the implementation in `src/production/verify.py`. The factory and destructor execute against a symbolic heap before the successful path is serialized as C++ package evidence. Failure paths terminate in the source interpreter and emit no private witness.

## Failed second allocation

With a valid allocator and default capacity, factory point 20 creates the parent `r0` in allocator argument 0. Point 99 returns null for the 1024-byte child request. Point 95 stores null into `data`. Point 113 releases the original parent base with allocator argument 0 and `sizeof.KlHttpBufReader`. The heap has no live allocations at the null return. The factory summary permits a null result. The public client's null branch returns with no owning handle and no release operation. The client summary hides which allocation failed.

## Successful destruction

On the branch with a positive smaller limit, the child `r1` is created at point 99 with extent `arg2`. Points 82, 89, 95 and 134 store the destructor, allocator, child and capacity. The owning first-member result seals these obligations. The private witness's `owns` records require release of `r1 arg0 arg2` followed by `r0 arg0 sizeof.KlHttpBufReader`. Independently observed `release` operands come from destructor points 11 and 27 after enclosing recovery at point 3. The registry compares the release sequence and the installed and recovered layout with the original witness. The nonnull client path acquires the package, moves it, acquires and ends a shared view, dispatches through the public destructor member and exits with zero live obligations. The client needs only the registered factory and its public contract. These traces describe M8's immediate destruction judgment.

## Weakest correspondence assumption

Clang's structural event audit counts operation kinds at byte offsets. The interpreter determines which actual allocation, member and extent each operand denotes. Those interpretations enter both the witness and the certification process, leaving common-mode errors possible even if the structural audit and C++ ledger checks agree. The new review test changes only the three-letter member `cap` to `len` in the actual child release. Every recorded event kind and byte offset in both checked bodies remains identical. The valid source passes and the altered source fails specifically on the size obligation. A regression that invents the released extent from the allocation ledger would accept the change and fail this test.

## Adjacent declarator and alignment cases

The audit now checks the original type of function-adjusted parameters as well as array-adjusted parameters. On an object-pointer bitcast, it queries Clang's target layout for the destination's effective alignment. This covers alignments inherited from a typedef or raised by an aligned field even where the selected function body contains no alignment attribute. Auditing every such cast conservatively excludes transfers that would require a stronger alignment contract. The two inherited-alignment tests exercise the audit directly. They are new exclusion evidence, not evidence that the full M8 admission pipeline previously certified those types. An ordinary-alignment control passes.

The expanded declarator audit passed 11 source cases and the paired operand-correspondence regression. The real Keel static package test and two-provider separate-client test also passed with the modified plugin. Proof of lowered operand correspondence remains open.

## Mutation boundary findings

A temporary holding an interior offset into a child retained its old generation after replacement. The value reader originally checked generations only on base values. It now checks both forms. The paired test permits overwriting the stale temporary without reading it and rejects reading it after a second successful replacement. A separate linked regression installs a different same-signature method. Another creates two readers with different configured limits and attempts to use one reader's guard for the other. Both reject.

The Clang plugin now produces a second, native interpretation of selected release operands. The regression keeps the source and AST fixed and corrupts each of allocator, base and extent in the lowered event. Each mismatch rejects. Receipt counts distinguish operands the second decoder classified from other forms. Constructor store events and recovery identities remain shared inputs, and the native decoder currently covers ordinary destructor releases.
