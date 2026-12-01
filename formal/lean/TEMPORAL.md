# Temporal outputs and suspension

A parser publication lends one initialized byte range from one parser instance. The token identifies the current backing allocation generation, publication epoch, start and length. Ghost counters are unbounded and never enter production C. The range check uses subtraction after checking the offset. The producer must establish the initialized extent, physical allocation identity and representability in the target C types.

The output transition requires separate local output slots disjoint from the parser and other live storage. Its data result installs a shared token and its other result establishes no usable token. Reusing an output variable may leave its numerical C value intact. Permission to read depends on the result branch. Copying the pair preserves its token. Ending the loan retires every such alias. An independently copied sequence of bytes survives subsequent parser events. The executable fixture represents that copy as a single independent value with sufficient destination capacity. Destination allocation, cleanup and bytewise equality require their own obligations.

The public contract can expire the view on data delivery or advancement even when no bytes or physical addresses change. Overwriting can invalidate its contents without replacing the allocation. Replacement changes the physical allocation generation even at the same address. Destruction ends the underlying lifetime. The checked effect rules require ending the outstanding loan before these operations. A later publication always has a fresh epoch. A live view can survive a suspension whose entire interference set consists of observations of this parser. Disjoint effects on other objects may be classified as observations only after establishing their frame. An unknown scheduler or an effect that can mutate or retire this parser fails the rule. A richer post-suspension state relation is needed to admit these effect sets even with no active loan.

The generic output, transition and suspension functions operate over arbitrary natural epochs and byte ranges. The executable trace language fixes one parser, three initialized bytes, one active output, one saved pair and one independent copy. Output alias checking and suspension-effect inference at a C call site remain frontend obligations. Passing the disjointness flag or the allowed-event list manually provides a conditional IR judgment.

Lean checks one native counter-bound lemma and 14 temporal theorems, including preservation under any finite list of admitted observations, output validity, exclusion of mutation or destruction with a live loan, non-resurrection after a clock edge, and coverage of every executable operation by the clock-edge relation. The separate concrete interpreter uses object identity for leases. Its differential corpus checks every intermediate observation across 5,231 inputs, with 4,819 rejecting and 12 targeted expected outcomes.

## Independently checked package witness

The existing C++ package engine produces per-instruction owner slots and loan state via its batch trace driver. PackageWitness.lean takes a trusted instruction stream and an independently supplied witness file. From a fixed successful two-allocation construction it replays the formal implementation step, compares the claimed public state after each instruction, checks the private discharge at destruction, checks the number of boundaries and requires a consumed exit. The theorem accepted_discharges states that acceptance entails successful formal execution to the consumed state. Release obligations in this fixture specify child then parent, allocator identity, allocation base and size.

The reproducible example executes borrow, end, move, read and destruction through the destination slot. Six corrupted witnesses and two invalid program obligations reject. The checker accepts observations equivalent under abstraction. It establishes no cryptographic provenance and requires the program input, initial obligations and release contract to come from an independent trusted source. The current demonstration uses a fixed package IR fixture. C source lowering, representation refinement, CFG joins, loops, production entry assumptions, parser receipts and external allocator behavior remain outside its theorem.

Run from the repository root with Lean 4.19 and the built C++ trace emitter.

```sh
python3 tests/differential/temporal.py lean
python3 tests/differential/package_witness.py lean build/src/package/package_trace
```
