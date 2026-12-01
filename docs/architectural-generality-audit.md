# Architectural generality audit

**Recommendation: keep feature development paused and consolidate the verification architecture.** CRust has a reusable verifier for a restricted annotated C subset. It also has a package checker with some genuine implementation independence. Its most advanced production judgments depend on executable proof rules written specifically for Keel, Hull and Lua. A new application cannot access the advertised combination of aggregate mutation, temporal views, output effects and suspension by supplying ordinary C and contracts alone.

The audit examined the unpublished M12 working sources based on commit `8a3768046091bac16bcc8ebd98155af3c3f8d214`. The [M12 receipt](m12.md) identifies the production profile evaluated. The experiments used temporary C copies. The audit changed documentation and added audit harnesses only.

## Findings and evidence

| Question | Finding |
|---|---|
| Can the annotated C checker operate independently? | Yes, after removing one unconditional build edge. A fresh ASan/UBSan build with the production subtree absent passed all 21 remaining tests. The independent package witness accepted one complete lifecycle and rejected six corrupted witnesses and two invalid programs. |
| Can that build express the production judgments? | Only in part. Its ordinary C frontend links the slot kernel. The package linker consumes a different summary/evidence language. Multipart effects reach a suite of Python proof interpreters and a separate Lean graph checker. There is no ordinary C command that sends those effects through a common verifier. |
| Do external applications work today? | Four actual functions from three independent projects stopped at translation or signature admission. The closest production growth overlay also failed for json-c: ordinary realloc and the implementation’s helper have different signatures from the mandatory sized-hook schema. A separate client of an opaque API could verify a nullable owner lifecycle using two trusted primitives. Header and signature admission failures give no verdict about safety of the original bodies. |
| Are the production proofs sensitive to incidental syntax? | Yes. Renaming a local cost Hull its cancellation-dispatch judgment and Keel its conditional parser judgment. Ordinary annotated ownership examples survived the tested alpha-renamings and equivalent branches. Two different private providers passed behind an unchanged public header and client within the same one-child package schema. |
| What does Lean independently establish? | Validity for an explicitly supplied abstract program under its entry conditions. The parser checker accepted the graph with both publication edges removed when corresponding witness rows were removed too. Completeness of the source projection remains with the source verifier. |
| Does the audit invalidate earlier certificates? | The observed failures of generality constrain the scope of the reported certificates. The experiments identified representation and coverage assumptions, unnecessary refusals and missing entry points. They did not demonstrate a violation of the claimed Keel ownership invariant on the qualified input. |

## Physical separation test

A positive build with the external checkout paths unset would leave the production verifier installed. We instead staged only the frontend, slot kernel, package library and their generic test and build prerequisites. The stock root configuration failed at its mandatory production subdirectory. Removing that one line in the **disposable copy** allowed configuration, build, 21 tests, the Ownership Lean definitions and the independent PackageWitness replay to pass. No Keel or Hull checkout or adapter was supplied to that build. The optional target block in the root build file still mentions Keel, but it is inactive. A complete extraction should move its configuration into the consumer layer as well.

```sh
python3 tests/generality/separation.py --llvm /opt/homebrew/opt/llvm --lean /tmp/crust-lean-419/bin/lean
```

This experiment establishes build and execution independence of the smaller product. Deleting the production subtree also removes the only C admission for several advanced capabilities. The surviving formal models can run in isolation, but a common checked semantics does not follow from running them separately.

## Consequences for users

- An application with a fresh opaque pointer, a known release primitive and explicit moves can use CRust without being known to the tool. A trusted primitive must still meet its declared contract at runtime.
- An application with a path-dependent replacement, a retained child and a borrowed output cannot generally combine those effects in the same source-level contract. A new JSON role mapping helps only when the implementation already fits a recognized proof family.
- A maintainer can change a local name and lose a certificate whose diagnostic suggests a semantic failure. In this situation the accurate verdict is *source proof no longer applies*. A proved violation requires separate evidence.
- The useful consumer-specific knowledge includes lifecycle invariants, ABI bindings, arithmetic lemmas and target assumptions. A consumer is an appropriate place for those. Having a trusted verifier routine associate a fixed sequence of syntax with a manually assigned effect makes each such routine part of the proof's trusted implementation.

## Refactoring order and exit gates

| Priority | Change | Evidence required to finish |
|---|---|---|
| 1. Make proof boundaries visible | Give the ordinary verifier a consumer-free build and test configuration. Isolate consumer role bindings, source rules and proof drivers. Preserve all M12 regression evidence under its exact profile. Distinguish external assumptions, C obligations, supplied invariants and checked transitions in reports. | The removal experiment passes against the stock core build. Neither verifier binaries nor generic witness replay load consumer code or require consumer fixtures. Each production receipt identifies the engine and scope for every nonprimitive fact. |
| 2. Establish one portable vertical slice | Start from the existing typed CFG. Use json-c’s array_list_new2 partial-construction lifecycle as the first target. Treat the stored callback as an opaque field during construction and require a separate contract before exercising it. Support its smallest necessary owned parameter/result or nullable-field summary, including failure exits. Check a callee's postcondition against its body before importing it at a caller. | The actual body and a separately compiled client pass with only primitive contracts and declared invariants. Dropped cleanup, duplicated ownership and wrong-family release fail. Alpha-renaming and a valid helper extraction preserve the result. No new application identifiers or recognizers enter the verifier. |
| 3. Connect packages to that same slice | Give allocation, place, allocator/extent and loan operands shared meanings. Represent package open/close as obligations on the same CFG. Move the built-in append byte budget into a checked scalar invariant instantiated by the client. Retain the existing finite state representation where its quotient is justified. | Two implementations behind one interface differ in representation or cleanup control flow. Both export the same checked contract, while a changed extent or leaked child fails. An independent checker replays the *same* admitted CFG and rejects altered operands and omitted edges against that graph. |
| 4. Migrate one production lifetime end to end | Express one real output handoff using the backed range, an explicit expiration effect, a contract branch and independently checked entry/exit conditions. Keep parser typestate and accounting lemmas in the consumer proof input. | Both the external application and a Keel/Hull path use the same verified transfer rules. An equivalent source refactoring retains the judgment, and retaining the expired view fails. Remaining trust concerns include actual C lowering and external effects, enumerated separately. |

Do not require a universal theorem prover, arbitrary heap graph or a single monolithic Lean module. The important test is whether one module can preserve another module's resource obligations in a checked execution. Resume new ownership features after an unrelated implementation and its negative controls pass through the shared contract/CFG/witness path. Adding further application certificates before this gate would enlarge the review surface without settling the architecture.

## Detailed deliverables

- [Dependency map and inventory](audit-dependencies.md)
- [Semantic coherence, contract expressiveness, Lean and witness assessment](audit-semantics.md)
- [Independent C application experiments, edits, timing and trust](audit-independent.md)
- [Metamorphic trials and counterexamples to generality](audit-metamorphic.md)
