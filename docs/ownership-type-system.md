# Ownership types and contract consolidation

## G3A design decision

A lifetime annotation selects a semantic dependency. It cannot establish that the C implementation obeys it. For instance, a function can accept two identically typed pointers and return the second while advertising a loan from the first. Checking only their pointee types would let a caller destroy the actual backing. The restricted declaration form marks the source parameter itself. The caller maps its ordinal to the evaluated argument. A verified body or an enumerated external assumption must independently supply the postcondition. General lifetime names and arbitrary predicate strings add no evidence.

The shared CFG already represents moves, nullable creation, allocator families, aggregate export, replacement, bounded views and conditional control flow. Keep those operations. For named loans, carry the *immediate* lender in the loan binding. Do not flatten a derived loan to its ultimate owner: an exclusive parent could then be used or ended too early. Each edge borrows an existing permission into a vacant slot, so a reachable loan forest is acyclic. A child's usable lifetime is contained in its parent's live interval, transitively down from the owning resource. Destruction, move, reset and replacement must respect the pinned root loan. A parked view holds a separate revocable association; its lifetime contract permits expiration. It cannot be accessed while parked. No pin can be retroactively revoked to justify a conflicting operation.

Use storage-place annotations for ownership roles, typed CFG effects for state changes, parameter bindings for result origins and separate evidence fields for assurance. Infer scalar copies and unambiguous single-source returns. Require an explicit transfer at the C annotation boundary. A private field move empties that field and leaves other child obligations intact. Reinitialization needs a vacant destination and a fresh or transferred permission. Terminating returns must account for every live owned resource. This is a linear exit obligation layered on affine access. It proves neither eventual termination nor reclamation on all infinite paths.

Keep exact scalar pre/post equalities, nullable guards and positive-size replacement outcomes in structured overlays. The allocator specifies whether failure preserves the original and the initialized prefix retained on success. A zero return from a method is not itself proof that replacement occurred. Arbitrary output predicates, unchecked static references and unknown storage escapes stay outside this contract language.

## Rust comparison

| Concept | Decision for C11 |
|---|---|
| Moves, Copy, partial initialization | Adopt unique owning authority and use-after-move checks. C scalar assignment is ordinarily copyable. Struct assignment of an ownership-bearing type needs explicit field effects or rejection. Rust moves and copies depend on place context and the value type. [Rust expressions](https://doc.rust-lang.org/reference/expressions.html) |
| Drop and leaks | Adapt destruction to explicit calls and allocator provenance. Rust has drop scopes, partial moves and safe ways to forget a resource. CRust's exit inventory is an additional policy. [Destructors](https://doc.rust-lang.org/reference/destructors.html) |
| References, reborrowing and slices | Adopt restricted shared/exclusive permissions, containment and checked windows. C pointer constness alone cannot establish alias control, validity, a length or an initialized prefix. [Pointer types](https://doc.rust-lang.org/reference/types/pointer.html) |
| Lifetimes, elision and outlives | Adopt unambiguous input-output relationships. Named loan derivation establishes a checked containment edge. General higher-ranked lifetimes, conditional origins and inferred outlives constraints require a larger contract solver. [Lifetime elision](https://doc.rust-lang.org/reference/lifetime-elision.html) |
| Last-use and field sensitivity | Adapt place projections where layout and nonoverlap are established. Keep explicit termination until backward liveness and escape analysis justify more. MIR, dataflow and non-lexical region inference describe rustc's implementation. [MIR borrow check](https://rustc-dev-guide.rust-lang.org/borrow_check.html) |
| Unsafe, raw pointers and interior mutability | Trusted effects need inventory and provenance. A raw escape annotation without a checked return boundary would lose control of aliasing. Interior mutability needs its own synchronization or dynamic exclusivity evidence. [UnsafeCell](https://doc.rust-lang.org/std/cell/struct.UnsafeCell.html) |
| Send, Sync, Pin and async | Defer transfer across threads, shared access across threads, address stability and suspension-aware external loans. Each needs protocol and interference obligations. Moving permission does not imply a guarantee of stable address. [Pin](https://doc.rust-lang.org/std/pin/) · [Send and Sync](https://doc.rust-lang.org/nomicon/send-and-sync.html) |
| Experimental alias models | Do not treat an experimental operational model or an implementation detail as a Rust language guarantee. No equivalence to safe Rust follows from the shared vocabulary. [Rust undefined behavior](https://doc.rust-lang.org/reference/behavior-considered-undefined.html) |

## C11 erasure

A generic selection does not evaluate its controlling expression, and the selected expression determines its value category. MOVE selects the ordinary operand, including lvalue behavior. END selects a void constant expression and performs no access. Both operands must still be syntactically valid C. Array and function designators follow their ordinary contextual conversions. Verified markers admit a narrower set of operands than the production preprocessor. Declaration annotations erase entirely. C11 §6.5.1.1 and §6.3.2.1 govern these distinctions. [C11 draft N1570](https://www.open-std.org/jtc1/sc22/wg14/www/docs/n1570.pdf)

## Acceptance boundaries

| Area | Qualified subset or outstanding obligation |
|---|---|
| Effects and evidence | A consuming package contract accepts separate definition/assumption evidence. Borrowed-result providers distinguish checked local definitions and external declarations. Creation, replacement and arena primitives still have profile-specific evidence rules. Legacy trust macros remain documented shorthands for their original effects. |
| Lifetime origins | One parameter selected by declaration identity, or single-pointer elision. The direct-return rule verifies an implementation. Conditional or multiple origins, static storage, region-return relations and general outlives quantification remain unsupported. |
| Derived permissions | A direct parent may lend shared authority, or lend exclusive authority while available. Ending a parent with a live child fails. Arbitrary pointer copies and last-use inference remain outside admission. |
| Views and projections | Fixed, positive byte intervals under a 32- or 64-bit size profile. The source must separately establish initialization. First-member projections require checked layout, a declared relationship and a compatible consuming contract. Symbolic slice arithmetic, general subview expressions and arbitrary enclosing-object recovery remain open. |
| Formal coverage | The shared CFG checks loan parents, bounded windows, replacement effects and first-member witness relationships. C type adjustment, declaration binding, source layout, source coverage and external primitives remain in the trust boundary. Region and package models still have correspondence work. |
| Production lifecycle | The acquired HTSlib client has a checked starting inventory. Initial allocation from null, proof of the first initialized prefix and exporting that state from construction are outstanding. The frozen curl experiment additionally needs a failure contract that can discard the prior child. |

The smallest next extension is to give nullable CFG creation a checked allocation extent and to carry a verified initialized prefix across constructor export. The decisive test is an independent client starting with no owned resource. Its first growth must establish the allocation and the initialized bytes needed for the getter. A missing terminator write, an overstated prefix and an allocation-failure path that loses the parent should each fail at the appropriate transition.

## Local qualification

The arm64 Darwin build used LLVM 22.1.8, ASan/UBSan and Lean 4.19.0. The clean build ran 88 CTests. The coverage test detected the changed embedded public header digest. After review, the manifest pin was updated, the borrowed-return example and its expected source ordinal were added, and coverage passed. The other 87 tests passed in the full run. A separate disposable checkout with consumer directories physically absent passed 38 tests and replayed the isolated constructor and opaque-client witnesses.

C++ and Lean agreed on 82 view/projection graphs. Lean accepted 25 witnesses and rejected 226 corrupted ones. The nested-loan suite checked 10 graphs and rejected three corrupted lender relationships. Lean also replayed the CFG for the public checked-return example. Its provider result rests on a separate frontend check of the C body. The static review checked 20 C cases. The native annotation review passed six C11 compiler/optimization configurations. These counts refer to different test populations.

The acquired HTSlib client received a verified-with-trust verdict and its composed CFG passed independent replay. The full construction experiment and the frozen curl assessment remain as recorded in the acceptance boundaries. Both native harnesses passed eight outcome/address-policy combinations. The current working tree has local qualification only. The latest published CI run inspected was a failure on a32f27b, a different revision.

The subsequent [verified initialization milestone](verified-initialization.md) implements the restricted constructor extension identified above. The acquired HTSlib receipt keeps its original entry assumptions.
