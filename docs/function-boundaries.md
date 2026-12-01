# Function entry, return and caller discharge

A provider judgment universally quantifies over each incoming state satisfying the declared premises. A caller judgment must derive those premises from the state at the call instruction. Checking an external declaration, or checking a provider on a sample state, cannot supply that derivation.

## Common CFG proof interface

`ContractProof` in ResourceCFG takes an entry predicate, an outgoing-store/exit postcondition and a proof of initiation and preservation for the common CFG. Each reachable block must execute successfully. On return the postcondition refers to the store **after** the block instructions. The proof covers finite prefixes and permits loops. A proof for an unsatisfiable entry gives no callable instances. A declaration-bound public contract must determine the predicates before any proof has evidentiary value. The formal block executor takes the declared exit check; existing serialized witnesses retain the default closure rule. The framed-read qualification uses the same executor with an exit check requiring exact store preservation, for arbitrary live backing, scalar value and unrelated resources. It proves the ownership effect of a CFG read; it does not attach a scalar result to that instruction.

A read-only method must preserve the caller's ownership frame, including independent owners and other shared loans. Ending a borrow supplied by the caller merely to satisfy the default function exit would break that postcondition. A release contract instead consumes its designated input. A move changes the owning place while retaining the backing identity. Allocation and conditional effects have distinct outgoing states selected by the result. A borrowed return must tie the result to the instantiated backing lifetime. These effects need different preconditions and postconditions but can use the same common CFG block proof.

## What the shared entry lemmas establish

`SatisfiesField` relates a function parameter to the existing null binding or to an existing shared loan, its symbolic backing and a valid initialized scalar cell. `fieldReturn_of_entry` proves that the existing shared-return rule succeeds for every satisfying input. `bindFieldArgument_sound` proves that successful lookup of the formal ordinal in an evaluated argument list supplies that relation for the selected caller slot. Its resource check observes an existing loan. It performs no abstract allocation or ownership transfer.

The formal caller supplies the initialized-field environment for the current lifetime. Its validity is an entry premise, not evidence that a C caller initialized that allocation. The resource store can be identical before and after finishing a loan, destroying the backing allocation, allocating in its old slot and borrowing again. The executable slot-reuse regression in FieldCases.lean establishes this equality. Carrying the old field environment through such a sequence would let the caller read an unwritten field of the new allocation. A safe initial implementation can invalidate field evidence whenever the backing dies or is rebound; it need not introduce a runtime generation counter. A checked field write or constructor export would have to establish fresh evidence.

## Open replay obligations

* The graph must bind a formal loan to a symbolic external backing without placing a synthetic owner in the function's local obligations.
* A typed definition at a particular instruction must become available only when that instruction executes. Return evaluation must read that definition from the current path, applying the C return conversion. Distinct fields containing equal scalar values cannot substitute for one another. The existing typed scalar evaluator can evaluate constants, inputs and conversions; the ownership witness currently lacks a path-local field-load definition environment.
* The verified postcondition must be associated with the actual callee and compilation profile. Cross-translation-unit application additionally requires compatible declarations; equal local field ordinals and layout do not establish this.
* A checked C caller needs executable creation, initialization, loan and cleanup effects. Deserializing an external field environment as a witness assumption would bypass the caller's initialization proof.

The sequential interference boundary excludes conflicting modeled access through the ownership permissions. Unmodeled external writers still require a separately established synchronization or noninterference guarantee.

## Qualification of this increment

The separate C caller in `tests/contracts/shared_field/caller.c` allocates its own record, initializes both integer members, calls the provider on a null argument and on two overlapping shared readers, ends those readers, writes a new value, reads it and frees the allocation. It passed configured body admission and a native C11 ASan/UBSan run. Its C call instructions do not have a verified provider postcondition to instantiate. No caller-discharge judgment was issued.

Independent review found a coordinated corruption of field offset or type width in the inspection graph and its summary. The correspondence validator now obtains the offset from a separate traversal of the configured AST's member expression, and the width from the target integer profile. Both altered projections are rejected. This relies on Clang's target layout and stays separate from a proof about a supplied graph. The slot-reuse and cross-translation-unit concerns above also came from this review.

The subsequent [allocation-lifetime and result-evidence qualification](allocation-lifetimes.md) adds history transport and proof replay for the provider. The earlier open replay obligations above describe the boundary before that change. Typed field initialization in the separate C caller remains open.
