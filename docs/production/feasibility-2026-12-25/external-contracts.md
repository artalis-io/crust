# Conditional external contracts

**Finding.** CRust already permits limited assumed effects. A verified provider is required for the existing M1 direct-summary claim. Some local trace and frame arguments can be made conditionally with a much smaller provider interface. This changes the evidence boundary whenever an undischarged provider obligation replaces a verified summary.

## Existing evidence types

* Allocator contracts in the W18 submission declare descriptor, base, old and new sizes and preservation. The allocator's real compliance remains external. Success and failure must be checked as separate alternatives, including instance, lifetime, content and frame.
* S2 path imports in src/contracts/function_effects.py and src/frontend/lowering.hpp admit a named read-only int query of an identified path object. The imported result is unconstrained and used in a condition. Both successors remain possible. The C row is trusted. This gives no equality with a returned result. The ordinary shared provider form requires definition evidence. The narrow external sealed-consumer rule in src/contracts/check.py refuses hiding a visible definition.
* M1 and M1.2 direct binding in src/contracts/dispatch_binding.py and native_route.cpp requires verified graph and effective contract identity, caller/provider profile, linkage, canonical declaration, common layout and interface facts. classify_callee_premises and classifyCalleePremises discharge or propagate premises with provenance. ResourceCFG.summaryOf, nullableSummaryOf, call_closed_sound and callNullable_closed_sound justify the existing closed application. These theorems do not turn an unsigned claim or supplied graph into a provider proof.

## Minimal conditional judgment for possible later review

For every invocation satisfying the caller precondition, require all local accesses before the call to be valid. At each actual call prove the typed argument mapping, provider precondition and authority to lend exactly the stated footprint. Quantify over **every** permitted provider outcome and post-state under an explicitly named compliance obligation. Show the caller continuation is safe for all those alternatives and establishes the original local postcondition on every finite normal return. A nondeterministic result is a fresh typed value per invocation. Bind that same value at the return site. Equality to a particular predicate requires independent provider evidence. Termination and progress are outside the claim.

| Contract member | Required check |
|---|---|
| Identity | Source unit, declaration, definition when available, library or build identity, ABI, linkage, canonical types, preprocessing, headers, layout, model and contract digests. Reject shadowing, drift, unresolved targets and inconsistent evidence. Identity does not prove behavior. |
| Access | Bind actual ordinal, path, lifetime, validity, permitted interval, initialization, separation, non-interference, loans, retention and callback rights. Prove on relevant branches. No implicit permission from a pointer type. |
| Effects | Enumerate allowed reads and writes, allocation instance, acquired or retired lifetimes, captured extent, initialized prefix and any justified content relation. Explicit success and failure alternatives. Include globals, escapes and possible re-entry or refuse the call. |
| Frame and result | Preserve only locations demonstrably outside the effect and aliases. Invalidate modified facts. Bind the actual typed outcome to its arm. An unknown output effect cannot be represented as unchanged. |
| Evidence | Record provider owner, public basis and version, call site, applicable arm, each inherited premise, proof or open disposition, transitive assumptions and discharge status. Require feasible inputs and nonempty outcomes, including adverse ones. Reject contradictory or circular dependencies. |

Separate receipt statuses should distinguish verified body, conditional local verification using a trusted provider, and partial trace only. Preserve the conditional label through composition until a source-bound proof discharges every provider obligation with matching permissions and compatible effects. No change to historical receipts. Any new trusted class requires review. No caller assertion may determine a provider outcome, exclude failure, assert the desired postcondition, or erase resource or callback effects.

## Investment decision

* W24 can establish rejection paths, exact request identity and forwarding of an arbitrary int under a separately justified read-only import with result linkage. S2 cannot currently express the latter. The real leaf is tiny and available. Prefer verifying it and reusing its evidence in W29.
* W7 can establish its two early exits and output argument identity locally. Actual output permissions, aliasing and credential-provider effects remain necessary. An unconstrained return alone does not establish safety of effects on out.
* W18 already has a verified arithmetic reader and an explicit allocator boundary. An assumed growth helper would conceal the very replacement and content behavior being assessed. There is little additional benefit here.
* W11–13 can expose a local call-intent trace as partial evidence. No assumed purity, no recursion shortcut and no new provider summary may close the W9/W10 cycle. Their registered scoring rules remain unchanged.

A conditional interface can cut the graph at a meaningful, independently specified external boundary while preserving the **local implication**. It cannot provide equal assurance to an independently verified implementation without discharge. No new registered successes are forecast. Defer a general interface. A future result-linked read-only import alone would cost an estimated 3–6 engineering days after path binding, plus contract review and subsequent provider discharge. That does not include mutable output or resource summaries.
