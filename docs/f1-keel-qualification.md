# Keel qualification and F1 decision log

Keel is the primary engineering target. A production source location identifies the subject of a receipt; it cannot select a semantic rule. Core C11 v1 remains the [proposed language](core-c11/specification.md). The common arithmetic, ownership and Lean models were unchanged in this increment.

## Decisions

| Evidence | Decision | Qualification boundary |
|---|---|---|
| A helper operating on three sizes includes a header declaring flags with a value outside C11's int range. | Keep normal strict compilation. On this specific Clang diagnostic, retry the same frozen TU with only that diagnostic remapped. Inspect the AST for every wide enumerator. Accept an isolated file-scope anonymous enum typedef only if its sole typedef name and every enumerator occur exactly once in the expanded identifier stream. | No wide-enum value, enum-dependent ABI or implicit integer conversion is admitted by the retry. A use in another unrelated function can still cause conservative refusal. The normal route additionally examines selected declaration dependencies for wide values even if a diagnostic pragma hid the compiler error. |
| An encoder declares a block-local static const char array initialized from an ordinary string literal. | Admit the inferred declarator for source audit when Clang establishes the final constant array bound equals the literal byte length plus one. Bind the exemption to the particular TypeLoc. | No static storage ownership, initialized read or index bound is invented in the CFG. Verifying the encoder also requires input and output span permissions, arithmetic, and path-dependent output initialization. |
| All functions in the primary cohort use a Darwin SDK feature-test definition in their recorded host configuration. | Admit the explicit SDK switch on its native Apple target; include it in the frozen driver profile and run native syntax checking with the recorded flags. | Compiler builtin overrides, conflicting macros, and unsupported options remain outside admission. A host survey configuration does not qualify every deployment target. |
| The independent cohort includes resource effects more complex than unconditional base release. | Preserve selection and intended contracts. Report an unattempted proof stage separately from a verifier rejection. | The positive release control is outside the cohort. No weaker overlay, specialized receipt, or native execution contributes to the cohort's ownership result. |

**New semantic primitives: none.** Record any future proposal here before implementation. Each decision needs the missing general rule, alternatives considered, positive and negative fixtures, a second domain, trust assumptions, formal scope and regression evidence. A frontend shortcoming alone does not justify a kernel extension.

## Reproduction and integrity

The [sealed selection](../tests/ownership_adoption/scoped/keel100/selection.md) documents the project revision, frame, exclusions, strata and independent selector. The [obligation inventory](../tests/ownership_adoption/scoped/keel100/obligations.json) records the intended behavior per function. The [measurement runner](../tests/ownership_adoption/scoped/keel100/measure.py) checks the source hashes, translates all selection flags explicitly, checks the candidate stamp before and after the run, and counts every case. The profile uses Clang 22.1.8 on Darwin. The configured frontend uses its frozen SDK include namespace and strict C11 diagnostics. Native syntax checking uses the SDK sysroot directly.

~~~sh
cohort=tests/ownership_adoption/scoped/keel100
python3 "$cohort/measure.py" --driver build-g4-room/native/src/contracts/crust-contracts \
  --clang /opt/homebrew/opt/llvm/bin/clang --sdk "$(xcrun --show-sdk-path)" \
  --keel ../keel --output /tmp/keel100-results.json
python3 ci/general_boundary.py
~~~

The architecture gate scans the generic frontend, admission, contracts, kernel, packages and shared formal files for consumer identifiers and reverse production dependencies. It cannot detect all forms of semantic overfitting. Preserve the existing cross-project holdouts and independently chosen five-project reserve sample for subsequent frozen experiments. Keep the positive control's entry permissions and external allocator trust visible.

## Primary measurement

| Stage | Successes / 100 selected | Attempted | Meaning |
|---|---:|---:|---|
| Native Clang syntax check | 100 | 100 | The pinned implementation parses under the recorded survey compilation flags. |
| Configured source admission | 93 | 100 | Selected AST and supported operand audit completed. |
| Shared ownership CFG lowering | 0 | 0 | No existing standalone contract represented the reviewed full resource effect. |
| Ownership judgment, including under trust | 0 | 0 | No accepted or rejected ownership execution for these cases. |
| Independent Lean replay | 0 | 0 | No ownership graph was submitted. |
| Caller-side discharge | 0 | 0 | No enclosing production caller was qualified. |

The primary admission rates by preselected stratum were 10/10 transfer, 17/18 allocation, 18/18 destruction, 16/18 borrowing, 15/18 field access and 17/18 conditional cleanup. The classifications are sampling signals. Source review found, for example, that a destructor-like function may free several children while preserving ownership of its parent.

Seven first refusals account for the entire gap from syntax to source admission:

- **Two adjusted parameter declarations.** An array-spelled destination address and the SDK declaration of the two-output descriptor array in a call to pipe require faithful parameter adjustment and effect binding.
- **Two array bounds.** Request construction uses a compile-time capacity expression. The current audit certifies an explicit literal bound and a narrow inferred string bound; these composite bounds still need source operand correspondence.
- **Three UEFI TU diagnostics.** A conversion between a function pointer and an object pointer elsewhere in the configured TU rejects three selected bodies. Reachability of that conversion has not been established separately for each. No ownership violation was demonstrated.

Per-case diagnostics and evidence are in the [100 results](../tests/ownership_adoption/scoped/keel100/results.json). The separate [Keel release control](../tests/ownership_adoption/scoped/keel100/controls/stdlib_free.json) passed configured lowering, ownership verification under the original external free assumption, and independent Lean replay. Caller provenance, non-nullness, default allocator family, absence of children and outstanding loans remain entry premises.

The five original design holdouts reached body admission **5/5**, previously **3/5**. No holdout ownership judgment was attempted under weaker contracts. The two existing OTTO and bitnet.c release controls separately retained their conditional ownership judgments and Lean acceptance. [Holdout and control receipts](../tests/ownership_adoption/scoped/keel100/controls)

## Independent review and next engineering gate

The independent reviewer recomputed 93/100 from the rows and challenged wide-enum isolation through record size, alignment, array bounds, a macro and a called helper. Relevant uses were refused. Review also identified a missing launcher hash in the measurement stamp; the runner now checks the digest of the actual launcher and records the admission compiler from successful receipts separately from the native compiler.

The operand comparison covers selected operations and bindings. It omits the contents of string literals, so an equal-length substitution in a serialized initializer can escape that comparison. Static-array body admission carries no independently validated initialization or spatial-read judgment. The Lean receipts are judgments about supplied graphs with explicit external effects.

**Priority after measurement:** qualify a declaration-bound shared inspection that returns a scalar under a nullable input contract. The idle-count function is a concrete pilot: its null path returns a constant and its non-null path reads one field. Bind the read to the actual live object, initialized field and target type. Do not model field access as a no-effect return or use a fabricated private package. Existing scalar-load support is tied to specific graph intents; determine whether the independent checker can validate this entry/read/exit composition before issuing a new verdict. Keep the 100 baseline immutable and compare later candidates on the same members.

### Shared scalar inspection: caller and representation evidence

At the pinned revision, the pool inspection reads an ordinary signed int declared in include/keel/http_client_pool.h:78. The initialization function explicitly stores zero at src/protocols/http/http_client_pool.c:140 on its success path. The unit test at tests/protocols/http/test_http_client_pool.c:26 passes the address of a local pool. A search of src and integrations for the function identifier in C implementation files found only its definition. This makes the function a provider and stack-object test; it cannot by itself demonstrate a verified production caller. The timer callback at http_client_pool.c:83 also writes the field. An initialized type and const-qualified parameter alone do not establish noninterference.

A public contract for this pilot should quantify over a live object independent of its storage duration. On null, the provider reads no object and returns zero. On non-null, require a readable permission covering the field for this call and an initialized, valid int value in the bound subobject. Preserve the surrounding ownership inventory and loan state on both exits. If the certificate promises the numerical result, bind its value to the actual field load at the evaluated program point. No bounds on the counter, ownership of the pool's children, heap provenance or eventual retirement follow. Construct a negative pair by substituting a distinct same-typed field; the result-binding check must distinguish this from a valid read permission for the original field.

ResourceCFG.lean's ordinary access operation checks permissions; it does not bind a returned scalar to a particular C subobject. Its scalar-load ownership rule requires constructor intent, a live parent owner and write permission; its numerical rule separately checks the current field/value binding. A stack object passed with shared access satisfies neither the constructor intent nor the exclusive premise. Reusing the constructor profile for the test would grant excess authority. The implementation gap therefore spans entry evidence, projection identity and the result binding, even though no new ownership category has been justified.

### Shared field rule under qualification

The formal field read reuses ResourceCFG's shared-loan access judgment. A place includes its record declaration, member declaration and target integer type. The initialized-field environment is indexed by the currently live backing slot and place. Its interpretation must be for the current lifetime and state. Entries denote initialized objects with valid scalar representations. Byte initialization alone would be insufficient for an arbitrary C type. A read returns the stored typed value and preserves the ownership store. The null arm returns its representable constant independently of the field environment. A different same-typed member is rejected even when it contains the same value.

A live direct shared loan denies write permission at its backing slot. Other shared readers may coexist. This is a property of modeled permissions. Importing such a loan from C requires the caller to establish absence of incompatible access for its lifetime, including retained aliases and concurrent writers. No event-loop affinity, mutex, or thread-safety property is inferred. A caller that cannot establish exclusion remains outside this rule.

The standalone model cases exercise null, missing initialization, dead backing, conflicting permissions, multiple readers and same-valued field substitution. The separate Clang correspondence test changes the returned member to another real declaration at the same location and with the same type. It compares the mutated serialized operand with the native AST observation. This checks one frontend boundary; it does not yet link either member identity to a replayed production graph.

The model operations are currently a formal foundation, outside parsed ResourceCFG witness instructions. Production coverage requires a declaration-bound entry contract for the live typed object and initialized field, validated target layout, original CFG null-test edges, load/result operands, and replay connecting the imported permission and place to those operations. No production receipt or G3.5 arithmetic theorem coverage is added here.

The previously selected Hull SMTP transport inspection at src/hull/cap/smtp_transport.c:1254 reads an ordinary int through a conditional expression with a zero fallback. The transport pump also writes the field. This independent example requires the same stable shared permission and result binding as the Keel inspection; its surface control flow differs. Neither provider currently establishes the caller's authority to supply that permission. The formal regression is in tests/contracts/shared_field/FieldCases.lean and runs with the existing ResourceCFG differential suite.

A different application domain provides the same operation in bitnet.c src/moe_cache.c:261: the cache-capacity query returns zero for null and otherwise reads the slot-count field. This is supporting source evidence for generality, outside the sealed cohort and outside production proof coverage.
