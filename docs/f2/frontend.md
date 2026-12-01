# F2 frontend audit and implementation plan

The architectural seam is the configured Clang AST. Clang already resolves the callee, argument ordinal, implicit conversion, field declaration, layout and expression type. CRust must determine which evaluated expression supplies an owned base and which instruction consumes it. Rebuilding C types from spelling inside every lowering rule adds refusals and risks losing qualifiers.

```mermaid
flowchart TD
  DB[Configured driver arguments and frozen files] --> TU[Clang preprocessor, Sema and ASTContext]
  TU --> Bind[Canonical declarations and parameter effects]
  TU --> Lower[Shared expression, place and statement lowering]
  Bind --> Lower
  Lower --> CFG[Canonical resource CFG]
  TU --> Evidence[Independent AST, dependency and layout comparison]
  CFG --> Evidence
  CFG --> Native[Native ownership execution]
  CFG --> Lean[Lean replay under declared premises]
```

| Stage and implementation | Clang result | CRust responsibility and duplication |
|---|---|---|
| Annotated driver, `src/frontend/database.cpp`, `headers.cpp`, `frontend.cpp` | Compiler argv, header search, declarations | Checks a single fixed arguments-only database record and bundled annotation header. Builds a virtual TU for the restricted annotation path. This duplicates configured admission and remains a migration target. |
| Configured driver, `src/admission/translation.py` | Driver triple and version, dependencies, target macros, tokens | Constructs a redirect-only frozen VFS with bounded header contents, verifies dependencies and compares production and analysis token streams. The snapshot and comparison are assurance checks. The option allowlist is also an accidental source of profile fragmentation. |
| Admission plugin, `audit.cpp`, `unused_enum.hpp`, `link_interface.hpp` | Semantic declarations, attributes, AST nodes, source ranges, target layout | Restricts the selected dependency closure and records operand identities. Executable attributes, linker redirection, unsupported projections and adjusted parameters are relevant even when unrelated declarations can be ignored. |
| Contract binding, `direct_return.hpp`, `frontend/lowering.hpp`, `contracts/schema.py` | Canonical declaration, original parameter type, linkage | Binds effects to declarations and ordinals. Standalone contracts and legacy grouped package schemas expose different subsets. Evidence mode must remain separate from the effect. |
| General lowerer, `frontend/lowering.hpp` | Implicit casts, operand expressions, places, source statements and branch structure | Builds resource operations and scalar definition sites. A reusable conversion from a typed resource reference to the same base can erase a pointer conversion from the resource CFG. Only separately established permission permits a subsequent consume. |
| Package lowering, `contracts/lower.py`, `evaluation.py`, `initialized_client.py`, `continuation.py`, `view_source.py` | AST operand structure and declared callees | Python performs additional statement, expression, package and continuation lowering. These are producer paths, not all independent validation. Retire a producer only after matching full receipts including every failure outcome. |
| Correspondence, `standalone_correspondence.py`, `typed_memory_correspondence.py`, `correspondence.py`, `init_correspondence.py` | AST JSON, separate target layout dumps and plugin reports | Independently compares evaluated bindings, store/load sites, traces, branches and return operands. Keep an implementation independent from the producer. Report an operand audit separately from a complete source trace. |
| ABI, imported contracts, replay | Clang layout and object declarations | `abi.py`, `link_compatibility.py` and `linked_provider.py` check additional ABI and controlled-link requirements. The kernel and Lean check graph semantics. Neither checker proves Clang correct. |

## Direct Clang reuse

Use a compilation database’s arguments vector as transport for a selected TU. Validate compiler identity, directory, source, ordered include paths, target and every semantic option. Reject shell commands, response files, unsupported plugins and ambiguous entries. Today the annotated driver validates a fixed database shape, and the configured driver accepts explicit options. Arbitrary compilation database import is outside the qualified profile. Using a preprocessed file alone loses macro provenance and evidence about the production configuration.

Clang CFG can identify syntactic successor structure and short-circuit evaluation. It does not encode allocator families, logical lifetimes, loan discharge, provider proofs or feasible resource outcomes. Replacing the canonical resource CFG with Clang CFG would lose obligations. The smaller migration is to use Clang's declaration, type, cast and expression identities at the lowering boundary, then validate the resulting resource operations and branch trace independently. Use compiler CFG output as an additional correspondence oracle only where its evaluation semantics are pinned and understood.

## Migration order

1. Seal the independent F2 selection before implementation. Preserve R7 selection and results byte-for-byte as development evidence.
2. Broaden the bounded configured argument vocabulary for literal macro values, documented platform feature switches and native CPU selection. Pass each admitted argument unchanged to preprocessing, layout queries, AST construction and compilation. Retain refusals for ambiguous, conflicting and unsupported options.
3. Resolve resource arguments through the evaluated place and checked conversion at declaration-bound calls. Start with an unqualified object pointer converted implicitly to plain void pointer. Preserve exact base, owner slot, family, lifetime and extent. Independently validate the same conversion from the configured AST.
4. Distinguish contract vocabulary gaps from missing semantics before exposing stronger judgments. Reuse typed scalar operations only when the existing wire format and provider theorem can express their types.
5. Freeze, rerun both corpora separately, qualify prior receipts, and record all refusals. Keep legacy package proofs available throughout migration.
