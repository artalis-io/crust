# Architectural dependency inventory

Scope is the local M12 tree, including unpublished files. Each row gives the primary classification and important secondary roles. A file can contain both a sound reusable operation and a proof that applies only to one program. The units inventoried here are verifier modules, rule files, configuration, models and drivers. Names in the listed overlays and normalized rule files are themselves the machine-readable inventories of bound declarations, fields and source premises.

## Execution paths

```text
annotated C → frontend/Clang AST → kernel::Program → kernel worklist → verdict

native C + overlays → production/translation + audit.cpp → Clang JSON and operand observations
    → verify.Run / method.Method / client.Client → textual package evidence → package linker
    → individual parser, window, metadata, VM and caller rules → Python composition → receipt
    → selected credit effects → manually projected CFG → Lean ParserCFG checker

package_trace → linear package witness → Lean PackageWitness importing Package
range_trace, mutation_trace, temporal interpreter ↔ differential oracles and separate Lean models
```

Arrows branching from the native AST are alternative consumers of the AST. The parser pipeline does not lower a whole multipart function to the ordinary kernel. The last two witness checkers validate different languages.

## Source inventory

| Modules or files | Dependency and classification |
|---|---|
| src/frontend/{frontend,headers,database}, include/crust.h | Reusable semantic lowering and temporary frontend limitations. Dispatch on annotation/effect names, exact declaration forms, first-member projection, exact types and supported call/statement forms. These include actual semantic side conditions and conservative syntax restrictions. No Keel or Hull API required. |
| src/kernel/{kernel,reader,driver} | Reusable IR and finite ownership analysis, including allocator/field/region operations. Fixed grammar, budgets and supported depths are restrictions on clients, independent of production parser names. |
| src/package/{package,check,link} | Separate reusable package registry and public client interpreter. A stream method leaks into this nominally generic boundary: link.cpp's transition knows an append event, starts its per-owner byte budget at zero and moves it with the owner. Its contracts are different from kernel::Program. |
| src/package/{mutation_trace,range_trace} | Reusable ideas in qualification executables built under BUILD_TESTING. Specific fixed initial states and instruction vocabularies. No ordinary C admission path into these runners. |
| production/{translation.py,audit.cpp} | Reusable frozen source namespace and native operand/layout validation. Restricted Clang 22 AST, native ABI, includes and recognized nodes constitute frontend limitations. Shared Clang implementation across observations limits independence. |
| production/{abi.py,terms12.py} | ABI comparison and closed AST normalization are reusable candidates. Spelled typedefs, named bindings and exact conversions constrain admissible sources. Terms.bind retains local names and rejects shadowing. Resolved IDs protect against name confusion but the rendered rules still depend on names. |
| production/{verify,allocator,invariant,method,client,run}.py | Mixed. Path allocation, sized release compatibility, affine comparisons and exclusive opens are reusable. Provider verification has a two-allocation existential shape. The allocator verifier expects exactly four fields including a context and three particular hook signatures. The method tracks one growing byte child and a prefix. Client lowering and ABI comparison connect those specific provider schemas. A different four-function allocator cannot be admitted merely by writing down equivalent resource effects. |
| production/{multipart,window,compact,growth,error_frame,view_callback}.py | Parameterized proof families. Nullable-slot destruction enumerates ownership inventories. Window advance, compaction, reserve, scalar-only error helpers and read-only callback bodies each have their own AST interpreter or shape checks. Each has a constrained operation/frame vocabulary. Other programs fitting a family can use it; their effects do not automatically compose in the kernel. |
| production/{construction10,factory12}.py | Application-specific proof. Constructor suffix, allocation cut, inline delimiter array, header lookup, validation, search helpers and failure returns. Actual allocation guards and binding checks have evidential value, but a new construction protocol needs a new proof. |
| production/{caller,parser_entry}.py | Forwarding callback and parser installation proofs. Specific nullable dispatch, request/context projection, parser entry signature and ordered prefix. Role selection is partly declarative. |
| production/{compose_input,counter_guard,slice_export,event_results,search_prefix}.py | Application-specific composed proof. Supply typed operations for fixed control skeletons, named return cuts, asserted edges, count bindings, match and tail publication. counter_guard names config.max_part_size. search_prefix identifies the BODY switch arm and a particular mp_find result and pointer subtraction. |
| production/consumer11.py | Application-specific. mp_chunks_drive, mp_chunks_continue, Lua calls, parser discriminator, park target and explicit branch and argument layouts. The output cells and their uses are actually checked. |
| production/{metadata12,loop12,hull_limits12,lua_copy12,retirement12}.py | Application-specific proof modules. Three string slots and helper names, multipart states/ledger, null-options/default caps, Lua interning/allocation/stack root, and Hull cancellation callback fields and dispatch order respectively. Each combines C-shape admission with domain-specific conclusions. A successful match is a scoped argument for that implementation. |
| production/{loop12,hull_limits12}.ir and {metadata12,lua_copy12}.rules | Manually encoded production-function premises. These are normalized program shapes with specific operands, fields, branches and calls. The .ir extension here does not identify the kernel's executable textual IR. |
| production/loop_witness12.py | Application-specific projection. certify requires the named parser, expected rule digest and effect inventory. projection constructs five fixed nodes and 22 edges. Lean replay checks the projected relation. Coverage of the original C CFG is a separate premise. |
| production/keel.json, multipart.json, growth.json, construction10.json, keel-{mutation,compact,errors,window,slice-export}.json, caller-llhttp.json | Declarative external role bindings or schema parameters. These name actual functions, allocator operations, concrete types, fields, output slots and tags. They do not define new effects or provide evidence that C implements them. Their interpretation resides in the Python checker. |
| src/production/{CMakeLists.txt,launcher.in}, top-level CMakeLists.txt, tests/production/caller.cmake | Qualification/build wiring. Native targets, paths and fixtures belong with consumers. The top-level frontend option also unconditionally configures production and its plugin/Python dependencies. |
| ci/{qualify_keel,qualify_multipart,keel_inventory}.py, ci/keel-{m10,m11}-policy.json | Qualification fixtures and executable application-specific proof composition. The drivers choose translation units, rule invocations, substitutions and trust/coverage inventories. Binding to a source revision is evidence of identity. ci/coverage.py and manifest.json separately track generic fixture coverage. |
| tests/{keel,production}, production documentation and receipts | Legitimate consumer fixtures, including source mutations and native tests. Their specialized API names are appropriate. They qualify the interpretations above. They do not belong on the execution path of the generic C checker. |
| formal/lean/{Ownership,Construction,Interface,Package,Mutation,View,Range,Temporal,PackageWitness} | Reusable standalone abstract models or checkers, with distinct representations and restrictions. formal/tla/Retirement.tla is a bounded protocol fixture. |
| formal/lean/{InputComposition,SearchPrefix,MultipartLedger,ParserCFG} | Scalar lemmas have potential reuse. The chosen ledger, guards, output protocol, graph vocabulary and ticket modes are proof developments motivated by the multipart application. ParserCFG is a real independent checker for its own abstract semantics. |

## Locations, identity and trust

Source cuts in construction10, compact and slice_export report derived byte offsets. counter_guard joins these offsets to operations in the same parsed function. translation and audit.cpp compare node locations and selected operands. We found dependencies on fixed **statement positions**, source paths, layout offsets, ABI types, operation ordering and tag values. We did not find a production verdict granted solely because a C filename had a particular line number or its bytes matched a previously approved Git blob. Source/rule identity and semantic equivalence are different checks.

The important digest exception is architectural. loop_witness12.certify checks a status, function name and normalized-rule digest before projecting a supplied effect list. The qualification driver obtains the receipt in process from checked source. Calling this helper on arbitrary JSON would bypass that provenance assumption. Its replay could succeed for a graph unrelated to the presented C. Likewise structurally matching rule files leaves proof of the rule interpretation in the trusted implementation. These are potential soundness defects **if** either boundary is promoted to a general proof of C validity. They are not demonstrated false acceptances of the end-to-end production command.

[Semantic and witness assessment](audit-semantics.md) · [Executable generality experiments](audit-independent.md) · [Metamorphic evidence](audit-metamorphic.md)

One literal source-position dependency exists in the generic header reader: it recognizes a conventional guard at line 1 and its matching definition at line 2. This is a conservative preprocessing limitation independent of consumer code. The loop checker additionally requires a 76-byte delimiter representation. Both constrain admission, at different layers. [Header reader](../src/frontend/headers.cpp) · [Delimiter requirement](../src/production/loop12.py)

## Exact bindings worth following during extraction

- Factory and allocator roles, three hook names, concrete allocation, child extent, first-member base and destructor slot are listed in the [buffer overlay](../src/production/keel.json). The [allocator ABI checker](../src/production/allocator.py) supplies the required context layout and wrapper bodies.
- Multipart inventory binds five owners: cur_name, cur_filename and cur_ctype at stored length plus one, and input_buf and hdr at the stored capacities. The borrowed input alias is separately named. The fixed three-slot metadata interpreter then projects part of that declarative inventory into a new representation. [Inventory](../src/production/multipart.json) · [Metadata interpreter and helper signatures](../src/production/metadata12.py)
- The return contract binds KL_HTTP_MP_EVT_PART_DATA, data, data_len, input_consumed, current_part_size, found, body_len and safe. The consumer additionally requires KL_HTTP_MP_EVT_NEED_DATA and named continuation functions. [Output schema](../src/production/keel-slice-export.json) · [Consumer branch admission](../src/production/consumer11.py)
- The complete stored parser premise records the enum states, transitions, callbacks, scalar expressions and member projections. The other three stored programs fix metadata helper bodies, Hull route-option defaults and Lua object construction respectively. These are the exact operands for reproducible inspection. [Parser](../src/production/loop12.ir) · [Metadata](../src/production/metadata12.rules) · [Route configuration](../src/production/hull_limits12.ir) · [Lua strings](../src/production/lua_copy12.rules)
- Some bindings have no overlay at all. The factory prefix signature table, matched-search body/offset substitution and wrapper cancellation/destruction order live directly in Python. Moving only the JSON and normalized rules out of the verifier would leave these dependencies in place. [Factory](../src/production/factory12.py) · [Search](../src/production/search_prefix.py) · [Teardown](../src/production/retirement12.py)
