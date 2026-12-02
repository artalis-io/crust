# F3 function contracts and applicability

The parent revision is 6bf8570. Both earlier twenty-function selections are development data. The independent selection was sealed before verifier edits with SHA-256 d55abe15ce6ce52f8957ac443cfe056a0c388f6265472f4ce1087f5bb2291fcd.

| Restriction | Origin and decision |
|---|---|
| Package schemas 1, 2 and 4 and their mandatory role groups | Historical package interfaces and specialized source producers. Preserve their receipts. Standalone declaration clauses need no package or companions. Package-specific aggregate exports cannot be assumed from a standalone signature. |
| Signed-int-only field/result and const-only receiver | Historical binding and wire restrictions. Existing shared entry, field access and parametric return theorem are typed. Encode the Clang canonical signedness, rank and width in the projection. A non-const receiver may supply a shared permission under the same read-only body proof. |
| Scalar-only closed functions, resource-only or mixed call arguments, void consumption | Different execution contexts. Closed invocation replay and parametric provider replay have different entry judgments. Existing call formal positions and evaluated arguments remain authoritative. A general scalar provider with arbitrary scalar preconditions would require a parametric scalar entry judgment. |
| Arbitrary parameter ordinal versus single designated field receiver | Actual declaration ordinals are checked. The existing field-return theorem quantifies over one nullable resource; adding another independently mutable receiver would change its frame. |
| Standalone postcondition vocabulary | The configured overlay accepts permissions, effects and a result separately from evidence. The checked combinations normalize into the same binding and execution used by historical standalone rows. Unknown premises or postconditions refuse. No new package schema, lowering visitor or execution interpreter was added. |
| Mutable receiver | The existing checked store acts on a created byte-owner slot with known layout, guaranteed alignment and actual RHS. An incoming loan refers to a different slot. Treating the loan as a locally created owner would change write authority and lifetime. Parametric loan-to-backing store execution and a framed, updated postcondition are missing. |
| Cleanup of owned children | Existing package and external-helper effects require particular owner and child bindings. A live pointer field does not prove a separately owned child, allocation family, release extent or remaining receiver invariant. There is no general standalone entry and exit judgment for this combination. |
| Cross-unit imports | The qualified linked interface still uses its checked signed-int declaration mapping. Wider standalone provider receipts do not enlarge R5/R6 caller compatibility. |

## Supported signature and clauses

On the configured target, signed and unsigned int, long and long long fields and results may share one exact canonical type; typedefs including size_t resolve through Clang. A source load must produce that type. A zero literal can undergo an implicit integer conversion that preserves its value. Other value-changing return conversions refuse. Null fallbacks are bounded by the signed 64-bit wire literal range and the actual destination type. Field values in the parametric theorem range over the full declared type. Smaller types subject to promotions, plain char, enum, floating and aggregate results remain outside this extension.

A nullable field result names its formal parameter, member declaration and null constant. It entails initialized typed storage when present and preservation of the incoming resource frame. A void cleanup can combine distinct owned parameters with shared inputs and consume only the designated owners. A closed scalar result has an empty input inventory. Evidence is selected separately as a verified definition or an assumed external callee where the existing checker permits it.

For example, the following overlay qualifies a definition under the stated incoming permission.

```json
[{"function":"count","linkage":"external","evidence":"definition",
  "permissions":[{"parameter":0,"permission":"nullable_shared"}],
  "effects":[],"result":{"member_of":0,"member":"n","on_null":0}}]
```

Source correspondence compares the configured field identity, canonical type and target width, both source paths and the graph. The generated proof checks against both the decoded graph and an expected theorem instantiated with the declaration's type. The producer's proposed certificate supplies no trusted result value. Native provider syntax validation and independently checked parametric provider safety are distinct judgments. No whole-CFG arithmetic claim follows.

The contract surface gained one compositional spelling with three supported clause combinations. The three historical package schema versions, four legacy standalone effect tags, and independent lowering/validation split remain. This is a migration with measurable receipt reach, not elimination of the legacy package producers. General typed call arguments in the existing call model do not by themselves authorize arbitrary C provider signatures.
