# Frozen R7 horizontal qualification

The unchanged R6 caller has a verified closed lifecycle. The independent R7 selection produced **0 source-level ownership judgments in 20 previously unqualified production definitions**. The first loss was configured compilation-profile admission. After that, contract expression, declaration binding and call lowering account for the remainder. No selected function reached ownership analysis. This experiment provides no estimate of the ownership checker’s accuracy on functions that reach it.

| Project | Selected | Native C objects | Configured frontend | Proposed provider overlays | Successful binding | CFG / native ownership / Lean receipt |
|---|---:|---:|---:|---:|---:|---:|
| Keel | 4 | 4 | 4 | 1 | 0 | 0 / 0 / 0 |
| Hull | 5 | 5 | 0 | 2 | 0 | 0 / 0 / 0 |
| bitnet.c | 4 | 4 | 0 | 2 | 0 | 0 / 0 / 0 |
| Inkleberry | 3 | 3 | 0 | 2 | 0 | 0 / 0 / 0 |
| OTTO | 3 | 3 | 3 | 1 | 1 | 0 / 0 / 0 |
| Lua | 1 | 1 | 1 | 0 | 0 | 0 / 0 / 0 |
| **Total** | **20** | **20** | **8** | **8** | **1** | **0 / 0 / 0** |

* Eight Hull and Inkleberry definitions stopped at macro configuration admission. Four bitnet.c definitions stopped at compiler flag admission. The production flags were retained.
* Six of the eight admitted bodies lacked an adequate standalone contract for the intended effect. Examples include storing a borrowed span, moving an owned field to the result, and returning a descriptor whose validity depends on an external call. The inventory records the intended effects for all twenty definitions.
* Of the two admitted bodies with an overlay, Keel’s `kl_datagram_provider_caps` returns an unsigned member. The frozen inspector contract requires signed C `int`. OTTO’s `fw_free_json` calls `free` on a `char *` owner. Its diagnostic comes from the shared lowerer after successful declaration binding. Lowering requires the actual pointer type to match the formal exactly. The proposed owned-input contract covers a non-null allocation base and uses an assumed external release effect. No provider receipt was issued.
* There were zero verified positives eligible for positive-derived adversarial variants. The horizontal false-acceptance and false-rejection rates are unmeasured. Configured frontend refusals count as unsupported. No ownership violation was demonstrated. Independent review checked the two attempted overlays and these classifications.

## Scope and reproducibility

An independent selector sealed four functions in each obligation class before the first attempt. The sample is purposive. Twelve selected definitions already had a documented barrier to expressing their complete intended effect through the public contract surface. Several involve external effects. This limits what the sample can establish about horizontal reuse **within** the qualified semantic profile. It also exposes a genuine cost to reaching the kernel from ordinary C. All twenty selections remain in the denominator. The sealed 100-function Keel survey has a different selection and judgment protocol.

The burden was zero production edits, zero new inline annotations, eight proposed definition overlays and two proposed assumed callee declarations. No successful receipt consumed those assumptions. The row data retains the original configured flags, source digests, refusal diagnostics and elapsed seconds for native object compilation, configured admission and attempted contract verification. [Selection](selection.json) · [Per-function results](results.json) · [Measurement harness](measure.py)

The runner used the frozen arm64 macOS verifier, Clang 22.1.8 and the configured macOS SDK. The first harness attempt detected that the local Inkleberry checkout differed from the sealed source. The next attempt against pinned checkouts exposed missing gitlink dependencies. Final measurement used isolated checkouts of the recorded commits and populated the exact Hull and OTTO submodule commits. Independent review also identified that the initial native baseline used syntax checking. The final baseline compiles each selected translation unit to an object. None of these corrections changed the selected functions, verifier, contracts or production sources.

For reproduction, check out each project at the recorded revision under a common projects directory, including its pinned submodules. Build the verifier and Lean checker from the recorded candidate manifest. Pass their containing candidate directory to the harness.

```sh
python3 tests/ownership_adoption/r7/measure.py \
  --candidate "$candidate" --projects "$projects" --clang "$clang" \
  --selection tests/ownership_adoption/r7/selection.json \
  --seal 959a98387e0456f42603c6ea86b41e95b0cc4202dd91f6cf304a29e5d2d47a0f \
  --output "$results"
```

## Architectural assessment

Keep the common call, memory and scalar execution semantics fixed. The most direct next experiment is a declaration-bound, base-preserving conversion from an object pointer to the release function’s `void *` parameter, with independent checks for allocator family, lifetime, authority and an unchanged base address. OTTO supplies a small observed lowering refusal for that experiment. The configuration refusals span three independent projects and merit a separate dependency-scoped admission study. Preserve the twenty frozen outcomes when measuring either change.
