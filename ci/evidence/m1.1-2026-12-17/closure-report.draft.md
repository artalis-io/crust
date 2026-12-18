# M1.1 closure (for review)

M1 (`89af894`, `39c4690`, `e1e77f4`, signed, local) was provisionally accepted. M1.1 closes the six items of the
review. Not pushed, frozen or tagged. No recursion, caching, expanded depth, new language features or production
adoption changes.

## A. Decoder compatibility

- **Theorem `decodeCallerNested_flat`.** On every input with:
  - `flatForm source` (a decidable predicate: the legacy form);
  - `inputContract source`;
  - `embeddedCount source ≤ 16`;

  `decodeCallerNested source = decodeCaller source`. Its axioms are `propext` and `Quot.sound`.
- **What `flatForm` requires:**
  - `provider N` blocks without nested blocks or direct targets, each closed by exactly `end_provider`, before the
    first block, with 32-bit ids;
  - for each embedded text, that splitting it at line feeds and joining it again gives it back.

  Lean core has no `String.splitOn`/`intercalate` round-trip lemma, so the round trip is checked as part of the
  predicate, not assumed.
- **Supporting lemmas:**
  - `split_agree`: the legacy and nested line splitters agree on flat line sequences;
  - `split_noHeaders`;
  - `decodeCallerAt_flatChild`: a flat embedded text decodes at any depth exactly as `decodeFunctionGraph` does;
  - `mapM_flat`, `filter_tagFlat`;
  - `decodeFunctionGraph_targets`: a decoded flat graph has no targets, from the decoder's own
    `guard (p = admittedProgram)`;
  - `guard_some_iff`.
- **One decoder, no selection.** `decodeCallerCLI` is now `decodeCallerNested`. `m1Markers` and the legacy path are
  gone from the CLI, so a failed nested decode is final.
- **Flat differential (`platform/direct-calls-decoder`).**
  - Of 98 caller graphs, 73 are accepted by the legacy decoder. All 73 are in the theorem's domain, and on each,
    `decodeCallerNested` equals `decodeCaller`.
  - The only graphs the CLI accepts that the legacy decoder refuses are the two M1 nested fixtures, which are not
    `flatForm`.
- **Malformed, mixed and ambiguous sequences.** The native kernel and Lean give the same verdict on all 17:
  - indented headers;
  - extra or misspelled words;
  - non-numeric and 2^32 ids;
  - stray, missing and extra `end_provider`;
  - `provider 1 2 3` inside a block;
  - a block after the first block;
  - the same id embedded both direct and indirect;
  - self-nesting;
  - a flat provider also marked `direct`. Both accept this: the summary is the same, and a `dispatch` still needs its
    interface binding.

## B. Canonical input contract

- **One language, natively and in Lean** (`reader.cpp` `canonicalInput`; Lean `inputContract`, `providersFirst`):
  - at most 1 MiB (1 048 576 bytes, every byte counted);
  - printable ASCII and line feeds only;
  - one optional final line feed;
  - every line non-blank and at most 4096 bytes: indentation, then tokens separated by single spaces, with no trailing
    space;
  - headers only unindented, by exact words, with 32-bit ids, before the level's first block;
  - depth 3 and 16 embedded occurrences, as before.
- **Boundary tests (16, native = Lean in each):**
  - exactly 1 MiB, and one byte more;
  - 4096 and 4097-byte lines;
  - no final, and two final, line feeds;
  - blank and whitespace-only lines;
  - indentation, trailing spaces, double spaces;
  - tab, CR, non-ASCII, control characters;
  - the empty text.
- **Production compatibility.** Every crust-ir text in the repository conforms (the largest is 17 KB), except the
  deliberately non-ASCII encoding controls of the correspondence checkers, which use their own reader.
  `src/production/loop12.ir` and `hull_limits12.ir` belong to another format.
  - Accepted receipts are unchanged: graph digests are identical under the pre-M1 build (§F).
  - The release-tier run covers every family.
- **Large-input scaling (investigated, not changed).**
  - `inputContract` is linear.
  - Both line splitters, legacy `decodeCaller.go` and `splitEmbedded`, are quadratic: they build lists with
    `rest ++ [l]` and `cur ++ [l]`. One-character lines take 0.5, 1.3 and 3.8 s at 10 000, 20 000 and 40 000 lines.
  - Extrapolated to a 1 MiB input of about 520 000 lines, that is roughly 10 minutes. The 60 s replay limit refuses
    such inputs, but the cost is real.
  - The fix is reversed accumulators. It is proposed separately, since it touches `splitEmbedded`'s proofs.
  - The earlier hour-long case was `m1Markers` scanning 4 MiB with the same pattern; it is no longer on the CLI path.

## C. Verification identity

- **The dependency-closure invariant.** A unit's dependency closure is a function of its bytes and the run's
  configuration. The frozen preprocessing resolves quoted includes only through the configured include directories,
  never the unit's own directory (verified: a sibling header is not found).
- **Configuration is fixed throughout a run.** Every dependency is verified with the run's exact options. Binding
  check 5 compares each receipt's effective configuration with the caller's.
- **The tree identity** is the unit content digest, the run's configuration digest, the function and the linkage. It
  is conservative: two definitions sharing an identity can only cause a false cycle refusal.
- **Lowered semantics are pinned.** The pinned verified-graph digest pins them, including the record layouts the
  graph embeds.
- **Controls (`platform/direct-calls-nested`, both routes).** One unit's bytes under three configurations give three
  different verified graphs:
  - its included header from `identity/a`;
  - from `identity/b`;
  - with `-DG_PAUSED_RESULT=3`.

  g pinned under one configuration and run under another is refused by the graph pin, under both the include
  directory and the `-D` variant. Re-pinned under the same configuration, it is accepted.

## D. Premise propagation

- **One classification per route, callable alone.**
  - Native: `classifyCalleePremises`, used by the route and by `crust classify-premises`.
  - Python: `dispatch_binding.classify_callee_premises`, used by `check.py`.
  - `E` classes outside 1–12 and over-long numeric keys are now unknown, so they are refused.
- **An independent auditor** in the nested harness reads only the receipts, never either classification.
  - Every callee premise must be discharged with the reason its class fixes, or propagated: present exactly once,
    with its provenance hop.
  - Every inherited row of the caller must come from exactly one callee premise.
  - The embedded graph must be the callee receipt's own.
- **Mutation controls, each refused by the auditor:**
  - a propagated premise dropped;
  - an inherited premise turned into a discharged one;
  - the intermediate hop (via g) removed;
  - an unsourced inherited row added;
  - an unknown class injected into h's receipt;
  - h's summary substituted by h′'s, from another verified unit.
- **Unknown class through the routes.** On a synthetic verified-summary fixture with an injected `X1` class, both
  classifications refuse, with identical messages. On h's real premises, both reproduce f's recorded accounting
  exactly.

## E. Non-vacuity coverage

| Mechanism | What it covers | Classes | Hypotheses |
|---|---|---|---|
| Kernel `decide`, flat (`M1Witness`) | a direct call of completion from a live caller | the retained class (one successor) | `callAdmitted`; successors; the negative without the direct mark |
| Kernel `decide`, nested (`M1Witness.Nested`) | a direct call of a callee that dispatches completion; no inputs, entry scalars or relations | retained (value 0, live entry) | every hypothesis of `call_summary_sound`, including a `Returns` derivation through the callee's dispatch; `summaryOf` link; both admissions |
| Kernel `decide`, L3 (`L3Witness`, pre-M1) | dispatch | retained, replaced, null | `dispatch_ranges_sound` and `dispatch_replace_extent` fully; E1 applicability; E2 |
| Evaluated, flat (`NonVacuity.witness`) | on_body (production), APPEND_COMPLETE, E1 caller | retained, replaced, null | the internal hypotheses of `dispatch_summary_sound`; semantic premises |
| Evaluated, nested (`nestedWitness`) | the decoded f→h→g→feed_impl chain and f′, at every level | retained and replaced, values −1/0/1, live entry | every internal hypothesis of `call_summary_sound`/`dispatch_summary_sound`; each applicable class covered; h's returns through g's summary (73 returns) |
| Evaluated equations (`admissionEquations`) | on_body, APPEND_COMPLETE, E1 caller, and each level of the chain | — | `dispatchAdmitted_eq` and the `callAdmitted` counterpart, both sides equal at every point, for admitted and refuted variants (31 evaluations) |

**Not covered by any witness:** a null class through a direct call. The chain's entries premise a live child, and
the null class is covered for dispatch only.

## F. Receipt compatibility

The pre-M1 build (`3a17bd6`, exported with `git archive`) and the current build verified the same inputs (an L3c
provider and an E2/L3c caller) by both routes:
- every baseline value is unchanged, apart from the build-identity digests (the executable, the audit plugin and the
  Lean model);
- status and graph digests are unchanged;
- the only additions are `kernel_ir`, `dependency_tree` and `dispatch_providers[].kind`/`premises`.

The release snapshot has no git history to rebuild the baseline from, so this is recorded evidence
(`tests/contracts/direct_calls/receipts.py`, archived), not a registered release check. The production harnesses,
which consume receipts, pass.

Accepted as decided: the alternative g′ mutation, the early self-binding refusal, and the dependency-limit ordering.

## Qualification

GATE_RESULT

RELEASE_RESULT
