# Increment D: composing S1's two conditional verifications (proposal for review)

Status: proposal only. Nothing here is implemented. The Lean below is the proposed text; it has not been compiled.

## 1. What D combines, and what it does not claim

Two receipts exist for `kl_http_request_body_complete` (Keel `ee63966`). Each is verified through both routes:

| Alternative | Condition, at entry | Premises | Verification |
|---|---|---|---|
| A | `req->_server_ctx == NULL` | Q1, P0–P2, E1–E12 (request reader), I1/N1/T1 | dispatch of the request's reader |
| B | `req->_server_ctx != NULL` | P0–P3 (P1 premises the non-null value), E1–E12 (connection reader), W1, C1 (from S2), I1/N1/T1 | S2 applied by `call_nullable` |

D combines these into **one function-level conditional verification**:

> For every entry state and every normal return of S1:
> - if the condition member is null at entry and A's premises hold, A's guarantees hold;
> - if it is non-null and B's premises hold, B's guarantees hold;
> - and every entry state falls under exactly one condition.

**D does not discharge any premise.** The exhaustive partition is over the branch conditions, not over the branch premises. An execution whose condition holds but whose alternative's premises fail is covered by no claim, as before. The combined evidence must say so explicitly.

**Two design choices:**
- **Combine contracts, not graphs.** D combines qualified conditional contracts at the claim level. It adds no executable resource model.
- **The kernel is untouched**, and so is the executable semantics of `ResourceCFG.lean`.

## 2. Formal representation (new file `formal/lean/Alternatives.lean`; imports `Std` only)

The composition is a statement about two already-verified conditional claims over the **same** function's executions. It is parametric in the entry-state and run types, so it neither depends on nor changes the resource model.

```lean
namespace CRust.Alternatives

-- One function's executions: entry states, normal returns, and the run relation (from this entry, this return).
-- Shared by both alternatives: this is the "same configured function" requirement at the formal level.
structure Function where
  Entry : Type
  Run : Type
  Returns : Entry → Run → Prop

-- An independently verified conditional claim: under its condition and its premises, every normal return
-- satisfies its guarantee. `verified` is supplied by the existing per-alternative verification (the checkers'
-- correspondence and the per-graph soundness theorems), the same trust boundary as each alternative alone.
structure Alternative (F : Function) where
  condition : F.Entry → Prop
  premises : F.Entry → Prop
  guarantee : F.Entry → F.Run → Prop
  verified : ∀ e r, condition e → premises e → F.Returns e r → guarantee e r

-- The conditions partition the entry states: exactly one holds.
def Partition {F : Function} (A B : Alternative F) : Prop :=
  ∀ e, (A.condition e ∨ B.condition e) ∧ ¬ (A.condition e ∧ B.condition e)

-- The combined premises: each alternative's premises under its own condition only (never unconditionally).
def combinedPremises {F : Function} (A B : Alternative F) (e : F.Entry) : Prop :=
  (A.condition e → A.premises e) ∧ (B.condition e → B.premises e)

-- The combined guarantee: each alternative's guarantee under its own condition only.
def combinedGuarantee {F : Function} (A B : Alternative F) (e : F.Entry) (r : F.Run) : Prop :=
  (A.condition e → A.guarantee e r) ∧ (B.condition e → B.guarantee e r)

-- Soundness of the combination.
theorem alternatives_sound {F : Function} (A B : Alternative F) :
    ∀ e r, combinedPremises A B e → F.Returns e r → combinedGuarantee A B e r

-- Coverage: under a partition, every normal return from an entry satisfying the combined premises is covered by
-- exactly the alternative whose condition holds, with that alternative's guarantee.
theorem alternatives_cover {F : Function} (A B : Alternative F) (p : Partition A B) :
    ∀ e r, combinedPremises A B e → F.Returns e r →
      (A.condition e ∧ ¬ B.condition e ∧ A.guarantee e r) ∨ (B.condition e ∧ ¬ A.condition e ∧ B.guarantee e r)

-- No cross-alternative leakage: under B's condition the combination yields B's guarantee and nothing of A's
-- (A's guarantee is not derivable from it: `leak_free` exhibits alternatives where it fails).
theorem combined_under_B {F : Function} (A B : Alternative F) (p : Partition A B) {e r}
    (hB : B.condition e) (h : combinedGuarantee A B e r) : B.guarantee e r
theorem leak_free : ∃ (F : Function) (A B : Alternative F) (p : Partition A B) (e : F.Entry) (r : F.Run),
    B.condition e ∧ combinedGuarantee A B e r ∧ ¬ A.guarantee e r

-- Premises are not discharged: a partition and both verifications do not imply the combined premises.
theorem premises_not_discharged : ∃ (F : Function) (A B : Alternative F), Partition A B ∧
    ∃ e, ¬ combinedPremises A B e

-- The null partition: one entry value, null or not (S1: the entry value of req->_server_ctx).
theorem null_partition {F : Function} {Ptr : Type} (isNull : Ptr → Prop) (v : F.Entry → Ptr)
    (A B : Alternative F) (hA : ∀ e, A.condition e ↔ isNull (v e)) (hB : ∀ e, B.condition e ↔ ¬ isNull (v e)) :
    Partition A B

end CRust.Alternatives
```

**Proof difficulty.** All of these are first-order propositional reasoning. The witnesses for `leak_free` and `premises_not_discharged` are small concrete types such as `Bool` and `Unit`.

**Expected axioms:** `propext` at most; `Classical.choice` is not needed for the null partition when the condition is decidable. They will be audited.

**Nothing in `ResourceCFG.lean` changes**, so all historical statements and axiom sets are preserved.

**What the formal layer establishes, and what it does not.**
- It establishes how the two claims compose, exhaustively and without leakage.
- It does not establish that A and B are such claims about S1's executions. That link is each alternative's existing verification, at the existing trust boundary: source correspondence by two independent checkers, the per-graph theorems, and the premises. D adds no new link and no new trust.

## 3. The combined receipt

The combined receipt is `kl_http_request_body_complete.alternatives.receipt.json`:

```json
{
  "function": {"name": "kl_http_request_body_complete", "unit_sha256": "...", "compiler": {...},
               "configuration_sha256": "...", "keel": {"revision": "ee63966...", "configured_header_sha256": "..."}},
  "condition": {"member": "_server_ctx", "designates": "KlHttpConn", "accessor": "kl_http_request_conn",
                "partition": ["null", "non-null"], "evaluated": "at entry (stable: Q1 under A, P1 under B)"},
  "alternatives": [
    {"condition": "null", "native_receipt_sha256": "...", "reference_receipt_sha256": "...",
     "graph_sha256": "...", "kernel_graph_sha256": "...", "status": ["native_verified", "verified_with_trust"],
     "premises": ["under req->_server_ctx == NULL: <row>", ...],
     "guarantees": ["under req->_server_ctx == NULL: <ensures row>", ...]},
    {"condition": "non-null", "...": "...",
     "premises": ["under req->_server_ctx != NULL: <row, including W1/C1 with their provenance from S2>", ...]}
  ],
  "coverage": "exhaustive over the branch conditions (null / non-null entry value of req->_server_ctx)",
  "premises_discharged": false,
  "verdict": "verified_under_conditional_premises"
}
```

**The validator, two independent implementations.** A native one (`crust combine`) and a Python one (`combine.py`) each recompute the combined receipt from the two alternatives' receipts and the contracts. Both must produce byte-identical output. Each implementation refuses unless all of the following hold:

1. **Same function identity:**
   - function name, unit digest and linkage;
   - compiler identity and configuration digest;
   - Keel revision and configured header, all equal across both receipts.
2. **Same condition identity:** the conditions' member, designation and accessor are equal, with opposite polarity (`null`: true and false). Exactly two alternatives.
3. **Both verified:** every alternative is native-verified and verified with trust (Lean accepted), with its embedded digests equal to the receipts given.
4. **Contract consistency:** each receipt's effective contract is its alternative's row, and the two rows differ only in `path`, `interface`, `accesses`, `calls` and `condition`.
5. **Conditional premises:** every premise row is rendered under its alternative's condition. No row is unconditional. Each alternative's premise list is exactly its receipt's, in order: no union, and no row moved between alternatives.
6. **Conditional guarantees:** the guarantee list is exactly the disjoint union of the alternatives' conditional ensures. No row relates A's reader to B's reader, or either path to the other, so no allocation identity is inferred.
7. **Provenance:** B's inherited W1 and C1 rows keep their provenance text (`inherited via the direct call of conn_body_complete…`).
8. **The literal fields:** `premises_discharged` is `false`, and the verdict is `verified_under_conditional_premises`. Never `verified`.

## 4. Qualification

**Accepted:** S1's two receipts produce a combined receipt, byte-identical from both validators.

**Controls**, each refused by both validators:
- a different unit digest;
- a different compiler or configuration digest;
- the same polarity twice, which is not exhaustive;
- one alternative only;
- three alternatives;
- another condition member, accessor or designation;
- an alternative not verified (an unsupported receipt);
- a receipt digest substitution;
- a premise row moved to the other alternative;
- an unconditional premise row;
- an extra combined guarantee (an inferred identity);
- B's provenance text stripped;
- `premises_discharged: true`.

**Formal:**
- `Alternatives.lean` compiles under the pinned toolchain;
- the axiom audit is extended to it;
- kernel-checked witnesses instantiate `alternatives_cover` with a decidable null partition over `Option Unit`.

**Release:** one complete immutable release with the new check `platform/production-keel-s1-alternatives`.

## 5. Assessment

| Question | Answer |
|---|---|
| Native resource-transition kernel modified? | No |
| Lean executable resource semantics (`ResourceCFG.lean`) modified? | No. A new, independent, parametric file |
| New trusted premise? | No. The combined premises are the alternatives' own, each under its condition |
| Historical theorem statements changed? | None |
| New executable semantics? | None. Two receipt validators (native and Python) over existing receipts |
| Estimated effort | Lean about 0.5 day; validators about 1–1.5 days; qualification and controls about 1 day; release about 0.5 day. **2.5–3.5 days** |

**S1's status after D.** "Verified under conditional premises" as a whole function, recorded as such. The premises stay trusted. It would not change F1, F7 or C1–C3. Promotion in the inventory would be a separate, explicit decision.
