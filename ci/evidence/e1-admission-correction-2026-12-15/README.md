# Evidence: E1 admission correction (2026-12-15)

These are the original records of the correction described in
[docs/production/e1-admission-correction.md](../../../docs/production/e1-admission-correction.md), copied unchanged
from the runs. Nothing was regenerated.

| Path | Contents |
|---|---|
| `resourcecfg.diff` | the complete change to `formal/lean/ResourceCFG.lean`: the parenthesized argument check and the separate agreement conjunct, and the one proof projection |
| `focused/` | the focused qualification run on frozen sources (`sources.sha256` recorded before and checked after; `changed.txt` empty; the compiled model byte-identical to its sources). Graph suite 45/45; non-vacuity; axiom audit (`axioms.txt`, 580 theorems); `on_body` 25/25; S4 31/31; S2 34/34; dispatch-source 65/65 and 18/18 |
| `receipts/` | the three production receipts produced by that run under the corrected model |
| `probes/receipts-comparison.txt` | the comparison against the committed receipts: S4 and S2 identical in every semantic field; `on_body` differing only in the provider unit's absolute path (the committed receipt's former `/private/tmp` checkout), with an identical content digest and binding checks |
| `probes/reachability.txt` | reachability probes P0–P6, run against the uncorrected and the corrected model, native and Lean. Every probe has the same verdict on both models |
| `probes/direct-before-after.txt` | the direct admission control on both models. The uncorrected model admitted the inconsistent zero-input state (`inputs=0 … inconsistent=true`); the corrected model refuses it |
| `probes/probe.py`, `probes/E1Admission.lean`, `probes/compare_receipts.py` | the scripts that produced the probe files |

**What the reachability probes show:**
- **P1, P2:** nulling a live child is refused at the instruction in both routes.
- **P3, P3a:** releasing a non-nullable child is outside an exclusive receiver's authority.
- **P3n, P5:** a dispatch after an untested release, or after a release that was not nulled, is refused by
  receiver readiness (native check 3).
- **P4:** an untested release of a nullable child fails on its null start.
- **P0, P6:** the consistent states are accepted by both routes.

**Limitations:**
- The redundancy of the agreement conjunct on reachable admitted states is argued (from the admitted operation
  profile and these probes), not proved.
- There is no native direct admission control: the kernel's admission internals are not exposed to unit tests.
