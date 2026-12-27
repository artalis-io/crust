# CRust 2 — R2 summary

**The Python and Lean implementations generated identical verification conditions for all five development functions. No production property has been proved yet.**

## Results

- R0/R1 was published in three signed commits through [f48b5d7](https://github.com/artalis-io/crust/commit/f48b5d779596b69a82298ed8554a620c9b104508). [Hosted Linux qualification](https://github.com/artalis-io/crust/actions/runs/52112220297) passed 5/5. The experimental frontend and R2 were tested locally.
- Lean checked 57 new statements covering opaque ownership, lifetime changes, release, signed arithmetic and conservative handling of unknown effects.
- Both implementations generated 3,102 obligation entries across 552 source occurrences and rejected all 108 corrupted cases. All obligations remain open.

## Next decision

R3 would connect local proofs across complete execution paths, including allocation failure, ownership transfer and destruction. The estimate is **8–13 working days**. R4 would test cross-file reuse after freezing the executable, with another **4–7 working days** estimated.

R2 remains uncommitted for review. The holdout is untouched. CRust 1 remains frozen at `062251d`.

[Full report](r2/README.md) · [Formal statements](r2/evidence/statements.txt) · [Qualification evidence](r2/evidence/qualification.json)
