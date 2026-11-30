# Independent frontend and kernel review

The reviewer implemented the kernel and reviewed the frontend independently of its author. This is an internal engineering review. A separate review of the kernel implementation and its correspondence to the model remains due.

The first frontend build accepted a TU with unmodeled file-scope assembly, marked a production-leaking conditional-compilation variant verified under trust and returned success with an empty inventory for a designated prototype. The revised frontend rejects all three fixtures. Its restricted preprocessing profile rejects even some harmless comments. The retained examples also check a VLA-bound call in the function signature and reentry to a declaration through a backward jump. Both receive unsupported diagnostics. C11 6.8p3 requires storing an indeterminate value each time an uninitialized automatic declaration is reached. Widening goto support requires modeling this effect before lifting the current forward-jump restriction.

The closed AST rules reject implicit pointer copies and arbitrary nested expressions. Path splitting in the IR preserves the correlation of loans and owners. Trusted contracts must guarantee family compatibility for every input of the declared handle type and relinquishment by every alias on destruction. Type equality alone cannot establish either fact. Multiple translation units, resource limits during Clang parsing, preprocessing under a production build and independent validation of the linked contract implementations remain qualification obligations.

Run `python3 tests/review/review.py path/to/crust` to check all five rejection fixtures.

A follow-up inspection found a second inventory omission for a designated block-scope prototype inside a legacy body. The frontend now traverses declarations throughout the TU and rejects function contracts outside file scope before emitting an inventory. local_prototype.c retains this regression.
