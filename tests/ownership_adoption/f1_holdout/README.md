# F1 frozen frontend adoption

The original 17 functions and the prior six holdouts retain their source pins, compiler profile, overlays and verification designations. An independent agent selected six more definitions from two previously untested components vendored at the pinned Hull revision. The additional selection was sealed before candidate measurements with SHA-256 `302bd56b3d8c295dbe6411316c82218797a3d29569b5ad3373146f35dd736247`. All twenty-nine definitions were compiled on the arm64 macOS C11 profile. The selection samples distinct operations and is not a statistical sample of C software.

| Additional definition | Source operation and next proof obligation |
|---|---|
| log.c `log_set_level` | Store an integer in the global logger. A public verification boundary must account for mutation of that global. |
| log.c `log_level_string` | Index the global level-name table and return a static string. The API needs an in-range level for the table access. |
| log.c `log_add_callback` | Search for an empty callback slot, then store a function pointer and caller data. The data lifetime depends on retention. |
| sh_json `sh_json_string_len` | Read a scalar from the active member of a tagged union after guarding a nullable input. |
| sh_json `sh_json_as_string` | Return either the caller's fallback or a string owned by the parsed document. Those alternatives have different borrowing sources. |
| sh_json `sh_json_array_get` | Return a nullable, arena-dependent element through an index checked against the selected array's count. |

The primary verification path retains the prior source designations, contract assumptions, whole-function CFG requirement and witness scope. The additional cohort uses one temporary verification designation per definition, with no proposed primitive contracts or upstream changes. Each configured admission attempt takes the function name and a frozen compilation profile. That independent attempt establishes a front-end audit only. An audited body contributes zero whole-function ownership, arithmetic or independently witnessed judgments. An operand audit and a full implementation proof therefore occupy separate columns.

## Reproduction

`freeze.py --build BUILD --snapshot NEW_DIRECTORY` copies the general sources, kernel, frontend, admission plugin, annotation header and formal model. It compares all member digests before and after the freeze. Supply the pinned toolchain and source checkouts described in the original [campaign instructions](../corpus/README.md).

- `configured.py --snapshot SNAP --clang CLANG --system SYSTEM_INCLUDES --keel KEEL --hull HULL --curl CURL --output FILE` runs the configured definition audit on all 29 pinned functions.
- `fixed.py --snapshot SNAP --cohort-runner corpus` and `fixed.py --snapshot SNAP --cohort-runner holdout_next` accept the respective existing runner's arguments, including the underlying Lean executable when using the SHA-checked module cache.
- `run.py --snapshot SNAP --clang CLANG --system SYSTEM_INCLUDES --hull HULL --output FILE` compiles the new definitions, runs their source-designation verification and captures the separate operand audit.
- `compare.py` checks identical selected definitions, results, proof scope, trust, contracts, CFG digests and first refusals before reusing prior whole-definition funnel classifications. A change to any such field requires fresh classification. Timings are local wall-clock samples with overlapping invocations and must not be summed.

## Local frozen results

| Cohort | Native C11 | Configured source audit | Primary contract admitted | Primary whole-function ownership and independent proof | Conditional call site |
|---|---:|---:|---:|---:|---:|
| Original 17 | 17/17 | 15/17 (88.2%) | 4/17 | 3/17 (17.6%) | 1/17 |
| Prior six-function holdout | 6/6 | 5/6 (83.3%) | 0/6 | 0/6 | 0/6 |
| New six-function holdout | 6/6 | 6/6 (100%) | 0/6 | 0/6 | 0/6 |

The final frozen engine has digest `1a0f6fec47b92079b2d8818160421bffa02a79776812d93f92d2c688633a44eb` across 61 manifest entries. The standalone audit reached every Keel and Hull selection. Three miniz selections exceeded the configured frontend's 96 MiB serialized AST budget. All other configured source audits completed. The primary proofs retain their original contract shapes. The 17-function funnel still counts 17 native, seven through preprocessing, four through declaration and applicable contract checks, and three whole-function CFGs, ownership checks and accepted independent witnesses. Neither holdout reached ownership on its primary path. No selected run demonstrated a resource violation. All existing verdicts, trusted contracts and proof scopes matched the reproduced baseline. The additional auditable definitions provide targets for shared lowering and declaration binding.

[Configured per-function results and freeze manifest](configured.json) · [Primary funnel, proof scopes, trusts, timings and costs](comparison.json) · [New cohort baseline](baseline.json)

The subsequent [configured lowering campaign](configured-lowering.json) keeps these cohorts and their original attempts fixed. A separate declaration-bound overlay for Keel's stdlib release adds one whole-function judgment to the prior holdout. Its [receipt](../keel/stdlib_free.receipt.json) states the additional caller precondition, trusted release primitive and independent witness.
